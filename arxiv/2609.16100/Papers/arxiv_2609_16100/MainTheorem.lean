module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.Interpolation
public import Papers.arxiv_2609_16100.Parameters

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2609_16100.GaussianVolume
import Papers.arxiv_2609_16100.MomentBounds
import Papers.arxiv_2609_16100.SmoothWeight
import Papers.arxiv_2609_16100.TiltedDensity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Spencer Theorem

This module completes the formalization of Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the
Matrix Spencer Theorem* (`arXiv:2609.16100`), proved without extra hypothesis parameters via
`moment_bounds` under standard Lean axioms.

Combining `hasDerivAt_neg_logPartitionF`, `moment_bounds`, and `neg_logPartitionF_deriv_bound`
yields $-F'(t) \le n / 10$ for $t \in (0, 1]$, hence $Z_1 = \exp(F(1)) \ge e^{-n/10}$ by the mean
value theorem. Since $W_{b,\alpha}(X) \le \mathbf{1}_{\{\|X\| < 1\}}$, Giannopoulos's partial
coloring lemma gives a partial coloring $x \in \{-1, 0, 1\}^n$ with at least $n/4$ nonzero entries
and $\|\sum_i x_i A_i\| \le 360 d^{1/3} n^{1/6}$. Iterating partial colorings over surviving
active indices gives a full $\{-1, 1\}^d$ signing with discrepancy at most $8640 \sqrt{d}$.

## Main declarations

- `Papers.«arxiv-2609.16100».neg_logPartitionF_deriv_le`: interpolation derivative bound
  $-F'(t) \le n / 10$ for $t \in (0, 1]$.
- `Papers.«arxiv-2609.16100».gaussian_volume_lower_bound`: Gaussian volume lower bound
  $e^{-n/10} \le \gamma_n(\{g \mid \|X(g)\| < 1\})$.
- `Papers.«arxiv-2609.16100».partial_coloring_matrix_spencer`: one-round partial coloring of
  $n \le d$ symmetric contractions with at least $n / 4$ signs and discrepancy
  $360 d^{1/3} n^{1/6}$.
- `Papers.«arxiv-2609.16100».matrix_spencer_explicit`,
  `Papers.«arxiv-2609.16100».matrix_spencer`: full Matrix Spencer theorem with explicit constant
  $C = 8640$ for every $d \in \mathbb{N}$ (including $d = 0$), proved without extra hypothesis
  parameters via `moment_bounds` under standard Lean axioms.
- `Papers.«arxiv-2609.16100».pauliXZ_noncommuting_witness`: joint satisfiability and
  standard-Lean-axioms-only discrepancy verification on the non-commuting Pauli $X, Z$ matrices.

## Source correspondence

- Section 1 (`\label{sec:introduction}`), Theorem `\label{thm:spencer}`:
  `matrix_spencer_explicit`, `matrix_spencer`.
- Section 2 (`\label{sec:general}`), eqs. `\eqref{eq1}`–`\eqref{eq3}` and paragraph
  "Finishing the Proof": `neg_logPartitionF_deriv_le`, `gaussian_volume_lower_bound`,
  `partial_coloring_matrix_spencer`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_16100

private lemma hasDerivAt_neg_logPartitionF_explicit {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ -logPartitionF (bParam spencerL d n) (alphaParam spencerL d n)
        (partialRadius spencerL d n) A hA_herm s)
      ((2 / t) *
        (bParam spencerL d n *
          (∫ g, (t • rescaledMatrix (partialRadius spencerL d n) A g) ^ 2
            ∂(tiltedMeasure (bParam spencerL d n) (alphaParam spencerL d n)
              (partialRadius spencerL d n) A hA_herm t)).trace +
          alphaParam spencerL d n *
          (∫ g, (t • rescaledMatrix (partialRadius spencerL d n) A g) ^ 4 *
              (1 - t • rescaledMatrix (partialRadius spencerL d n) A g)⁻¹
            ∂(tiltedMeasure (bParam spencerL d n) (alphaParam spencerL d n)
              (partialRadius spencerL d n) A hA_herm t)).trace))
      t := by
  have hL : (36 : ℝ) ≤ spencerL := by rw [spencerL_def]
  have hb := (bParam_pos hn hnd hL).le
  have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < alphaParam spencerL d n := by linarith [alphaParam_gt hn hnd hL]
  exact hasDerivAt_neg_logPartitionF hb hbα hα A hA_herm ht

/-- Interpolation derivative bound `-F'(t) ≤ n / 10` for `t ∈ (0, 1]`, proved without extra
hypothesis parameters via `moment_bounds` under standard Lean axioms. -/
theorem neg_logPartitionF_deriv_le {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    deriv (fun s ↦ -logPartitionF (bParam spencerL d n) (alphaParam spencerL d n)
      (partialRadius spencerL d n) A hA_herm s) t ≤ (n : ℝ) / 10 := by
  have hL : (36 : ℝ) ≤ spencerL := by rw [spencerL_def]
  set r := partialRadius spencerL d n
  set b := bParam spencerL d n
  set α := alphaParam spencerL d n
  set η := etaParam spencerL d n
  have hd := hasDerivAt_neg_logPartitionF_explicit hn hnd hA_herm ht₀
  rw [hd.deriv]
  obtain ⟨_, _, hm2, hm4⟩ := moment_bounds hn hnd hL hA_herm hA_norm ht₀.le ht₁
  have hm4' :
      (∫ g, (t • rescaledMatrix r A g) ^ 4 * (1 - t • rescaledMatrix r A g)⁻¹
        ∂(tiltedMeasure b α r A hA_herm t)).trace ≤ 128 * η ^ 2 * t ^ 4 * (d : ℝ) := by
    simpa [barrierResolvent_apply] using hm4
  have hb_nonneg := (bParam_pos hn hnd hL).le
  have hα_nonneg := (alphaParam_pos hn hnd hL).le
  have hη_nonneg := (etaParam_pos hn hnd hL).le
  have ht_ne : t ≠ 0 := ht₀.ne'
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have hstep1 :
      (2 / t) * (b * (∫ g, (t • rescaledMatrix r A g) ^ 2
          ∂(tiltedMeasure b α r A hA_herm t)).trace +
        α * (∫ g, (t • rescaledMatrix r A g) ^ 4 * (1 - t • rescaledMatrix r A g)⁻¹
          ∂(tiltedMeasure b α r A hA_herm t)).trace) ≤
        (2 / t) * (b * (8 * η * t ^ 2 * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 4 * (d : ℝ))) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hm2 hb_nonneg)
        (mul_le_mul_of_nonneg_left hm4' hα_nonneg))
      (by positivity)
  have hrew : (2 / t) * (b * (8 * η * t ^ 2 * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 4 * (d : ℝ))) =
      2 * t * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ))) := by
    field_simp
  have hinner : b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ)) ≤
      b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * (d : ℝ)) := by
    refine add_le_add_right ?_ _
    refine mul_le_mul_of_nonneg_left ?_ hα_nonneg
    calc 128 * η ^ 2 * t ^ 2 * (d : ℝ)
        ≤ 128 * η ^ 2 * 1 * (d : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht2_le (by positivity)) (Nat.cast_nonneg d)
      _ = 128 * η ^ 2 * (d : ℝ) := by ring
  have hstep2 : 2 * t * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ))) ≤
      2 * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * (d : ℝ))) := by
    have hnonneg : 0 ≤ b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ)) := by
      positivity
    calc 2 * t * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ)))
        ≤ 2 * 1 * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ = 2 * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * t ^ 2 * (d : ℝ))) := by ring
      _ ≤ 2 * (b * (8 * η * (d : ℝ)) + α * (128 * η ^ 2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
  exact hstep1.trans (hrew ▸ hstep2.trans (neg_logPartitionF_deriv_bound hn hnd))

/-- Gaussian volume lower bound `exp (-n / 10) ≤ γ_n({g | ‖rescaledMatrix r A g‖ < 1})`,
proved without extra hypothesis parameters via `moment_bounds` under standard Lean axioms. -/
theorem gaussian_volume_lower_bound {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) :
    Real.exp (-(n : ℝ) / 10) ≤
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g : EuclideanSpace ℝ (Fin n) | ‖rescaledMatrix (partialRadius spencerL d n) A g‖ < 1} := by
  have hL : (36 : ℝ) ≤ spencerL := by rw [spencerL_def]
  set r := partialRadius spencerL d n
  set b := bParam spencerL d n
  set α := alphaParam spencerL d n
  have hb := (bParam_pos hn hnd hL).le
  have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  let f : ℝ → ℝ := fun s ↦ -logPartitionF b α r A hA_herm s
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (continuous_logPartitionF hb hbα hα A hA_herm).neg.continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (deriv f s) s := fun s hs ↦
    (hasDerivAt_neg_logPartitionF_explicit hn hnd hA_herm hs.1).differentiableAt.hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one hcont hderiv
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [logPartitionF_zero, neg_zero]
  rw [hf0, sub_zero, sub_zero, div_one] at hslope
  have hc_le : deriv f c ≤ (n : ℝ) / 10 :=
    neg_logPartitionF_deriv_le hn hnd hA_herm hA_norm hc.1 hc.2.le
  have hF1 : -(n : ℝ) / 10 ≤ logPartitionF b α r A hA_herm 1 := by
    have hneg : -logPartitionF b α r A hA_herm 1 ≤ (n : ℝ) / 10 := by
      change f 1 ≤ (n : ℝ) / 10
      rw [← hslope]
      exact hc_le
    linarith
  have hexp : Real.exp (-(n : ℝ) / 10) ≤ partitionZ b α r A hA_herm 1 := by
    have hZ_pos : 0 < partitionZ b α r A hA_herm 1 := partitionZ_pos hα A hA_herm 1
    calc Real.exp (-(n : ℝ) / 10)
        ≤ Real.exp (logPartitionF b α r A hA_herm 1) := Real.exp_le_exp.mpr hF1
      _ = partitionZ b α r A hA_herm 1 := by
          rw [logPartitionF_def, Real.exp_log hZ_pos]
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let K : Set (EuclideanSpace ℝ (Fin n)) := {g | ‖rescaledMatrix r A g‖ < 1}
  have hK_eq : K = barrierDomain r A 1 := by
    ext g
    simp only [K, Set.mem_ofPred_eq, mem_barrierDomain_iff, one_smul]
  have hK_meas : MeasurableSet K := by
    rw [hK_eq]
    exact (isOpen_barrierDomain r A 1).measurableSet
  have hwt_cont : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α ((1 : ℝ) • rescaledSelfAdjoint r A hA_herm g)) :=
    (differentiable_smoothBarrierWeight d hα).continuous.comp
      ((continuous_const (y := (1 : ℝ))).smul (rescaledSelfAdjointCLM r A hA_herm).continuous)
  have hwt_int : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      smoothBarrierWeight b α ((1 : ℝ) • rescaledSelfAdjoint r A hA_herm g)) γ :=
    Integrable.of_bound hwt_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothBarrierWeight_nonneg b α _)]
      exact smoothBarrierWeight_le_one hb hbα _)
  have hK_int : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) γ :=
    (integrable_indicator_iff hK_meas).mpr integrableOn_const
  have hpt_le : ∀ g : EuclideanSpace ℝ (Fin n),
      smoothBarrierWeight b α ((1 : ℝ) • rescaledSelfAdjoint r A hA_herm g) ≤
        K.indicator (fun _ ↦ (1 : ℝ)) g := fun g ↦ by
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
      exact smoothBarrierWeight_le_one hb hbα _
    · rw [Set.indicator_of_notMem hg]
      let Y : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := (1 : ℝ) • rescaledSelfAdjoint r A hA_herm g
      have hY_eq : (Y : Matrix (Fin d) (Fin d) ℝ) = rescaledMatrix r A g := by
        change (1 : ℝ) • rescaledMatrix r A g = rescaledMatrix r A g
        rw [one_smul]
      have hg_ge : 1 ≤ ‖(Y : Matrix (Fin d) (Fin d) ℝ)‖ := by
        rw [hY_eq]
        exact not_lt.mp hg
      change smoothBarrierWeight b α Y ≤ 0
      rw [smoothBarrierWeight_eq_zero_of_one_le_norm (b := b) (α := α) hg_ge]
  have hZ_le : partitionZ b α r A hA_herm 1 ≤ γ.real K := by
    rw [partitionZ_def]
    calc ∫ g, smoothBarrierWeight b α ((1 : ℝ) • rescaledSelfAdjoint r A hA_herm g) ∂γ
        ≤ ∫ g, K.indicator (fun _ ↦ (1 : ℝ)) g ∂γ := integral_mono hwt_int hK_int hpt_le
      _ = γ.real K := integral_indicator_one hK_meas
  exact hexp.trans hZ_le

/-- **Partial coloring for Matrix Spencer**: for `1 ≤ n ≤ d` and `n` real symmetric matrices `A i`
with `‖A i‖ ≤ 1`, there exists `x : Fin n → ℝ` taking values in `{-1, 0, 1}` with at least
`n / 4` nonzero entries and `‖∑ i, x i • A i‖ ≤ 360 * d^(1/3) * n^(1/6)`, proved without extra
hypothesis parameters via `moment_bounds` under standard Lean axioms. -/
theorem partial_coloring_matrix_spencer {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) :
    ∃ x : Fin n → ℝ,
      (∀ i : Fin n, x i = -1 ∨ x i = 0 ∨ x i = 1) ∧
      (n : ℝ) / 4 ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℝ) ∧
      ‖∑ i : Fin n, x i • A i‖ ≤ 360 * (d : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hL : (36 : ℝ) ≤ spencerL := by rw [spencerL_def]
  set r := partialRadius spencerL d n
  have hr_pos : 0 < r := partialRadius_pos hn hnd hL
  let K : Set (EuclideanSpace ℝ (Fin n)) := {g | ‖rescaledMatrix r A g‖ < 1}
  have hK_eq : K = barrierDomain r A 1 := by
    ext g
    simp only [K, Set.mem_ofPred_eq, mem_barrierDomain_iff, one_smul]
  have hK_meas : MeasurableSet K := by
    rw [hK_eq]
    exact (isOpen_barrierDomain r A 1).measurableSet
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    exact convex_barrierDomain r A 1
  have hK_symm : ∀ g ∈ K, -g ∈ K := by
    intro g hg
    rw [hK_eq] at hg ⊢
    exact neg_mem_barrierDomain hg
  obtain ⟨x, hx_mem, hx_vals, hx_card⟩ := giannopoulos_partial_coloring n hn K hK_meas hK_conv
    hK_symm (gaussian_volume_lower_bound hn hnd hA_herm hA_norm)
  refine ⟨fun i ↦ x i, fun i ↦ ?_, hx_card, ?_⟩
  · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx_vals i
  · obtain ⟨y, hyK, hyx⟩ := hx_mem
    have hy_norm : ‖rescaledMatrix r A y‖ < 1 := hyK
    have hsum_eq : (∑ i : Fin n, x i • A i) = (10 * r) • rescaledMatrix r A y := by
      have hres_smul : rescaledMatrix r A ((10 : ℝ) • y) = (10 : ℝ) • rescaledMatrix r A y := by
        rw [rescaledMatrix_def, rescaledMatrix_def, smul_comm (10 : ℝ) (1 / r)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul, smul_smul]
      have hmul : r • rescaledMatrix r A x = ∑ i : Fin n, x i • A i := by
        rw [rescaledMatrix_def, smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
      have hyx' : (10 : ℝ) • y = x := hyx
      rw [← hmul, ← hyx', hres_smul, smul_smul, mul_comm r 10]
    have hnorm_lt : ‖∑ i : Fin n, x i • A i‖ < 10 * r := by
      rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have h10r : 10 * r = 360 * (d : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [show r = partialRadius spencerL d n from rfl, partialRadius_def, spencerL_def]
      ring
    exact hnorm_lt.le.trans_eq h10r

private lemma iterated_coloring_subset {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1) :
    ∀ (m : ℕ) (S : Finset (Fin d)), S.card = m →
      ∃ ε : Fin d → ℝ,
        (∀ i : Fin d, ε i = 1 ∨ ε i = -1) ∧
        ‖∑ i ∈ S, ε i • A i‖ ≤
          8640 * (d : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 6) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [Finset.card_eq_zero.mp hSm]
      refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
      simp only [Finset.sum_empty, norm_zero]
      positivity
    · have hmd : m ≤ d := by
        calc m = S.card := hSm.symm
          _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ S
          _ = d := Fintype.card_fin d
      let e : S ≃ Fin m := S.equivFinOfCardEq hSm
      let B : Fin m → Matrix (Fin d) (Fin d) ℝ := fun j ↦ A (e.symm j)
      have hB_herm : ∀ j, (B j).IsHermitian := fun j ↦ hA_herm (e.symm j)
      have hB_norm : ∀ j, ‖B j‖ ≤ 1 := fun j ↦ hA_norm (e.symm j)
      obtain ⟨x, hx_vals, hx_card, hx_norm⟩ :=
        partial_coloring_matrix_spencer hm_pos hmd hB_herm hB_norm
      let Z : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x j = 0
      let NZ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x j ≠ 0
      let emb : Fin m ↪ Fin d :=
        ⟨fun j ↦ (e.symm j : Fin d), fun j₁ j₂ h ↦ e.symm.injective (Subtype.ext h)⟩
      let S₁ : Finset (Fin d) := Z.map emb
      have hS₁_card : S₁.card = Z.card := Finset.card_map _
      have hZ_add_NZ : Z.card + NZ.card = m := by
        simpa [Z, NZ] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin m ↦ x j = 0)
      have hS₁_real_le : (S₁.card : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) := by
        rw [hS₁_card]
        have hsum_real : (Z.card : ℝ) + (NZ.card : ℝ) = (m : ℝ) := by exact_mod_cast hZ_add_NZ
        linarith
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hS₁_lt_m : S₁.card < m := by
        have hreal : (S₁.card : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast hreal
      have hS₁_sub : S₁ ⊆ S := by
        intro i hi
        simp only [S₁, Finset.mem_map] at hi
        obtain ⟨j, _, hij⟩ := hi
        subst hij
        exact (e.symm j).2
      obtain ⟨ε₁, hε₁_vals, hε₁_norm⟩ := ih S₁.card hS₁_lt_m S₁ rfl
      let ε : Fin d → ℝ := fun i ↦
        if hi : i ∈ S then
          if x (e ⟨i, hi⟩) = 0 then ε₁ i else x (e ⟨i, hi⟩)
        else 1
      have hε_vals : ∀ i : Fin d, ε i = 1 ∨ ε i = -1 := by
        intro i
        dsimp only [ε]
        split_ifs with hi hx0
        · exact hε₁_vals i
        · rcases hx_vals (e ⟨i, hi⟩) with h | h | h
          · exact Or.inr h
          · exact absurd h hx0
          · exact Or.inl h
        · exact Or.inl rfl
      have hS₁_sum : ∑ i ∈ S₁, ε i • A i = ∑ i ∈ S₁, ε₁ i • A i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiS : i ∈ S := hS₁_sub hi
        simp only [S₁, Finset.mem_map, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hj, hij⟩ := hi
        have hij' : (e.symm j : Fin d) = i := hij
        subst hij'
        have heq : e ⟨(e.symm j : Fin d), hiS⟩ = j := e.apply_symm_apply j
        dsimp only [ε]
        rw [dite_eq_left hiS, heq, ite_eq_left hj]
      have hS_sdiff_sum : ∑ i ∈ S \ S₁, ε i • A i = ∑ j : Fin m, x j • B j := by
        have hsum_NZ : ∑ j : Fin m, x j • B j = ∑ j ∈ NZ, x j • B j := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun j : Fin m ↦ x j ≠ 0)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ x j ≠ 0), x j • B j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
              simp [hj]
          rw [h0, add_zero]
        rw [hsum_NZ]
        refine (Finset.sum_bij (fun j _ ↦ (e.symm j : Fin d)) ?_ ?_ ?_ ?_).symm
        · intro j hj
          simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_sdiff]
          refine ⟨(e.symm j).2, ?_⟩
          simp only [S₁, Finset.mem_map, Z, Finset.mem_filter, Finset.mem_univ, true_and,
            not_exists, not_and]
          intro j' hj' heq
          have hj_eq : j' = j := e.symm.injective (Subtype.ext heq)
          subst hj_eq
          exact hj hj'
        · intro j₁ _ j₂ _ h
          exact e.symm.injective (Subtype.ext h)
        · intro i hi
          rw [Finset.mem_sdiff] at hi
          refine ⟨e ⟨i, hi.1⟩, ?_, congr_arg Subtype.val (e.symm_apply_apply ⟨i, hi.1⟩)⟩
          simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hx0
          apply hi.2
          simp only [S₁, Finset.mem_map, Z, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e ⟨i, hi.1⟩, hx0, congr_arg Subtype.val (e.symm_apply_apply ⟨i, hi.1⟩)⟩
        · intro j hj
          simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hiS : (e.symm j : Fin d) ∈ S := (e.symm j).2
          have heq : e ⟨(e.symm j : Fin d), hiS⟩ = j := e.apply_symm_apply j
          dsimp only [ε, B]
          rw [dite_eq_left hiS, heq, ite_eq_right hj]
      have hsplit : ∑ i ∈ S, ε i • A i = (∑ j : Fin m, x j • B j) + ∑ i ∈ S₁, ε₁ i • A i := by
        rw [← Finset.sum_sdiff hS₁_sub, hS₁_sum, hS_sdiff_sum, add_comm]
      have hrpow_frac : ((3 / 4 : ℝ) * (m : ℝ)) ^ ((1 : ℝ) / 6) ≤
          (23 / 24 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [Real.mul_rpow (by norm_num) hm_real_pos.le]
        have hpow6 : (3 / 4 : ℝ) ≤ (23 / 24 : ℝ) ^ 6 := by norm_num
        have h34 : (3 / 4 : ℝ) ^ ((1 : ℝ) / 6) ≤ 23 / 24 := by
          calc (3 / 4 : ℝ) ^ ((1 : ℝ) / 6)
              ≤ ((23 / 24 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
                Real.rpow_le_rpow (by norm_num) hpow6 (by norm_num)
            _ = ((23 / 24 : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by norm_cast
            _ = 23 / 24 := by
                rw [← Real.rpow_mul (by norm_num)]
                norm_num
        exact mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg hm_real_pos.le _)
      have hS₁_rpow : (S₁.card : ℝ) ^ ((1 : ℝ) / 6) ≤ (23 / 24 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 6) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hS₁_real_le (by norm_num)).trans hrpow_frac
      have hd13_nonneg : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hnorm_total : ‖∑ i ∈ S, ε i • A i‖ ≤
          8640 * (d : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [hsplit]
        calc ‖(∑ j : Fin m, x j • B j) + ∑ i ∈ S₁, ε₁ i • A i‖
            ≤ ‖∑ j : Fin m, x j • B j‖ + ‖∑ i ∈ S₁, ε₁ i • A i‖ := norm_add_le _ _
          _ ≤ 360 * (d : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 6) +
                8640 * (d : ℝ) ^ ((1 : ℝ) / 3) * (S₁.card : ℝ) ^ ((1 : ℝ) / 6) :=
              add_le_add hx_norm hε₁_norm
          _ ≤ 360 * (d : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 6) +
                8640 * (d : ℝ) ^ ((1 : ℝ) / 3) * ((23 / 24 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 6)) := by
              gcongr
          _ = 8640 * (d : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 6) := by ring
      exact ⟨ε, hε_vals, hnorm_total⟩

/-- **Matrix Spencer theorem (explicit constant)**: for every `d : ℕ` and every family
`A : Fin d → Matrix (Fin d) (Fin d) ℝ` of real symmetric matrices with `‖A i‖ ≤ 1`, there exist
signs `ε : Fin d → ℝ` with `ε i ∈ {-1, 1}` such that `‖∑ i, ε i • A i‖ ≤ 8640 * √d`,
proved without extra hypothesis parameters via `moment_bounds` under standard Lean axioms. -/
theorem matrix_spencer_explicit {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1) :
    ∃ ε : Fin d → ℝ,
      (∀ i : Fin d, ε i = 1 ∨ ε i = -1) ∧
      ‖∑ i : Fin d, ε i • A i‖ ≤ 8640 * √(d : ℝ) := by
  obtain ⟨ε, hε_vals, hε_norm⟩ :=
    iterated_coloring_subset A hA_herm hA_norm d Finset.univ (Fintype.card_fin d)
  refine ⟨ε, hε_vals, ?_⟩
  have hpow : (d : ℝ) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 6) = √(d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · norm_num
    · have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rw [← Real.rpow_add hd, Real.sqrt_eq_rpow]
      norm_num
  rw [mul_assoc, hpow] at hε_norm
  exact hε_norm

/-- **Matrix Spencer theorem**: there exists a universal constant `C > 0` such that for every
`d : ℕ` and every family `A : Fin d → Matrix (Fin d) (Fin d) ℝ` of real symmetric matrices with
`‖A i‖ ≤ 1`, there exist signs `ε : Fin d → ℝ` in `{-1, 1}` with `‖∑ i, ε i • A i‖ ≤ C * √d`,
proved without extra hypothesis parameters via `moment_bounds` under standard Lean axioms. -/
theorem matrix_spencer :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, (A i).IsHermitian) → (∀ i, ‖A i‖ ≤ 1) →
      ∃ ε : Fin d → ℝ, (∀ i : Fin d, ε i = 1 ∨ ε i = -1) ∧
        ‖∑ i : Fin d, ε i • A i‖ ≤ C * √(d : ℝ) :=
  ⟨8640, by norm_num, fun _ A hA_herm hA_norm ↦
    matrix_spencer_explicit A hA_herm hA_norm⟩

private def pauliX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def pauliZ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

private def pauliXZ (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then pauliX else pauliZ

private lemma isHermitian_pauliXZ (i : Fin 2) : (pauliXZ i).IsHermitian := by
  fin_cases i
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliXZ, pauliX]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliXZ, pauliZ]

private lemma norm_pauliXZ_le_one (i : Fin 2) : ‖pauliXZ i‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(pauliXZ i).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have h0 : ((pauliXZ i).toEuclideanLin x).ofLp 0 =
      Matrix.mulVec (pauliXZ i) x.ofLp 0 := rfl
  have h1 : ((pauliXZ i).toEuclideanLin x).ofLp 1 =
      Matrix.mulVec (pauliXZ i) x.ofLp 1 := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  fin_cases i <;>
    simp [pauliXZ, pauliX, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linarith

/-- Joint non-vacuity and non-commuting $2 \times 2$ domain witness on the Pauli $X$ and $Z$
matrices: the family `A` satisfies all standing hypotheses of `matrix_spencer_explicit`, the two
matrices do not commute (`A 0 * A 1 ≠ A 1 * A 0`), and the signed sum `A 0 + A 1` satisfies
`‖∑ i, ε i • A i‖ ≤ 8640 * √2` under strictly standard Lean axioms. -/
theorem pauliXZ_noncommuting_witness :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      A 0 * A 1 ≠ A 1 * A 0 ∧
      (∀ i, (A i).IsHermitian) ∧
      (∀ i, ‖A i‖ ≤ 1) ∧
      (∃ ε : Fin 2 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ‖∑ i : Fin 2, ε i • A i‖ ≤ 8640 * √(2 : ℝ)) := by
  refine ⟨pauliXZ, ?_, isHermitian_pauliXZ, norm_pauliXZ_le_one, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [pauliXZ, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
    have hsum_norm : ‖∑ i : Fin 2, (1 : ℝ) • pauliXZ i‖ ≤ √(2 : ℝ) := by
      let M : Matrix (Fin 2) (Fin 2) ℝ := ∑ i : Fin 2, (1 : ℝ) • pauliXZ i
      change ‖M‖ ≤ √(2 : ℝ)
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      change ‖M.toEuclideanLin x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      have hM : M = pauliX + pauliZ := by
        simp [M, Fin.sum_univ_two, pauliXZ]
      have h0 : (M.toEuclideanLin x).ofLp 0 = Matrix.mulVec (pauliX + pauliZ) x.ofLp 0 := by
        rw [hM]; rfl
      have h1 : (M.toEuclideanLin x).ofLp 1 = Matrix.mulVec (pauliX + pauliZ) x.ofLp 1 := by
        rw [hM]; rfl
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
      simp [pauliX, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    exact hsum_norm.trans (le_mul_of_one_le_left (Real.sqrt_nonneg 2) (by norm_num))

end Papers.arxiv_2609_16100
