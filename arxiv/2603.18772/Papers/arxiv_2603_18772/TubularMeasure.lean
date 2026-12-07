module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_18772.LinearizedSpectra

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases

/-!
# Tubular Neighborhoods of $Z^r_+$ and Exact Lebesgue Measures

Formalization of the tubular neighborhoods $\mathcal{U}^r_d(a, b)$ (`\eqref{Sr2e}`) in Section 7,
the $O(d^4)$ Lebesgue measure scaling `\eqref{slo}` in Theorem `\ref{t1}`(ii), and the null-measure
property $|Z^r| = 0$ noted in Appendix C of Komech and Kopylova, *On single-frequency asymptotics
for the Maxwell--Bloch equations: mixed states* (`arXiv:2603.18772`).

## Main declarations

- `harmonicBranchPlusSegment`: compact segment $Z^r_+(a, b) \subset Z^r_2$ (`\eqref{Sr2e}`).
- `tubularNeighborhood`: normal tubular neighborhood $\mathcal{U}^r_d(a, b)$ (`\eqref{Sr2e}`) with
  product norm `max ‖M + A0‖ ‖(S₀ + α_r A0.re, S₁ + α_r A0.im)‖ ≤ d`.
- `euclideanTubularNeighborhood`: Euclidean-norm normal tubular neighborhood with
  `‖M + A0‖^2 + (S₀ + α_r A0.re)^2 + (S₁ + α_r A0.im)^2 ≤ d^2`.
- `volume_tubularNeighborhood`, `volume_euclideanTubularNeighborhood`: exact $O(d^4)$ Lebesgue
  volumes (`(b - a) * π^2 * d^4` and `(b - a) * (π^2 / 2) * d^4`, proving `\eqref{slo}`).
- `tubularNeighborhood_subset_blochBall`: containment in `ℂ × blochBall` and height control for
  sufficiently small $d > 0$.
- `volume_harmonicBranchOne`, `volume_harmonicBranchTwo`, `volume_harmonicBranchPlus`,
  `volume_harmonicSet`: Lebesgue nullity $|Z^r| = 0$ (Appendix C).

## Source correspondence

- §1 (`\eqref{slo}`): `volume_tubularNeighborhood`, `volume_euclideanTubularNeighborhood`.
- §7 (`\eqref{Sr2e}`): `harmonicBranchPlusSegment`, `tubularNeighborhood`,
  `euclideanTubularNeighborhood`, `tubularNeighborhood_subset_blochBall`.
- Appendix C (line 1907): `volume_harmonicSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

private lemma euclid4_norm_sq (a b c d : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp

private lemma euclid2_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-! ### 1. Tubular Neighborhoods $\mathcal{U}^r_d(a, b)$ (`\eqref{Sr2e}`) -/

section TubularDefinitions

/-- Compact segment $Z^r_+(a, b) = \{\mathbf{Z}^r_2(\mathbf{S}_3) : \mathbf{S}_3 \in [a, b]\}$
(`\eqref{Sr2e}`). -/
noncomputable def harmonicBranchPlusSegment (P : MBEParams) (A0 : ℂ) (a b : ℝ) :
    Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X | X.1 = -A0 ∧ X.2 0 = -(P.alphaR * A0.re) ∧ X.2 1 = -(P.alphaR * A0.im) ∧
    X.2 2 ∈ Icc a b}

lemma harmonicBranchPlusSegment_def (P : MBEParams) (A0 : ℂ) (a b : ℝ) :
    harmonicBranchPlusSegment P A0 a b =
      {X | X.1 = -A0 ∧ X.2 0 = -(P.alphaR * A0.re) ∧ X.2 1 = -(P.alphaR * A0.im) ∧
        X.2 2 ∈ Icc a b} := rfl

@[simp, grind =] lemma mem_harmonicBranchPlusSegment_iff {P : MBEParams} {A0 : ℂ} {a b : ℝ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ harmonicBranchPlusSegment P A0 a b ↔
      X.1 = -A0 ∧ X.2 0 = -(P.alphaR * A0.re) ∧ X.2 1 = -(P.alphaR * A0.im) ∧
        X.2 2 ∈ Icc a b := Iff.rfl

/-- Normal tubular neighborhood $\mathcal{U}^r_d(a, b)$ of $Z^r_+(a, b)$ (`\eqref{Sr2e}`),
measured with the product norm on $\mathbb{C} \times \mathbb{R}^2$ orthogonal to the $S_3$-axis. -/
noncomputable def tubularNeighborhood (P : MBEParams) (A0 : ℂ) (a b d : ℝ) :
    Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X | X.2 2 ∈ Icc a b ∧
    ‖(X.1 + A0, WithLp.toLp 2 ![X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im])‖ ≤ d}

lemma tubularNeighborhood_def (P : MBEParams) (A0 : ℂ) (a b d : ℝ) :
    tubularNeighborhood P A0 a b d =
      {X | X.2 2 ∈ Icc a b ∧
        ‖(X.1 + A0, WithLp.toLp 2 ![X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im])‖ ≤ d} :=
  rfl

@[simp, grind =] lemma mem_tubularNeighborhood_iff {P : MBEParams} {A0 : ℂ} {a b d : ℝ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ tubularNeighborhood P A0 a b d ↔
      X.2 2 ∈ Icc a b ∧
        ‖(X.1 + A0, WithLp.toLp 2 ![X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im])‖ ≤ d :=
  Iff.rfl

/-- Normal tubular neighborhood $\mathcal{U}^r_d(a, b)$ measured with the Euclidean norm in
$\mathbb{C} \times \mathbb{R}^2 \cong \mathbb{R}^4$ orthogonal to the $S_3$-axis. -/
noncomputable def euclideanTubularNeighborhood (P : MBEParams) (A0 : ℂ) (a b d : ℝ) :
    Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X | X.2 2 ∈ Icc a b ∧
    ‖(WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
      X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] : EuclideanSpace ℝ (Fin 4))‖ ≤ d}

lemma euclideanTubularNeighborhood_def (P : MBEParams) (A0 : ℂ) (a b d : ℝ) :
    euclideanTubularNeighborhood P A0 a b d =
      {X | X.2 2 ∈ Icc a b ∧
        ‖(WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
          X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] : EuclideanSpace ℝ (Fin 4))‖ ≤ d} :=
  rfl

@[simp, grind =] lemma mem_euclideanTubularNeighborhood_iff {P : MBEParams} {A0 : ℂ} {a b d : ℝ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ euclideanTubularNeighborhood P A0 a b d ↔
      X.2 2 ∈ Icc a b ∧
        ‖(WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
          X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] : EuclideanSpace ℝ (Fin 4))‖ ≤ d :=
  Iff.rfl

lemma euclideanTubularNeighborhood_subset_tubularNeighborhood (P : MBEParams) (A0 : ℂ)
    (a b d : ℝ) :
    euclideanTubularNeighborhood P A0 a b d ⊆ tubularNeighborhood P A0 a b d := by
  intro X hX
  rw [mem_euclideanTubularNeighborhood_iff] at hX
  rw [mem_tubularNeighborhood_iff]
  refine ⟨hX.1, ?_⟩
  have hd : 0 ≤ d := (norm_nonneg _).trans hX.2
  have hsq : ‖(WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
      X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤
      d ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
        X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] : EuclideanSpace ℝ (Fin 4))]
  rw [euclid4_norm_sq] at hsq
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · refine le_of_sq_le_sq ?_ hd
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (X.2 0 + P.alphaR * A0.re), sq_nonneg (X.2 1 + P.alphaR * A0.im)]
  · refine le_of_sq_le_sq ?_ hd
    rw [euclid2_norm_sq]
    nlinarith [sq_nonneg (X.1.re + A0.re), sq_nonneg (X.1.im + A0.im)]

lemma tubularNeighborhood_subset_euclideanTubularNeighborhood (P : MBEParams) (A0 : ℂ)
    {a b d : ℝ} (hd : 0 ≤ d) :
    tubularNeighborhood P A0 a b d ⊆ euclideanTubularNeighborhood P A0 a b (Real.sqrt 2 * d) := by
  intro X hX
  rw [mem_tubularNeighborhood_iff, Prod.norm_def, max_le_iff] at hX
  rw [mem_euclideanTubularNeighborhood_iff]
  refine ⟨hX.1, le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : (X.1.re + A0.re) ^ 2 + (X.1.im + A0.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (X.1 + A0)) hd).mpr hX.2.1
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at h
    linarith
  have h2 : (X.2 0 + P.alphaR * A0.re) ^ 2 + (X.2 1 + P.alphaR * A0.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hd).mpr hX.2.2
    rw [euclid2_norm_sq] at h
    linarith
  rw [euclid4_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

lemma harmonicBranchPlusSegment_subset_tubularNeighborhood {P : MBEParams} {A0 : ℂ} {a b d : ℝ}
    (hd : 0 ≤ d) :
    harmonicBranchPlusSegment P A0 a b ⊆ tubularNeighborhood P A0 a b d := by
  intro X hX
  rw [mem_harmonicBranchPlusSegment_iff] at hX
  rw [mem_tubularNeighborhood_iff]
  refine ⟨hX.2.2.2, ?_⟩
  have hz1 : X.1 + A0 = 0 := by simp [hX.1]
  have hz2 : (WithLp.toLp 2 ![X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im] :
      EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [hX.2.1, hX.2.2.1]
  rw [hz1, hz2]
  simpa using hd

/-- Explicit small-radius threshold ensuring `tubularNeighborhood P A0 a b d ⊆ ℂ × blochBall`. -/
noncomputable def tubularRadiusThreshold (P : MBEParams) (A0 : ℂ) (a b : ℝ) : ℝ :=
  min a (min (betaR P A0 - b) ((betaR P A0 ^ 2 - b ^ 2) / (4 * |P.alphaR| * ‖A0‖ + 4)))

lemma tubularRadiusThreshold_def (P : MBEParams) (A0 : ℂ) (a b : ℝ) :
    tubularRadiusThreshold P A0 a b =
      min a (min (betaR P A0 - b) ((betaR P A0 ^ 2 - b ^ 2) / (4 * |P.alphaR| * ‖A0‖ + 4))) :=
  rfl

lemma tubularRadiusThreshold_pos {P : MBEParams} {A0 : ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < betaR P A0) :
    0 < tubularRadiusThreshold P A0 a b := by
  have hb0 : 0 ≤ b := ha.le.trans hab
  have hnum : 0 < betaR P A0 ^ 2 - b ^ 2 := by nlinarith
  have hden : 0 < 4 * |P.alphaR| * ‖A0‖ + 4 := by positivity
  rw [tubularRadiusThreshold]
  exact lt_min ha (lt_min (sub_pos.mpr hb) (div_pos hnum hden))

/-- For `0 < a ≤ b` and `0 ≤ d ≤ tubularRadiusThreshold P A0 a b`, every point in
`tubularNeighborhood P A0 a b d` lies in the physical state space `ℂ × blochBall` with
`S 2 ∈ [a, b]`. -/
theorem tubularNeighborhood_subset_blochBall {P : MBEParams} {A0 : ℂ} {a b d : ℝ}
    (hle : |P.alphaR| * ‖A0‖ ≤ 1) (ha : 0 < a) (hab : a ≤ b)
    (hd0 : 0 ≤ d) (hd : d ≤ tubularRadiusThreshold P A0 a b) :
    ∀ X ∈ tubularNeighborhood P A0 a b d, X.2 ∈ blochBall ∧ X.2 2 ∈ Icc a b := by
  intro X hX
  rw [mem_tubularNeighborhood_iff, Prod.norm_def, max_le_iff] at hX
  refine ⟨?_, hX.1⟩
  rw [mem_blochBall_iff_sum_sq]
  let v0 : ℝ := X.2 0 + P.alphaR * A0.re
  let v1 : ℝ := X.2 1 + P.alphaR * A0.im
  have hv_sq : v0 ^ 2 + v1 ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hd0).mpr hX.2.2
    rw [euclid2_norm_sq] at h
    simpa only [v0, v1] using h
  have hv0_abs : |v0| ≤ d := by
    have h1 : v0 ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg v1]
    exact (sq_le_sq₀ (abs_nonneg v0) hd0).mp (by simpa [sq_abs] using h1)
  have hv1_abs : |v1| ≤ d := by
    have h1 : v1 ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg v0]
    exact (sq_le_sq₀ (abs_nonneg v1) hd0).mp (by simpa [sq_abs] using h1)
  have hA_re : |A0.re| ≤ ‖A0‖ := Complex.abs_re_le_norm A0
  have hA_im : |A0.im| ≤ ‖A0‖ := Complex.abs_im_le_norm A0
  have hS0_eq : X.2 0 = v0 - P.alphaR * A0.re := by dsimp [v0]; ring
  have hS1_eq : X.2 1 = v1 - P.alphaR * A0.im := by dsimp [v1]; ring
  have hS01 : X.2 0 ^ 2 + X.2 1 ^ 2 ≤
      (P.alphaR * ‖A0‖) ^ 2 + (4 * |P.alphaR| * ‖A0‖ + 4) * d := by
    have hnorm : A0.re ^ 2 + A0.im ^ 2 = ‖A0‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hbase : (P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2 = (P.alphaR * ‖A0‖) ^ 2 := by
      calc (P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2
          = P.alphaR ^ 2 * (A0.re ^ 2 + A0.im ^ 2) := by ring
        _ = (P.alphaR * ‖A0‖) ^ 2 := by rw [hnorm]; ring
    have hc0 : -2 * P.alphaR * A0.re * v0 ≤ 2 * |P.alphaR| * ‖A0‖ * d := by
      calc -2 * P.alphaR * A0.re * v0 ≤ |-2 * P.alphaR * A0.re * v0| := le_abs_self _
        _ = 2 * |P.alphaR| * |A0.re| * |v0| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
        _ ≤ 2 * |P.alphaR| * ‖A0‖ * d := by gcongr
    have hc1 : -2 * P.alphaR * A0.im * v1 ≤ 2 * |P.alphaR| * ‖A0‖ * d := by
      calc -2 * P.alphaR * A0.im * v1 ≤ |-2 * P.alphaR * A0.im * v1| := le_abs_self _
        _ = 2 * |P.alphaR| * |A0.im| * |v1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
        _ ≤ 2 * |P.alphaR| * ‖A0‖ * d := by gcongr
    have hd_le_one : d ≤ 1 := by
      have hth := hd.trans (le_trans (min_le_right _ _) (min_le_right _ _))
      have hden_ge : 4 ≤ 4 * |P.alphaR| * ‖A0‖ + 4 := by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * |P.alphaR|) (norm_nonneg A0)]
      have hnum_le : betaR P A0 ^ 2 - b ^ 2 ≤ 1 := by
        have hrad : (P.alphaR * ‖A0‖) ^ 2 ≤ 1 := by
          simpa [mul_pow, sq_abs, one_pow] using (sq_le_one_iff₀ (by positivity)).mpr hle
        rw [betaR_def, Real.sq_sqrt (sub_nonneg.mpr hrad)]
        nlinarith [sq_nonneg b, sq_nonneg (P.alphaR * ‖A0‖)]
      calc d ≤ (betaR P A0 ^ 2 - b ^ 2) / (4 * |P.alphaR| * ‖A0‖ + 4) := hth
        _ ≤ 1 / 4 := div_le_div₀ zero_le_one hnum_le (by norm_num) hden_ge
        _ ≤ 1 := by norm_num
    have hd_sq : d ^ 2 ≤ d := by nlinarith
    calc X.2 0 ^ 2 + X.2 1 ^ 2
        = ((P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2) +
            (-2 * P.alphaR * A0.re * v0) + (-2 * P.alphaR * A0.im * v1) + (v0 ^ 2 + v1 ^ 2) := by
          rw [hS0_eq, hS1_eq]; ring
      _ ≤ (P.alphaR * ‖A0‖) ^ 2 + 2 * |P.alphaR| * ‖A0‖ * d +
            2 * |P.alphaR| * ‖A0‖ * d + d ^ 2 := by linarith
      _ ≤ (P.alphaR * ‖A0‖) ^ 2 + (4 * |P.alphaR| * ‖A0‖ + 4) * d := by linarith
  have hS2_sq : X.2 2 ^ 2 ≤ b ^ 2 := by
    have h0 : 0 ≤ X.2 2 := ha.le.trans hX.1.1
    nlinarith [hX.1.2]
  have hbeta_sq : betaR P A0 ^ 2 = 1 - (P.alphaR * ‖A0‖) ^ 2 := by
    have hrad : (P.alphaR * ‖A0‖) ^ 2 ≤ 1 := by
      simpa [mul_pow, sq_abs, one_pow] using (sq_le_one_iff₀ (by positivity)).mpr hle
    exact Real.sq_sqrt (sub_nonneg.mpr hrad)
  have hd_lin : (4 * |P.alphaR| * ‖A0‖ + 4) * d ≤ betaR P A0 ^ 2 - b ^ 2 := by
    have hth := hd.trans (le_trans (min_le_right _ _) (min_le_right _ _))
    have hden_pos : 0 < 4 * |P.alphaR| * ‖A0‖ + 4 := by positivity
    rw [le_div_iff₀ hden_pos] at hth
    linarith
  linarith

end TubularDefinitions

/-! ### 2. Exact Lebesgue Measures (`\eqref{slo}` and $|Z^r| = 0$) -/

section TubularVolumes

private noncomputable def euclid3SplitEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma volume_preserving_euclid3SplitEquiv :
    MeasurePreserving euclid3SplitEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (ι := Fin 2))
  exact (h1.trans h2).trans h3

private lemma volume_preserving_prodComm_complex_real :
    MeasurePreserving (MeasurableEquiv.prodComm : ℂ × ℝ ≃ᵐ ℝ × ℂ) volume volume := by
  refine ⟨measurable_swap, ?_⟩
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact Measure.prod_swap

private noncomputable def phaseProductTubeEquiv (P : MBEParams) (A0 : ℂ) :
    (ℂ × EuclideanSpace ℝ (Fin 3)) ≃ᵐ ℝ × (ℂ × EuclideanSpace ℝ (Fin 2)) :=
  ((MeasurableEquiv.refl ℂ).prodCongr euclid3SplitEquiv).trans
    (((MeasurableEquiv.prodAssoc : (ℂ × ℝ) × EuclideanSpace ℝ (Fin 2) ≃ᵐ
      ℂ × (ℝ × EuclideanSpace ℝ (Fin 2))).symm).trans
      (((MeasurableEquiv.prodComm : ℂ × ℝ ≃ᵐ ℝ × ℂ).prodCongr (MeasurableEquiv.refl _)).trans
        ((MeasurableEquiv.prodAssoc : (ℝ × ℂ) × EuclideanSpace ℝ (Fin 2) ≃ᵐ
          ℝ × (ℂ × EuclideanSpace ℝ (Fin 2))).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            ((MeasurableEquiv.addRight A0).prodCongr
              (MeasurableEquiv.addRight
                (WithLp.toLp 2 ![P.alphaR * A0.re, P.alphaR * A0.im])))))))

private lemma volume_preserving_phaseProductTubeEquiv (P : MBEParams) (A0 : ℂ) :
    MeasurePreserving (phaseProductTubeEquiv P A0) volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℂ).prodCongr euclid3SplitEquiv) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℂ)).prod volume_preserving_euclid3SplitEquiv
  have h2 := (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℂ) (β₁ := ℝ)
    (γ₁ := EuclideanSpace ℝ (Fin 2))).symm
  have h3 : MeasurePreserving
      ((MeasurableEquiv.prodComm : ℂ × ℝ ≃ᵐ ℝ × ℂ).prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact volume_preserving_prodComm_complex_real.prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  have h4 := MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℂ)
    (γ₁ := EuclideanSpace ℝ (Fin 2))
  have h5 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.addRight A0).prodCongr
          (MeasurableEquiv.addRight
            (WithLp.toLp 2 ![P.alphaR * A0.re, P.alphaR * A0.im])))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((measurePreserving_add_right (volume : Measure ℂ) A0).prod
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (WithLp.toLp 2 ![P.alphaR * A0.re, P.alphaR * A0.im])))
  exact (((h1.trans h2).trans h3).trans h4).trans h5

private lemma phaseProductTubeEquiv_apply (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseProductTubeEquiv P A0 X =
      (X.2 2, (X.1 + A0, WithLp.toLp 2 ![X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im])) := by
  refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i ↦ ?_))
  fin_cases i <;> rfl

/-- Exact Lebesgue measure of `tubularNeighborhood P A0 a b d`:
$\mathrm{vol}(\mathcal{U}^r_d(a, b)) = (b - a)\pi^2 d^4$ for $a \le b$ and $d \ge 0$
(`\eqref{slo}`). -/
theorem volume_tubularNeighborhood (P : MBEParams) (A0 : ℂ) {a b d : ℝ}
    (hab : a ≤ b) (hd : 0 ≤ d) :
    volume (tubularNeighborhood P A0 a b d) =
      ENNReal.ofReal ((b - a) * Real.pi ^ 2 * d ^ 4) := by
  let S : Set (ℝ × (ℂ × EuclideanSpace ℝ (Fin 2))) :=
    Icc a b ×ˢ (Metric.closedBall (0 : ℂ) d ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) d)
  have hpre : tubularNeighborhood P A0 a b d = (phaseProductTubeEquiv P A0) ⁻¹' S := by
    ext X
    simp only [mem_tubularNeighborhood_iff, mem_preimage, S, mem_prod,
      phaseProductTubeEquiv_apply, Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
      max_le_iff]
  have hmp := volume_preserving_phaseProductTubeEquiv P A0
  have hmeas : MeasurableSet S :=
    measurableSet_Icc.prod (Metric.isClosed_closedBall.measurableSet.prod
      Metric.isClosed_closedBall.measurableSet)
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  dsimp only [S]
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc, Complex.volume_closedBall, EuclideanSpace.volume_closedBall_fin_two]
  have hpi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  rw [hpi, ← ENNReal.ofReal_pow hd 2, ← ENNReal.ofReal_mul (sq_nonneg d),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  congr 1; ring

private noncomputable def complexToEuclid2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  map_add' z w := PiLp.ext fun i ↦ by fin_cases i <;> simp
  map_smul' r z := PiLp.ext fun i ↦ by fin_cases i <;> simp
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv v := PiLp.ext fun i ↦ by fin_cases i <;> simp
  norm_map' z := by
    change ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
    refine le_antisymm ?_ ?_
    · refine le_of_sq_le_sq ?_ (norm_nonneg z)
      rw [euclid2_norm_sq, Complex.sq_norm, Complex.normSq_apply, sq, sq]
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [euclid2_norm_sq, Complex.sq_norm, Complex.normSq_apply, sq, sq]

private noncomputable def withLpEuclid2ToEuclid4 :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.ofLp.1 0, p.ofLp.1 1, p.ofLp.2 0, p.ofLp.2 1]
  invFun v := WithLp.toLp 2 (WithLp.toLp 2 ![v 0, v 1], WithLp.toLp 2 ![v 2, v 3])
  map_add' p q := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  map_smul' r p := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  left_inv p := by
    apply WithLp.ofLp_injective
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_) <;> (fin_cases i <;> rfl)
  right_inv v := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  norm_map' p := by
    change ‖(WithLp.toLp 2 ![p.ofLp.1 0, p.ofLp.1 1, p.ofLp.2 0, p.ofLp.2 1] :
      EuclideanSpace ℝ (Fin 4))‖ = ‖p‖
    have hsq : ‖(WithLp.toLp 2 ![p.ofLp.1 0, p.ofLp.1 1, p.ofLp.2 0, p.ofLp.2 1] :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [euclid4_norm_sq, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sq]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg p)).mp hsq

private noncomputable def complexEuclid2ToEuclid4 :
    (ℂ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ (Fin 4) :=
  ((complexToEuclid2.toHomeomorph.toMeasurableEquiv.prodCongr
      (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))).trans
    (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))).trans
    withLpEuclid2ToEuclid4.toHomeomorph.toMeasurableEquiv

private lemma volume_preserving_complexEuclid2ToEuclid4 :
    MeasurePreserving complexEuclid2ToEuclid4 volume volume := by
  have h1 : MeasurePreserving
      (complexToEuclid2.toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin 2)))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact complexToEuclid2.measurePreserving.prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  have h2 := WithLp.volume_preserving_toLp
    (U := EuclideanSpace ℝ (Fin 2)) (V := EuclideanSpace ℝ (Fin 2))
  have h3 := withLpEuclid2ToEuclid4.measurePreserving
  exact (h1.trans h2).trans h3

private lemma complexEuclid2ToEuclid4_apply (p : ℂ × EuclideanSpace ℝ (Fin 2)) :
    complexEuclid2ToEuclid4 p =
      WithLp.toLp 2 ![p.1.re, p.1.im, p.2 0, p.2 1] := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

private noncomputable def phaseEuclid4TubeEquiv (P : MBEParams) (A0 : ℂ) :
    (ℂ × EuclideanSpace ℝ (Fin 3)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 4) :=
  (phaseProductTubeEquiv P A0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr complexEuclid2ToEuclid4)

private lemma volume_preserving_phaseEuclid4TubeEquiv (P : MBEParams) (A0 : ℂ) :
    MeasurePreserving (phaseEuclid4TubeEquiv P A0) volume volume := by
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr complexEuclid2ToEuclid4) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      volume_preserving_complexEuclid2ToEuclid4
  exact (volume_preserving_phaseProductTubeEquiv P A0).trans h2

private lemma phaseEuclid4TubeEquiv_apply (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseEuclid4TubeEquiv P A0 X =
      (X.2 2, WithLp.toLp 2 ![X.1.re + A0.re, X.1.im + A0.im,
        X.2 0 + P.alphaR * A0.re, X.2 1 + P.alphaR * A0.im]) := by
  rw [phaseEuclid4TubeEquiv, MeasurableEquiv.trans_apply, phaseProductTubeEquiv_apply]
  exact Prod.ext rfl (complexEuclid2ToEuclid4_apply _)

/-- Exact Lebesgue measure of the Euclidean-norm tubular neighborhood
`euclideanTubularNeighborhood P A0 a b d`:
$\mathrm{vol}(\mathcal{U}^r_{d,\mathrm{Eucl}}(a, b)) = (b - a)\frac{\pi^2}{2} d^4$ for
$a \le b$ and $d \ge 0$ (`\eqref{slo}`). -/
theorem volume_euclideanTubularNeighborhood (P : MBEParams) (A0 : ℂ) {a b d : ℝ}
    (hab : a ≤ b) (hd : 0 ≤ d) :
    volume (euclideanTubularNeighborhood P A0 a b d) =
      ENNReal.ofReal ((b - a) * (Real.pi ^ 2 / 2) * d ^ 4) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 4)) :=
    Icc a b ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) d
  have hpre : euclideanTubularNeighborhood P A0 a b d = (phaseEuclid4TubeEquiv P A0) ⁻¹' S := by
    ext X
    simp only [mem_euclideanTubularNeighborhood_iff, mem_preimage, S, mem_prod,
      phaseEuclid4TubeEquiv_apply, Metric.mem_closedBall, dist_zero_right]
  have hmp := volume_preserving_phaseEuclid4TubeEquiv P A0
  have hmeas : MeasurableSet S := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  dsimp only [S]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have hball := InnerProductSpace.volume_closedBall_of_dim_even
    (E := EuclideanSpace ℝ (Fin 4)) hdim (0 : EuclideanSpace ℝ (Fin 4)) d
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, hball, hfin,
    ← ENNReal.ofReal_pow hd 4, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  congr 1; norm_num [Nat.factorial]; ring

/-- The harmonic branch $Z^r_1$ has Lebesgue measure zero in $\mathbb{C} \times \mathbb{R}^3$. -/
theorem volume_harmonicBranchOne (P : MBEParams) (A0 : ℂ) :
    volume (harmonicBranchOne P A0) = 0 := by
  have hsub : harmonicBranchOne P A0 ⊆
      (phaseProductTubeEquiv P A0) ⁻¹' ({0} ×ˢ univ) := by
    intro X hX
    rw [mem_harmonicBranchOne_iff] at hX
    simp [phaseProductTubeEquiv_apply, hX.2.2.2.2]
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet (({0} : Set ℝ) ×ˢ (univ : Set (ℂ × EuclideanSpace ℝ (Fin 2)))) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  rw [(volume_preserving_phaseProductTubeEquiv P A0).measure_preimage hmeas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- The harmonic branch $Z^r_2$ has Lebesgue measure zero in $\mathbb{C} \times \mathbb{R}^3$. -/
theorem volume_harmonicBranchTwo (P : MBEParams) (A0 : ℂ) :
    volume (harmonicBranchTwo P A0) = 0 := by
  have hsub : harmonicBranchTwo P A0 ⊆ ({-A0} : Set ℂ) ×ˢ univ := by
    intro X hX
    rw [mem_harmonicBranchTwo_iff] at hX
    exact ⟨hX.2.1, trivial⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- The stable harmonic submanifold $Z^r_+$ has Lebesgue measure zero. -/
theorem volume_harmonicBranchPlus (P : MBEParams) (A0 : ℂ) :
    volume (harmonicBranchPlus P A0) = 0 :=
  measure_mono_null (harmonicBranchPlus_subset_two P A0) (volume_harmonicBranchTwo P A0)

/-- The full harmonic state set $Z^r = Z^r_1 \cup Z^r_2$ has Lebesgue measure zero
(Appendix C, line 1907). -/
theorem volume_harmonicSet (P : MBEParams) (A0 : ℂ) :
    volume (harmonicSet P A0) = 0 := by
  rw [harmonicSet_def]
  exact measure_union_null (volume_harmonicBranchOne P A0) (volume_harmonicBranchTwo P A0)

end TubularVolumes

end Papers.arxiv_2603_18772
