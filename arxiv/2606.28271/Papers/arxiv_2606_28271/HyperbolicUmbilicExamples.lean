module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.SouthEastRule
public import Papers.arxiv_2606_28271.CatastropheSeriesAndWick
public import Papers.arxiv_2606_28271.UmbilicCatastrophes
public import Papers.arxiv_2606_28271.SwallowtailAndUmbilic
public import Papers.arxiv_2606_28271.HyperbolicBerryHowls

import Papers.arxiv_2606_28271.RootLocalization
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Umbilic ($D_4^+$) Regulation, Collinearity, and Regions 1--4

This module completes Section 6.3 (Figure 13) of `arXiv:2606.28271v2`
under standard Lean axioms: unboundedness and naive phase-rotation divergence of the real $D_4^+$
phase on $\mathbb{R}^2$, quartic $(u^4 + v^4) / L$ analytic stabilization, existence of a global
real minimum auxiliary saddle with $\mathrm{Im}(t_{\mathrm{aux}}(L)) \to +\infty$, fold caustic
degeneracy, higher-order Stokes collinearity bridges, `southEastRule` saddle relevance theorems for
Regions 1--4, and complete complex-saddle Borel localization for all four $z = 1$ Padé parameters.

## Main declarations

- **Real $D_4^+$ unboundedness and $(u^4 + v^4) / L$ regulation**:
  `Papers.«arxiv-2606.28271».catastropheD4PlusReal`,
  `Papers.«arxiv-2606.28271».regulatedHyperbolicPhase`,
  `Papers.«arxiv-2606.28271».regulatedHyperbolicReal`,
  `Papers.«arxiv-2606.28271».not_bddBelow_range_catastropheD4PlusReal`,
  `Papers.«arxiv-2606.28271».not_bddAbove_range_catastropheD4PlusReal`,
  `Papers.«arxiv-2606.28271».not_integrable_rotated_catastropheD4PlusReal`,
  `Papers.«arxiv-2606.28271».bddBelow_range_regulatedHyperbolicReal`,
  `Papers.«arxiv-2606.28271».integrable_rotated_regulatedHyperbolicReal`,
  `Papers.«arxiv-2606.28271».isHolomorphicCriticalPoint_regulatedHyperbolic_iff`,
  `Papers.«arxiv-2606.28271».exists_regulatedHyperbolic_aux_minimum`, and
  `Papers.«arxiv-2606.28271».hyperbolicFoldCaustic_iff_exists_degenerate_saddle`.
- **Higher-order Stokes collinearity and Regions 1--4 (`southEastRule` & Padé saddles)**:
  `Papers.«arxiv-2606.28271».hyperbolic_collinear_higherOrderStokes`,
  `Papers.«arxiv-2606.28271».southEastRule_hyperbolic_region1`,
  `Papers.«arxiv-2606.28271».southEastRule_hyperbolic_region2`,
  `Papers.«arxiv-2606.28271».southEastRule_hyperbolic_region3`,
  `Papers.«arxiv-2606.28271».southEastRule_hyperbolic_region4`,
  `Papers.«arxiv-2606.28271».exists_hyperbolic_all_regions_configurations`,
  `Papers.«arxiv-2606.28271».hyperbolicPade_zOne_real_critical_points`, and
  `Papers.«arxiv-2606.28271».hyperbolicPade_zOne_all_critical_points_borel`.

## Source correspondence

- Section 6.3, Eqs. (60) and (61) (`main.tex` lines 1277--1318): unboundedness of $D_4^+$,
  $(u^4 + v^4) / L$ regulator, auxiliary real minimum, and higher-order Stokes collinearity
  transitions (`line 1294`).
- Figure 13 (`main.tex` lines 1322--1513): fold caustic degeneracy, Borel-plane
  `southEastRule` theorems across Regions 1--4, and complete $z = 1$ Padé complex saddle analysis.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology ENNReal

noncomputable section

/-! ### 1. Private Helpers for 2D Measures, Derivatives, and `Fin 4 ⊕ Unit` Rules -/

private lemma rotated_ofReal_re_2d (k θ r : ℝ) :
    (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)).re =
      -k * Real.sin θ * r := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma sin_neg_of_mem_Ioo_neg_pi_zero_2d {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    Real.sin θ < 0 := by
  have hpos : 0 < Real.sin (-θ) :=
    Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [hθ.1])
  rw [Real.sin_neg] at hpos
  linarith

private lemma volume_preserving_fin2 :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.measurePreserving_finTwoArrow volume)

private lemma poly4_1d_ge_sq {L : ℝ} (hL : 0 < L) (c₁ c₂ : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, (1 / (2 * L)) * u ^ 2 - C ≤ u ^ 3 + c₂ * u ^ 2 + c₁ * u + u ^ 4 / L := by
  let R : ℝ := 1 + 2 * L * (1 + |c₂| + |c₁|)
  have hR1 : 1 ≤ R := by
    dsimp only [R]; linarith [show 0 ≤ 2 * L * (1 + |c₂| + |c₁|) by positivity]
  refine ⟨1 / (2 * L) + (R ^ 3 + |c₂| * R ^ 2 + |c₁| * R), fun u ↦ ?_⟩
  have hpos4 : 0 ≤ u ^ 4 / (2 * L) := by positivity
  have hu24 : (1 / (2 * L)) * u ^ 2 ≤ u ^ 4 / (2 * L) + 1 / (2 * L) := by
    suffices h : 0 ≤ u ^ 4 / (2 * L) + 1 / (2 * L) - (1 / (2 * L)) * u ^ 2 by linarith
    rw [show u ^ 4 / (2 * L) + 1 / (2 * L) - (1 / (2 * L)) * u ^ 2 =
      (u ^ 2 - 1 / 2) ^ 2 / (2 * L) + 3 / (8 * L) by field_simp [hL.ne']; ring]
    positivity
  have hsplit : u ^ 4 / L = u ^ 4 / (2 * L) + u ^ 4 / (2 * L) := by ring
  rcases le_or_gt R |u| with hge | hlt
  · have hu1 : 1 ≤ |u| := hR1.trans hge
    have hu3 : 0 ≤ |u| ^ 3 := by positivity
    have htri : -(u ^ 3 + c₂ * u ^ 2 + c₁ * u) ≤ (1 + |c₂| + |c₁|) * |u| ^ 3 := by
      have h0 := neg_abs_le (u ^ 3 + c₂ * u ^ 2 + c₁ * u)
      have h1 : |u ^ 3 + c₂ * u ^ 2 + c₁ * u| ≤ |u| ^ 3 + |c₂| * |u| ^ 2 + |c₁| * |u| := by
        have := abs_add_le (u ^ 3 + c₂ * u ^ 2) (c₁ * u)
        have := abs_add_le (u ^ 3) (c₂ * u ^ 2)
        simp only [abs_mul, abs_pow] at *; linarith
      have := pow_le_pow_right₀ hu1 (by decide : 2 ≤ 3)
      have : |u| ≤ |u| ^ 3 := by simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 3)
      nlinarith [abs_nonneg c₂, abs_nonneg c₁]
    have hdom : (1 + |c₂| + |c₁|) * |u| ^ 3 ≤ u ^ 4 / (2 * L) := by
      have hR' : 2 * L * (1 + |c₂| + |c₁|) ≤ |u| := by dsimp only [R] at hge; linarith
      have := mul_le_mul_of_nonneg_right hR' hu3
      rw [le_div_iff₀ (by positivity)]
      calc (1 + |c₂| + |c₁|) * |u| ^ 3 * (2 * L)
          = 2 * L * (1 + |c₂| + |c₁|) * |u| ^ 3 := by ring
        _ ≤ |u| * |u| ^ 3 := this
        _ = |u| ^ 4 := by ring
        _ = u ^ 4 := Even.pow_abs (by decide) u
    have : 0 ≤ R ^ 3 + |c₂| * R ^ 2 + |c₁| * R := by positivity
    linarith
  · have htri : -(u ^ 3 + c₂ * u ^ 2 + c₁ * u) ≤ R ^ 3 + |c₂| * R ^ 2 + |c₁| * R := by
      have h0 := neg_abs_le (u ^ 3 + c₂ * u ^ 2 + c₁ * u)
      have h1 : |u ^ 3 + c₂ * u ^ 2 + c₁ * u| ≤ |u| ^ 3 + |c₂| * |u| ^ 2 + |c₁| * |u| := by
        have := abs_add_le (u ^ 3 + c₂ * u ^ 2) (c₁ * u)
        have := abs_add_le (u ^ 3) (c₂ * u ^ 2)
        simp only [abs_mul, abs_pow] at *; linarith
      have := pow_le_pow_left₀ (abs_nonneg u) hlt.le 3
      have := pow_le_pow_left₀ (abs_nonneg u) hlt.le 2
      nlinarith [abs_nonneg c₂, abs_nonneg c₁]
    linarith

private lemma poly4_hyperbolic_ge_sq {L : ℝ} (hL : 0 < L) (x y z : ℝ) :
    ∃ C : ℝ, ∀ u v : ℝ,
      (1 / (2 * L)) * (u ^ 2 + v ^ 2) - C ≤
        u ^ 3 + v ^ 3 + z * u * v + y * v + x * u + (u ^ 4 + v ^ 4) / L := by
  obtain ⟨Cu, hCu⟩ := poly4_1d_ge_sq hL x (-|z| / 2)
  obtain ⟨Cv, hCv⟩ := poly4_1d_ge_sq hL y (-|z| / 2)
  refine ⟨Cu + Cv, fun u v ↦ ?_⟩
  have huv_abs : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hzuv : -(|z| / 2) * (u ^ 2 + v ^ 2) ≤ z * u * v := by
    have h0 := neg_abs_le (z * u * v)
    rw [abs_mul, abs_mul] at h0
    have h1 : |z| * |u| * |v| ≤ (|z| / 2) * (u ^ 2 + v ^ 2) := by
      nlinarith [abs_nonneg z]
    linarith
  linarith [hCu u, hCv v, hzuv,
    show (u ^ 4 + v ^ 4) / L = u ^ 4 / L + v ^ 4 / L by ring,
    show -(|z| / 2) * (u ^ 2 + v ^ 2) = (-|z| / 2) * u ^ 2 + (-|z| / 2) * v ^ 2 by ring,
    show 1 / (2 * L) * (u ^ 2 + v ^ 2) = 1 / (2 * L) * u ^ 2 + 1 / (2 * L) * v ^ 2 by ring]

private lemma not_integrable_prod_of_one_le {g : ℝ × ℝ → ℂ} {s : Set ℝ}
    (hs : MeasurableSet s) (hvol : volume s = ⊤)
    (hge : ∀ p ∈ s ×ˢ Set.Icc (0 : ℝ) 1, 1 ≤ ‖g p‖) : ¬ Integrable g := by
  intro hint
  have hprod : MeasurableSet (s ×ˢ Set.Icc (0 : ℝ) 1) := hs.prod measurableSet_Icc
  have hvol_prod : (volume : Measure (ℝ × ℝ)) (s ×ˢ Set.Icc (0 : ℝ) 1) = ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.top_mul one_ne_zero]
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ p in s ×ˢ Set.Icc (0 : ℝ) 1, ‖g p‖₊ := calc
    (⊤ : ℝ≥0∞) = volume (s ×ˢ Set.Icc (0 : ℝ) 1) := hvol_prod.symm
    _ = ∫⁻ _ in s ×ˢ Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := (setLIntegral_one _).symm
    _ ≤ ∫⁻ p in s ×ˢ Set.Icc (0 : ℝ) 1, ‖g p‖₊ := setLIntegral_mono' hprod fun p hp ↦
        ENNReal.one_le_coe_iff.mpr (by exact_mod_cast hge p hp)
  exact lt_irrefl ⊤ (htop.trans_lt hint.integrableOn.2)

private lemma fin4_cases_2d {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hn⟩ => False.elim (by omega)

private lemma fin4_relevant_eq_2d {w : Fin 4 → ℤ} {S : Set (Fin 4)}
    (h0 : w 0 ≠ 0 ↔ (0 : Fin 4) ∈ S) (h1 : w 1 ≠ 0 ↔ (1 : Fin 4) ∈ S)
    (h2 : w 2 ≠ 0 ↔ (2 : Fin 4) ∈ S) (h3 : w 3 ≠ 0 ↔ (3 : Fin 4) ∈ S) :
    {i : Fin 4 | IsRelevantWeight (w i)} = S := by
  ext i; simp only [Set.mem_ofPred_eq, isRelevantWeight_iff]; revert i
  exact fin4_cases_2d h0 h1 h2 h3

private lemma not_se_of_re_ge_2d {a b : ℂ} (h : b.re ≤ a.re) : ¬ IsStrictSouthEast a b :=
  fun hse ↦ by have hr := hse.1; simp only [Complex.sub_re] at hr; linarith

private lemma not_se_of_im_le_2d {a b : ℂ} (h : a.im ≤ b.im) : ¬ IsStrictSouthEast a b :=
  fun hse ↦ by have hi := hse.2; simp only [Complex.sub_im] at hi; linarith

private lemma southEastRule_fin4_unit_reduce {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (n_eff : Fin 4 → ℤ)
    (h : ∀ j : Fin 4,
      (0 < (t (Sum.inl j)).re → IsAdjacentStokes K (Sum.inr ()) (Sum.inl j) →
        IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl j)) →
        n_eff j = n₀ (Sum.inl j) + n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl j)) ∧
      (¬ (IsAdjacentStokes K (Sum.inr ()) (Sum.inl j) ∧
        IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl j))) →
        n_eff j = n₀ (Sum.inl j))) (i : Fin 4) :
    southEastRule t K n₀ (Sum.inl i) =
      southEastRule (t ∘ Sum.inl) (fun j k ↦ K (Sum.inl j) (Sum.inl k)) n_eff i := by
  classical
  have hno : ∀ (x : Fin 4 ⊕ Unit) (_ : Unit),
      ¬ (IsAdjacentStokes K x (Sum.inr ()) ∧ IsStrictSouthEast (t x) (t (Sum.inr ())))
    | Sum.inl j, _, ⟨_, hse⟩ => by
        have him := hse.2; simp only [Complex.sub_im] at him; linarith [ht_top j]
    | Sum.inr (), _, ⟨_, hse⟩ => not_isStrictSouthEast_self _ hse
  rw [southEastRule_sum_aux_eq t K n₀ hno (fun _ i j k ↦ hsteep i j k) i]
  congr 1; ext j
  rw [Finset.sum_filter, Fintype.sum_unique]
  split_ifs with hcond
  · rcases lt_or_ge 0 (t (Sum.inl j)).re with hpos | hle
    · exact ((h j).1 hpos hcond.1 hcond.2).symm
    · have hr := hcond.2.1; simp only [Complex.sub_re, ht_aux] at hr; linarith
  · exact (add_zero _).trans ((h j).2 hcond).symm

private lemma foldl_stokesAngleJump_fixed_2d {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) (S : Set I)
    (hS : ∀ k ∈ S, n₀ k = 0 ∧
      ∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ S) :
    ∀ (L : List ℝ),
      (∀ k ∈ S, L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ k = 0) ∧
      (∀ k : I, (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ S) →
        L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ k = n₀ k) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun k hk ↦ (hS k hk).1, fun _ _ ↦ rfl⟩
  | append_singleton L' θ ih =>
      classical
      rcases ih with ⟨ihZ, ihF⟩
      have hstep : ∀ k : I,
          (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ S) →
          stokesAngleJump t K θ (L'.foldl (fun n φ ↦ stokesAngleJump t K φ n) n₀) k =
            L'.foldl (fun n φ ↦ stokesAngleJump t K φ n) n₀ k := fun k hk ↦ by
        rw [stokesAngleJump_apply, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · rw [ihZ j (hk j h.1 h.2.1), zero_mul]
          · rfl, add_zero]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep k (hS k hk).2, ihZ k hk]
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep k hk, ihF k hk]

private lemma re_lt_zero_closed_2d {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ} {n₀ : Fin 4 → ℤ}
    (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0) :
    ∀ k ∈ {j : Fin 4 | (t j).re < 0}, n₀ k = 0 ∧
      ∀ j : Fin 4, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) →
        j ∈ {j : Fin 4 | (t j).re < 0} := fun k hk ↦
  ⟨hzero k hk, fun j _ hse ↦ by
    have hr := hse.1; simp only [Complex.sub_re] at hr; change (t j).re < 0
    linarith [show (t k).re < 0 from hk]⟩

private lemma southEastRule_zero_of_re_lt {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ}
    {n₀ : Fin 4 → ℤ} (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0)
    {k : Fin 4} (hk : (t k).re < 0) : southEastRule t K n₀ k = 0 := by
  rw [southEastRule_def]
  exact (foldl_stokesAngleJump_fixed_2d t K n₀ _ (re_lt_zero_closed_2d hzero) _).1 k hk

private lemma southEastRule_eq_n₀_of_no_pos {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ}
    {n₀ : Fin 4 → ℤ} (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0)
    {k : Fin 4} (hk : ∀ j : Fin 4, 0 ≤ (t j).re → IsAdjacentStokes K j k →
      IsStrictSouthEast (t j) (t k) → False) : southEastRule t K n₀ k = n₀ k := by
  rw [southEastRule_def]
  refine (foldl_stokesAngleJump_fixed_2d t K n₀ _ (re_lt_zero_closed_2d hzero) _).2 k
    fun j hadj hse ↦ ?_
  change (t j).re < 0
  rcases lt_or_ge (t j).re 0 with hlt | hnn
  · exact hlt
  · exact False.elim (hk j hnn hadj hse)

private lemma southEastRule_add_single_source {t : Fin 4 → ℂ}
    {K : Fin 4 → Fin 4 → ℤ} {n₀ : Fin 4 → ℤ}
    (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0)
    {m j₀ : Fin 4} (hj₀_adj : IsAdjacentStokes K j₀ m)
    (hj₀_se : IsStrictSouthEast (t j₀) (t m))
    (hj₀_fix : ∀ j : Fin 4, 0 ≤ (t j).re → IsAdjacentStokes K j j₀ →
      IsStrictSouthEast (t j) (t j₀) → False)
    (hm_in : ∀ j : Fin 4, 0 ≤ (t j).re → IsAdjacentStokes K j m →
      IsStrictSouthEast (t j) (t m) → j = j₀) :
    southEastRule t K n₀ m = n₀ m + n₀ j₀ * K j₀ m := by
  classical
  let S : Set (Fin 4) := {j : Fin 4 | (t j).re < 0}
  have hS := re_lt_zero_closed_2d (K := K) hzero
  have hj₀_fix' : ∀ j : Fin 4, IsAdjacentStokes K j j₀ → IsStrictSouthEast (t j) (t j₀) → j ∈ S :=
    fun j hadj hse ↦ by
      change (t j).re < 0; rcases lt_or_ge (t j).re 0 with hlt | hnn
      · exact hlt
      · exact False.elim (hj₀_fix j hnn hadj hse)
  let θ₀ : ℝ := -borelEdgeSlope (t j₀) (t m)
  have hfold : ∀ L : List ℝ, L.Nodup →
      L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ m =
        n₀ m + if θ₀ ∈ L then n₀ j₀ * K j₀ m else 0 := by
    intro L hnodup
    induction L using List.reverseRecOn with
    | nil => simp
    | append_singleton L' θ ih =>
        have hnodup' : L'.Nodup := (List.nodup_append.mp hnodup).1
        have hnotmem : θ ∉ L' := fun hmem ↦
          (List.nodup_append.mp hnodup).2.2 θ hmem θ List.mem_cons_self rfl
        have hsum : ∑ j ∈ @Finset.filter (Fin 4)
            (fun j ↦ IsAdjacentStokes K j m ∧ IsStrictSouthEast (t j) (t m) ∧
              borelEdgeSlope (t j) (t m) = -θ) (Classical.decPred _) Finset.univ,
            (L'.foldl (fun n φ ↦ stokesAngleJump t K φ n) n₀) j * K j m =
            if θ = θ₀ then n₀ j₀ * K j₀ m else 0 := by
          rw [Finset.sum_filter, Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)]
          · split_ifs with h1 h2 h2
            · rw [(foldl_stokesAngleJump_fixed_2d t K n₀ S hS L').2 j₀ hj₀_fix']
            · exact False.elim (h2 (by dsimp [θ₀]; linarith [h1.2.2]))
            · exact False.elim (h1 ⟨hj₀_adj, hj₀_se, by dsimp [θ₀] at h2; linarith⟩)
            · rfl
          · intro j _ hjne
            split_ifs with h
            · rcases lt_or_ge (t j).re 0 with hlt | hnn
              · rw [(foldl_stokesAngleJump_fixed_2d t K n₀ S hS L').1 j hlt, zero_mul]
              · exact False.elim (hjne (hm_in j hnn h.1 h.2.1))
            · rfl
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stokesAngleJump_apply,
          ih hnodup', hsum]
        by_cases hθ : θ = θ₀
        · subst hθ; simp [hnotmem]
        · by_cases hmem : θ₀ ∈ L' <;> simp [hθ, hmem, Ne.symm hθ]
  rw [southEastRule_def, hfold _ ((activeStokesAngles t K).sort_nodup (· ≥ ·)),
    ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ((Finset.mem_sort (r := (· ≥ ·))).mpr
      (mem_activeStokesAngles_iff.mpr ⟨j₀, m, hj₀_adj, hj₀_se, rfl⟩))))]

private lemma slope_aux_lt_finite {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ}
    (haux : ∀ i : Fin 4, IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      (t (Sum.inl i) - t (Sum.inr ())).re ≤ 2 ∧ (t (Sum.inl i) - t (Sum.inr ())).im ≤ -28)
    (hfin : ∀ j k : Fin 4, IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      (1 / 4 : ℝ) ≤ (t (Sum.inl k) - t (Sum.inl j)).re ∧ -3 ≤ (t (Sum.inl k) - t (Sum.inl j)).im) :
    ∀ i j k : Fin 4, IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)) := by
  intro i j k hadj1 hse1 hadj2 hse2
  rw [borelEdgeSlope_lt_iff_of_re_pos hse1.1 hse2.1]
  obtain ⟨hre1, him1⟩ := haux i hadj1 hse1
  obtain ⟨hre2, him2⟩ := hfin j k hadj2 hse2
  have h1 : (t (Sum.inl i) - t (Sum.inr ())).im * (t (Sum.inl k) - t (Sum.inl j)).re ≤ -7 := by
    calc (t (Sum.inl i) - t (Sum.inr ())).im * (t (Sum.inl k) - t (Sum.inl j)).re
        ≤ (t (Sum.inl i) - t (Sum.inr ())).im * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonpos_left hre2 (by linarith)
      _ ≤ (-28 : ℝ) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right him1 (by norm_num)
      _ = -7 := by norm_num
  have h2 : (-6 : ℝ) ≤
      (t (Sum.inl k) - t (Sum.inl j)).im * (t (Sum.inl i) - t (Sum.inr ())).re := by
    calc (-6 : ℝ) = (-3 : ℝ) * 2 := by norm_num
      _ ≤ (-3 : ℝ) * (t (Sum.inl i) - t (Sum.inr ())).re :=
          mul_le_mul_of_nonpos_left hre1 (by norm_num)
      _ ≤ (t (Sum.inl k) - t (Sum.inl j)).im * (t (Sum.inl i) - t (Sum.inr ())).re :=
          mul_le_mul_of_nonneg_right him2 hse1.1.le
  linarith

/-! ### 2. Real $D_4^+$ Unboundedness, Divergence, and $(u^4 + v^4) / L$ Regulation -/

/-- Real hyperbolic umbilic ($D_4^+$) phase function
$f_{D_4^+}(u, v) = u^3 + v^3 + z u v + y v + x u$ on `EuclideanSpace ℝ (Fin 2)`. -/
def catastropheD4PlusReal (x y z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0

/-- Unapplied definitional form of `catastropheD4PlusReal`. -/
theorem catastropheD4PlusReal_def (x y z : ℝ) :
    catastropheD4PlusReal x y z = fun p ↦
      (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0 := by rfl

/-- Evaluation of `catastropheD4PlusReal`. -/
@[simp, grind =]
theorem catastropheD4PlusReal_apply (x y z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    catastropheD4PlusReal x y z p =
      (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0 := by rfl

/-- Compatibility between complex `catastropheD4Plus` and real `catastropheD4PlusReal`. -/
theorem catastropheD4Plus_ofReal (x y z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ) (realToComplex 2 p) =
      (catastropheD4PlusReal x y z p : ℂ) := by
  simp only [catastropheD4Plus_apply, catastropheD4PlusReal_apply, realToComplex_apply,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Complex quartic-regulated hyperbolic umbilic phase
$f_{D_4^+, L}(u, v) = f_{D_4^+}(u, v) + (u^4 + v^4) / L$. -/
def regulatedHyperbolicPhase (x y z L : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  catastropheD4Plus x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L

/-- Unapplied definitional form of `regulatedHyperbolicPhase`. -/
theorem regulatedHyperbolicPhase_def (x y z L : ℂ) :
    regulatedHyperbolicPhase x y z L = fun p ↦
      catastropheD4Plus x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L := by rfl

/-- Evaluation of `regulatedHyperbolicPhase`. -/
@[simp, grind =]
theorem regulatedHyperbolicPhase_apply (x y z L : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    regulatedHyperbolicPhase x y z L p =
      catastropheD4Plus x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L := by rfl

/-- Real quartic-regulated hyperbolic umbilic phase
$f_{D_4^+, L}(u, v) = u^3 + v^3 + z u v + y v + x u + (u^4 + v^4) / L$ on $\mathbb{R}^2$. -/
def regulatedHyperbolicReal (x y z L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  catastropheD4PlusReal x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L

/-- Unapplied definitional form of `regulatedHyperbolicReal`. -/
theorem regulatedHyperbolicReal_def (x y z L : ℝ) :
    regulatedHyperbolicReal x y z L = fun p ↦
      catastropheD4PlusReal x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L := by rfl

/-- Evaluation of `regulatedHyperbolicReal`. -/
@[simp, grind =]
theorem regulatedHyperbolicReal_apply (x y z L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    regulatedHyperbolicReal x y z L p =
      catastropheD4PlusReal x y z p + ((p 0) ^ 4 + (p 1) ^ 4) / L := by rfl

/-- Compatibility between complex `regulatedHyperbolicPhase` and real `regulatedHyperbolicReal`.
-/
theorem regulatedHyperbolicPhase_ofReal (x y z L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    regulatedHyperbolicPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (realToComplex 2 p) =
      (regulatedHyperbolicReal x y z L p : ℂ) := by
  simp only [regulatedHyperbolicPhase_apply, regulatedHyperbolicReal_apply,
    catastropheD4Plus_ofReal, realToComplex_apply, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_pow]

/-- The real $D_4^+$ phase is not bounded below on $\mathbb{R}^2$. -/
theorem not_bddBelow_range_catastropheD4PlusReal (x y z : ℝ) :
    ¬ BddBelow (Set.range (catastropheD4PlusReal x y z)) := by
  rintro ⟨M, hM⟩
  let u : ℝ := -(1 + |x| + max (-M) 0 + 1)
  have hu_le : u ≤ -1 := by dsimp only [u]; linarith [abs_nonneg x, le_max_right (-M) 0]
  have hu_pos : 0 < -u := by linarith
  have h1 : |x| + 1 ≤ u ^ 2 := by
    dsimp only [u]; nlinarith [abs_nonneg x, le_max_right (-M) 0]
  have hstep : u ^ 3 ≤ -(|x| + 1) * (-u) := by nlinarith
  have hx : x * u ≤ |x| * (-u) := by nlinarith [neg_abs_le x]
  have hval : catastropheD4PlusReal x y z (toLp 2 ![u, 0]) = u ^ 3 + x * u := by
    simp [catastropheD4PlusReal_apply]
  have hle := hM ⟨toLp 2 ![u, 0], rfl⟩
  rw [hval] at hle
  have hlt : u < M := by dsimp only [u]; linarith [le_max_left (-M) 0, abs_nonneg x]
  linarith

/-- The real $D_4^+$ phase is not bounded above on $\mathbb{R}^2$. -/
theorem not_bddAbove_range_catastropheD4PlusReal (x y z : ℝ) :
    ¬ BddAbove (Set.range (catastropheD4PlusReal x y z)) := by
  rintro ⟨M, hM⟩
  let u : ℝ := 1 + |x| + max M 0 + 1
  have hu2 : 1 + |x| ≤ u ^ 2 := by
    dsimp only [u]; nlinarith [abs_nonneg x, le_max_right M 0]
  have hle := hM ⟨toLp 2 ![u, 0], rfl⟩
  have hval : catastropheD4PlusReal x y z (toLp 2 ![u, 0]) = u ^ 3 + x * u := by
    simp [catastropheD4PlusReal_apply]
  rw [hval] at hle
  have hneg : -|x| * u ≤ x * u := by
    have : 0 ≤ u := by dsimp only [u]; positivity
    nlinarith [neg_abs_le x]
  dsimp only [u] at hle hu2 hneg
  nlinarith [le_max_left M 0, le_max_right M 0, abs_nonneg x]

/-- **Naive Rotation Divergence for Hyperbolic Umbilic ($D_4^+$)**: for every $k > 0$ and every
non-zero rotation angle $\theta \in (-\pi, \pi) \setminus \{0\}$, the unregulated integrand
$p \mapsto \exp(i k e^{i\theta} f_{D_4^+}(p))$ is not integrable on $\mathbb{R}^2$. -/
theorem not_integrable_rotated_catastropheD4PlusReal {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) (x y z : ℝ) :
    ¬ Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (catastropheD4PlusReal x y z p : ℂ))) := by
  let G : ℝ × ℝ → ℂ := fun uv ↦
    Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((uv.1 ^ 3 + uv.2 ^ 3 + z * uv.1 * uv.2 + y * uv.2 + x * uv.1 : ℝ) : ℂ))
  have hrew : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (catastropheD4PlusReal x y z p : ℂ))) =
      G ∘ ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow) := by
    ext p; rfl
  rw [hrew, (volume_preserving_fin2.integrable_comp_emb
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      MeasurableEquiv.finTwoArrow).measurableEmbedding)]
  let R : ℝ := 1 + |z| + |y| + |x|
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · have hsin : Real.sin θ < 0 := sin_neg_of_mem_Ioo_neg_pi_zero_2d ⟨hθ.1, hneg⟩
    have hks : 0 < -k * Real.sin θ := by nlinarith
    refine not_integrable_prod_of_one_le (measurableSet_Ici (a := R)) (Real.volume_Ici (a := R))
      fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_
    change R ≤ u at hu
    have hu1 : 1 ≤ u := hR1.trans hu
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hpoly : 0 ≤ u ^ 3 + v ^ 3 + z * u * v + y * v + x * u := by
      have hz : -(|z| * u) ≤ z * u * v := by
        have hzu : -(|z| * u) ≤ z * u := by nlinarith [neg_abs_le z]
        have hzu' : z * u * v ≥ -(|z| * u) * 1 := by
          rcases le_total 0 (z * u) with hnn | hnp
          · calc -(|z| * u) * 1 ≤ 0 := by nlinarith [abs_nonneg z]
              _ ≤ z * u * v := mul_nonneg hnn hv0
          · nlinarith
        linarith
      have hy : -|y| ≤ y * v := by
        rcases le_total 0 y with hnn | hnp
        · linarith [abs_nonneg y, mul_nonneg hnn hv0]
        · nlinarith [neg_abs_le y]
      have hx : -(|x| * u) ≤ x * u := by nlinarith [neg_abs_le x]
      have hcub : |z| * u + |y| + |x| * u ≤ u ^ 3 := by
        have h1 : |y| ≤ |y| * u := le_mul_of_one_le_right (abs_nonneg y) hu1
        have h2 : (|z| + |y| + |x|) * u ≤ u ^ 2 * u := by
          gcongr; calc |z| + |y| + |x| ≤ R := by dsimp [R]; linarith
            _ ≤ u := hu
            _ ≤ u ^ 2 := by nlinarith
        nlinarith [show 0 ≤ v ^ 3 by positivity]
      nlinarith [show 0 ≤ v ^ 3 by positivity]
    dsimp only [G]
    rw [Complex.norm_exp, rotated_ofReal_re_2d]
    exact Real.one_le_exp (mul_nonneg hks.le hpoly)
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hθ.2
    have hks : 0 < k * Real.sin θ := mul_pos hk hsin
    refine not_integrable_prod_of_one_le (measurableSet_Iic (a := -R)) (Real.volume_Iic (a := -R))
      fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_
    change u ≤ -R at hu
    have hu1 : 1 ≤ -u := by linarith
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hpoly : u ^ 3 + v ^ 3 + z * u * v + y * v + x * u ≤ 0 := by
      have hv3 : v ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
      have hz : z * u * v ≤ |z| * (-u) := by
        have hzu : z * u ≤ |z| * (-u) := by
          have : -(z * (-u)) ≤ |z| * (-u) := by
            have := neg_abs_le z; nlinarith
          linarith
        rcases le_total 0 (z * u) with hnn | hnp
        · nlinarith [mul_le_of_le_one_right hnn hv1]
        · calc z * u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hv0
            _ ≤ |z| * (-u) := by positivity
      have hy : y * v ≤ |y| := by
        rcases le_total 0 y with hnn | hnp
        · exact (mul_le_of_le_one_right hnn hv1).trans (le_abs_self y)
        · exact (mul_nonpos_of_nonpos_of_nonneg hnp hv0).trans (abs_nonneg y)
      have hx : x * u ≤ |x| * (-u) := by
        have := le_abs_self x; nlinarith [neg_abs_le x]
      have hcub : 1 + |z| * (-u) + |y| + |x| * (-u) ≤ (-u) ^ 3 := by
        have h1 : 1 ≤ -u := hu1
        have hy' : |y| ≤ |y| * (-u) := le_mul_of_one_le_right (abs_nonneg y) hu1
        have h2 : (1 + |z| + |y| + |x|) * (-u) ≤ (-u) ^ 2 * (-u) := by
          gcongr; calc 1 + |z| + |y| + |x| = R := rfl
            _ ≤ -u := by linarith
            _ ≤ (-u) ^ 2 := by nlinarith
        linarith
      rw [show (-u) ^ 3 = -(u ^ 3) by ring] at hcub
      linarith
    dsimp only [G]
    rw [Complex.norm_exp, rotated_ofReal_re_2d]
    exact Real.one_le_exp (by nlinarith)

/-- For every $L > 0$, the regulated hyperbolic umbilic phase
`regulatedHyperbolicReal x y z L` is bounded below on $\mathbb{R}^2$. -/
theorem bddBelow_range_regulatedHyperbolicReal {L : ℝ} (hL : 0 < L) (x y z : ℝ) :
    BddBelow (Set.range (regulatedHyperbolicReal x y z L)) := by
  obtain ⟨C, hC⟩ := poly4_hyperbolic_ge_sq hL x y z
  refine ⟨-C, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [regulatedHyperbolicReal_apply, catastropheD4PlusReal_apply]
  have hsq : 0 ≤ (1 / (2 * L)) * ((p 0) ^ 2 + (p 1) ^ 2) := by positivity
  linarith [hC (p 0) (p 1)]

/-- For every $L > 0$, $k > 0$, and $\theta \in (0, \pi)$, the $(u^4 + v^4) / L$-regulated
hyperbolic umbilic integrand is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_rotated_regulatedHyperbolicReal {k θ L : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hL : 0 < L) (x y z : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (regulatedHyperbolicReal x y z L p : ℂ))) := by
  obtain ⟨C, hC⟩ := poly4_hyperbolic_ge_sq hL x y z
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hks : 0 < k * Real.sin θ := mul_pos hk hsin
  have hc : 0 < k * Real.sin θ / (2 * L) := by positivity
  let G : ℝ × ℝ → ℂ := fun uv ↦
    Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((uv.1 ^ 3 + uv.2 ^ 3 + z * uv.1 * uv.2 + y * uv.2 + x * uv.1 +
        (uv.1 ^ 4 + uv.2 ^ 4) / L : ℝ) : ℂ))
  have hrew : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (regulatedHyperbolicReal x y z L p : ℂ))) =
      G ∘ ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow) := by
    ext p; simp [G, regulatedHyperbolicReal_apply, catastropheD4PlusReal_apply]
  rw [hrew, (volume_preserving_fin2.integrable_comp_emb
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      MeasurableEquiv.finTwoArrow).measurableEmbedding)]
  have h1d := (integrable_exp_neg_mul_sq hc).const_mul (Real.exp (k * Real.sin θ * C))
  have hprod : Integrable (fun uv : ℝ × ℝ ↦
      (Real.exp (k * Real.sin θ * C) * Real.exp (-(k * Real.sin θ / (2 * L)) * uv.1 ^ 2)) *
        Real.exp (-(k * Real.sin θ / (2 * L)) * uv.2 ^ 2)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact h1d.mul_prod (integrable_exp_neg_mul_sq hc)
  have hcont : Continuous G := by
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    fun_prop
  refine hprod.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  have hnonneg : 0 ≤ (Real.exp (k * Real.sin θ * C) *
      Real.exp (-(k * Real.sin θ / (2 * L)) * u ^ 2)) *
      Real.exp (-(k * Real.sin θ / (2 * L)) * v ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Complex.norm_exp, rotated_ofReal_re_2d, ← Real.exp_add,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have huv := hC u v
  have hlin : -k * Real.sin θ * (u ^ 3 + v ^ 3 + z * u * v + y * v + x * u +
      (u ^ 4 + v ^ 4) / L) ≤ -k * Real.sin θ * ((1 / (2 * L)) * (u ^ 2 + v ^ 2) - C) := by
    nlinarith
  linarith [show -k * Real.sin θ * ((1 / (2 * L)) * (u ^ 2 + v ^ 2) - C) =
    k * Real.sin θ * C + -(k * Real.sin θ / (2 * L)) * u ^ 2 +
      -(k * Real.sin θ / (2 * L)) * v ^ 2 by ring]

private lemma hasFDerivAt_regulatedHyperbolicPhase (x y z L : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (regulatedHyperbolicPhase x y z L)
      ((4 * (p 0) ^ 3 / L + 3 * (p 0) ^ 2 + z * p 1 + x) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) +
        (4 * (p 1) ^ 3 / L + 3 * (p 1) ^ 2 + z * p 0 + y) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) p := by
  let proj₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  let proj₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0) proj₀ p := proj₀.hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 1) proj₁ p := proj₁.hasFDerivAt
  have hreg : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ ((q 0) ^ 4 + (q 1) ^ 4) / L)
      ((4 * (p 0) ^ 3 / L) • proj₀ + (4 * (p 1) ^ 3 / L) • proj₁) p := by
    have h40 := ((hasDerivAt_pow 4 (p 0)).comp_hasFDerivAt p hp0).mul_const L⁻¹
    have h41 := ((hasDerivAt_pow 4 (p 1)).comp_hasFDerivAt p hp1).mul_const L⁻¹
    refine ((h40.add h41).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      simp [div_eq_mul_inv]; ring)).congr_fderiv ?_
    ext v; simp [proj₀, proj₁, div_eq_mul_inv]; ring
  have hbase : HasFDerivAt (catastropheD4Plus x y z)
      ((3 * (p 0) ^ 2 + z * p 1 + x) • proj₀ + (3 * (p 1) ^ 2 + z * p 0 + y) • proj₁) p := by
    have h30 := (hasDerivAt_pow 3 (p 0)).comp_hasFDerivAt p hp0
    have h31 := (hasDerivAt_pow 3 (p 1)).comp_hasFDerivAt p hp1
    have hm := (hp0.const_mul z).mul hp1
    have hx := hp0.const_mul x
    have hy := hp1.const_mul y
    refine (((((h30.add h31).add hm).add hy).add hx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp [catastropheD4Plus_apply])).congr_fderiv ?_
    ext v; simp [proj₀, proj₁]; ring
  exact (hbase.add hreg).congr_fderiv (by ext v; simp [proj₀, proj₁]; ring)

/-- Critical-point characterization for the regulated hyperbolic umbilic phase on $\mathbb{C}^2$:
$4 p_0^3 / L + 3 p_0^2 + z p_1 + x = 0$ and $4 p_1^3 / L + 3 p_1^2 + z p_0 + y = 0$. -/
theorem isHolomorphicCriticalPoint_regulatedHyperbolic_iff (x y z L : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint (regulatedHyperbolicPhase x y z L) p ↔
      4 * (p 0) ^ 3 / L + 3 * (p 0) ^ 2 + z * p 1 + x = 0 ∧
        4 * (p 1) ^ 3 / L + 3 * (p 1) ^ 2 + z * p 0 + y = 0 := by
  have hfd := hasFDerivAt_regulatedHyperbolicPhase x y z L p
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ⟨hfd.differentiableAt, ?_⟩⟩
  · have he := hfd.fderiv.symm.trans h0
    exact ⟨by simpa using ContinuousLinearMap.ext_iff.mp he (complexBasisVec 2 0),
      by simpa using ContinuousLinearMap.ext_iff.mp he (complexBasisVec 2 1)⟩
  · rw [hfd.fderiv, hA, hB]; ext v; simp

/-- **Asymptotic Auxiliary Global Minimum for Regulated Hyperbolic Umbilic ($D_4^+$)**: for every
$(x, y, z) \in \mathbb{R}^3$ and every $L > 0$, `regulatedHyperbolicReal x y z L` attains a global
minimum at a real point $p_{\mathrm{aux}}(L) \in \mathbb{R}^2$ that solves the regulated critical
equations and maps to the imaginary Borel axis with $\mathrm{Im}(t_{\mathrm{aux}}(L)) \to +\infty$
as $L \to +\infty$. -/
theorem exists_regulatedHyperbolic_aux_minimum (x y z : ℝ) :
    ∃ p_aux : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ L : ℝ, 0 < L →
        (∀ q : EuclideanSpace ℝ (Fin 2),
          regulatedHyperbolicReal x y z L (p_aux L) ≤ regulatedHyperbolicReal x y z L q) ∧
        IsHolomorphicCriticalPoint
          (regulatedHyperbolicPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ))
          (realToComplex 2 (p_aux L)) ∧
        (borelValue (regulatedHyperbolicPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ))
          (realToComplex 2 (p_aux L))).re = 0) ∧
      Tendsto (fun L : ℝ ↦
        (borelValue (regulatedHyperbolicPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ))
          (realToComplex 2 (p_aux L))).im) atTop atTop := by
  have hex : ∀ L : ℝ, ∃ p : EuclideanSpace ℝ (Fin 2), 0 < L →
      (∀ q : EuclideanSpace ℝ (Fin 2),
        regulatedHyperbolicReal x y z L p ≤ regulatedHyperbolicReal x y z L q) := by
    intro L
    by_cases hL : 0 < L
    · obtain ⟨C, hC⟩ := poly4_hyperbolic_ge_sq hL x y z
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := regulatedHyperbolicReal x y z L
      have hF_cont : Continuous F := by
        have hfun : F = fun q ↦
            (q 0) ^ 3 + (q 1) ^ 3 + z * q 0 * q 1 + y * q 1 + x * q 0 +
              ((q 0) ^ 4 + (q 1) ^ 4) / L := by
          ext q; simp [F, regulatedHyperbolicReal_apply, catastropheD4PlusReal_apply]
        rw [hfun]; fun_prop
      let R₀ : ℝ := 1 + 2 * L * (|F 0| + |C| + 1)
      have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
      have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
        isCompact_closedBall 0 R₀
      have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀).Nonempty :=
        ⟨0, Metric.mem_closedBall_self hR₀⟩
      obtain ⟨p, _, hp_min⟩ := hcomp.exists_isMinOn hne hF_cont.continuousOn
      refine ⟨p, fun _ q ↦ ?_⟩
      by_cases hq : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀
      · exact hp_min hq
      · have hp0 : F p ≤ F 0 := hp_min (Metric.mem_closedBall_self hR₀)
        have hq_norm : R₀ < ‖q‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
        have hq_sq_ge : 2 * L * (|F 0| + |C| + 1) ≤ ‖q‖ ^ 2 := by
          have hR₀_pos : 0 ≤ 2 * L * (|F 0| + |C| + 1) := by positivity
          have h1 : 1 ≤ ‖q‖ := (by dsimp [R₀]; linarith : 1 ≤ R₀).trans hq_norm.le
          have h2 : 2 * L * (|F 0| + |C| + 1) ≤ ‖q‖ := by dsimp [R₀] at hq_norm; linarith
          nlinarith
        have hnorm_sq : (q 0) ^ 2 + (q 1) ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hFq := hC (q 0) (q 1)
        have hF0_gt : F 0 ≤ F q := by
          change (1 / (2 * L)) * ((q 0) ^ 2 + (q 1) ^ 2) - C ≤ F q at hFq
          rw [hnorm_sq] at hFq
          have hdiv : |F 0| + |C| + 1 ≤ (1 / (2 * L)) * ‖q‖ ^ 2 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          linarith [le_abs_self (F 0), le_abs_self C]
        exact hp0.trans hF0_gt
    · exact ⟨0, fun h ↦ False.elim (hL h)⟩
  choose p_aux hp_aux using hex
  refine ⟨p_aux, fun L hL ↦ ?_, ?_⟩
  · have hmin := hp_aux L hL
    have hloc : IsLocalMin (regulatedHyperbolicReal x y z L) (p_aux L) :=
      Filter.Eventually.of_forall hmin
    have hfd_zero : fderiv ℝ (regulatedHyperbolicReal x y z L) (p_aux L) = 0 := hloc.fderiv_eq_zero
    let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hp0r : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) proj₀ (p_aux L) :=
      proj₀.hasFDerivAt
    have hp1r : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) proj₁ (p_aux L) :=
      proj₁.hasFDerivAt
    have hfd_real : HasFDerivAt (regulatedHyperbolicReal x y z L)
        ((4 * (p_aux L 0) ^ 3 / L + 3 * (p_aux L 0) ^ 2 + z * p_aux L 1 + x) • proj₀ +
          (4 * (p_aux L 1) ^ 3 / L + 3 * (p_aux L 1) ^ 2 + z * p_aux L 0 + y) • proj₁)
        (p_aux L) := by
      have h1 := ((hasDerivAt_pow 3 (p_aux L 0)).comp_hasFDerivAt (p_aux L) hp0r).add
        ((hasDerivAt_pow 3 (p_aux L 1)).comp_hasFDerivAt (p_aux L) hp1r)
      have h2 := (hp0r.const_mul z).mul hp1r
      have h3 := hp1r.const_mul y
      have h4 := hp0r.const_mul x
      have h5 := (((hasDerivAt_pow 4 (p_aux L 0)).comp_hasFDerivAt (p_aux L) hp0r).add
        ((hasDerivAt_pow 4 (p_aux L 1)).comp_hasFDerivAt (p_aux L) hp1r)).mul_const L⁻¹
      refine (((((h1.add h2).add h3).add h4).add h5).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by
          simp [regulatedHyperbolicReal_apply, catastropheD4PlusReal_apply,
            div_eq_mul_inv])).congr_fderiv ?_
      ext v; simp [proj₀, proj₁, div_eq_mul_inv]; ring
    have heq0 := hfd_real.fderiv.symm.trans hfd_zero
    have heq_u : 4 * (p_aux L 0) ^ 3 / L + 3 * (p_aux L 0) ^ 2 + z * p_aux L 1 + x = 0 := by
      have hv := ContinuousLinearMap.ext_iff.mp heq0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      simpa [proj₀, proj₁] using hv
    have heq_v : 4 * (p_aux L 1) ^ 3 / L + 3 * (p_aux L 1) ^ 2 + z * p_aux L 0 + y = 0 := by
      have hv := ContinuousLinearMap.ext_iff.mp heq0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      simpa [proj₀, proj₁] using hv
    refine ⟨hmin, ?_, ?_⟩
    · rw [isHolomorphicCriticalPoint_regulatedHyperbolic_iff]
      simp only [realToComplex_apply]
      exact ⟨by exact_mod_cast heq_u, by exact_mod_cast heq_v⟩
    · rw [borelValue_re, regulatedHyperbolicPhase_ofReal, Complex.ofReal_im]
  · have hbound : ∀ᶠ L : ℝ in atTop,
        (27 / 256 : ℝ) * L ^ 3 - (3 / 4 : ℝ) * |x| * L ≤
          (borelValue (regulatedHyperbolicPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ))
            (realToComplex 2 (p_aux L))).im := by
      refine (eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ ?_
      have hmin := hp_aux L hL (toLp 2 ![-(3 / 4 : ℝ) * L, 0])
      have htest : regulatedHyperbolicReal x y z L (toLp 2 ![-(3 / 4 : ℝ) * L, 0]) =
          -(27 / 256 : ℝ) * L ^ 3 - (3 / 4 : ℝ) * x * L := by
        rw [regulatedHyperbolicReal_apply, catastropheD4PlusReal_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hL.ne']; ring
      have hneg_x : -((3 / 4 : ℝ) * |x| * L) ≤ (3 / 4 : ℝ) * x * L := by
        nlinarith [neg_abs_le x]
      rw [borelValue_im, regulatedHyperbolicPhase_ofReal, Complex.ofReal_re]
      linarith
    refine tendsto_atTop_mono' atTop hbound ?_
    rw [show (fun L : ℝ ↦ (27 / 256 : ℝ) * L ^ 3 - (3 / 4 : ℝ) * |x| * L) =
        fun L : ℝ ↦ L * ((27 / 256 : ℝ) * L ^ 2 - (3 / 4 : ℝ) * |x|) by ext L; ring]
    exact Tendsto.atTop_mul_atTop₀ tendsto_id
      (Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide)))
        tendsto_const_nhds)

/-! ### 3. Higher-Order Stokes Collinearity and Hyperbolic Umbilic Regions 1--4 -/

/-- **Higher-Order Stokes Collinearity for Hyperbolic Umbilic (`main.tex` line 1294)**: when
three Borel branch points $t_i, t_j, t_k$ become collinear along a strict South-East ray at
transition angle $\theta = -\mathrm{borelEdgeSlope}(t_i, t_j)$, $e^{i\theta}$ lies on
`Asymptotics.higherOrderStokesLine` where the Stokes adjacency between $j$ and $k$ turns on or off.
-/
theorem hyperbolic_collinear_higherOrderStokes {t_i t_j t_k : ℂ}
    (hij : IsStrictSouthEast t_i t_j) (hjk : IsStrictSouthEast t_j t_k)
    (hcol : (t_j - t_i).im * (t_k - t_j).re = (t_k - t_j).im * (t_j - t_i).re) :
    let θ := -borelEdgeSlope t_i t_j
    Complex.exp (Complex.I * (θ : ℂ)) ∈
      Asymptotics.higherOrderStokesLine (fun w ↦ w * (t_j - t_i)) (fun w ↦ w * (t_k - t_i)) :=
  collinear_higherOrderStokesLine_of_same_borelEdgeSlope hij hjk
    ((borelEdgeSlope_eq_iff_of_re_pos hij.1 hjk.1).mpr hcol)

/-- **Hyperbolic Umbilic Region 1 Relevance & Cancellation Theorem (`fig:hyperoblic_unfolding_Borel`
(a))**: with two real saddles `0, 1`, LHP complex saddle `2`, RHP complex saddle `3` below `0`
($\mathrm{Im}(t_3) < \mathrm{Im}(t_0)$), and auxiliary minimum `inr ()` on the positive imaginary
axis turning on `3` while `0` turns `3` back off via exact cancellation
$n_0(\mathrm{aux}) K_{\mathrm{aux}, 3} + n_0(0) K_{0, 3} = 0$, `southEastRule` selects `{0, 1}`
(two real saddles only). -/
theorem southEastRule_hyperbolic_region1 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re = 0) (ht1 : (t (Sum.inl 1)).re = 0)
    (ht2 : (t (Sum.inl 2)).re < 0)
    (hse03 : IsStrictSouthEast (t (Sum.inl 0)) (t (Sum.inl 3)))
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hK03 : K (Sum.inl 0) (Sum.inl 3) ≠ 0) (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) ≠ 0)
    (hcancel : n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) +
      n₀ (Sum.inl 0) * K (Sum.inl 0) (Sum.inl 3) = 0)
    (h13 : K (Sum.inl 1) (Sum.inl 3) = 0 ∨ ¬ IsStrictSouthEast (t (Sum.inl 1)) (t (Sum.inl 3)))
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn_aux : n₀ (Sum.inr ()) ≠ 0) (hn0 : n₀ (Sum.inl 0) ≠ 0) (hn1 : n₀ (Sum.inl 1) ≠ 0)
    (hn2 : n₀ (Sum.inl 2) = 0) (hn3 : n₀ (Sum.inl 3) = 0) :
    n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) ≠ 0 ∧
      southEastRule t K n₀ (Sum.inl 0) = n₀ (Sum.inl 0) ∧
      southEastRule t K n₀ (Sum.inl 1) = n₀ (Sum.inl 1) ∧
      southEastRule t K n₀ (Sum.inl 2) = 0 ∧
      southEastRule t K n₀ (Sum.inl 3) = 0 ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ :=
    ![n₀ (Sum.inl 0), n₀ (Sum.inl 1), 0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3)]
  have hse_aux3 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 3)) := by
    have hr := hse03.1; simp only [Complex.sub_re, ht0, sub_zero] at hr
    rw [isStrictSouthEast_iff, Complex.sub_re, Complex.sub_im, ht_aux, sub_zero]
    exact ⟨hr, sub_neg.mpr (ht_top 3)⟩
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce ht_aux ht_top hsteep n_eff
      (fin4_cases_2d ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ hn2.symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn3, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux3, hse_aux3⟩)⟩)
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → n_eff j = 0 :=
    fin4_cases_2d (fun hlt ↦ by dsimp [tI] at hlt; linarith)
      (fun hlt ↦ by dsimp [tI] at hlt; linarith) (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux3.1; simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt
        linarith)
  have h0_fix : ∀ j : Fin 4, 0 ≤ (tI j).re → IsAdjacentStokes KI j 0 →
      IsStrictSouthEast (tI j) (tI 0) → False :=
    fun j hnn _ hse ↦ not_se_of_re_ge_2d (by dsimp [tI] at hnn ⊢; linarith) hse
  have hr0 : southEastRule tI KI n_eff 0 = n₀ (Sum.inl 0) :=
    southEastRule_eq_n₀_of_no_pos hzero h0_fix
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inl 1) := southEastRule_eq_n₀_of_no_pos
    hzero (fun _ hnn _ hse ↦ not_se_of_re_ge_2d (by dsimp [tI] at hnn ⊢; linarith) hse)
  have hr2 : southEastRule tI KI n_eff 2 = 0 := southEastRule_zero_of_re_lt hzero ht2
  have hr3 : southEastRule tI KI n_eff 3 = 0 := by
    have h := southEastRule_add_single_source (t := tI) (K := KI) hzero (m := 3) (j₀ := 0)
      hK03 hse03 h0_fix (fin4_cases_2d (fun _ _ _ ↦ rfl)
        (fun _ hadj hse ↦ by
          rcases h13 with hK | hnse
          · exact False.elim (hadj hK)
          · exact False.elim (hnse hse))
        (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith [ht2])
        (fun _ _ hse ↦ False.elim (not_isStrictSouthEast_self _ hse)))
    simpa [n_eff, KI, hcancel] using h
  refine ⟨mul_ne_zero hn_aux hK_aux3, (hred 0).trans hr0, (hred 1).trans hr1,
    (hred 2).trans hr2, (hred 3).trans hr3, ?_⟩
  refine fin4_relevant_eq_2d ?_ ?_ ?_ ?_ <;> simp [hred, hr0, hr1, hr2, hr3, hn0, hn1]

/-- **Hyperbolic Umbilic Region 2 Relevance Theorem (`fig:hyperoblic_unfolding_Borel` (b))**: with
real saddles `0, 1` lying below complex saddles `2, 3` ($\mathrm{Im}(t_0), \mathrm{Im}(t_1) \le
\mathrm{Im}(t_3)$) and `2` in the left half-plane ($\mathrm{Re}(t_2) < 0$), `(0, 3)` and `(1, 3)`
run North-East (not South-East), so the auxiliary minimum turns on `3` and `southEastRule` selects
`{0, 1, 3}` (two real and one complex saddle). -/
theorem southEastRule_hyperbolic_region2 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re = 0) (ht1 : (t (Sum.inl 1)).re = 0)
    (ht2 : (t (Sum.inl 2)).re < 0)
    (ht03 : (t (Sum.inl 0)).im ≤ (t (Sum.inl 3)).im)
    (ht13 : (t (Sum.inl 1)).im ≤ (t (Sum.inl 3)).im)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hse_aux3 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 3)))
    (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) ≠ 0)
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn_aux : n₀ (Sum.inr ()) ≠ 0) (hn0 : n₀ (Sum.inl 0) ≠ 0) (hn1 : n₀ (Sum.inl 1) ≠ 0)
    (hn2 : n₀ (Sum.inl 2) = 0) (hn3 : n₀ (Sum.inl 3) = 0) :
    southEastRule t K n₀ (Sum.inl 0) = n₀ (Sum.inl 0) ∧
      southEastRule t K n₀ (Sum.inl 1) = n₀ (Sum.inl 1) ∧
      southEastRule t K n₀ (Sum.inl 2) = 0 ∧
      southEastRule t K n₀ (Sum.inl 3) = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ :=
    ![n₀ (Sum.inl 0), n₀ (Sum.inl 1), 0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3)]
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce ht_aux ht_top hsteep n_eff
      (fin4_cases_2d ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ hn2.symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn3, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux3, hse_aux3⟩)⟩)
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → n_eff j = 0 :=
    fin4_cases_2d (fun hlt ↦ by dsimp [tI] at hlt; linarith)
      (fun hlt ↦ by dsimp [tI] at hlt; linarith) (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux3.1; simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt
        linarith)
  have hr0 : southEastRule tI KI n_eff 0 = n₀ (Sum.inl 0) := southEastRule_eq_n₀_of_no_pos
    hzero (fun _ hnn _ hse ↦ not_se_of_re_ge_2d (by dsimp [tI] at hnn ⊢; linarith) hse)
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inl 1) := southEastRule_eq_n₀_of_no_pos
    hzero (fun _ hnn _ hse ↦ not_se_of_re_ge_2d (by dsimp [tI] at hnn ⊢; linarith) hse)
  have hr2 : southEastRule tI KI n_eff 2 = 0 := southEastRule_zero_of_re_lt hzero ht2
  have hr3 : southEastRule tI KI n_eff 3 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) :=
    southEastRule_eq_n₀_of_no_pos hzero (fin4_cases_2d
      (fun _ _ hse ↦ not_se_of_im_le_2d ht03 hse) (fun _ _ hse ↦ not_se_of_im_le_2d ht13 hse)
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_isStrictSouthEast_self _ hse))
  refine ⟨(hred 0).trans hr0, (hred 1).trans hr1, (hred 2).trans hr2, (hred 3).trans hr3, ?_⟩
  refine fin4_relevant_eq_2d ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, hn0, hn1, mul_ne_zero hn_aux hK_aux3]

/-- **Hyperbolic Umbilic Region 3 Relevance Theorem (`fig:hyperoblic_unfolding_Borel` (c))**: when
all four critical points are complex with $\mathrm{Re}(t_0), \mathrm{Re}(t_2) < 0 <
\mathrm{Re}(t_3) \le \mathrm{Re}(t_1)$ and the auxiliary minimum is adjacent only to `0, 1`
($K_{\mathrm{aux}, 3} = 0$), even though `1` and `3` are adjacent, `(1, 3)` goes South-West (not
South-East), so `southEastRule` selects `{1}` (one complex saddle only). -/
theorem southEastRule_hyperbolic_region3 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re < 0) (ht2 : (t (Sum.inl 2)).re < 0)
    (ht31 : (t (Sum.inl 3)).re ≤ (t (Sum.inl 1)).re)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hse_aux1 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 1)))
    (hK_aux1 : K (Sum.inr ()) (Sum.inl 1) ≠ 0) (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) = 0)
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn_aux : n₀ (Sum.inr ()) ≠ 0) (hn_cplx : ∀ i : Fin 4, n₀ (Sum.inl i) = 0) :
    southEastRule t K n₀ (Sum.inl 0) = 0 ∧
      southEastRule t K n₀ (Sum.inl 1) = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) ∧
      southEastRule t K n₀ (Sum.inl 2) = 0 ∧
      southEastRule t K n₀ (Sum.inl 3) = 0 ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ := ![0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1), 0, 0]
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce ht_aux ht_top hsteep n_eff
      (fin4_cases_2d ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 0).symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn_cplx 1, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux1, hse_aux1⟩)⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 2).symm⟩
        ⟨fun _ hadj _ ↦ False.elim (hadj hK_aux3), fun _ ↦ (hn_cplx 3).symm⟩)
  let S : Set (Fin 4) := {j : Fin 4 | (tI j).re < 0 ∨ j = 3}
  have hS : ∀ k ∈ S, n_eff k = 0 ∧
      ∀ j : Fin 4, IsAdjacentStokes KI j k → IsStrictSouthEast (tI j) (tI k) → j ∈ S := by
    intro k hk
    have hk0 : n_eff k = 0 := by
      rcases hk with hlt | rfl
      · rcases eq_or_ne k 1 with rfl | hk1
        · have hr := hse_aux1.1
          simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt
          linarith
        · fin_cases k <;> simp_all [n_eff]
      · rfl
    refine ⟨hk0, fun j hadj hse ↦ ?_⟩
    rcases hk with hlt | rfl
    · have hr := hse.1; simp only [Complex.sub_re] at hr
      exact Or.inl (by linarith)
    · fin_cases j
      · exact Or.inl ht0
      · exact False.elim (not_se_of_re_ge_2d ht31 hse)
      · exact Or.inl ht2
      · exact False.elim (not_isStrictSouthEast_self _ hse)
  have hinv := foldl_stokesAngleJump_fixed_2d tI KI n_eff S hS
    ((activeStokesAngles tI KI).sort (· ≥ ·))
  have hr0 : southEastRule tI KI n_eff 0 = 0 := by
    rw [southEastRule_def]; exact hinv.1 0 (Or.inl ht0)
  have hr2 : southEastRule tI KI n_eff 2 = 0 := by
    rw [southEastRule_def]; exact hinv.1 2 (Or.inl ht2)
  have hr3 : southEastRule tI KI n_eff 3 = 0 := by
    rw [southEastRule_def]; exact hinv.1 3 (Or.inr rfl)
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) := by
    rw [southEastRule_def]
    refine hinv.2 1 fun j _ hse ↦ ?_
    fin_cases j
    · exact Or.inl ht0
    · exact False.elim (not_isStrictSouthEast_self _ hse)
    · exact Or.inl ht2
    · exact Or.inr rfl
  refine ⟨(hred 0).trans hr0, (hred 1).trans hr1, (hred 2).trans hr2, (hred 3).trans hr3, ?_⟩
  refine fin4_relevant_eq_2d ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, mul_ne_zero hn_aux hK_aux1]

/-- **Hyperbolic Umbilic Region 4 Relevance Theorem (`fig:hyperoblic_unfolding_Borel` (d))**: when
all four critical points are complex with $\mathrm{Re}(t_0), \mathrm{Re}(t_2) < 0$,
$\mathrm{Re}(t_1) \le \mathrm{Re}(t_3)$, $\mathrm{Im}(t_1) \le \mathrm{Im}(t_3)$, and the
auxiliary minimum turns on both right-half-plane saddles `1` and `3`, neither `(1, 3)` (North-East)
nor `(3, 1)` (South-West) is strict South-East, so `southEastRule` selects `{1, 3}` (two complex
saddles). -/
theorem southEastRule_hyperbolic_region4 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re < 0) (ht2 : (t (Sum.inl 2)).re < 0)
    (ht13_re : (t (Sum.inl 1)).re ≤ (t (Sum.inl 3)).re)
    (ht13_im : (t (Sum.inl 1)).im ≤ (t (Sum.inl 3)).im)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hse_aux1 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 1)))
    (hK_aux1 : K (Sum.inr ()) (Sum.inl 1) ≠ 0)
    (hse_aux3 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 3)))
    (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) ≠ 0)
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn_aux : n₀ (Sum.inr ()) ≠ 0) (hn_cplx : ∀ i : Fin 4, n₀ (Sum.inl i) = 0) :
    southEastRule t K n₀ (Sum.inl 0) = 0 ∧
      southEastRule t K n₀ (Sum.inl 1) = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) ∧
      southEastRule t K n₀ (Sum.inl 2) = 0 ∧
      southEastRule t K n₀ (Sum.inl 3) = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1, 3} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ :=
    ![0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1), 0,
      n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3)]
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce ht_aux ht_top hsteep n_eff
      (fin4_cases_2d ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 0).symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn_cplx 1, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux1, hse_aux1⟩)⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 2).symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn_cplx 3, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux3, hse_aux3⟩)⟩)
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → n_eff j = 0 :=
    fin4_cases_2d (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux1.1
        simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt; linarith)
      (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux3.1
        simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt; linarith)
  have hr0 : southEastRule tI KI n_eff 0 = 0 := southEastRule_zero_of_re_lt hzero ht0
  have hr2 : southEastRule tI KI n_eff 2 = 0 := southEastRule_zero_of_re_lt hzero ht2
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) :=
    southEastRule_eq_n₀_of_no_pos hzero (fin4_cases_2d
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_isStrictSouthEast_self _ hse)
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_se_of_re_ge_2d ht13_re hse))
  have hr3 : southEastRule tI KI n_eff 3 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) :=
    southEastRule_eq_n₀_of_no_pos hzero (fin4_cases_2d
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_se_of_im_le_2d ht13_im hse)
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_isStrictSouthEast_self _ hse))
  refine ⟨(hred 0).trans hr0, (hred 1).trans hr1, (hred 2).trans hr2, (hred 3).trans hr3, ?_⟩
  refine fin4_relevant_eq_2d ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, mul_ne_zero hn_aux hK_aux1, mul_ne_zero hn_aux hK_aux3]

/-- Joint non-vacuity witness instantiating `southEastRule_hyperbolic_region1`,
`southEastRule_hyperbolic_region2`, `southEastRule_hyperbolic_region3`, and
`southEastRule_hyperbolic_region4` on explicit Borel-plane coordinates matching
`fig:hyperoblic_unfolding_Borel` (a)--(d) and all red/dashed edges. -/
theorem exists_hyperbolic_all_regions_configurations :
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ) (n₀ : Fin 4 ⊕ Unit → ℤ),
      n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) ≠ 0 ∧
      southEastRule t K n₀ (Sum.inl 3) = 0 ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ) (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inr ())).re = 0 ∧ (t (Sum.inl 0)).re = 0 ∧ (t (Sum.inl 1)).re = 0 ∧
      (t (Sum.inl 2)).re < 0 ∧ 0 < (t (Sum.inl 3)).re ∧
      n₀ (Sum.inl 3) = 0 ∧ K (Sum.inr ()) (Sum.inl 3) ≠ 0 ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ) (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inr ())).re = 0 ∧ (∀ i : Fin 4, n₀ (Sum.inl i) = 0) ∧
      K (Sum.inr ()) (Sum.inl 1) ≠ 0 ∧ K (Sum.inl 1) (Sum.inl 3) ≠ 0 ∧
      ¬ IsStrictSouthEast (t (Sum.inl 1)) (t (Sum.inl 3)) ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ) (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inr ())).re = 0 ∧ (∀ i : Fin 4, n₀ (Sum.inl i) = 0) ∧
      K (Sum.inr ()) (Sum.inl 1) ≠ 0 ∧ K (Sum.inr ()) (Sum.inl 3) ≠ 0 ∧
      K (Sum.inl 1) (Sum.inl 3) ≠ 0 ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1, 3}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim
      ![-(2 / 10 : ℂ) * Complex.I, -(17 / 10 : ℂ) * Complex.I,
        -(1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I, (1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I]
      (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl 0, Sum.inl 1 | Sum.inl 0, Sum.inl 2 => 1
      | Sum.inl 0, Sum.inl 3 => -1
      | Sum.inr (), Sum.inl 0 | Sum.inr (), Sum.inl 2 | Sum.inr (), Sum.inl 3 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 0, 0] (fun _ ↦ 1)
    have hsteep := slope_aux_lt_finite (t := t) (K := K)
      (fun i hadj hse ↦ by
        obtain ⟨hr, _⟩ := hse; revert i hadj hr
        exact fin4_cases_2d (fun _ hr ↦ by norm_num [t] at hr) (fun hadj _ ↦ by cases hadj rfl)
          (fun _ hr ↦ by norm_num [t] at hr) (fun _ _ ↦ by norm_num [t]))
      (fun j k hadj hse ↦ by
        obtain ⟨hr, _⟩ := hse; revert j k hadj hr
        refine fin4_cases_2d
          (fin4_cases_2d (fun _ hr ↦ by norm_num [t] at hr) (fun _ hr ↦ by norm_num [t] at hr)
            (fun _ hr ↦ by norm_num [t] at hr) (fun _ _ ↦ by norm_num [t]))
          (fin4_cases_2d (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl)
            (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl)
            (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl)
            (fun h _ ↦ by cases h rfl) (fun h _ ↦ by cases h rfl)))
    have h1 := southEastRule_hyperbolic_region1 (t := t) (K := K) (n₀ := n₀)
      (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
      (by rw [isStrictSouthEast_iff]; norm_num [t])
      (fin4_cases_2d (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
      (by decide) (by decide) (by decide) (Or.inl rfl) hsteep (by decide) (by decide) (by decide)
      rfl rfl
    exact ⟨t, K, n₀, h1.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim
      ![-Complex.I, -(17 / 10 : ℂ) * Complex.I,
        -(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I]
      (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl 0, Sum.inl 1 | Sum.inl 0, Sum.inl 2 | Sum.inl 0, Sum.inl 3 => 1
      | Sum.inl 2, Sum.inl 3 => 1
      | Sum.inr (), Sum.inl 0 | Sum.inr (), Sum.inl 2 | Sum.inr (), Sum.inl 3 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 0, 0] (fun _ ↦ 1)
    have hsteep := slope_aux_lt_finite (t := t) (K := K)
      (fun i hadj hse ↦ by
        obtain ⟨hr, _⟩ := hse; revert i hadj hr
        exact fin4_cases_2d (fun _ hr ↦ by norm_num [t] at hr) (fun hadj _ ↦ by cases hadj rfl)
          (fun _ hr ↦ by norm_num [t] at hr) (fun _ _ ↦ by norm_num [t]))
      (fun j k hadj hse ↦ by
        obtain ⟨hr, hi⟩ := hse; revert j k hadj hr hi
        refine fin4_cases_2d
          (fin4_cases_2d (fun _ hr _ ↦ by norm_num [t] at hr)
            (fun _ hr _ ↦ by norm_num [t] at hr) (fun _ hr _ ↦ by norm_num [t] at hr)
            (fun _ _ hi ↦ by norm_num [t] at hi))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun _ _ hi ↦ by norm_num [t] at hi))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)))
    have h2 := southEastRule_hyperbolic_region2 (t := t) (K := K) (n₀ := n₀)
      (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
      (by norm_num [t]) (by norm_num [t])
      (fin4_cases_2d (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
      (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) hsteep (by decide) (by decide)
      (by decide) rfl rfl
    exact ⟨t, K, n₀, by norm_num [t], by norm_num [t], by norm_num [t], by norm_num [t],
      by norm_num [t], rfl, by decide, h2.2.2.2.2⟩
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim
      ![-(14 / 10 : ℂ) + (11 / 10 : ℂ) * Complex.I, (14 / 10 : ℂ) + (11 / 10 : ℂ) * Complex.I,
        -(4 / 10 : ℂ) - (16 / 10 : ℂ) * Complex.I, (4 / 10 : ℂ) - (16 / 10 : ℂ) * Complex.I]
      (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl 0, Sum.inl 1 | Sum.inl 0, Sum.inl 2 | Sum.inl 0, Sum.inl 3 => 1
      | Sum.inl 1, Sum.inl 2 | Sum.inl 1, Sum.inl 3 => 1
      | Sum.inr (), Sum.inl 0 | Sum.inr (), Sum.inl 1 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![0, 0, 0, 0] (fun _ ↦ 1)
    have hsteep := slope_aux_lt_finite (t := t) (K := K)
      (fun i hadj hse ↦ by
        obtain ⟨hr, _⟩ := hse; revert i hadj hr
        exact fin4_cases_2d (fun _ hr ↦ by norm_num [t] at hr) (fun _ _ ↦ by norm_num [t])
          (fun hadj _ ↦ by cases hadj rfl) (fun hadj _ ↦ by cases hadj rfl))
      (fun j k hadj hse ↦ by
        obtain ⟨hr, hi⟩ := hse; revert j k hadj hr hi
        refine fin4_cases_2d
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun _ _ hi ↦ by norm_num [t] at hi)
            (fun _ _ _ ↦ by norm_num [t]) (fun _ _ _ ↦ by norm_num [t]))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun _ hr _ ↦ by norm_num [t] at hr) (fun _ hr _ ↦ by norm_num [t] at hr))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)))
    have h3 := southEastRule_hyperbolic_region3 (t := t) (K := K) (n₀ := n₀)
      (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
      (fin4_cases_2d (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
      (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) (by decide) hsteep (by decide)
      (fin4_cases_2d rfl rfl rfl rfl)
    exact ⟨t, K, n₀, by norm_num [t], fin4_cases_2d rfl rfl rfl rfl, by decide, by decide,
      fun hse ↦ by have := hse.1; norm_num [t] at this, h3.2.2.2.2⟩
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim
      ![-(4 / 10 : ℂ) - (11 / 10 : ℂ) * Complex.I, (4 / 10 : ℂ) - (11 / 10 : ℂ) * Complex.I,
        -(13 / 10 : ℂ) + (8 / 10 : ℂ) * Complex.I, (13 / 10 : ℂ) + (8 / 10 : ℂ) * Complex.I]
      (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl 0, Sum.inl 1 | Sum.inl 0, Sum.inl 2 => 1
      | Sum.inl 1, Sum.inl 3 => 1
      | Sum.inr (), Sum.inl _ => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![0, 0, 0, 0] (fun _ ↦ 1)
    have hsteep := slope_aux_lt_finite (t := t) (K := K)
      (fun i _ hse ↦ by
        fin_cases i
        · exact absurd hse.1 (by norm_num [t])
        · exact ⟨by norm_num [t], by norm_num [t]⟩
        · exact absurd hse.1 (by norm_num [t])
        · exact ⟨by norm_num [t], by norm_num [t]⟩)
      (fun j k hadj hse ↦ by
        obtain ⟨hr, hi⟩ := hse; revert j k hadj hr hi
        refine fin4_cases_2d
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun _ _ hi ↦ by norm_num [t] at hi)
            (fun _ _ hi ↦ by norm_num [t] at hi) (fun h _ _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun _ _ hi ↦ by norm_num [t] at hi))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl))
          (fin4_cases_2d (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)
            (fun h _ _ ↦ by cases h rfl) (fun h _ _ ↦ by cases h rfl)))
    have h4 := southEastRule_hyperbolic_region4 (t := t) (K := K) (n₀ := n₀)
      (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
      (fin4_cases_2d (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
      (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide)
      (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) hsteep (by decide)
      (fin4_cases_2d rfl rfl rfl rfl)
    exact ⟨t, K, n₀, by norm_num [t], fin4_cases_2d rfl rfl rfl rfl, by decide, by decide,
      by decide, h4.2.2.2.2⟩

/-- **Exact $z = 1$ Parameter Real-Saddle Witness (`fig:hyperbolic_pade`)**: at the four
explicit Borel--Padé parameter triples `(x, y, 1)` used in `main.tex` line 1512,
Regions 1 `(1/10, -1/10, 1)` and 2 `(0, -1/2, 1)` each possess two distinct real critical points
of `catastropheD4Plus`, whereas Regions 3 `(1/2, 2/5, 1)` and 4 `(1, -1/2, 1)` possess zero real
critical points. -/
theorem hyperbolicPade_zOne_real_critical_points :
    (∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2), p₁ 0 < 0 ∧ 0 < p₂ 0 ∧
      IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1)
        (realToComplex 2 p₁) ∧
      IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1)
        (realToComplex 2 p₂)) ∧
    (∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2), p₁ 0 < 0 ∧ 0 < p₂ 0 ∧
      IsHolomorphicCriticalPoint (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1)
        (realToComplex 2 p₁) ∧
      IsHolomorphicCriticalPoint (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1)
        (realToComplex 2 p₂)) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      ¬ IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1)
        (realToComplex 2 p)) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      ¬ IsHolomorphicCriticalPoint (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1)
        (realToComplex 2 p)) := by
  have exists_root_neg_pos : ∀ {Q : ℝ → ℝ}, Continuous Q → ∀ {a b : ℝ},
      a ≤ b → Q a < 0 → 0 < Q b → ∃ r, a < r ∧ r < b ∧ Q r = 0 := by
    intro Q hcont a b hab ha hb
    obtain ⟨r, ⟨har, hrb⟩, hr⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨r, lt_of_le_of_ne har fun h ↦ by rw [← h] at hr; linarith,
      lt_of_le_of_ne hrb fun h ↦ by rw [h] at hr; linarith, hr⟩
  have exists_root_pos_neg : ∀ {Q : ℝ → ℝ}, Continuous Q → ∀ {a b : ℝ},
      a ≤ b → 0 < Q a → Q b < 0 → ∃ r, a < r ∧ r < b ∧ Q r = 0 := by
    intro Q hcont a b hab ha hb
    obtain ⟨r, har, hrb, hr⟩ :=
      exists_root_neg_pos hcont.neg hab (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
    exact ⟨r, har, hrb, neg_eq_zero.mp hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · let Q₁ : ℝ → ℝ := fun u ↦ 27 * u ^ 4 + (9 / 5) * u ^ 2 + u - 7 / 100
    have hcont : Continuous Q₁ := by dsimp [Q₁]; fun_prop
    obtain ⟨r₁, _, hr₁_lt, hr₁⟩ :=
      exists_root_pos_neg hcont (by norm_num : (-1 : ℝ) ≤ 0)
        (by dsimp [Q₁]; norm_num) (by dsimp [Q₁]; norm_num)
    obtain ⟨r₂, hr₂_gt, _, hr₂⟩ :=
      exists_root_neg_pos hcont (by norm_num : (0 : ℝ) ≤ 1)
        (by dsimp [Q₁]; norm_num) (by dsimp [Q₁]; norm_num)
    let p₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![r₁, -(3 * r₁ ^ 2 + 1 / 10)]
    let p₂ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![r₂, -(3 * r₂ ^ 2 + 1 / 10)]
    have hcrit : ∀ r : ℝ, Q₁ r = 0 →
        IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1)
          (realToComplex 2 (toLp 2 ![r, -(3 * r ^ 2 + 1 / 10)])) := by
      intro r hr
      rw [isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff _ _ one_ne_zero]
      simp only [realToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrc := congrArg (Complex.ofReal : ℝ → ℂ) hr
      dsimp [Q₁] at hrc; push_cast at hrc ⊢
      refine ⟨by ring, ?_⟩
      linear_combination hrc
    exact ⟨p₁, p₂, hr₁_lt, hr₂_gt, hcrit r₁ hr₁, hcrit r₂ hr₂⟩
  · let Q₂ : ℝ → ℝ := fun u ↦ 27 * u ^ 4 + u - 1 / 2
    have hcont : Continuous Q₂ := by dsimp [Q₂]; fun_prop
    obtain ⟨r₁, _, hr₁_lt, hr₁⟩ :=
      exists_root_pos_neg hcont (by norm_num : (-1 : ℝ) ≤ 0)
        (by dsimp [Q₂]; norm_num) (by dsimp [Q₂]; norm_num)
    obtain ⟨r₂, hr₂_gt, _, hr₂⟩ :=
      exists_root_neg_pos hcont (by norm_num : (0 : ℝ) ≤ 1)
        (by dsimp [Q₂]; norm_num) (by dsimp [Q₂]; norm_num)
    let p₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![r₁, -(3 * r₁ ^ 2)]
    let p₂ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![r₂, -(3 * r₂ ^ 2)]
    have hcrit : ∀ r : ℝ, Q₂ r = 0 →
        IsHolomorphicCriticalPoint (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1)
          (realToComplex 2 (toLp 2 ![r, -(3 * r ^ 2)])) := by
      intro r hr
      rw [isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff _ _ one_ne_zero]
      simp only [realToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrc := congrArg (Complex.ofReal : ℝ → ℂ) hr
      dsimp [Q₂] at hrc; push_cast at hrc ⊢
      refine ⟨by ring, ?_⟩
      linear_combination hrc
    exact ⟨p₁, p₂, hr₁_lt, hr₂_gt, hcrit r₁ hr₁, hcrit r₂ hr₂⟩
  · intro p hcrit
    rw [isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff _ _ one_ne_zero] at hcrit
    have hre : 27 * (p 0) ^ 4 + 9 * (p 0) ^ 2 + p 0 + 23 / 20 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      have h := hcrit.2
      simp only [realToComplex_apply] at h
      linear_combination h
    nlinarith [sq_nonneg (p 0 ^ 2), sq_nonneg (3 * p 0 + 1 / 6)]
  · intro p hcrit
    rw [isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff _ _ one_ne_zero] at hcrit
    have hre : 27 * (p 0) ^ 4 + 18 * (p 0) ^ 2 + p 0 + 5 / 2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      have h := hcrit.2
      simp only [realToComplex_apply] at h
      linear_combination h
    nlinarith [sq_nonneg (p 0 ^ 2), sq_nonneg (6 * p 0 + 1 / 6)]

/-- **Hyperbolic Umbilic ($D_4^+$) Fold Caustic Characterization**: a real parameter triple
`(x, y, z)` lies on the hyperbolic umbilic fold caustic iff `catastropheD4Plus x y z` admits a
real degenerate holomorphic critical point. -/
theorem hyperbolicFoldCaustic_iff_exists_degenerate_saddle (x y z : ℝ) :
    (∃ u v : ℝ, 3 * u ^ 2 + z * v + x = 0 ∧ 3 * v ^ 2 + z * u + y = 0 ∧
        36 * u * v - z ^ 2 = 0) ↔
      ∃ p : EuclideanSpace ℂ (Fin 2), (∀ i, (p i).im = 0) ∧
        IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)) p ∧
        ¬ IsNondegenerateHolomorphicSaddle (catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)) p := by
  constructor
  · rintro ⟨u, v, h1, h2, h3⟩
    refine ⟨realToComplex 2 (toLp 2 ![u, v]), fun i ↦ by fin_cases i <;> simp, ?_, ?_⟩
    · rw [isHolomorphicCriticalPoint_catastropheD4Plus_iff]
      simp only [realToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by exact_mod_cast (by linarith : 3 * u ^ 2 + x + z * v = 0),
        by exact_mod_cast (by linarith : 3 * v ^ 2 + y + z * u = 0)⟩
    · rw [isNondegenerateHolomorphicSaddle_iff, complexHessian_catastropheD4Plus_det,
        not_and, not_not]
      intro _; simp only [realToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact_mod_cast h3
  · rintro ⟨p, him, hcrit, hdeg⟩
    rw [isHolomorphicCriticalPoint_catastropheD4Plus_iff] at hcrit
    rw [isNondegenerateHolomorphicSaddle_iff, complexHessian_catastropheD4Plus_det,
      not_and, not_not] at hdeg
    have hdet := hdeg ((isHolomorphicCriticalPoint_catastropheD4Plus_iff _ _ _ _).mpr hcrit)
    have hp0 : p 0 = ((p 0).re : ℂ) := Complex.ext rfl (him 0)
    have hp1 : p 1 = ((p 1).re : ℂ) := Complex.ext rfl (him 1)
    refine ⟨(p 0).re, (p 1).re, ?_, ?_, ?_⟩
    · have h := hcrit.1; rw [hp0, hp1] at h
      have hr := congrArg Complex.re h; simp [pow_two] at hr; linarith
    · have h := hcrit.2; rw [hp0, hp1] at h
      have hr := congrArg Complex.re h; simp [pow_two] at hr; linarith
    · rw [hp0, hp1] at hdet
      have hr := congrArg Complex.re hdet; simp [pow_two] at hr; linarith

/-- **Complete Complex-Saddle Borel Localization for `fig:hyperbolic_pade` ($z = 1$)**: at each of
the four explicit parameter pairs `(1/10, -1/10)` (Region 1), `(0, -1/2)` (Region 2), `(1/2, 2/5)`
(Region 3), and `(1, -1/2)` (Region 4) at `z = 1`, `catastropheD4Plus` has exactly four pairwise
distinct, nondegenerate complex critical points whose Borel values `t_i = -i f(p_i)` realize the
exact real/imaginary orderings of `fig:hyperbolic_pade` (a)--(d). -/
theorem hyperbolicPade_zOne_all_critical_points_borel :
    (∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1)
        (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1) (p i)
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 2).re = -(t 3).re ∧
      (t 1).im < (t 3).im ∧ (t 3).im < (t 0).im ∧ (t 2).im = (t 3).im ∧
      IsStrictSouthEast (t 0) (t 3) ∧ ¬ IsStrictSouthEast (t 1) (t 3)) ∧
    (∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) (p i)
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 2).re = -(t 3).re ∧
      (t 1).im < (t 0).im ∧ (t 0).im < 0 ∧ 0 < (t 3).im ∧ (t 2).im = (t 3).im) ∧
    (∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1)
        (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1) (p i)
      (t 0).re < (t 2).re ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 3).re < (t 1).re ∧
      (t 0).re = -(t 1).re ∧ (t 2).re = -(t 3).re ∧
      (t 2).im = (t 3).im ∧ (t 3).im < 0 ∧ 0 < (t 1).im ∧ (t 0).im = (t 1).im) ∧
    (∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) (p i)
      (t 2).re < (t 0).re ∧ (t 0).re < 0 ∧ 0 < (t 1).re ∧ (t 1).re < (t 3).re ∧
      (t 0).re = -(t 1).re ∧ (t 2).re = -(t 3).re ∧
      (t 0).im = (t 1).im ∧ (t 1).im < 0 ∧ 0 < (t 3).im ∧ (t 2).im = (t 3).im) :=
  ⟨hyperbolicPade_zOne_region1_critical_points_borel,
    hyperbolicPade_zOne_region2_critical_points_borel,
    hyperbolicPade_zOne_region3_critical_points_borel,
    hyperbolicPade_zOne_region4_critical_points_borel⟩

end

end Papers.arxiv_2606_28271
