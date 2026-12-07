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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Swallowtail ($A_4$) Diffraction Integral: Regulation, Fold Caustic, and Regions 1--5

This module formalizes Section 6.2 of `arXiv:2606.28271v2` under standard Lean axioms:
unboundedness and naive phase-rotation divergence of the swallowtail ($A_4$) integral, analytic
stabilization via the $u^6 / L$ regulator, asymptotic auxiliary global minimum in the Borel plane,
characterization of the fold caustic via degenerate real saddles, `southEastRule` region
decompositions across all five $A_4$ regions, and concrete $z = -1$ parameter realizations with all
four nondegenerate critical points and Borel-plane orderings. The hyperbolic umbilic ($D_4^+$)
Berry--Howls 1D reduction lives in `HyperbolicBerryHowls.lean`, and $D_4^+$ regulation,
higher-order Stokes collinearity, and Regions 1--4 live in `HyperbolicUmbilicExamples.lean`.

## Main declarations

- **Swallowtail ($A_4$) unboundedness, $u^6 / L$ regulation, and auxiliary saddle**:
  `Papers.«arxiv-2606.28271».catastropheA4Real`,
  `Papers.«arxiv-2606.28271».regulatedSwallowtailPhase`,
  `Papers.«arxiv-2606.28271».regulatedSwallowtailReal`,
  `Papers.«arxiv-2606.28271».not_bddBelow_range_catastropheA4Real`,
  `Papers.«arxiv-2606.28271».not_bddAbove_range_catastropheA4Real`,
  `Papers.«arxiv-2606.28271».not_integrable_rotated_catastropheA4Real`,
  `Papers.«arxiv-2606.28271».bddBelow_range_regulatedSwallowtailReal`,
  `Papers.«arxiv-2606.28271».integrable_rotated_regulatedSwallowtailReal`,
  `Papers.«arxiv-2606.28271».isHolomorphicCriticalPoint_regulatedSwallowtail_iff`,
  `Papers.«arxiv-2606.28271».exists_regulatedSwallowtail_aux_minimum`, and
  `Papers.«arxiv-2606.28271».swallowtailFoldCaustic_iff_exists_degenerate_saddle`.
- **Swallowtail ($A_4$) Regions 1--5 (`southEastRule` and concrete $z = -1$ saddles)**:
  `Papers.«arxiv-2606.28271».southEastRule_swallowtail_region1`,
  `Papers.«arxiv-2606.28271».southEastRule_swallowtail_region2`,
  `Papers.«arxiv-2606.28271».southEastRule_swallowtail_region3`,
  `Papers.«arxiv-2606.28271».southEastRule_swallowtail_region4`,
  `Papers.«arxiv-2606.28271».southEastRule_swallowtail_region5`,
  `Papers.«arxiv-2606.28271».exists_swallowtail_all_regions_configurations`, and
  `Papers.«arxiv-2606.28271».exists_swallowtail_concrete_phase_saddles`.

## Source correspondence

- Section 6.2 (Eq. (59) and Figure 12): swallowtail unboundedness, $u^6 / L$ regulator,
  auxiliary real minimum, fold caustic degeneracy, and Regions 1--5 relevance and Borel-plane
  saddle analysis.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology ENNReal

noncomputable section

/-! ### 1. Private Analytical and `southEastRule` Helpers -/

private lemma rotated_ofReal_re (k θ r : ℝ) :
    (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (r : ℂ)).re =
      -k * Real.sin θ * r := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma sin_neg_of_mem_Ioo_neg_pi_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    Real.sin θ < 0 := by
  have hpos : 0 < Real.sin (-θ) :=
    Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [hθ.1])
  rw [Real.sin_neg] at hpos
  linarith

private lemma poly6_regulated_ge_sq {L : ℝ} (hL : 0 < L) (x y z : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ,
      (1 / (2 * L)) * u ^ 2 - C ≤ u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u + u ^ 6 / L := by
  let R : ℝ := 1 + 2 * L * (1 + |z| + |y| + |x|)
  have hR1 : 1 ≤ R := by
    dsimp only [R]; linarith [show 0 ≤ 2 * L * (1 + |z| + |y| + |x|) by positivity]
  refine ⟨1 / (2 * L) + (R ^ 5 + |z| * R ^ 3 + |y| * R ^ 2 + |x| * R), fun u ↦ ?_⟩
  have hpos6 : 0 ≤ u ^ 6 / (2 * L) := by positivity
  have hu26 : (1 / (2 * L)) * u ^ 2 ≤ u ^ 6 / (2 * L) + 1 / (2 * L) := by
    rcases le_or_gt |u| 1 with hu1 | hu1
    · have husq : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg u) hu1
      have hdiv : (1 / (2 * L)) * u ^ 2 ≤ 1 / (2 * L) := by
        calc (1 / (2 * L)) * u ^ 2 ≤ (1 / (2 * L)) * 1 := by gcongr
          _ = 1 / (2 * L) := mul_one _
      linarith
    · have hu26' : u ^ 2 ≤ u ^ 6 := by
        rw [← sq_abs, ← Even.pow_abs (by decide : Even 6) u]
        exact pow_le_pow_right₀ hu1.le (by decide : 2 ≤ 6)
      have hdiv : (1 / (2 * L)) * u ^ 2 ≤ u ^ 6 / (2 * L) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hu26' (by positivity)
      linarith [show 0 ≤ 1 / (2 * L) by positivity]
  have hsplit : u ^ 6 / L = u ^ 6 / (2 * L) + u ^ 6 / (2 * L) := by ring
  rcases le_or_gt R |u| with hge | hlt
  · have hu1 : 1 ≤ |u| := hR1.trans hge
    have hu5 : 0 ≤ |u| ^ 5 := by positivity
    have htri : -(u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u) ≤ (1 + |z| + |y| + |x|) * |u| ^ 5 := by
      have h0 := neg_abs_le (u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u)
      have h1 : |u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u| ≤
          |u| ^ 5 + |z| * |u| ^ 3 + |y| * |u| ^ 2 + |x| * |u| := by
        have := abs_add_le (u ^ 5 + z * u ^ 3 + y * u ^ 2) (x * u)
        have := abs_add_le (u ^ 5 + z * u ^ 3) (y * u ^ 2)
        have := abs_add_le (u ^ 5) (z * u ^ 3)
        simp only [abs_mul, abs_pow] at *; linarith
      have := pow_le_pow_right₀ hu1 (by decide : 3 ≤ 5)
      have := pow_le_pow_right₀ hu1 (by decide : 2 ≤ 5)
      have : |u| ≤ |u| ^ 5 := by simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 5)
      nlinarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
    have hdom : (1 + |z| + |y| + |x|) * |u| ^ 5 ≤ u ^ 6 / (2 * L) := by
      have hR' : 2 * L * (1 + |z| + |y| + |x|) ≤ |u| := by dsimp only [R] at hge; linarith
      have := mul_le_mul_of_nonneg_right hR' hu5
      rw [le_div_iff₀ (by positivity)]
      calc (1 + |z| + |y| + |x|) * |u| ^ 5 * (2 * L)
          = 2 * L * (1 + |z| + |y| + |x|) * |u| ^ 5 := by ring
        _ ≤ |u| * |u| ^ 5 := this
        _ = |u| ^ 6 := by ring
        _ = u ^ 6 := Even.pow_abs (by decide) u
    have : 0 ≤ R ^ 5 + |z| * R ^ 3 + |y| * R ^ 2 + |x| * R := by positivity
    linarith
  · have htri : -(u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u) ≤
        R ^ 5 + |z| * R ^ 3 + |y| * R ^ 2 + |x| * R := by
      have h0 := neg_abs_le (u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u)
      have h1 : |u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u| ≤
          |u| ^ 5 + |z| * |u| ^ 3 + |y| * |u| ^ 2 + |x| * |u| := by
        have := abs_add_le (u ^ 5 + z * u ^ 3 + y * u ^ 2) (x * u)
        have := abs_add_le (u ^ 5 + z * u ^ 3) (y * u ^ 2)
        have := abs_add_le (u ^ 5) (z * u ^ 3)
        simp only [abs_mul, abs_pow] at *; linarith
      have := pow_le_pow_left₀ (abs_nonneg u) hlt.le 5
      have := pow_le_pow_left₀ (abs_nonneg u) hlt.le 3
      have := pow_le_pow_left₀ (abs_nonneg u) hlt.le 2
      nlinarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
    linarith

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hn⟩ => False.elim (by omega)

private lemma southEastRule_fin4_unit_reduce_of_re_zero (t : Fin 4 ⊕ Unit → ℂ)
    (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ) (n₀ : Fin 4 ⊕ Unit → ℤ)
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

private lemma steep_of_aux_im_ge {t : Fin 4 ⊕ Unit → ℂ}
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

private lemma foldl_stokesAngleJump_of_fixed {I : Type*} [Fintype I] (t : I → ℂ)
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

private lemma re_lt_zero_closed {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ} {n₀ : Fin 4 → ℤ}
    (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0) :
    ∀ k ∈ {j : Fin 4 | (t j).re < 0}, n₀ k = 0 ∧
      ∀ j : Fin 4, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) →
        j ∈ {j : Fin 4 | (t j).re < 0} := fun k hk ↦
  ⟨hzero k hk, fun j _ hse ↦ by
    have hr := hse.1; simp only [Complex.sub_re] at hr; change (t j).re < 0
    linarith [show (t k).re < 0 from hk]⟩

private lemma not_se_of_re_ge {a b : ℂ} (h : b.re ≤ a.re) : ¬ IsStrictSouthEast a b := fun hse ↦ by
  have hr := hse.1; simp only [Complex.sub_re] at hr; linarith

private lemma not_se_of_im_le {a b : ℂ} (h : a.im ≤ b.im) : ¬ IsStrictSouthEast a b := fun hse ↦ by
  have hi := hse.2; simp only [Complex.sub_im] at hi; linarith

private lemma southEastRule_eq_zero_of_re_lt_zero {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ}
    {n₀ : Fin 4 → ℤ} (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0)
    {k : Fin 4} (hk : (t k).re < 0) :
    southEastRule t K n₀ k = 0 := by
  rw [southEastRule_def]
  exact (foldl_stokesAngleJump_of_fixed t K n₀ _ (re_lt_zero_closed hzero) _).1 k hk

private lemma southEastRule_eq_n₀_of_no_pos_in {t : Fin 4 → ℂ} {K : Fin 4 → Fin 4 → ℤ}
    {n₀ : Fin 4 → ℤ} (hzero : ∀ j : Fin 4, (t j).re < 0 → n₀ j = 0)
    {k : Fin 4} (hk : ∀ j : Fin 4, 0 ≤ (t j).re → IsAdjacentStokes K j k →
      IsStrictSouthEast (t j) (t k) → False) :
    southEastRule t K n₀ k = n₀ k := by
  rw [southEastRule_def]
  refine (foldl_stokesAngleJump_of_fixed t K n₀ _ (re_lt_zero_closed hzero) _).2 k
    fun j hadj hse ↦ ?_
  change (t j).re < 0
  rcases lt_or_ge (t j).re 0 with hlt | hnn
  · exact hlt
  · exact False.elim (hk j hnn hadj hse)

private lemma southEastRule_eq_add_single_source_of_re_lt_zero {t : Fin 4 → ℂ}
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
  have hS := re_lt_zero_closed (K := K) hzero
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
            · rw [(foldl_stokesAngleJump_of_fixed t K n₀ S hS L').2 j₀ hj₀_fix']
            · exact False.elim (h2 (by dsimp [θ₀]; linarith [h1.2.2]))
            · exact False.elim (h1 ⟨hj₀_adj, hj₀_se, by dsimp [θ₀] at h2; linarith⟩)
            · rfl
          · intro j _ hjne
            split_ifs with h
            · rcases lt_or_ge (t j).re 0 with hlt | hnn
              · rw [(foldl_stokesAngleJump_of_fixed t K n₀ S hS L').1 j hlt, zero_mul]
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

private lemma fin4_relevant_eq {w : Fin 4 → ℤ} {S : Set (Fin 4)}
    (h0 : w 0 ≠ 0 ↔ (0 : Fin 4) ∈ S) (h1 : w 1 ≠ 0 ↔ (1 : Fin 4) ∈ S)
    (h2 : w 2 ≠ 0 ↔ (2 : Fin 4) ∈ S) (h3 : w 3 ≠ 0 ↔ (3 : Fin 4) ∈ S) :
    {i : Fin 4 | IsRelevantWeight (w i)} = S := by
  ext i; simp only [Set.mem_ofPred_eq, isRelevantWeight_iff]; revert i
  exact fin4_cases h0 h1 h2 h3

/-! ### 2. Section 6.2: Swallowtail ($A_4$) Unboundedness, Regulation, and Auxiliary Minimum -/

/-- Real swallowtail ($A_4$) catastrophe phase $f_{A_4}(u) = u^5 + z u^3 + y u^2 + x u$. -/
def catastropheA4Real (x y z u : ℝ) : ℝ := u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u

/-- Unapplied definitional form of `catastropheA4Real`. -/
theorem catastropheA4Real_def (x y z : ℝ) :
    catastropheA4Real x y z = fun u ↦ u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl

/-- Pointwise evaluation of `catastropheA4Real`. -/
@[simp, grind =]
theorem catastropheA4Real_apply (x y z u : ℝ) :
    catastropheA4Real x y z u = u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl

/-- Compatibility between complex `catastropheA4Phase` and real `catastropheA4Real`. -/
theorem catastropheA4Phase_ofReal (x y z u : ℝ) :
    catastropheA4Phase (x : ℂ) (y : ℂ) (z : ℂ) (u : ℂ) = (catastropheA4Real x y z u : ℂ) := by
  simp only [catastropheA4Phase_apply, catastropheA4Real_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- Complex regulated swallowtail phase $f_{A_4, L}(u) = u^5 + z u^3 + y u^2 + x u + u^6 / L$. -/
def regulatedSwallowtailPhase (x y z L u : ℂ) : ℂ :=
  catastropheA4Phase x y z u + u ^ 6 / L

/-- Unapplied definitional form of `regulatedSwallowtailPhase`. -/
theorem regulatedSwallowtailPhase_def (x y z L : ℂ) :
    regulatedSwallowtailPhase x y z L = fun u ↦ catastropheA4Phase x y z u + u ^ 6 / L := by rfl

/-- Pointwise evaluation of `regulatedSwallowtailPhase`. -/
@[simp, grind =]
theorem regulatedSwallowtailPhase_apply (x y z L u : ℂ) :
    regulatedSwallowtailPhase x y z L u = catastropheA4Phase x y z u + u ^ 6 / L := by rfl

/-- Real regulated swallowtail phase $f_{A_4, L}(u) = u^5 + z u^3 + y u^2 + x u + u^6 / L$. -/
def regulatedSwallowtailReal (x y z L u : ℝ) : ℝ :=
  catastropheA4Real x y z u + u ^ 6 / L

/-- Unapplied definitional form of `regulatedSwallowtailReal`. -/
theorem regulatedSwallowtailReal_def (x y z L : ℝ) :
    regulatedSwallowtailReal x y z L = fun u ↦ catastropheA4Real x y z u + u ^ 6 / L := by rfl

/-- Pointwise evaluation of `regulatedSwallowtailReal`. -/
@[simp, grind =]
theorem regulatedSwallowtailReal_apply (x y z L u : ℝ) :
    regulatedSwallowtailReal x y z L u = catastropheA4Real x y z u + u ^ 6 / L := by rfl

/-- Compatibility between complex and real regulated swallowtail phases. -/
theorem regulatedSwallowtailPhase_ofReal (x y z L u : ℝ) :
    regulatedSwallowtailPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (u : ℂ) =
      (regulatedSwallowtailReal x y z L u : ℂ) := by
  simp only [regulatedSwallowtailPhase_apply, regulatedSwallowtailReal_apply,
    catastropheA4Phase_ofReal, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow]

private lemma catastropheA4Real_ge_of_ge {x y z u : ℝ} (hu : 1 + |z| + |y| + |x| ≤ u) :
    u - |z| - |y| - |x| ≤ catastropheA4Real x y z u := by
  have hu1 : 1 ≤ u := by linarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu1
  have h34 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by decide)
  have h24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by decide)
  have h14 : u ≤ u ^ 4 := by simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 4)
  have hz : -(|z| * u ^ 4) ≤ z * u ^ 3 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le z) (pow_nonneg hu0 3)
    nlinarith [abs_nonneg z]
  have hy : -(|y| * u ^ 4) ≤ y * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le y) (sq_nonneg u)
    nlinarith [abs_nonneg y]
  have hx : -(|x| * u ^ 4) ≤ x * u := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le x) hu0
    nlinarith [abs_nonneg x]
  rw [catastropheA4Real_apply]; nlinarith

private lemma catastropheA4Real_le_of_le {x y z u : ℝ} (hu : u ≤ -(1 + |z| + |y| + |x|)) :
    catastropheA4Real x y z u ≤ u + |z| + |y| + |x| := by
  have hge := catastropheA4Real_ge_of_ge (x := x) (y := -y) (z := z) (u := -u)
    (by rw [abs_neg]; linarith)
  rw [abs_neg, catastropheA4Real_apply] at hge; rw [catastropheA4Real_apply]; linarith

private lemma not_integrable_of_one_le_on_set {α : Type*} [MeasureSpace α]
    {g : α → ℂ} {s : Set α} (hs : MeasurableSet s)
    (hvol : volume s = ⊤) (hge : ∀ u ∈ s, 1 ≤ ‖g u‖) : ¬ Integrable g := fun hint ↦
  lt_irrefl ⊤ (calc (⊤ : ℝ≥0∞) = volume s := hvol.symm
    _ = ∫⁻ _ in s, (1 : ℝ≥0∞) := (setLIntegral_one s).symm
    _ ≤ ∫⁻ u in s, ‖g u‖₊ := setLIntegral_mono' hs fun u hu ↦
        ENNReal.one_le_coe_iff.mpr (by exact_mod_cast hge u hu)
    _ < ⊤ := hint.integrableOn.2)

private lemma not_integrable_of_one_le_on_Ici {g : ℝ → ℂ} (R : ℝ)
    (hge : ∀ u ∈ Set.Ici R, 1 ≤ ‖g u‖) : ¬ Integrable g :=
  not_integrable_of_one_le_on_set measurableSet_Ici Real.volume_Ici hge

private lemma not_integrable_of_one_le_on_Iic {g : ℝ → ℂ} (R : ℝ)
    (hge : ∀ u ∈ Set.Iic R, 1 ≤ ‖g u‖) : ¬ Integrable g :=
  not_integrable_of_one_le_on_set measurableSet_Iic Real.volume_Iic hge

/-- The real swallowtail phase $f_{A_4}(u) = u^5 + z u^3 + y u^2 + x u$ is not bounded below on
$\mathbb{R}$. -/
theorem not_bddBelow_range_catastropheA4Real (x y z : ℝ) :
    ¬ BddBelow (Set.range (catastropheA4Real x y z)) := by
  rintro ⟨M, hM⟩
  let u : ℝ := -(1 + |z| + |y| + |x| + max (-M) 0 + 1)
  have h1 := catastropheA4Real_le_of_le (x := x) (y := y) (z := z) (u := u)
    (by dsimp only [u]; linarith [le_max_right (-M) 0])
  have h2 := hM ⟨u, rfl⟩
  dsimp only [u] at h1; linarith [le_max_left (-M) 0]

/-- The real swallowtail phase $f_{A_4}(u) = u^5 + z u^3 + y u^2 + x u$ is not bounded above on
$\mathbb{R}$. -/
theorem not_bddAbove_range_catastropheA4Real (x y z : ℝ) :
    ¬ BddAbove (Set.range (catastropheA4Real x y z)) := by
  rintro ⟨M, hM⟩
  let u : ℝ := 1 + |z| + |y| + |x| + max M 0 + 1
  have h1 := catastropheA4Real_ge_of_ge (x := x) (y := y) (z := z) (u := u)
    (by dsimp only [u]; linarith [le_max_right M 0])
  have h2 := hM ⟨u, rfl⟩
  dsimp only [u] at h1; linarith [le_max_left M 0]

/-- **Naive Rotation Divergence for Swallowtail ($A_4$)**: for every $k > 0$ and every non-zero
rotation angle $\theta \in (-\pi, \pi) \setminus \{0\}$, the unregulated integrand
$u \mapsto \exp(i k e^{i\theta} f_{A_4}(u))$ is not integrable on $\mathbb{R}$. -/
theorem not_integrable_rotated_catastropheA4Real {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) (x y z : ℝ) :
    ¬ Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (catastropheA4Real x y z u : ℂ))) := by
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · have hsin : Real.sin θ < 0 := sin_neg_of_mem_Ioo_neg_pi_zero ⟨hθ.1, hneg⟩
    have hks : 0 < -k * Real.sin θ := by nlinarith
    refine not_integrable_of_one_le_on_Ici (1 + |z| + |y| + |x|) fun u hu ↦ ?_
    rw [Complex.norm_exp, rotated_ofReal_re]
    have hu' : 1 + |z| + |y| + |x| ≤ u := hu
    have hf := catastropheA4Real_ge_of_ge (x := x) (y := y) (z := z) hu'
    have hf0 : 0 ≤ catastropheA4Real x y z u := by
      linarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
    exact Real.one_le_exp (mul_nonneg hks.le hf0)
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hθ.2
    have hks : 0 < k * Real.sin θ := mul_pos hk hsin
    refine not_integrable_of_one_le_on_Iic (-(1 + |z| + |y| + |x|)) fun u hu ↦ ?_
    rw [Complex.norm_exp, rotated_ofReal_re]
    have hu' : u ≤ -(1 + |z| + |y| + |x|) := hu
    have hf := catastropheA4Real_le_of_le (x := x) (y := y) (z := z) hu'
    have hf0 : catastropheA4Real x y z u ≤ 0 := by
      linarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
    have hmul : 0 ≤ -k * Real.sin θ * catastropheA4Real x y z u := by nlinarith
    exact Real.one_le_exp hmul

/-- For every $L > 0$, the regulated swallowtail phase $f_{A_4}(u) + u^6 / L$ is bounded below
on $\mathbb{R}$. -/
theorem bddBelow_range_regulatedSwallowtailReal {L : ℝ} (hL : 0 < L) (x y z : ℝ) :
    BddBelow (Set.range (regulatedSwallowtailReal x y z L)) := by
  obtain ⟨C, hC⟩ := poly6_regulated_ge_sq hL x y z
  refine ⟨-C, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [regulatedSwallowtailReal_apply, catastropheA4Real_apply]
  have hsq : 0 ≤ (1 / (2 * L)) * u ^ 2 := by positivity
  linarith [hC u]

/-- For every $L > 0$, $k > 0$, and $\theta \in (0, \pi)$, the $u^6 / L$-regulated swallowtail
integrand $u \mapsto \exp(i k e^{i\theta} (f_{A_4}(u) + u^6 / L))$ is integrable on $\mathbb{R}$. -/
theorem integrable_rotated_regulatedSwallowtailReal {k θ L : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hL : 0 < L) (x y z : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (regulatedSwallowtailReal x y z L u : ℂ))) := by
  obtain ⟨C, hC⟩ := poly6_regulated_ge_sq hL x y z
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hks : 0 < k * Real.sin θ := mul_pos hk hsin
  have hc : 0 < k * Real.sin θ / (2 * L) := by positivity
  have hdom : Integrable (fun u : ℝ ↦
      Real.exp (k * Real.sin θ * C) * Real.exp (-(k * Real.sin θ / (2 * L)) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).const_mul _
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (regulatedSwallowtailReal x y z L u : ℂ))) := by
    have hfun : regulatedSwallowtailReal x y z L =
        fun u : ℝ ↦ u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u + u ^ 6 / L := by
      ext u; rw [regulatedSwallowtailReal_apply, catastropheA4Real_apply]
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    rw [hfun]; fun_prop
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_exp, rotated_ofReal_re,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hu := hC u
  rw [regulatedSwallowtailReal_apply, catastropheA4Real_apply]
  have hlin : -k * Real.sin θ * (u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u + u ^ 6 / L) ≤
      -k * Real.sin θ * ((1 / (2 * L)) * u ^ 2 - C) := by
    nlinarith
  calc -k * Real.sin θ * (u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u + u ^ 6 / L)
      ≤ -k * Real.sin θ * ((1 / (2 * L)) * u ^ 2 - C) := hlin
    _ = k * Real.sin θ * C + -(k * Real.sin θ / (2 * L)) * u ^ 2 := by ring

/-- First derivative of the complex regulated swallowtail phase `regulatedSwallowtailPhase`. -/
theorem hasDerivAt_regulatedSwallowtailPhase (x y z L u : ℂ) :
    HasDerivAt (regulatedSwallowtailPhase x y z L)
      (6 * u ^ 5 / L + 5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x) u := by
  have h1 : HasDerivAt (catastropheA4Phase x y z)
      (5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x) u := by
    have hp := ((((hasDerivAt_pow 5 u).add ((hasDerivAt_pow 3 u).const_mul z)).add
      ((hasDerivAt_pow 2 u).const_mul y)).add ((hasDerivAt_id u).const_mul x))
    exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      simp only [catastropheA4Phase_apply, Pi.add_apply, id_eq])).congr_deriv
      (by push_cast; ring)
  have h2 : HasDerivAt (fun v : ℂ ↦ v ^ 6 / L) (6 * u ^ 5 / L) u := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_pow 6 u).div_const L).congr_deriv
      (by push_cast; ring)
  exact ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
    (regulatedSwallowtailPhase_apply x y z L v).symm)).congr_deriv (by ring)

/-- Critical-point characterization for the regulated swallowtail phase on $\mathbb{C}^1$:
$6 p_0^5 / L + 5 p_0^4 + 3 z p_0^2 + 2 y p_0 + x = 0$. -/
theorem isHolomorphicCriticalPoint_regulatedSwallowtail_iff (x y z L : ℂ)
    (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (fun q : EuclideanSpace ℂ (Fin 1) ↦
        regulatedSwallowtailPhase x y z L (q 0)) p ↔
      6 * (p 0) ^ 5 / L + 5 * (p 0) ^ 4 + 3 * z * (p 0) ^ 2 + 2 * y * p 0 + x = 0 := by
  let proj : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt
      (fun q : EuclideanSpace ℂ (Fin 1) ↦ regulatedSwallowtailPhase x y z L (q 0))
      ((6 * (p 0) ^ 5 / L + 5 * (p 0) ^ 4 + 3 * z * (p 0) ^ 2 + 2 * y * p 0 + x) • proj) p :=
    ((hasDerivAt_regulatedSwallowtailPhase x y z L (p 0)).comp_hasFDerivAt p
      proj.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h0 ↦ ⟨hfd.differentiableAt, ?_⟩⟩
  · simpa [proj] using
      ContinuousLinearMap.ext_iff.mp (hfd.fderiv.symm.trans h0) (complexBasisVec 1 0)
  · rw [hfd.fderiv, h0]; ext v; simp

private lemma quad_abs_le_sq {c₂ c₁ c₀ L u : ℝ} (hL : 1 ≤ L) (hu : |u| ≤ L) :
    |c₂ * u ^ 2 + c₁ * u + c₀| ≤ (|c₂| + |c₁| + |c₀|) * L ^ 2 := by
  have hu2 : u ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hu1 : |u| ≤ L ^ 2 := hu.trans (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 2))
  have h12 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have htri : |c₂ * u ^ 2 + c₁ * u + c₀| ≤ |c₂| * u ^ 2 + |c₁| * |u| + |c₀| := by
    have h1 := abs_add_le (c₂ * u ^ 2 + c₁ * u) c₀
    have h2 := abs_add_le (c₂ * u ^ 2) (c₁ * u)
    simp only [abs_mul, abs_sq] at h1 h2; linarith
  have h1 : |c₂| * u ^ 2 ≤ |c₂| * L ^ 2 := mul_le_mul_of_nonneg_left hu2 (abs_nonneg c₂)
  have h2 : |c₁| * |u| ≤ |c₁| * L ^ 2 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg c₁)
  have h3 : |c₀| ≤ |c₀| * L ^ 2 := le_mul_of_one_le_right (abs_nonneg c₀) h12
  linarith

private lemma cubic_abs_le_cube {c₃ c₂ c₁ c₀ L u : ℝ} (hL : 1 ≤ L) (hu : |u| ≤ L) :
    |c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀| ≤ (|c₃| + |c₂| + |c₁| + |c₀|) * L ^ 3 := by
  have hu3 : |u| ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
  have hu2 : u ^ 2 ≤ L ^ 3 :=
    (sq_abs u).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg u) hu 2).trans
      (pow_le_pow_right₀ hL (by decide)))
  have hu1 : |u| ≤ L ^ 3 := hu.trans (by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3))
  have h13 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have htri : |c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀| ≤
      |c₃| * |u| ^ 3 + |c₂| * u ^ 2 + |c₁| * |u| + |c₀| := by
    have h1 := abs_add_le (c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u) c₀
    have h2 := abs_add_le (c₃ * u ^ 3 + c₂ * u ^ 2) (c₁ * u)
    have h3 := abs_add_le (c₃ * u ^ 3) (c₂ * u ^ 2)
    simp only [abs_mul, abs_pow, sq_abs] at h1 h2 h3; linarith
  have h1 : |c₃| * |u| ^ 3 ≤ |c₃| * L ^ 3 := mul_le_mul_of_nonneg_left hu3 (abs_nonneg c₃)
  have h2 : |c₂| * u ^ 2 ≤ |c₂| * L ^ 3 := mul_le_mul_of_nonneg_left hu2 (abs_nonneg c₂)
  have h3 : |c₁| * |u| ≤ |c₁| * L ^ 3 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg c₁)
  have h4 : |c₀| ≤ |c₀| * L ^ 3 := le_mul_of_one_le_right (abs_nonneg c₀) h13
  linarith

/-- **Asymptotic Auxiliary Minimum for Swallowtail ($A_4$)**: for any real parameters $x, y, z$,
for all sufficiently large $L > 0$ there exists a real auxiliary critical point
$u_{\mathrm{aux}}(L)$ satisfying $-L < u_{\mathrm{aux}}(L) < -2 L / 3$, solving the regulated
critical equation, lying on the imaginary Borel axis with $\mathrm{Im}(t_{\mathrm{aux}}(L)) \to
+\infty$ as $L \to +\infty$. -/
theorem exists_regulatedSwallowtail_aux_minimum (x y z : ℝ) :
    ∃ (L₀ : ℝ) (u_aux : ℝ → ℝ), 0 < L₀ ∧
      (∀ L : ℝ, L₀ ≤ L → -L < u_aux L ∧ u_aux L < -(2 / 3 : ℝ) * L ∧
        6 * (u_aux L) ^ 5 / L + 5 * (u_aux L) ^ 4 +
          3 * z * (u_aux L) ^ 2 + 2 * y * u_aux L + x = 0 ∧
        IsHolomorphicCriticalPoint
          (fun q : EuclideanSpace ℂ (Fin 1) ↦
            regulatedSwallowtailPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (q 0))
          (realToComplex 1 (toLp 2 ![u_aux L])) ∧
        (borelValue (fun q : EuclideanSpace ℂ (Fin 1) ↦
            regulatedSwallowtailPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (q 0))
          (realToComplex 1 (toLp 2 ![u_aux L]))).re = 0) ∧
      Tendsto (fun L : ℝ ↦ (borelValue (fun q : EuclideanSpace ℂ (Fin 1) ↦
          regulatedSwallowtailPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (q 0))
        (realToComplex 1 (toLp 2 ![u_aux L]))).im) atTop atTop := by
  let L₀ : ℝ := 1 + 40 * (3 * |z| + 2 * |y| + |x| + 1)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  let P : ℝ → ℝ → ℝ := fun L u ↦ 6 * u ^ 5 / L + 5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x
  have hpert : ∀ L : ℝ, L₀ ≤ L → ∀ u : ℝ, |u| ≤ L →
      |3 * z * u ^ 2 + 2 * y * u + x| ≤ (1 / 40 : ℝ) * L ^ 4 := fun L hL u hu ↦ by
    have hL1 : 1 ≤ L := by dsimp [L₀] at hL; linarith [abs_nonneg z, abs_nonneg y, abs_nonneg x]
    have hq := quad_abs_le_sq (c₂ := 3 * z) (c₁ := 2 * y) (c₀ := x) hL1 hu
    have habs : |3 * z| + |2 * y| + |x| = 3 * |z| + 2 * |y| + |x| := by simp [abs_mul]
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by decide)
    have hLb : 40 * (3 * |z| + 2 * |y| + |x|) ≤ L := by dsimp [L₀] at hL; linarith
    calc |3 * z * u ^ 2 + 2 * y * u + x| ≤ (3 * |z| + 2 * |y| + |x|) * L ^ 2 := by rwa [← habs]
      _ ≤ (3 * |z| + 2 * |y| + |x|) * L ^ 3 := mul_le_mul_of_nonneg_left hL23 (by positivity)
      _ = (1 / 40 : ℝ) * (40 * (3 * |z| + 2 * |y| + |x|)) * L ^ 3 := by ring
      _ ≤ (1 / 40 : ℝ) * L * L ^ 3 := by gcongr
      _ = (1 / 40 : ℝ) * L ^ 4 := by ring
  have hP_neg : ∀ L : ℝ, L₀ ≤ L → P L (-(9 / 10 : ℝ) * L) < 0 := fun L hL ↦ by
    have hL_pos : 0 < L := hL₀_pos.trans_le hL
    have habs : |-(9 / 10 : ℝ) * L| ≤ L := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hL_pos]; linarith
    have hb := (le_abs_self _).trans (hpert L hL _ habs)
    have hlead : 6 * (-(9 / 10 : ℝ) * L) ^ 5 / L + 5 * (-(9 / 10 : ℝ) * L) ^ 4 =
        -(6561 / 25000 : ℝ) * L ^ 4 := by field_simp [hL_pos.ne']; ring
    dsimp [P]; nlinarith [pow_pos hL_pos 4]
  have hP_pos : ∀ L : ℝ, L₀ ≤ L → 0 < P L (-(4 / 5 : ℝ) * L) := fun L hL ↦ by
    have hL_pos : 0 < L := hL₀_pos.trans_le hL
    have habs : |-(4 / 5 : ℝ) * L| ≤ L := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hL_pos]; linarith
    have hb := (neg_le_abs _).trans (hpert L hL _ habs)
    have hlead : 6 * (-(4 / 5 : ℝ) * L) ^ 5 / L + 5 * (-(4 / 5 : ℝ) * L) ^ 4 =
        (256 / 3125 : ℝ) * L ^ 4 := by field_simp [hL_pos.ne']; ring
    dsimp [P]; nlinarith [pow_pos hL_pos 4]
  have hex : ∀ L : ℝ, ∃ u : ℝ, L₀ ≤ L →
      u ∈ Set.Icc (-(9 / 10 : ℝ) * L) (-(4 / 5 : ℝ) * L) ∧ P L u = 0 := fun L ↦ by
    by_cases hL : L₀ ≤ L
    · obtain ⟨u, hm, he⟩ := intermediate_value_Icc (by linarith [hL₀_pos.trans_le hL])
        (by dsimp [P]; fun_prop : Continuous (P L)).continuousOn
        ⟨(hP_neg L hL).le, (hP_pos L hL).le⟩
      exact ⟨u, fun _ ↦ ⟨hm, he⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hL h)⟩
  choose u_aux hu_aux using hex
  refine ⟨L₀, u_aux, hL₀_pos, fun L hL ↦ ?_, ?_⟩
  · obtain ⟨hm, he⟩ := hu_aux L hL
    have hL_pos : 0 < L := hL₀_pos.trans_le hL
    refine ⟨by linarith [hm.1], by linarith [hm.2], he, ?_, ?_⟩
    · rw [isHolomorphicCriticalPoint_regulatedSwallowtail_iff]
      simp only [realToComplex_apply, Matrix.cons_val_zero]; exact_mod_cast he
    · rw [borelValue_re]
      simp only [realToComplex_apply, Matrix.cons_val_zero,
        regulatedSwallowtailPhase_ofReal, Complex.ofReal_im]
  · have hbound : ∀ᶠ L : ℝ in atTop,
        (1024 / 31250 : ℝ) * L ^ 5 - (|z| + |y| + |x|) * L ^ 3 ≤
          (borelValue (fun q : EuclideanSpace ℂ (Fin 1) ↦
              regulatedSwallowtailPhase (x : ℂ) (y : ℂ) (z : ℂ) (L : ℂ) (q 0))
            (realToComplex 1 (toLp 2 ![u_aux L]))).im := by
      refine (eventually_ge_atTop (max L₀ 1)).mono fun L hL ↦ ?_
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hL_pos : 0 < L := zero_lt_one.trans_le hL1
      obtain ⟨hm, _⟩ := hu_aux L ((le_max_left _ _).trans hL)
      rw [borelValue_im]
      simp only [realToComplex_apply, Matrix.cons_val_zero, regulatedSwallowtailPhase_ofReal,
        Complex.ofReal_re, regulatedSwallowtailReal_apply, catastropheA4Real_apply]
      have h1_plus : (1 / 10 : ℝ) ≤ 1 + u_aux L / L := by
        have : -(9 / 10 : ℝ) ≤ u_aux L / L := by rw [le_div_iff₀ hL_pos]; linarith [hm.1]
        linarith
      have hu5_le : (u_aux L) ^ 5 ≤ (-(4 / 5 : ℝ) * L) ^ 5 :=
        (Odd.pow_le_pow (by decide : Odd 5)).mpr hm.2
      have hu5_neg : (u_aux L) ^ 5 ≤ 0 := hu5_le.trans (by have := pow_nonneg hL_pos.le 5; linarith)
      have hmain : (u_aux L) ^ 5 + (u_aux L) ^ 6 / L ≤ -(1024 / 31250 : ℝ) * L ^ 5 := by
        rw [show (u_aux L) ^ 5 + (u_aux L) ^ 6 / L = (u_aux L) ^ 5 * (1 + u_aux L / L) by
          field_simp [hL_pos.ne']]
        calc (u_aux L) ^ 5 * (1 + u_aux L / L) ≤ (u_aux L) ^ 5 * (1 / 10 : ℝ) :=
              mul_le_mul_of_nonpos_left h1_plus hu5_neg
          _ ≤ (-(4 / 5 : ℝ) * L) ^ 5 * (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hu5_le (by norm_num)
          _ = -(1024 / 31250 : ℝ) * L ^ 5 := by ring
      have habs_u : |u_aux L| ≤ L := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hcub := (le_abs_self _).trans
        (cubic_abs_le_cube (c₃ := z) (c₂ := y) (c₁ := x) (c₀ := 0) hL1 habs_u)
      simp only [add_zero, abs_zero] at hcub; linarith
    refine tendsto_atTop_mono' atTop hbound ?_
    rw [show (fun L : ℝ ↦ (1024 / 31250 : ℝ) * L ^ 5 - (|z| + |y| + |x|) * L ^ 3) =
      fun L : ℝ ↦ L ^ 3 * ((1024 / 31250 : ℝ) * L ^ 2 - (|z| + |y| + |x|)) by ext L; ring]
    exact Tendsto.atTop_mul_atTop₀ (tendsto_pow_atTop (by decide))
      (Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide)))
        tendsto_const_nhds)

/-! ### 3. Section 6.2: Swallowtail Unfolding Regions 1--5 (`southEastRule` & $z = -1$ Roots) -/

/-- **Swallowtail Region 1 Relevance Theorem**: with two real saddles `0, 1`, left-half-plane
complex saddle `2`, right-half-plane complex saddle `3` South-East adjacent to `0` (and not
turned on by `1` or the auxiliary saddle), `southEastRule` selects `{0, 1, 3}` (two real and one
complex saddle). -/
theorem southEastRule_swallowtail_region1 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re = 0) (ht1 : (t (Sum.inl 1)).re = 0)
    (ht2 : (t (Sum.inl 2)).re < 0) (ht3 : 0 < (t (Sum.inl 3)).re)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hse03 : IsStrictSouthEast (t (Sum.inl 0)) (t (Sum.inl 3)))
    (hK03 : K (Sum.inl 0) (Sum.inl 3) ≠ 0) (hKaux3 : K (Sum.inr ()) (Sum.inl 3) = 0)
    (h13 : K (Sum.inl 1) (Sum.inl 3) = 0 ∨ ¬ IsStrictSouthEast (t (Sum.inl 1)) (t (Sum.inl 3)))
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn0 : n₀ (Sum.inl 0) ≠ 0) (hn1 : n₀ (Sum.inl 1) ≠ 0)
    (hn2 : n₀ (Sum.inl 2) = 0) (hn3 : n₀ (Sum.inl 3) = 0) :
    {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let nI : Fin 4 → ℤ := fun j ↦ n₀ (Sum.inl j)
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI nI i :=
    southEastRule_fin4_unit_reduce_of_re_zero t K n₀ ht_aux ht_top hsteep nI
      (fin4_cases ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun _ hadj _ ↦ False.elim (hadj hKaux3), fun _ ↦ rfl⟩)
  have hseed : ∀ j : Fin 4, nI j ≠ 0 → (tI j).re = 0 :=
    fin4_cases (fun _ ↦ ht0) (fun _ ↦ ht1)
      (fun hj ↦ False.elim (hj hn2)) (fun hj ↦ False.elim (hj hn3))
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → nI j = 0 := fun j hj ↦ by
    rcases eq_or_ne (nI j) 0 with h0 | hne
    · exact h0
    · linarith [hseed j hne]
  have hr0 : southEastRule tI KI nI 0 = n₀ (Sum.inl 0) := southEastRule_real_saddle_eq hseed ht0
  have hr1 : southEastRule tI KI nI 1 = n₀ (Sum.inl 1) := southEastRule_real_saddle_eq hseed ht1
  have hr2 : southEastRule tI KI nI 2 = 0 := southEastRule_eq_zero_of_re_lt_zero hzero ht2
  have hr3 : southEastRule tI KI nI 3 = n₀ (Sum.inl 0) * K (Sum.inl 0) (Sum.inl 3) := by
    have h := southEastRule_eq_add_single_source_of_re_lt_zero (t := tI) (K := KI) hzero
      (m := 3) (j₀ := 0) hK03 hse03
      (fun j ↦ by
        revert j
        exact fin4_cases (fun _ _ hse ↦ not_se_of_re_ge (by dsimp [tI]; linarith) hse)
          (fun _ _ hse ↦ not_se_of_re_ge (by dsimp [tI]; linarith) hse)
          (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
          (fun _ _ hse ↦ not_se_of_re_ge (by dsimp [tI]; linarith) hse))
      (fun j ↦ by
        revert j
        refine fin4_cases (fun _ _ _ ↦ rfl) (fun _ hadj hse ↦ ?_)
          (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith [ht2])
          (fun _ _ hse ↦ False.elim (not_isStrictSouthEast_self _ hse))
        rcases h13 with hK | hnse
        · exact False.elim (hadj hK)
        · exact False.elim (hnse hse))
    simpa [nI, hn3] using h
  refine fin4_relevant_eq ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, hn0, hn1, mul_ne_zero hn0 hK03]

/-- **Swallowtail Region 2 Relevance Theorem**: when all four swallowtail critical points are real
($\mathrm{Re}(t_i) = 0$) and initially relevant ($n_0(i) \neq 0$), `southEastRule` preserves all
four real saddles regardless of the auxiliary minimum on the imaginary axis. -/
theorem southEastRule_swallowtail_region2 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht_real : ∀ i : Fin 4, (t (Sum.inl i)).re = 0)
    (hn_real : ∀ i : Fin 4, n₀ (Sum.inl i) ≠ 0) :
    {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = Set.univ := by
  have hseed : ∀ x : Fin 4 ⊕ Unit, n₀ x ≠ 0 → (t x).re = 0 :=
    Sum.rec (fun i _ ↦ ht_real i) (fun _ _ ↦ ht_aux)
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isRelevantWeight_iff,
    southEastRule_real_saddle_eq hseed (ht_real i)]
  exact hn_real i

/-- **Swallowtail Region 3 Two-Step Cascade Theorem (`fig:Swallowtail_unfolding_Borel`)**: with
four complex saddles ($\mathrm{Re}(t_0), \mathrm{Re}(t_2) < 0 < \mathrm{Re}(t_1), \mathrm{Re}(t_3)$)
where the auxiliary minimum turns on saddle `1` (paper `2`) and `1` turns on `3` (paper `4`) via
South-East adjacency, `southEastRule` selects `{1, 3}` (two relevant complex saddles). -/
theorem southEastRule_swallowtail_region3 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re < 0) (ht2 : (t (Sum.inl 2)).re < 0)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hse_aux1 : IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl 1)))
    (hK_aux1 : K (Sum.inr ()) (Sum.inl 1) ≠ 0)
    (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) = 0)
    (hse13 : IsStrictSouthEast (t (Sum.inl 1)) (t (Sum.inl 3)))
    (hK13 : K (Sum.inl 1) (Sum.inl 3) ≠ 0)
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
      southEastRule t K n₀ (Sum.inl 3) =
        n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) * K (Sum.inl 1) (Sum.inl 3) ∧
      {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1, 3} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ := ![0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1), 0, 0]
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce_of_re_zero t K n₀ ht_aux ht_top hsteep n_eff
      (fin4_cases ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 0).symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn_cplx 1, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux1, hse_aux1⟩)⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ (hn_cplx 2).symm⟩
        ⟨fun _ hadj _ ↦ False.elim (hadj hK_aux3), fun _ ↦ (hn_cplx 3).symm⟩)
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → n_eff j = 0 :=
    fin4_cases (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux1.1
        simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt; linarith)
      (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr1 := hse_aux1.1; have hr3 := hse13.1
        simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr1 hr3 hlt; linarith)
  have hr0 : southEastRule tI KI n_eff 0 = 0 := southEastRule_eq_zero_of_re_lt_zero hzero ht0
  have hr2 : southEastRule tI KI n_eff 2 = 0 := southEastRule_eq_zero_of_re_lt_zero hzero ht2
  have h1_fix : ∀ j : Fin 4, 0 ≤ (tI j).re → IsAdjacentStokes KI j 1 →
      IsStrictSouthEast (tI j) (tI 1) → False :=
    fin4_cases (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_isStrictSouthEast_self _ hse)
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ hse13.not_symm hse)
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) :=
    southEastRule_eq_n₀_of_no_pos_in hzero h1_fix
  have hr3 : southEastRule tI KI n_eff 3 =
      n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) * K (Sum.inl 1) (Sum.inl 3) := by
    have h := southEastRule_eq_add_single_source_of_re_lt_zero (t := tI) (K := KI) hzero
      (m := 3) (j₀ := 1) hK13 hse13 h1_fix
      (fin4_cases (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith) (fun _ _ _ ↦ rfl)
        (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
        (fun _ _ hse ↦ False.elim (not_isStrictSouthEast_self _ hse)))
    simpa [n_eff] using h
  refine ⟨(hred 0).trans hr0, (hred 1).trans hr1, (hred 2).trans hr2, (hred 3).trans hr3, ?_⟩
  have hne1 : n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 1) ≠ 0 := mul_ne_zero hn_aux hK_aux1
  refine fin4_relevant_eq ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, hne1, mul_ne_zero hne1 hK13]

/-- **Swallowtail Region 4 Relevance Theorem**: with two real saddles `0, 1` below complex saddle
`3` ($\mathrm{Im}(t_0), \mathrm{Im}(t_1) \le \mathrm{Im}(t_3)$) and complex saddle `2` in the
left half-plane, when the auxiliary minimum turns on `3` via South-East adjacency, `southEastRule`
selects `{0, 1, 3}` (two real and one complex saddle). -/
theorem southEastRule_swallowtail_region4 {t : Fin 4 ⊕ Unit → ℂ}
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
    {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let n_eff : Fin 4 → ℤ :=
    ![n₀ (Sum.inl 0), n₀ (Sum.inl 1), 0, n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3)]
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI n_eff i :=
    southEastRule_fin4_unit_reduce_of_re_zero t K n₀ ht_aux ht_top hsteep n_eff
      (fin4_cases ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ hn2.symm⟩
        ⟨fun _ _ _ ↦ by dsimp [n_eff]; rw [hn3, zero_add],
          fun hn ↦ False.elim (hn ⟨hK_aux3, hse_aux3⟩)⟩)
  have hzero : ∀ j : Fin 4, (tI j).re < 0 → n_eff j = 0 :=
    fin4_cases (fun hlt ↦ by dsimp [tI] at hlt; linarith)
      (fun hlt ↦ by dsimp [tI] at hlt; linarith) (fun _ ↦ rfl)
      (fun hlt ↦ by
        have hr := hse_aux3.1
        simp only [tI, Function.comp_apply, Complex.sub_re, ht_aux] at hr hlt; linarith)
  have hr0 : southEastRule tI KI n_eff 0 = n₀ (Sum.inl 0) := southEastRule_eq_n₀_of_no_pos_in
    hzero (fun _ hnn _ hse ↦ not_se_of_re_ge (by dsimp [tI] at hnn ⊢; linarith) hse)
  have hr1 : southEastRule tI KI n_eff 1 = n₀ (Sum.inl 1) := southEastRule_eq_n₀_of_no_pos_in
    hzero (fun _ hnn _ hse ↦ not_se_of_re_ge (by dsimp [tI] at hnn ⊢; linarith) hse)
  have hr2 : southEastRule tI KI n_eff 2 = 0 := southEastRule_eq_zero_of_re_lt_zero hzero ht2
  have hr3 : southEastRule tI KI n_eff 3 = n₀ (Sum.inr ()) * K (Sum.inr ()) (Sum.inl 3) :=
    southEastRule_eq_n₀_of_no_pos_in hzero (fin4_cases
      (fun _ _ hse ↦ not_se_of_im_le ht03 hse) (fun _ _ hse ↦ not_se_of_im_le ht13 hse)
      (fun hnn _ _ ↦ by dsimp [tI] at hnn; linarith)
      (fun _ _ hse ↦ not_isStrictSouthEast_self _ hse))
  refine fin4_relevant_eq ?_ ?_ ?_ ?_ <;>
    simp [hred, hr0, hr1, hr2, hr3, hn0, hn1, mul_ne_zero hn_aux hK_aux3]

/-- **Swallowtail Region 5 Relevance Theorem**: when the two real saddles `0, 1` lie at or below
complex saddle `3` ($\mathrm{Im}(t_0), \mathrm{Im}(t_1) \le \mathrm{Im}(t_3)$) and `3` is not
adjacent to the auxiliary minimum ($K_{\mathrm{aux}, 3} = 0$), `southEastRule` selects `{0, 1}`
(two real saddles only). -/
theorem southEastRule_swallowtail_region5 {t : Fin 4 ⊕ Unit → ℂ}
    {K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ} {n₀ : Fin 4 ⊕ Unit → ℤ}
    (ht_aux : (t (Sum.inr ())).re = 0)
    (ht0 : (t (Sum.inl 0)).re = 0) (ht1 : (t (Sum.inl 1)).re = 0)
    (ht2 : (t (Sum.inl 2)).re < 0)
    (ht03 : (t (Sum.inl 0)).im ≤ (t (Sum.inl 3)).im)
    (ht13 : (t (Sum.inl 1)).im ≤ (t (Sum.inl 3)).im)
    (ht_top : ∀ i : Fin 4, (t (Sum.inl i)).im < (t (Sum.inr ())).im)
    (hK_aux3 : K (Sum.inr ()) (Sum.inl 3) = 0)
    (hsteep : ∀ i j k : Fin 4,
      IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (hn0 : n₀ (Sum.inl 0) ≠ 0) (hn1 : n₀ (Sum.inl 1) ≠ 0)
    (hn2 : n₀ (Sum.inl 2) = 0) (hn3 : n₀ (Sum.inl 3) = 0) :
    {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1} := by
  let tI : Fin 4 → ℂ := t ∘ Sum.inl
  let KI : Fin 4 → Fin 4 → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let nI : Fin 4 → ℤ := fun j ↦ n₀ (Sum.inl j)
  have hred : ∀ i : Fin 4, southEastRule t K n₀ (Sum.inl i) = southEastRule tI KI nI i :=
    southEastRule_fin4_unit_reduce_of_re_zero t K n₀ ht_aux ht_top hsteep nI
      (fin4_cases ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun h _ _ ↦ by linarith, fun _ ↦ rfl⟩
        ⟨fun _ hadj _ ↦ False.elim (hadj hK_aux3), fun _ ↦ rfl⟩)
  have hseed : ∀ j : Fin 4, nI j ≠ 0 → (tI j).re = 0 :=
    fin4_cases (fun _ ↦ ht0) (fun _ ↦ ht1)
      (fun hj ↦ False.elim (hj hn2)) (fun hj ↦ False.elim (hj hn3))
  have hr0 : southEastRule tI KI nI 0 = n₀ (Sum.inl 0) := southEastRule_real_saddle_eq hseed ht0
  have hr1 : southEastRule tI KI nI 1 = n₀ (Sum.inl 1) := southEastRule_real_saddle_eq hseed ht1
  have hr2 : southEastRule tI KI nI 2 = 0 := southEastRule_left_half_plane_eq_zero hseed ht2
  have hr3 : southEastRule tI KI nI 3 = 0 := southEastRule_eq_zero_of_im_ge hn3
    (fin4_cases (fun _ ↦ ht03) (fun _ ↦ ht13)
      (fun hj ↦ False.elim (hj hn2)) (fun hj ↦ False.elim (hj hn3)))
  refine fin4_relevant_eq ?_ ?_ ?_ ?_ <;> simp [hred, hr0, hr1, hr2, hr3, hn0, hn1]

/-- Joint non-vacuity witness for Swallowtail Regions 1--5, using the exact TikZ Borel coordinates
and complete $K_4$ graph from `fig:Swallowtail_unfolding_Borel` for Region 3 together with
concrete $z = -1$ quartic root counts in Regions 1, 2, and 3 and explicit `southEastRule`
configurations realizing Regions 1, 2, 4, and 5. -/
theorem exists_swallowtail_all_regions_configurations :
    (∀ u : ℝ, 0 < 5 * u ^ 4 - 3 * u ^ 2 + 1) ∧
    (∃ u₁ u₂ : ℝ, u₁ < 0 ∧ 0 < u₂ ∧
      ∀ u : ℝ, 5 * u ^ 4 - 3 * u ^ 2 - 1 = 0 ↔ u = u₁ ∨ u = u₂) ∧
    (∃ u₁ u₂ u₃ u₄ : ℝ, u₁ < u₂ ∧ u₂ < u₃ ∧ u₃ < u₄ ∧
      (∀ u ∈ ({u₁, u₂, u₃, u₄} : Set ℝ), 5 * u ^ 4 - 3 * u ^ 2 + 1 / 4 = 0)) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ)
      (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inr ())).re = 0 ∧ (∀ i : Fin 4, n₀ (Sum.inl i) = 0) ∧
        (t (Sum.inl 0)).re < 0 ∧ 0 < (t (Sum.inl 1)).re ∧
        (t (Sum.inl 2)).re < 0 ∧ 0 < (t (Sum.inl 3)).re ∧
        K (Sum.inr ()) (Sum.inl 1) ≠ 0 ∧ K (Sum.inl 1) (Sum.inl 3) ≠ 0 ∧
        {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {1, 3}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ)
      (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inl 0)).re = 0 ∧ (t (Sum.inl 1)).re = 0 ∧ (t (Sum.inl 2)).re < 0 ∧
        0 < (t (Sum.inl 3)).re ∧
        {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ)
      (n₀ : Fin 4 ⊕ Unit → ℤ),
      (∀ i : Fin 4, (t (Sum.inl i)).re = 0) ∧
        {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = Set.univ) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ)
      (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inl 0)).re = 0 ∧ (t (Sum.inl 1)).re = 0 ∧ (t (Sum.inl 2)).re < 0 ∧
        K (Sum.inr ()) (Sum.inl 3) ≠ 0 ∧
        {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1, 3}) ∧
    (∃ (t : Fin 4 ⊕ Unit → ℂ) (K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ)
      (n₀ : Fin 4 ⊕ Unit → ℤ),
      (t (Sum.inl 0)).re = 0 ∧ (t (Sum.inl 1)).re = 0 ∧ (t (Sum.inl 2)).re < 0 ∧
        K (Sum.inr ()) (Sum.inl 3) = 0 ∧
        {i : Fin 4 | IsRelevantWeight (southEastRule t K n₀ (Sum.inl i))} = {0, 1}) := by
  refine ⟨fun u ↦ by nlinarith [sq_nonneg (u ^ 2 - 3 / 10)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h29_sq : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    have h29_gt3 : 3 < Real.sqrt 29 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 29)]
    let r : ℝ := Real.sqrt ((3 + Real.sqrt 29) / 10)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (3 + Real.sqrt 29) / 10 := Real.sq_sqrt (by positivity)
    refine ⟨-r, r, neg_lt_zero.mpr hr_pos, hr_pos, fun u ↦ ?_⟩
    have hfac : 5 * u ^ 4 - 3 * u ^ 2 - 1 =
        5 * (u ^ 2 - r ^ 2) * (u ^ 2 + (Real.sqrt 29 - 3) / 10) := by
      rw [hr_sq]; ring_nf; rw [h29_sq]; ring
    rw [hfac, mul_eq_zero, mul_eq_zero]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> exact Or.inl (Or.inr (by ring))⟩
    rcases h with (h0 | h0) | h0
    · norm_num at h0
    · exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0)).symm
    · linarith [sq_nonneg u]
  · refine ⟨-Real.sqrt (1 / 2), -Real.sqrt (1 / 10), Real.sqrt (1 / 10), Real.sqrt (1 / 2),
      by have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10)
          (by norm_num : (1 / 10 : ℝ) < 1 / 2); linarith,
      by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 10); linarith,
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_⟩
    have h12 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have h110 : Real.sqrt (1 / 10) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
    have hfac : ∀ u : ℝ, 5 * u ^ 4 - 3 * u ^ 2 + 1 / 4 = 5 * (u ^ 2 - 1 / 2) * (u ^ 2 - 1 / 10) :=
      fun u ↦ by ring
    rintro u (rfl | rfl | rfl | rfl) <;> rw [hfac] <;> norm_num [h12, h110]
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim
      ![-(1 / 2 : ℂ) + Complex.I, (1 / 2 : ℂ) + Complex.I, -1 - Complex.I, 1 - Complex.I]
      (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl i, Sum.inl j => if i = j then 0 else 1
      | Sum.inr _, Sum.inl 0 | Sum.inr _, Sum.inl 1 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![0, 0, 0, 0] (fun _ ↦ 1)
    have hsteep := steep_of_aux_im_ge (t := t) (K := K)
      (fun i hadj hse ↦ by
        obtain ⟨hr, _⟩ := hse; revert i hadj hr
        exact fin4_cases (fun _ hr ↦ by norm_num [t] at hr) (fun _ _ ↦ by norm_num [t])
          (fun hadj _ ↦ False.elim (hadj (by decide))) (fun hadj _ ↦ False.elim (hadj (by decide))))
      (fun j k _ hse ↦ by
        obtain ⟨hr, hi⟩ := hse; revert j k hr hi
        refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
          intro hr hi <;> norm_num [t] at *)
    exact ⟨t, K, n₀, by norm_num [t], fin4_cases rfl rfl rfl rfl, by norm_num [t],
      by norm_num [t], by norm_num [t], by norm_num [t], by decide, by decide,
      (southEastRule_swallowtail_region3 (by norm_num [t]) (by norm_num [t])
        (by norm_num [t])
        (fin4_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
        (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) (by decide)
        (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) hsteep (by decide)
        (fin4_cases rfl rfl rfl rfl)).2.2.2.2⟩
  · let t : Fin 4 ⊕ Unit → ℂ := Sum.elim ![Complex.I, -Complex.I, -1, 1] (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inl 0, Sum.inl 3 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 0, 0] (fun _ ↦ 1)
    have hsteep : ∀ i j k : Fin 4, IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
        IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
        IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
        IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
        borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
          borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)) :=
      fun i _ _ hadj _ _ _ ↦ False.elim (hadj ((fin4_cases rfl rfl rfl rfl :
        ∀ m : Fin 4, K (Sum.inr ()) (Sum.inl m) = 0) i))
    exact ⟨t, K, n₀, by norm_num [t], by norm_num [t], by norm_num [t], by norm_num [t],
      southEastRule_swallowtail_region1 (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (by norm_num [t]) (by norm_num [t])
        (fin4_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
        (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) rfl
        (Or.inl rfl) hsteep (by decide) (by decide) rfl rfl⟩
  · let t : Fin 4 ⊕ Unit → ℂ :=
      Sum.elim ![Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I] (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun _ _ ↦ 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 1, 1] (fun _ ↦ 1)
    have hreal : ∀ i : Fin 4, (t (Sum.inl i)).re = 0 :=
      fin4_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
    exact ⟨t, K, n₀, hreal, southEastRule_swallowtail_region2 (by norm_num [t]) hreal
      (fin4_cases (by decide) (by decide) (by decide) (by decide))⟩
  · let t : Fin 4 ⊕ Unit → ℂ :=
      Sum.elim ![0, -Complex.I, -1, 1 + Complex.I] (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun x y ↦ match x, y with
      | Sum.inr _, Sum.inl 3 => 1
      | _, _ => 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 0, 0] (fun _ ↦ 1)
    have hsteep : ∀ i j k : Fin 4, IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
        IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
        IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
        IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
        borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
          borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)) :=
      fun _ j k _ _ hadj _ ↦ False.elim (hadj ((fin4_cases (fin4_cases rfl rfl rfl rfl)
        (fin4_cases rfl rfl rfl rfl) (fin4_cases rfl rfl rfl rfl)
        (fin4_cases rfl rfl rfl rfl) : ∀ a b : Fin 4, K (Sum.inl a) (Sum.inl b) = 0) j k))
    exact ⟨t, K, n₀, by norm_num [t], by norm_num [t], by norm_num [t], by decide,
      southEastRule_swallowtail_region4 (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (fin4_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
        (by rw [isStrictSouthEast_iff]; norm_num [t]) (by decide) hsteep
        (by decide) (by decide) (by decide) rfl rfl⟩
  · let t : Fin 4 ⊕ Unit → ℂ :=
      Sum.elim ![0, -Complex.I, -1, 1 + Complex.I] (fun _ ↦ 30 * Complex.I)
    let K : (Fin 4 ⊕ Unit) → (Fin 4 ⊕ Unit) → ℤ := fun _ _ ↦ 0
    let n₀ : Fin 4 ⊕ Unit → ℤ := Sum.elim ![1, 1, 0, 0] (fun _ ↦ 1)
    have hsteep : ∀ i j k : Fin 4, IsAdjacentStokes K (Sum.inr ()) (Sum.inl i) →
        IsStrictSouthEast (t (Sum.inr ())) (t (Sum.inl i)) →
        IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
        IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
        borelEdgeSlope (t (Sum.inr ())) (t (Sum.inl i)) <
          borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)) :=
      fun _ _ _ hadj _ _ _ ↦ False.elim (hadj rfl)
    exact ⟨t, K, n₀, by norm_num [t], by norm_num [t], by norm_num [t], rfl,
      southEastRule_swallowtail_region5 (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (fin4_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]))
        rfl hsteep (by decide) (by decide) rfl rfl⟩

/-! ### 4. Section 6.2: Swallowtail Fold Caustic and Concrete $z = -1$ Phase Saddles -/

/-- **Swallowtail ($A_4$) Fold Caustic Characterization**: a real parameter triple `(x, y, z)`
lies on the swallowtail fold caustic (simultaneous vanishing of the first and second derivatives
of $u^5 + z u^3 + y u^2 + x u$ at a real point $u$) if and only if `catastropheA4 x y z` admits a
real degenerate holomorphic critical point. -/
theorem swallowtailFoldCaustic_iff_exists_degenerate_saddle (x y z : ℝ) :
    (∃ u : ℝ, 5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x = 0 ∧
        20 * u ^ 3 + 6 * z * u + 2 * y = 0) ↔
      ∃ u : ℝ,
        IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (z : ℂ))
          (realToComplex 1 (toLp 2 ![u])) ∧
        ¬ IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (z : ℂ))
          (realToComplex 1 (toLp 2 ![u])) := by
  constructor <;> rintro ⟨u, h1, h2⟩ <;> refine ⟨u, ?_, ?_⟩
  · rw [isHolomorphicCriticalPoint_catastropheA4_iff]
    simp only [realToComplex_apply, Matrix.cons_val_zero]
    exact_mod_cast h1
  · rw [isNondegenerateHolomorphicSaddle_iff, Matrix.det_fin_one,
      complexHessian_catastropheA4_apply]
    simp only [realToComplex_apply, Matrix.cons_val_zero, not_and, not_not]
    intro _
    exact_mod_cast h2
  · rw [isHolomorphicCriticalPoint_catastropheA4_iff] at h1
    simp only [realToComplex_apply, Matrix.cons_val_zero] at h1
    exact_mod_cast h1
  · rw [isNondegenerateHolomorphicSaddle_iff, Matrix.det_fin_one,
      complexHessian_catastropheA4_apply, not_and, not_not] at h2
    have h0 := h2 h1
    simp only [realToComplex_apply, Matrix.cons_val_zero] at h0
    exact_mod_cast h0

private lemma swallowtail_saddles_of_vieta {x y : ℝ} {p : Fin 4 → ℂ}
    (hinj : Function.Injective p)
    (hfac : ∀ u : ℂ, 5 * u ^ 4 - 3 * u ^ 2 + 2 * (y : ℂ) * u + (x : ℂ) =
      5 * (u - p 0) * (u - p 1) * (u - p 2) * (u - p 3)) :
    (∀ i : Fin 4, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ i : Fin 4, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q : EuclideanSpace ℂ (Fin 1),
        IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
          ∃ i : Fin 4, q = toLp 2 ![p i]) := by
  have hcrit : ∀ i : Fin 4,
      IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i]) := fun i ↦ by
    rw [isHolomorphicCriticalPoint_catastropheA4_iff]; simp only [Matrix.cons_val_zero]
    have h := hfac (p i)
    calc 5 * (p i) ^ 4 + 3 * (-1 : ℂ) * (p i) ^ 2 + 2 * (y : ℂ) * p i + (x : ℂ)
        = 5 * (p i) ^ 4 - 3 * (p i) ^ 2 + 2 * (y : ℂ) * p i + (x : ℂ) := by ring
      _ = 5 * (p i - p 0) * (p i - p 1) * (p i - p 2) * (p i - p 3) := h
      _ = 0 := by fin_cases i <;> simp
  have hderiv : ∀ u : ℂ, 20 * u ^ 3 - 6 * u + 2 * (y : ℂ) =
      5 * ((u - p 1) * (u - p 2) * (u - p 3) + (u - p 0) * (u - p 2) * (u - p 3) +
        (u - p 0) * (u - p 1) * (u - p 3) + (u - p 0) * (u - p 1) * (u - p 2)) := fun u ↦ by
    have hL : HasDerivAt (fun v : ℂ ↦ 5 * v ^ 4 - 3 * v ^ 2 + 2 * (y : ℂ) * v + (x : ℂ))
        (20 * u ^ 3 - 6 * u + 2 * (y : ℂ)) u :=
      (((((hasDerivAt_pow 4 u).const_mul (5 : ℂ)).sub ((hasDerivAt_pow 2 u).const_mul (3 : ℂ))).add
        ((hasDerivAt_id u).const_mul (2 * (y : ℂ)))).add (hasDerivAt_const u (x : ℂ))).congr_deriv
        (by push_cast; ring)
    have hR : HasDerivAt (fun v : ℂ ↦ 5 * (v - p 0) * (v - p 1) * (v - p 2) * (v - p 3))
        (5 * ((u - p 1) * (u - p 2) * (u - p 3) + (u - p 0) * (u - p 2) * (u - p 3) +
          (u - p 0) * (u - p 1) * (u - p 3) + (u - p 0) * (u - p 1) * (u - p 2))) u := by
      have f0 : HasDerivAt (fun v : ℂ ↦ 5 * (v - p 0)) 5 u := by
        simpa using ((hasDerivAt_id u).sub_const (p 0)).const_mul (5 : ℂ)
      have f1 : HasDerivAt (fun v : ℂ ↦ v - p 1) 1 u := (hasDerivAt_id u).sub_const (p 1)
      have f2 : HasDerivAt (fun v : ℂ ↦ v - p 2) 1 u := (hasDerivAt_id u).sub_const (p 2)
      have f3 : HasDerivAt (fun v : ℂ ↦ v - p 3) 1 u := (hasDerivAt_id u).sub_const (p 3)
      exact (((f0.mul f1).mul f2).mul f3).congr_deriv (by simp only [Pi.mul_apply]; ring)
    exact hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac))
  have hnondeg : ∀ i : Fin 4,
      IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i]) := by
    intro i; refine ⟨hcrit i, ?_⟩
    rw [Matrix.det_fin_one, complexHessian_catastropheA4_apply]; simp only [Matrix.cons_val_zero]
    have hEq : 20 * (p i) ^ 3 + 6 * (-1 : ℂ) * p i + 2 * (y : ℂ) =
        20 * (p i) ^ 3 - 6 * p i + 2 * (y : ℂ) := by ring
    rw [hEq, hderiv (p i)]
    have hne : ∀ a b : Fin 4, a ≠ b → p a - p b ≠ 0 :=
      fun a b hab ↦ sub_ne_zero.mpr (hinj.ne hab)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [sub_self, zero_mul, mul_zero, add_zero, zero_add] <;>
      exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
        (hne _ _ (by decide)) (hne _ _ (by decide))) (hne _ _ (by decide)))
  refine ⟨hcrit, hnondeg, fun q hq ↦ ?_⟩
  rw [isHolomorphicCriticalPoint_catastropheA4_iff] at hq
  have hEq : 5 * (q 0) ^ 4 - 3 * (q 0) ^ 2 + 2 * (y : ℂ) * q 0 + (x : ℂ) = 0 := by
    linear_combination hq
  rw [hfac (q 0)] at hEq
  simp only [mul_eq_zero, sub_eq_zero, OfNat.ofNat_ne_zero, false_or] at hEq
  have mkEq : ∀ i : Fin 4, q 0 = p i → ∃ j : Fin 4, q = toLp 2 ![p j] := fun i hi ↦
    ⟨i, by ext k; fin_cases k; simpa using hi⟩
  rcases hEq with ((h0 | h1) | h2) | h3
  · exact mkEq 0 h0
  · exact mkEq 1 h1
  · exact mkEq 2 h2
  · exact mkEq 3 h3

private def mkCplx (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private def fin4 (z0 z1 z2 z3 : ℂ) : Fin 4 → ℂ
  | ⟨0, _⟩ => z0
  | ⟨1, _⟩ => z1
  | ⟨2, _⟩ => z2
  | ⟨3, _⟩ => z3

private def vietaRoots (a br bi cr ci : ℝ) : Fin 4 → ℂ :=
  fin4 (mkCplx (a + br) bi) (mkCplx (a - br) (-bi))
    (mkCplx (-a + cr) ci) (mkCplx (-a - cr) (-ci))

private abbrev a4Re (x y a b : ℝ) : ℝ :=
  b * (5 * a ^ 4 - 10 * a ^ 2 * b ^ 2 + b ^ 4 - 3 * a ^ 2 + b ^ 2 + 2 * y * a + x)

private abbrev a4Im (x y a b : ℝ) : ℝ :=
  -(a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 - a ^ 3 + 3 * a * b ^ 2 +
    y * (a ^ 2 - b ^ 2) + x * a)

private lemma eval_a4_cplx (x y ak bk : ℝ) :
    (borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![mkCplx ak bk])).re =
      a4Re x y ak bk ∧
    (borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![mkCplx ak bk])).im =
      a4Im x y ak bk := by
  simp only [mkCplx, borelValue_re, borelValue_im, catastropheA4_apply, Matrix.cons_val_zero,
    pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  constructor <;> ring

private lemma eval_a4_vieta4 {x y a br bi cr ci r0 i0 r1 i1 r2 i2 r3 i3 : ℝ}
    (hr0 : a4Re x y (a + br) bi = r0) (hi0 : a4Im x y (a + br) bi = i0)
    (hr1 : a4Re x y (a - br) (-bi) = r1) (hi1 : a4Im x y (a - br) (-bi) = i1)
    (hr2 : a4Re x y (-a + cr) ci = r2) (hi2 : a4Im x y (-a + cr) ci = i2)
    (hr3 : a4Re x y (-a - cr) (-ci) = r3) (hi3 : a4Im x y (-a - cr) (-ci) = i3) :
    let t := fun k ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1))
      (toLp 2 ![vietaRoots a br bi cr ci k])
    ((t 0).re = r0 ∧ (t 0).im = i0) ∧ ((t 1).re = r1 ∧ (t 1).im = i1) ∧
    ((t 2).re = r2 ∧ (t 2).im = i2) ∧ ((t 3).re = r3 ∧ (t 3).im = i3) :=
  ⟨⟨(eval_a4_cplx x y (a + br) bi).1.trans hr0, (eval_a4_cplx x y (a + br) bi).2.trans hi0⟩,
   ⟨(eval_a4_cplx x y (a - br) (-bi)).1.trans hr1, (eval_a4_cplx x y (a - br) (-bi)).2.trans hi1⟩,
   ⟨(eval_a4_cplx x y (-a + cr) ci).1.trans hr2, (eval_a4_cplx x y (-a + cr) ci).2.trans hi2⟩,
   ⟨(eval_a4_cplx x y (-a - cr) (-ci)).1.trans hr3,
    (eval_a4_cplx x y (-a - cr) (-ci)).2.trans hi3⟩⟩

private lemma vieta_real_imag_saddles {x y a br bi cr ci : ℝ}
    (hinj : Function.Injective (vietaRoots a br bi cr ci))
    (hb : br * bi = 0) (hc : cr * ci = 0)
    (hsum : 2 * a ^ 2 + (br ^ 2 - bi ^ 2) + (cr ^ 2 - ci ^ 2) = 3 / 5)
    (hy : y = 5 * a * ((cr ^ 2 - ci ^ 2) - (br ^ 2 - bi ^ 2)))
    (hx : x = 5 * (a ^ 2 - (br ^ 2 - bi ^ 2)) * (a ^ 2 - (cr ^ 2 - ci ^ 2))) :
    (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![vietaRoots a br bi cr ci i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![vietaRoots a br bi cr ci i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![vietaRoots a br bi cr ci i]) := by
  refine swallowtail_saddles_of_vieta hinj fun u ↦ ?_
  have hsumC : 2 * (a : ℂ) ^ 2 + ((br : ℂ) ^ 2 - (bi : ℂ) ^ 2) +
      ((cr : ℂ) ^ 2 - (ci : ℂ) ^ 2) = (3 / 5 : ℂ) := by simpa using congrArg ((↑) : ℝ → ℂ) hsum
  have hyC : (y : ℂ) = 5 * (a : ℂ) * (((cr : ℂ) ^ 2 - (ci : ℂ) ^ 2) -
      ((br : ℂ) ^ 2 - (bi : ℂ) ^ 2)) := by exact_mod_cast hy
  have hxC : (x : ℂ) = 5 * ((a : ℂ) ^ 2 - ((br : ℂ) ^ 2 - (bi : ℂ) ^ 2)) *
      ((a : ℂ) ^ 2 - ((cr : ℂ) ^ 2 - (ci : ℂ) ^ 2)) := by exact_mod_cast hx
  have hbC : (br : ℂ) * (bi : ℂ) = 0 := by exact_mod_cast hb
  have hcC : (cr : ℂ) * (ci : ℂ) = 0 := by exact_mod_cast hc
  set B := (br : ℂ) + (bi : ℂ) * Complex.I; set C := (cr : ℂ) + (ci : ℂ) * Complex.I
  have hb2 : B ^ 2 = (br : ℂ) ^ 2 - (bi : ℂ) ^ 2 := by
    dsimp [B]; linear_combination (bi : ℂ) ^ 2 * Complex.I_sq + 2 * Complex.I * hbC
  have hc2 : C ^ 2 = (cr : ℂ) ^ 2 - (ci : ℂ) ^ 2 := by
    dsimp [C]; linear_combination (ci : ℂ) ^ 2 * Complex.I_sq + 2 * Complex.I * hcC
  have hRHS : 5 * (u - vietaRoots a br bi cr ci 0) * (u - vietaRoots a br bi cr ci 1) *
      (u - vietaRoots a br bi cr ci 2) * (u - vietaRoots a br bi cr ci 3) =
      5 * ((u - (a : ℂ)) ^ 2 - B ^ 2) * ((u + (a : ℂ)) ^ 2 - C ^ 2) := by
    simp only [vietaRoots, fin4, mkCplx, B, C]; push_cast; ring
  rw [hRHS, hb2, hc2, hyC, hxC]; linear_combination 5 * u ^ 2 * hsumC

private lemma fin4_inj_cplx {p : Fin 4 → ℂ} (h01 : p 0 ≠ p 1) (h02 : p 0 ≠ p 2) (h03 : p 0 ≠ p 3)
    (h12 : p 1 ≠ p 2) (h13 : p 1 ≠ p 3) (h23 : p 2 ≠ p 3) : Function.Injective p := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
    | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23
    | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03
    | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23

private lemma mkCplx_ne_re {a b c d : ℝ} (h : a ≠ c) : mkCplx a b ≠ mkCplx c d :=
  fun e ↦ h (by simpa [mkCplx] using congrArg Complex.re e)

private lemma mkCplx_ne_im {a b c d : ℝ} (h : b ≠ d) : mkCplx a b ≠ mkCplx c d :=
  fun e ↦ h (by simpa [mkCplx] using congrArg Complex.im e)

private lemma sse_of_vals {w z : ℂ} {rw iw rz iz : ℝ}
    (h1 : w.re = rw) (h2 : w.im = iw) (h3 : z.re = rz) (h4 : z.im = iz)
    (hre : 0 < rz - rw) (him : iz - iw < 0) : IsStrictSouthEast w z := by
  rw [isStrictSouthEast_iff]; simp only [Complex.sub_re, Complex.sub_im, h1, h2, h3, h4]
  exact ⟨hre, him⟩

private lemma not_sse_of_im_ge {w z : ℂ} {iw iz : ℝ}
    (h2 : w.im = iw) (h4 : z.im = iz) (hge : iw ≤ iz) : ¬ IsStrictSouthEast w z := by
  rw [isStrictSouthEast_iff]; simp only [Complex.sub_im, h2, h4]; rintro ⟨_, h⟩; linarith

/-- **Concrete Swallowtail ($A_4$) Phase Saddles Across Regions 1--5 (`fig:swallowtail_unfolding`,
`fig:Swallowtail_unfolding_Borel`)**: at $z = -1$, explicit rational parameter points `(x, y)` in
all five unfolding regions admit four pairwise distinct, exhaustive, nondegenerate holomorphic
critical points `p : Fin 4 → ℂ` of `catastropheA4 x y (-1)` whose actual Borel values
`t_i = borelValue (catastropheA4 x y (-1)) (toLp 2 ![p i])` realize the exact real/imaginary
half-plane and South-East orderings of Regions 1--5. -/
theorem exists_swallowtail_concrete_phase_saddles :
    (∃ (x y : ℝ) (p : Fin 4 → ℂ),
      Function.Injective p ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![p i]) ∧
      (p 0).im = 0 ∧ (p 1).im = 0 ∧ (p 2).im ≠ 0 ∧ (p 3).im ≠ 0 ∧
      let t := fun i ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧
      (t 1).im < (t 3).im ∧ (t 3).im < (t 0).im ∧ (t 2).im = (t 3).im ∧
      IsStrictSouthEast (t 0) (t 3) ∧ ¬ IsStrictSouthEast (t 1) (t 3)) ∧
    (∃ (x y : ℝ) (p : Fin 4 → ℂ),
      Function.Injective p ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![p i]) ∧
      (∀ i, (p i).im = 0) ∧
      let t := fun i ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])
      (∀ i, (t i).re = 0) ∧
      (t 2).im < (t 3).im ∧ (t 3).im < (t 1).im ∧ (t 1).im < (t 0).im) ∧
    (∃ (x y : ℝ) (p : Fin 4 → ℂ),
      Function.Injective p ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![p i]) ∧
      (∀ i, (p i).im ≠ 0) ∧
      let t := fun i ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])
      (t 2).re < (t 0).re ∧ (t 0).re < 0 ∧ 0 < (t 1).re ∧ (t 1).re < (t 3).re ∧
      (t 2).im = (t 3).im ∧ (t 3).im < (t 1).im ∧ (t 0).im = (t 1).im ∧
      IsStrictSouthEast (t 1) (t 3)) ∧
    (∃ (x y : ℝ) (p : Fin 4 → ℂ),
      0 < x ∧ Function.Injective p ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![p i]) ∧
      (p 0).im = 0 ∧ (p 1).im = 0 ∧ (p 2).im ≠ 0 ∧ (p 3).im ≠ 0 ∧
      let t := fun i ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧
      (t 1).im < (t 0).im ∧ (t 0).im < (t 3).im ∧ (t 2).im = (t 3).im ∧
      ¬ IsStrictSouthEast (t 0) (t 3) ∧ ¬ IsStrictSouthEast (t 1) (t 3)) ∧
    (∃ (x y : ℝ) (p : Fin 4 → ℂ),
      x < 0 ∧ Function.Injective p ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])) ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheA4 (x : ℂ) (y : ℂ) (-1))
        (toLp 2 ![p i])) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheA4 (x : ℂ) (y : ℂ) (-1)) q →
        ∃ i, q = toLp 2 ![p i]) ∧
      (p 0).im = 0 ∧ (p 1).im = 0 ∧ (p 2).im ≠ 0 ∧ (p 3).im ≠ 0 ∧
      let t := fun i ↦ borelValue (catastropheA4 (x : ℂ) (y : ℂ) (-1)) (toLp 2 ![p i])
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧
      (t 1).im < (t 0).im ∧ (t 0).im < (t 3).im ∧ (t 2).im = (t 3).im ∧
      ¬ IsStrictSouthEast (t 0) (t 3) ∧ ¬ IsStrictSouthEast (t 1) (t 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (vietaRoots 0 (4 / 5) 0 0 (1 / 5)) :=
      fin4_inj_cplx (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_im (by norm_num))
    have hs := vieta_real_imag_saddles (x := -(16 / 125)) (y := 0) hinj (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := eval_a4_vieta4 (x := -(16 / 125)) (y := 0) (a := 0) (br := 4 / 5)
      (bi := 0) (cr := 0) (ci := 1 / 5) (r0 := 0) (i0 := 896 / 3125) (r1 := 0)
      (i1 := -(896 / 3125)) (r2 := -(54 / 3125)) (i2 := 0) (r3 := 54 / 3125) (i3 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨-(16 / 125), 0, vietaRoots 0 (4 / 5) 0 0 (1 / 5), hinj, hs.1, hs.2.1, hs.2.2,
      by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx],
      by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx], h0.1, h1.1, ?_, ?_,
      ?_, ?_, by rw [h2.2, h3.2], sse_of_vals h0.1 h0.2 h3.1 h3.2 (by norm_num) (by norm_num),
      not_sse_of_im_ge h1.2 h3.2 (by norm_num)⟩ <;>
      simp only [h0.2, h1.2, h2.1, h3.1, h3.2] <;> norm_num
  · have hinj : Function.Injective (vietaRoots (1 / 5) (3 / 5) 0 (2 / 5) 0) :=
      fin4_inj_cplx (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
    have hs := vieta_real_imag_saddles (x := 24 / 125) (y := -(1 / 5)) hinj (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := eval_a4_vieta4 (x := 24 / 125) (y := -(1 / 5)) (a := 1 / 5)
      (br := 3 / 5) (bi := 0) (cr := 2 / 5) (ci := 0) (r0 := 0) (i0 := 496 / 3125) (r1 := 0)
      (i1 := 172 / 3125) (r2 := 0) (i2 := -(71 / 3125)) (r3 := 0) (i3 := 153 / 3125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨24 / 125, -(1 / 5), vietaRoots (1 / 5) (3 / 5) 0 (2 / 5) 0, hinj, hs.1, hs.2.1, hs.2.2,
      by intro i; fin_cases i <;> simp [vietaRoots, fin4, mkCplx], fin4_cases h0.1 h1.1 h2.1 h3.1,
      by rw [h2.2, h3.2]; norm_num, by rw [h3.2, h1.2]; norm_num, by rw [h1.2, h0.2]; norm_num⟩
  · have hinj : Function.Injective (vietaRoots (-(4 / 5)) 0 (-(1 / 5)) 0 (-(4 / 5))) :=
      fin4_inj_cplx (mkCplx_ne_im (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_im (by norm_num))
    have hs := vieta_real_imag_saddles (x := 544 / 125) (y := 12 / 5) hinj (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := eval_a4_vieta4 (x := 544 / 125) (y := 12 / 5) (a := -(4 / 5))
      (br := 0) (bi := -(1 / 5)) (cr := 0) (ci := -(4 / 5)) (r0 := -(266 / 3125))
      (i0 := 5484 / 3125) (r1 := 266 / 3125) (i1 := 5484 / 3125) (r2 := -(13184 / 3125))
      (i2 := -(9984 / 3125)) (r3 := 13184 / 3125) (i3 := -(9984 / 3125))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨544 / 125, 12 / 5, vietaRoots (-(4 / 5)) 0 (-(1 / 5)) 0 (-(4 / 5)), hinj,
      hs.1, hs.2.1, hs.2.2, by intro i; fin_cases i <;> simp [vietaRoots, fin4, mkCplx],
      by rw [h2.1, h0.1]; norm_num, by rw [h0.1]; norm_num, by rw [h1.1]; norm_num,
      by rw [h1.1, h3.1]; norm_num, by rw [h2.2, h3.2], by rw [h3.2, h1.2]; norm_num,
      by rw [h0.2, h1.2], sse_of_vals h1.1 h1.2 h3.1 h3.2 (by norm_num) (by norm_num)⟩
  · have hinj : Function.Injective (vietaRoots (3 / 5) (1 / 5) 0 0 (-(2 / 5))) :=
      fin4_inj_cplx (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_im (by norm_num))
    have hs := vieta_real_imag_saddles (x := 104 / 125) (y := -(3 / 5)) hinj (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := eval_a4_vieta4 (x := 104 / 125) (y := -(3 / 5)) (a := 3 / 5)
      (br := 1 / 5) (bi := 0) (cr := 0) (ci := -(2 / 5)) (r0 := 0) (i0 := -(304 / 3125)) (r1 := 0)
      (i1 := -(572 / 3125)) (r2 := -(912 / 3125)) (i2 := 1563 / 3125) (r3 := 912 / 3125)
      (i3 := 1563 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨104 / 125, -(3 / 5), vietaRoots (3 / 5) (1 / 5) 0 0 (-(2 / 5)), by norm_num, hinj,
      hs.1, hs.2.1, hs.2.2, by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx],
      by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx], h0.1, h1.1,
      by rw [h2.1]; norm_num, by rw [h3.1]; norm_num, by rw [h1.2, h0.2]; norm_num,
      by rw [h0.2, h3.2]; norm_num, by rw [h2.2, h3.2],
      not_sse_of_im_ge h0.2 h3.2 (by norm_num), not_sse_of_im_ge h1.2 h3.2 (by norm_num)⟩
  · have hinj : Function.Injective (vietaRoots (-(2 / 5)) (4 / 5) 0 0 (3 / 5)) :=
      fin4_inj_cplx (mkCplx_ne_re (by norm_num)) (mkCplx_ne_im (by norm_num))
        (mkCplx_ne_im (by norm_num)) (mkCplx_ne_re (by norm_num))
        (mkCplx_ne_re (by norm_num)) (mkCplx_ne_im (by norm_num))
    have hs := vieta_real_imag_saddles (x := -(156 / 125)) (y := 2) hinj (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := eval_a4_vieta4 (x := -(156 / 125)) (y := 2) (a := -(2 / 5))
      (br := 4 / 5) (bi := 0) (cr := 0) (ci := 3 / 5) (r0 := 0) (i0 := 728 / 3125) (r1 := 0)
      (i1 := -(11304 / 3125)) (r2 := -(162 / 3125)) (i2 := 1538 / 3125) (r3 := 162 / 3125)
      (i3 := 1538 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨-(156 / 125), 2, vietaRoots (-(2 / 5)) (4 / 5) 0 0 (3 / 5), by norm_num, hinj,
      hs.1, hs.2.1, hs.2.2, by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx],
      by simp [vietaRoots, fin4, mkCplx], by simp [vietaRoots, fin4, mkCplx], h0.1, h1.1,
      by rw [h2.1]; norm_num, by rw [h3.1]; norm_num, by rw [h1.2, h0.2]; norm_num,
      by rw [h0.2, h3.2]; norm_num, by rw [h2.2, h3.2],
      not_sse_of_im_ge h0.2 h3.2 (by norm_num), not_sse_of_im_ge h1.2 h3.2 (by norm_num)⟩

end

end Papers.arxiv_2606_28271
