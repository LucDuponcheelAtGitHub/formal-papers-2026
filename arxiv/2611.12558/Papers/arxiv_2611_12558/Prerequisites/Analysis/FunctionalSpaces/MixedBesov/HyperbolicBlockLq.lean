/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic

import PaperLib.Analysis.Fourier.TorusLittlewoodPaley
import PaperLib.Analysis.FunctionSpace.MixedBesov.AnisotropicNikolskii
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Periodic Littlewood–Paley Hyperbolic-Block $L_q$ Estimates

This module defines the signed dyadic frequency segments `UnitAddTorus.dyadicIntSegment`, the
corresponding coordinate boxes `UnitAddTorus.dyadicIntBox`, and the trigonometric projection blocks
`UnitAddTorus.dyadicBlockSum` on `UnitAddTorus (Fin d)`, proves Temlyakov's Littlewood–Paley
hyperbolic-block $L_q$ inequality (Temlyakov 1993, Ch. 2, Lemma 2.1), derives its finitary
trigonometric-polynomial corollary, and records the constant-function, zero-dimensional, and
reverse-exponent ($q < p$) boundary results.

## Main declarations

* `UnitAddTorus.dyadicIntSegment`, `UnitAddTorus.dyadicIntBox`, `UnitAddTorus.dyadicBlockSum`:
  signed dyadic segmentation of `ℤ^d` and the corresponding Fourier block projection.
* `UnitAddTorus.temlyakov_eLpNorm_le_dyadicBlockSum`: Temlyakov's (1993, Ch. 2, Lem. 2.1)
  Littlewood–Paley $L_q(\mathbb{T}^d)$ estimate for $1 < p < q < \infty$.
* `UnitAddTorus.temlyakov_trigPoly_eLpNorm_le`: finitary version for functions supported in
  finitely many dyadic boxes.
* `UnitAddTorus.dyadicBlockSum_const`, `UnitAddTorus.eLpNorm_dimZero_eq_dyadicBlockSum`,
  `UnitAddTorus.not_temlyakov_le_of_q_lt_p`: constant-function, `d = 0`, and `q < p` results.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace UnitAddTorus

/-! ### 1. Signed Dyadic Frequency Segments and Hyperbolic Blocks -/

/-- The signed dyadic integer segment `I_n ⊂ ℤ`: `I_0 = {0}`, `I_n = [2^(n-1), 2^n)` for `n ≥ 1`,
and `I_n = -I_{-n}` for `n < 0`. -/
def dyadicIntSegment (n : ℤ) : Finset ℤ :=
  if n = 0 then {0}
  else if 0 < n then Finset.Ico ((2 : ℤ) ^ (n.toNat - 1)) ((2 : ℤ) ^ n.toNat)
  else (Finset.Ico ((2 : ℤ) ^ ((-n).toNat - 1)) ((2 : ℤ) ^ (-n).toNat)).image Neg.neg

/-- Definitional unfolding of `UnitAddTorus.dyadicIntSegment`. -/
theorem dyadicIntSegment_def (n : ℤ) :
    dyadicIntSegment n =
      if n = 0 then {0}
      else if 0 < n then Finset.Ico ((2 : ℤ) ^ (n.toNat - 1)) ((2 : ℤ) ^ n.toNat)
      else (Finset.Ico ((2 : ℤ) ^ ((-n).toNat - 1)) ((2 : ℤ) ^ (-n).toNat)).image Neg.neg := (rfl)

@[simp] theorem dyadicIntSegment_zero : dyadicIntSegment 0 = {0} := by
  simp [dyadicIntSegment_def]

theorem dyadicIntSegment_neg (n : ℤ) :
    dyadicIntSegment (-n) = (dyadicIntSegment n).image Neg.neg := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hpos : 0 < -n := neg_pos.mpr hn
    have hne : -n ≠ 0 := hpos.ne'
    simp only [dyadicIntSegment_def, hne, ↓reduceIte, hpos, hn.ne, hn.not_gt]
    ext k
    simp only [Finset.mem_image]
    constructor
    · intro hk
      exact ⟨-k, ⟨k, hk, rfl⟩, neg_neg k⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
  · simp
  · have hneg : -n < 0 := neg_neg_of_pos hn
    simp only [dyadicIntSegment_def, hneg.ne, ↓reduceIte, hneg.not_gt, hn.ne', hn, neg_neg]

/-- Signed dyadic frequency box `I_j = ∏ i, I_{j_i} ⊂ ℤ^d` for `j : Fin d → ℤ`. -/
def dyadicIntBox {d : ℕ} (j : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ dyadicIntSegment (j i)

/-- Definitional unfolding of `UnitAddTorus.dyadicIntBox`. -/
theorem dyadicIntBox_def {d : ℕ} (j : Fin d → ℤ) :
    dyadicIntBox j = Fintype.piFinset fun i ↦ dyadicIntSegment (j i) := (rfl)

@[simp] theorem mem_dyadicIntBox {d : ℕ} {j k : Fin d → ℤ} :
    k ∈ dyadicIntBox j ↔ ∀ i : Fin d, k i ∈ dyadicIntSegment (j i) := by
  simp [dyadicIntBox_def]

/-- The Fourier partial sum of `f : UnitAddTorus (Fin d) → ℂ` on the signed dyadic box
`dyadicIntBox j`. -/
def dyadicBlockSum {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) (j : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ dyadicIntBox j, mFourierCoeff f k * mFourier k x

/-- Definitional unfolding of `UnitAddTorus.dyadicBlockSum`. -/
theorem dyadicBlockSum_def {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) (j : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    dyadicBlockSum f j x = ∑ k ∈ dyadicIntBox j, mFourierCoeff f k * mFourier k x := (rfl)

/-- The `ℓ¹` norm `∑ i, |j i|` of a dyadic multi-index `j : Fin d → ℤ`. -/
def dyadicIndexNorm {d : ℕ} (j : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (j i).natAbs

/-- Definitional unfolding of `UnitAddTorus.dyadicIndexNorm`. -/
theorem dyadicIndexNorm_def {d : ℕ} (j : Fin d → ℤ) :
    dyadicIndexNorm j = ∑ i : Fin d, (j i).natAbs := (rfl)

/-! ### 2. Temlyakov's Hyperbolic-Block $L_q$ Estimate and Corollary -/

private lemma dyadicIntSegment_eq_signedSegIcc (n : ℤ) : dyadicIntSegment n = signedSegIcc n := by
  ext k
  rw [dyadicIntSegment_def, mem_signedSegIcc, signedSegLo_def, signedSegHi_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp; omega
  · rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have hnlt : ¬ 0 < n := not_lt.mpr hneg.le
      simp only [hn0, ↓reduceIte, hnlt, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; omega
      · intro ⟨hk1, hk2⟩; exact ⟨-k, ⟨by omega, by omega⟩, neg_neg k⟩
    · simp only [hn0, ↓reduceIte, hpos, Finset.mem_Ico]; omega

private lemma mem_dyadicIntSegment_Icc_bound {n k : ℤ} (hk : k ∈ dyadicIntSegment n) :
    k ∈ Finset.Icc (-((2 ^ n.natAbs - 1 : ℕ) : ℤ)) ((2 ^ n.natAbs - 1 : ℕ) : ℤ) := by
  rw [Finset.mem_Icc]
  rw [dyadicIntSegment_def] at hk
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hk; simp [hk]
  · have hpow_z : ((2 ^ n.natAbs - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n.natAbs - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have hnlt : ¬ 0 < n := not_lt.mpr hneg.le
      simp only [hn0, ↓reduceIte, hnlt, Finset.mem_image, Finset.mem_Ico] at hk
      rcases hk with ⟨a, ⟨ha1, ha2⟩, rfl⟩
      have hnt : (-n).toNat = n.natAbs := by omega
      rw [hnt] at ha1 ha2
      have ha1_nn : (0 : ℤ) ≤ a := le_trans (by positivity) ha1
      omega
    · simp only [hn0, ↓reduceIte, hpos, Finset.mem_Ico] at hk
      have hnt : n.toNat = n.natAbs := by omega
      rw [hnt] at hk
      have hpow1_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (n.natAbs - 1) := by positivity
      omega

private lemma mem_Icc_two_pow_sub_one_iff_exists_dyadicIntSegment (N : ℕ) (k : ℤ) :
    k ∈ Finset.Icc (-((2 ^ N - 1 : ℕ) : ℤ)) ((2 ^ N - 1 : ℕ) : ℤ) ↔
      ∃ n ∈ Finset.Icc (-(N : ℤ)) N, k ∈ dyadicIntSegment n := by
  have hpow_z : ((2 ^ N - 1 : ℕ) : ℤ) = (2 : ℤ) ^ N - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  constructor
  · intro hk
    rw [Finset.mem_Icc, hpow_z] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
    · have hkne : k.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hk0
      set m : ℕ := Nat.log 2 k.natAbs + 1
      have hlo : 2 ^ (m - 1) ≤ k.natAbs := by
        simpa [m] using Nat.pow_log_le_self 2 hkne
      have hhi : k.natAbs < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two k.natAbs
      have hkab : k.natAbs < 2 ^ N := by
        have h1 : (k.natAbs : ℤ) ≤ (2 : ℤ) ^ N - 1 := by omega
        exact_mod_cast (by linarith : (k.natAbs : ℤ) < (2 : ℤ) ^ N)
      have hm_le : m ≤ N := by
        have hlt : 2 ^ (m - 1) < 2 ^ N := lt_of_le_of_lt hlo hkab
        have hmn : m - 1 < N := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
        omega
      rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
      · refine ⟨-(m : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [dyadicIntSegment_def]
        have hne : -(m : ℤ) ≠ 0 := by omega
        have hnlt : ¬ (0 : ℤ) < -(m : ℤ) := by omega
        rw [ite_eq_right hne, ite_eq_right hnlt, Finset.mem_image]
        refine ⟨(k.natAbs : ℤ), Finset.mem_Ico.2 ⟨?_, ?_⟩, by omega⟩
        · have hnt : (-(-(m : ℤ))).toNat = m := by omega
          rw [hnt]; exact_mod_cast hlo
        · have hnt : (-(-(m : ℤ))).toNat = m := by omega
          rw [hnt]; exact_mod_cast hhi
      · refine ⟨(m : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [dyadicIntSegment_def]
        have hne : (m : ℤ) ≠ 0 := by omega
        have hpos : (0 : ℤ) < m := by omega
        rw [ite_eq_right hne, ite_eq_left hpos, Finset.mem_Ico]
        have hnt : (m : ℤ).toNat = m := Int.toNat_natCast m
        rw [hnt]
        have hkz : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hkpos.le
        rw [← hkz]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rintro ⟨n, hn, hkn⟩
    rw [Finset.mem_Icc] at hn
    have hnat : n.natAbs ≤ N := by omega
    have hpow : 2 ^ n.natAbs - 1 ≤ 2 ^ N - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hnat) 1
    have hbd := mem_dyadicIntSegment_Icc_bound hkn
    rw [Finset.mem_Icc] at hbd ⊢
    have hpow_le : ((2 ^ n.natAbs - 1 : ℕ) : ℤ) ≤ ((2 ^ N - 1 : ℕ) : ℤ) := by exact_mod_cast hpow
    omega

private lemma sum_dyadicBlockSum_eq_rectBoxSum {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N), dyadicBlockSum f j x =
      rectBoxSum (fun _ ↦ 2 ^ N - 1) f x := by
  classical
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N)
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint dyadicIntBox := by
    intro j₁ _ j₂ _ hne
    change Disjoint (dyadicIntBox j₁) (dyadicIntBox j₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    apply hne; ext i; by_contra hnei
    have hd := disjoint_signedSegIcc hnei
    rw [← dyadicIntSegment_eq_signedSegIcc, ← dyadicIntSegment_eq_signedSegIcc] at hd
    exact Finset.disjoint_left.1 hd ((mem_dyadicIntBox.1 hk₁) i) ((mem_dyadicIntBox.1 hk₂) i)
  have hunion : S.biUnion dyadicIntBox =
      Fintype.piFinset (fun _ : Fin d ↦
        Finset.Icc (-((2 ^ N - 1 : ℕ) : ℤ)) ((2 ^ N - 1 : ℕ) : ℤ)) := by
    ext k
    simp only [Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_Icc, mem_dyadicIntBox, S]
    constructor
    · rintro ⟨j, hj, hkj⟩ i
      have hmem := (mem_Icc_two_pow_sub_one_iff_exists_dyadicIntSegment N (k i)).2
        ⟨j i, Finset.mem_Icc.2 (hj i), hkj i⟩
      exact Finset.mem_Icc.1 hmem
    · intro hk
      choose j hj_mem hk_mem using fun i : Fin d ↦
        (mem_Icc_two_pow_sub_one_iff_exists_dyadicIntSegment N (k i)).1
          (Finset.mem_Icc.2 (hk i))
      exact ⟨j, fun i ↦ Finset.mem_Icc.1 (hj_mem i), hk_mem⟩
  simp_rw [dyadicBlockSum_def]
  rw [← Finset.sum_biUnion hdisj, hunion, rectBoxSum_apply]

/-- **Temlyakov's Littlewood–Paley hyperbolic-block $L_q$ estimate** (V. N. Temlyakov,
*Approximation of Periodic Functions*, Nova Sci. Publ., New York, 1993, Ch. 2, Lemma 2.1):
for every dimension `d : ℕ` and exponents `1 < p < q < ∞`, there exists `C : ℝ≥0∞` (`0 < C`,
`C ≠ ⊤`, depending only on `d, p, q`) such that for every `f ∈ L^p(𝕋^d)`,
`‖f‖_{L^q} ≤ C * (∑_{j ∈ ℤ^d} ‖f_{I_j}‖_{L^p}^q * 2^{‖j‖₁ (q/p - 1)})^{1/q}`.
Stated in `ℝ≥0∞` so divergent right-hand series evaluate to `⊤` rather than `0`. -/
theorem temlyakov_eLpNorm_le_dyadicBlockSum (d : ℕ) {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ f : UnitAddTorus (Fin d) → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm f (ENNReal.ofReal q) volume ≤
          C * (∑' j : Fin d → ℤ,
            (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)))) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans hpq
  have hq_enn : 1 < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hq0]; exact hp.trans hpq
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_enn_gt1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hp0]; exact hp
  have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_enn_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_enn_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_vectorTrigPoly_dyadicBox_le.{0} d hq_enn hq_top
  obtain ⟨C₂, hC₂_pos, hC₂_top, hC₂⟩ := eLpNorm_dyadicBlockSquareSum_le_weightedSum (d := d) hp hpq
  refine ⟨(C₁ : ℝ≥0∞) * C₂,
    ENNReal.mul_pos (ENNReal.coe_pos.2 hC₁_pos).ne' hC₂_pos.ne',
    ENNReal.mul_ne_top ENNReal.coe_ne_top hC₂_top, fun f hf ↦ ?_⟩
  set R : ℝ≥0∞ := (C₁ : ℝ≥0∞) * C₂ * (∑' j : Fin d → ℤ,
    (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
      ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)))) ^ (1 / q)
  let g (N : ℕ) : UnitAddTorus (Fin d) → ℂ := rectBoxSum (fun _ ↦ 2 ^ N - 1) f
  have hbox_lp : ∀ j k : Fin d → ℤ, k ∈ dyadicIntBox j ↔ ∀ i, k i ∈ signedSegIcc (j i) :=
    fun j k ↦ by simp [mem_dyadicIntBox, dyadicIntSegment_eq_signedSegIcc]
  have hbox_nik (S : Finset (Fin d → ℤ)) :
      ∀ j ∈ S, ∀ i : Fin d, ∃ (a : ℤ) (N : ℕ), N + 1 ≤ 2 ^ (j i).natAbs ∧
        ∀ k ∈ dyadicIntBox j, k i ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)) := fun j _ i ↦ by
    refine ⟨0, 2 ^ (j i).natAbs - 1, ?_, fun k hk ↦ ?_⟩
    · have h1 : 1 ≤ 2 ^ (j i).natAbs := Nat.one_le_two_pow; omega
    · simpa only [zero_sub, zero_add] using
        mem_dyadicIntSegment_Icc_bound ((mem_dyadicIntBox.1 hk) i)
  have hblk_vec (j : Fin d → ℤ) :
      dyadicBlockSum f j = vectorTrigPoly (dyadicIntBox j) (mFourierCoeff f) := by
    ext x; simp [dyadicBlockSum_def, vectorTrigPoly_apply, mul_comm]
  have hblk_tor (j : Fin d → ℤ) :
      dyadicBlockSum f j = torusTrigPoly (dyadicIntBox j) (mFourierCoeff f) := by
    ext x; simp [dyadicBlockSum_def, torusTrigPoly_apply]
  have hg_bound (N : ℕ) : eLpNorm (g N) (ENNReal.ofReal q) volume ≤ R := by
    let S_N : Finset (Fin d → ℤ) :=
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N)
    have hg_eq : g N = fun x ↦ ∑ j ∈ S_N, dyadicBlockSum f j x :=
      funext fun x ↦ (sum_dyadicBlockSum_eq_rectBoxSum N f x).symm
    have h1 := hC₁ (H := ℂ) S_N dyadicIntBox hbox_lp (mFourierCoeff f)
    have h2 := hC₂ S_N dyadicIntBox (hbox_nik S_N) (mFourierCoeff f)
    simp_rw [← hblk_vec] at h1
    simp_rw [← hblk_tor] at h2
    have hsum_le : (∑ j ∈ S_N, (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
        ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)))) ≤
        ∑' j : Fin d → ℤ, (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
          ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1))) := by
      have hcast (j : Fin d → ℤ) :
          (∑ i : Fin d, ((j i).natAbs : ℝ)) = (dyadicIndexNorm j : ℝ) := by
        rw [dyadicIndexNorm_def, Nat.cast_sum]
      simp_rw [hcast]
      exact sum_le_tsum S_N
    rw [hg_eq]
    calc eLpNorm (fun x ↦ ∑ j ∈ S_N, dyadicBlockSum f j x) (ENNReal.ofReal q) volume
        ≤ (C₁ : ℝ≥0∞) * eLpNorm (fun x ↦
            √(∑ j ∈ S_N, ‖dyadicBlockSum f j x‖ ^ 2)) (ENNReal.ofReal q) volume := h1
      _ ≤ (C₁ : ℝ≥0∞) * (C₂ * (∑ j ∈ S_N,
            (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)))) ^
            (1 / q)) := mul_le_mul_right h2 _
      _ = ((C₁ : ℝ≥0∞) * C₂) * (∑ j ∈ S_N,
            (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
              ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (q / p - 1)))) ^
            (1 / q) := (mul_assoc _ _ _).symm
      _ ≤ R := mul_le_mul_right (ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq0.le)) _
  have htend := tendsto_eLpNorm_rectBoxSum hp_enn_gt1 hp_enn_top hf
  have hpow_tendsto : Filter.Tendsto (fun N : ℕ ↦ 2 ^ N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun N hN ↦ by
      have := Nat.lt_two_pow_self (n := N); omega⟩
  have htend_g : Filter.Tendsto
      (fun N : ℕ ↦ eLpNorm (fun x ↦ g N x - f x) (ENNReal.ofReal p) volume)
      Filter.atTop (𝓝 0) := htend.comp hpow_tendsto
  have hmeas_in : TendstoInMeasure volume g Filter.atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp_enn_ne0 htend_g
  obtain ⟨ns, -, hns_ae⟩ := hmeas_in.exists_seq_tendsto_ae
  have hlim_ae : ∀ᵐ x ∂volume,
      ‖f x‖ₑ ^ q = Filter.liminf (fun m : ℕ ↦ ‖g (ns m) x‖ₑ ^ q) Filter.atTop := by
    filter_upwards [hns_ae] with x hx
    exact ((ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp
      (continuous_eNorm.continuousAt.tendsto.comp hx)).liminf_eq.symm
  have hfatou : ∫⁻ x : UnitAddTorus (Fin d), ‖f x‖ₑ ^ q ≤
      Filter.liminf (fun m : ℕ ↦ ∫⁻ x : UnitAddTorus (Fin d), ‖g (ns m) x‖ₑ ^ q)
        Filter.atTop := by
    rw [lintegral_congr_ae hlim_ae]
    exact lintegral_liminf_le' fun m ↦
      (continuous_rectBoxSum (fun _ ↦ 2 ^ ns m - 1) f).aestronglyMeasurable.eNorm.pow_const q
  have hterm_le (m : ℕ) :
      ∫⁻ x : UnitAddTorus (Fin d), ‖g (ns m) x‖ₑ ^ q ≤ R ^ q := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) hq_enn_ne0 hq_top
      (continuous_rectBoxSum (fun _ ↦ 2 ^ ns m - 1) f).aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hq0.le] at he
    have hpow := ENNReal.rpow_le_rpow (hg_bound (ns m)) hq0.le
    rw [he, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hliminf_le :
      Filter.liminf (fun m : ℕ ↦ ∫⁻ x : UnitAddTorus (Fin d), ‖g (ns m) x‖ₑ ^ q) Filter.atTop ≤
        R ^ q :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hterm_le)
  have hf_int : ∫⁻ x : UnitAddTorus (Fin d), ‖f x‖ₑ ^ q ≤ R ^ q := hfatou.trans hliminf_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn_ne0 hq_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x : UnitAddTorus (Fin d), ‖f x‖ₑ ^ q) ^ (1 / q)
      ≤ (R ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hf_int (one_div_nonneg.mpr hq0.le)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Finitary version of Temlyakov's block bound when only finitely many dyadic blocks of `f` are
nonzero. -/
theorem temlyakov_trigPoly_eLpNorm_le (d : ℕ) {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ),
        MemLp f (ENNReal.ofReal p) volume →
        (∀ j : Fin d → ℤ, j ∉ S → dyadicBlockSum f j = 0) →
        (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤
          C * (∑ j ∈ S,
            (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume).toReal ^ q *
              (2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1))) ^ (1 / q) := by
  obtain ⟨C, hC0, hCtop, hTem⟩ := temlyakov_eLpNorm_le_dyadicBlockSum d hp hpq
  have hq0 : 0 < q := (lt_trans zero_lt_one hp).trans hpq
  refine ⟨C.toReal, ENNReal.toReal_pos hC0.ne' hCtop, fun S f hf hsupp ↦ ?_⟩
  have htsum :
      (∑' j : Fin d → ℤ,
        (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
          ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)))) =
      ENNReal.ofReal (∑ j ∈ S,
        (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume).toReal ^ q *
          (2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1))) := by
    rw [tsum_eq_sum (s := S) fun j hj ↦ by simp [hsupp j hj, ENNReal.zero_rpow_of_pos hq0]]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcont : Continuous (dyadicBlockSum f j) := by
        unfold dyadicBlockSum
        fun_prop
      have hmem : MemLp (dyadicBlockSum f j) (ENNReal.ofReal p) volume :=
        (memLp_const ‖(⟨dyadicBlockSum f j, hcont⟩ : C(UnitAddTorus (Fin d), ℂ))‖).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦
            (⟨dyadicBlockSum f j, hcont⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm x)
      have he_eq : eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume =
          ENNReal.ofReal (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume).toReal :=
        (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
      conv_lhs =>
        rw [he_eq, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    · intro j _
      exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg zero_le_two _)
  have hle := hTem f hf
  rw [htsum] at hle
  have hrhs_nn : 0 ≤ (∑ j ∈ S,
      (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume).toReal ^ q *
        (2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1))) ^ (1 / q) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg zero_le_two _)) _
  have hsum_nn : 0 ≤ ∑ j ∈ S,
      (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume).toReal ^ q *
        (2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg zero_le_two _)
  rw [ENNReal.ofReal_rpow_of_nonneg hsum_nn (one_div_nonneg.mpr hq0.le)] at hle
  have hC_eq : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCtop).symm
  rw [hC_eq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hle
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg hrhs_nn) hle

/-! ### 3. Base Cases and Sharpness of the Exponent Condition -/

/-- For a constant function, every nonzero dyadic block vanishes and the `0`-block reproduces the
constant. -/
theorem dyadicBlockSum_const {d : ℕ} (c : ℂ) (j : Fin d → ℤ) :
    dyadicBlockSum (fun _ : UnitAddTorus (Fin d) ↦ c) j =
      if j = 0 then (fun _ : UnitAddTorus (Fin d) ↦ c) else 0 := by
  have hfc (k : Fin d → ℤ) :
      mFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ c) k = if k = 0 then c else 0 := by
    have hfun : (fun _ : UnitAddTorus (Fin d) ↦ c) = c • ⇑(mFourier (0 : Fin d → ℤ)) := by
      ext x; simp [mFourier_zero]
    rw [hfun, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  split_ifs with hj
  · subst hj
    ext x
    have hbox0 : dyadicIntBox (0 : Fin d → ℤ) = {0} := by
      ext k
      simp [mem_dyadicIntBox, funext_iff]
    simp [dyadicBlockSum_def, hbox0, hfc, mFourier_zero]
  · ext x
    have h0not : (0 : Fin d → ℤ) ∉ dyadicIntBox j := by
      intro h0
      rw [mem_dyadicIntBox] at h0
      apply hj
      ext i
      have hi : (0 : ℤ) ∈ dyadicIntSegment (j i) := h0 i
      by_contra hji
      have hji' : j i ≠ 0 := fun h ↦ hji (by simpa using h)
      rw [dyadicIntSegment_def, ite_eq_right hji'] at hi
      split_ifs at hi with hpos
      · rw [Finset.mem_Ico] at hi
        have hpos2 : (0 : ℤ) < 2 ^ ((j i).toNat - 1) := by positivity
        omega
      · rw [Finset.mem_image] at hi
        rcases hi with ⟨a, ha, ha0⟩
        rw [Finset.mem_Ico] at ha
        have hpos2 : (0 : ℤ) < 2 ^ ((-j i).toNat - 1) := by positivity
        omega
    rw [dyadicBlockSum_def, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ h0not (h ▸ hk)
    simp [hfc k, hk0]

/-- In dimension zero, the `L^q` norm equals the weighted dyadic block sum with constant `1` for
all `0 < p, q`. -/
theorem eLpNorm_dimZero_eq_dyadicBlockSum {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (f : UnitAddTorus (Fin 0) → ℂ) :
    eLpNorm f (ENNReal.ofReal q) volume =
      (∑' j : Fin 0 → ℤ,
        (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
          ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)))) ^ (1 / q) := by
  have huniq : (∑' j : Fin 0 → ℤ,
      (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal p) volume) ^ q *
        ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (q / p - 1)))) =
      (eLpNorm (dyadicBlockSum f 0) (ENNReal.ofReal p) volume) ^ q *
        ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm (0 : Fin 0 → ℤ) : ℝ) * (q / p - 1))) :=
    tsum_eq_single (0 : Fin 0 → ℤ) fun j hj ↦ absurd (Subsingleton.elim j 0) hj
  have hnorm0 : dyadicIndexNorm (0 : Fin 0 → ℤ) = 0 := by simp [dyadicIndexNorm]
  rw [huniq, hnorm0, Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  let x0 : UnitAddTorus (Fin 0) := 0
  have hf_const : f = fun _ : UnitAddTorus (Fin 0) ↦ f x0 :=
    funext fun x ↦ congrArg f (Subsingleton.elim x x0)
  have hblk_const : dyadicBlockSum f 0 = fun _ : UnitAddTorus (Fin 0) ↦ f x0 := by
    rw [hf_const, dyadicBlockSum_const, ite_eq_left rfl]
  rw [hblk_const, hf_const,
    eLpNorm_const' (f x0) (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
    eLpNorm_const' (f x0) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
  simp [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, measure_univ]

/-- Sharpness of the condition `p < q`: for `d = 1`, `p = 2`, `q = 1`, no finite constant `C > 0`
satisfies Temlyakov's inequality. For any `C > 0`, a single character `mFourier k` in a high
dyadic block (`‖j‖₁ = n`) has `L^1` and `L^2` norm `1`, while the block weight `2^{n (1/2 - 1)}`
decays as `2^{-n/2}`, making `C * 2^{-n/2} < 1` for sufficiently large `n`. -/
theorem not_temlyakov_le_of_q_lt_p {C : ℝ} (hC : 0 < C) :
    ∃ f : UnitAddTorus (Fin 1) → ℂ,
      MemLp f (ENNReal.ofReal 2) volume ∧
        ENNReal.ofReal C * (∑' j : Fin 1 → ℤ,
          (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal 2) volume) ^ (1 : ℝ) *
            ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (1 / 2 - 1)))) ^ (1 / (1 : ℝ)) <
          eLpNorm f (ENNReal.ofReal 1) volume := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let n : ℕ := 2 * (m + 1)
  have hn1 : 1 ≤ n := by omega
  let k0 : Fin 1 → ℤ := fun _ ↦ (2 ^ (n - 1) : ℕ)
  let f : UnitAddTorus (Fin 1) → ℂ := mFourier k0
  have hf_mem : MemLp f (ENNReal.ofReal 2) volume :=
    (memLp_const ‖mFourier k0‖).mono' (mFourier k0).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (mFourier k0).norm_coe_le_norm x)
  refine ⟨f, hf_mem, ?_⟩
  have hnorm_pt (x : UnitAddTorus (Fin 1)) : ‖f x‖ = 1 := by
    simp [f, mFourier, fourier_apply, Circle.norm_coe]
  have h_eLp_mFourier (p : ℝ) (hp : 0 < p) : eLpNorm f (ENNReal.ofReal p) volume = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (mFourier k0).continuous.aestronglyMeasurable]
    have hpt :
        (fun x : UnitAddTorus (Fin 1) ↦ ‖(mFourier k0) x‖ₑ ^ (ENNReal.ofReal p).toReal) =
          fun _ ↦ 1 := by
      ext x
      rw [← ofReal_norm]
      change ENNReal.ofReal ‖f x‖ ^ (ENNReal.ofReal p).toReal = 1
      rw [hnorm_pt x, ENNReal.ofReal_one, ENNReal.one_rpow]
    simp [hpt, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hLHS : eLpNorm f (ENNReal.ofReal 1) volume = 1 := h_eLp_mFourier 1 one_pos
  let j0 : Fin 1 → ℤ := fun _ ↦ (n : ℤ)
  have hk0_mem : k0 ∈ dyadicIntBox j0 := by
    rw [mem_dyadicIntBox]
    intro i
    fin_cases i
    simp only [j0, k0, dyadicIntSegment_def]
    have hne : (n : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℤ) < n := by omega
    rw [ite_eq_right hne, ite_eq_left hpos, Finset.mem_Ico]
    have hnat : (n : ℤ).toNat = n := Int.toNat_natCast n
    rw [hnat]
    constructor
    · norm_cast
    · norm_cast; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have hfc (k : Fin 1 → ℤ) : mFourierCoeff f k = if k = k0 then 1 else 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases hk : k = k0
    · subst hk; simp
    · simp [hk]
  have hblk_ne (j : Fin 1 → ℤ) (hj : j ≠ j0) : dyadicBlockSum f j = 0 := by
    ext x
    rw [dyadicBlockSum_def, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases hkk0 : k = k0
    · subst hkk0
      exfalso
      apply hj
      ext i
      fin_cases i
      dsimp
      rw [mem_dyadicIntBox] at hk
      have h1 := hk 0
      have h2 := hk0_mem
      rw [mem_dyadicIntBox] at h2
      have h20 := h2 0
      by_contra hne_ji
      have hk0_pos : (0 : ℤ) < k0 0 := by simp [k0]
      rcases lt_trichotomy (j 0) 0 with hneg | hzero | hpos
      · rw [dyadicIntSegment_def, ite_eq_right hneg.ne, ite_eq_right hneg.not_gt,
          Finset.mem_image] at h1
        rcases h1 with ⟨a, ha, haeq⟩
        rw [Finset.mem_Ico] at ha
        have h2p : (0 : ℤ) < 2 ^ ((-j 0).toNat - 1) := by positivity
        omega
      · rw [hzero, dyadicIntSegment_zero, Finset.mem_singleton] at h1
        omega
      · rw [dyadicIntSegment_def, ite_eq_right hpos.ne', ite_eq_left hpos,
          Finset.mem_Ico] at h1
        have hj0_pos : (0 : ℤ) < j0 0 := by simp only [j0]; exact_mod_cast hn1
        rw [dyadicIntSegment_def, ite_eq_right hj0_pos.ne', ite_eq_left hj0_pos,
          Finset.mem_Ico] at h20
        have hm1 : (j 0).toNat ≠ (j0 0).toNat := fun heq ↦ by
          apply hne_ji
          have : ((j 0).toNat : ℤ) = ((j0 0).toNat : ℤ) := congrArg Nat.cast heq
          rwa [Int.toNat_of_nonneg hpos.le, Int.toNat_of_nonneg hj0_pos.le] at this
        rcases lt_or_gt_of_ne hm1 with hlt | hgt
        · have hle : (2 : ℤ) ^ (j 0).toNat ≤ 2 ^ ((j0 0).toNat - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega
        · have hle : (2 : ℤ) ^ (j0 0).toNat ≤ 2 ^ ((j 0).toNat - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega
    · simp [hfc k, hkk0]
  have hblk_j0 : dyadicBlockSum f j0 = f := by
    ext x
    rw [dyadicBlockSum_def, Finset.sum_eq_single k0]
    · simp [hfc, f]
    · intro k _ hne; simp [hfc k, hne]
    · intro hnot; exact absurd hk0_mem hnot
  have hRHS_eq :
      (∑' j : Fin 1 → ℤ,
        (eLpNorm (dyadicBlockSum f j) (ENNReal.ofReal 2) volume) ^ (1 : ℝ) *
          ENNReal.ofReal ((2 : ℝ) ^ ((dyadicIndexNorm j : ℝ) * (1 / 2 - 1)))) ^ (1 / (1 : ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * (-(1 / 2 : ℝ)))) := by
    rw [tsum_eq_single j0 fun j hj ↦ by simp [hblk_ne j hj]]
    have hnorm2 : eLpNorm (dyadicBlockSum f j0) (ENNReal.ofReal 2) volume = 1 := by
      rw [hblk_j0]; exact h_eLp_mFourier 2 two_pos
    have hidx : dyadicIndexNorm j0 = n := by
      simp [dyadicIndexNorm_def, j0]
    rw [hnorm2, hidx]
    norm_num
  rw [hLHS, hRHS_eq, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff
    zero_lt_one]
  have h2m : (2 * C) < (2 : ℝ) ^ (m + 1) := by
    have hnat : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have hm1 : 2 * C < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hm1.trans (by exact_mod_cast hnat)
  have hpow_eq : (2 : ℝ) ^ ((n : ℝ) * (-(1 / 2 : ℝ))) = ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [show (n : ℝ) * (-(1 / 2 : ℝ)) = -((m + 1 : ℕ) : ℝ) by
      simp only [n]; push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [hpow_eq, mul_inv_lt_iff₀ (by positivity)]
  linarith

end UnitAddTorus
