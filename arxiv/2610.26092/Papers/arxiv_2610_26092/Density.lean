module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26092.ConeBaseDensity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Section 3: Euclidean and Projective Zariski Density of Rational Points on $X_m$ ($m \ge 4$)

This module proves that the $\mathbb{Q}$-points of the projective affine-orbit variety $X_m$ are
dense in $X_m(\mathbb{R})$ in both the Euclidean topology and
`Projectivization.projZariskiTopology` for all $m \ge 4$ (Footnote 5 and lines 275–277, 298–302,
318–323 of Ben Gripaios, *Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem*,
`arXiv:2610.26092v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.26092».dense_ratPoints_affineOrbitPointSet_euclidean`,
  `Papers.«arxiv-2610.26092».dense_subtype_ratPoints_affineOrbitPointSet_euclidean`: Euclidean
  density of $X_m(\mathbb{Q})$ in $X_m(\mathbb{R})$ for $m \ge 4$.
* `Papers.«arxiv-2610.26092».dense_ratPoints_affineOrbitPointSet_projZariski`,
  `Papers.«arxiv-2610.26092».dense_subtype_ratPoints_affineOrbitPointSet_projZariski`: projective
  Zariski density of $X_m(\mathbb{Q})$ in $X_m(\mathbb{R})$ for $m \ge 4$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), Footnote 5
  (line 246) and lines 275–277, 298–302, 318–323.
-/

public section

namespace Papers.arxiv_2610_26092

open MvPolynomial AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

section AffineOrbitDensity

private theorem abs_sub_add_lt {a b c d ε₁ ε₂ ε : ℝ} (h1 : |a - c| < ε₁) (h2 : |b - d| < ε₂)
    (hle : ε₁ + ε₂ ≤ ε) : |(a + b) - (c + d)| < ε := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]; linarith [abs_add_le (a - c) (b - d)]

private theorem abs_sub_sub_lt {a b c d ε₁ ε₂ ε : ℝ} (h1 : |a - c| < ε₁) (h2 : |b - d| < ε₂)
    (hle : ε₁ + ε₂ ≤ ε) : |(a - b) - (c - d)| < ε := by
  rw [show (a - b) - (c - d) = (a - c) + (-(b - d)) by ring]
  linarith [abs_add_le (a - c) (-(b - d)), abs_neg (b - d)]

private theorem abs_avg_add_lt {a b c d ε : ℝ} (h1 : |a - c| < ε) (h2 : |b - d| < ε) :
    |(a + b) / 2 - (c + d) / 2| < ε := by
  rw [show (a + b) / 2 - (c + d) / 2 = ((a - c) + (b - d)) / 2 by ring, abs_div,
    show |(2 : ℝ)| = 2 by norm_num, div_lt_iff₀ (by norm_num)]
  linarith [abs_add_le (a - c) (b - d)]

private theorem abs_avg_sub_lt {a b c d ε : ℝ} (h1 : |a - c| < ε) (h2 : |b - d| < ε) :
    |(a - b) / 2 - (c - d) / 2| < ε := by
  rw [show (a - b) / 2 - (c - d) / 2 = ((a - c) + (-(b - d))) / 2 by ring, abs_div,
    show |(2 : ℝ)| = 2 by norm_num, div_lt_iff₀ (by norm_num)]
  linarith [abs_add_le (a - c) (-(b - d)), abs_neg (b - d)]

private theorem continuous_sectionU (m : ℕ) : Continuous (fun v : Fin m → ℝ ↦ sectionU v) :=
  continuous_pi fun i ↦ by
    simpa only [← eval_sectionLinearPoly] using
      MvPolynomial.continuous_eval (p := sectionLinearPoly ℝ m i)

private theorem sectionU_ratCast {m : ℕ} (hm : 1 ≤ m) (q : Fin m → ℚ) (i : Fin m) :
    ((sectionU q i : ℚ) : ℝ) = sectionU (fun j ↦ (q j : ℝ)) i := by
  let qR : Fin m → ℝ := fun j ↦ (q j : ℝ)
  have hconst : ∀ n (hn : n < m), ((sectionU q ⟨n, hn⟩ : ℚ) : ℝ) - sectionU qR ⟨n, hn⟩ =
      ((sectionU q ⟨0, hm⟩ : ℚ) : ℝ) - sectionU qR ⟨0, hm⟩ := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; have hq := congrArg (Rat.cast : ℚ → ℝ) (sectionU_succ_sub hk q)
      simp only [Rat.cast_sub, Rat.cast_add] at hq
      have hr := sectionU_succ_sub hk qR
      change ((sectionU q ⟨k + 1, hk⟩ : ℚ) : ℝ) - sectionU qR ⟨k + 1, hk⟩ = _
      linear_combination hq - hr + ih (by omega)
  have hsum_d : ∑ j : Fin m, (((sectionU q j : ℚ) : ℝ) - sectionU qR j) =
      (m : ℝ) * (((sectionU q ⟨0, hm⟩ : ℚ) : ℝ) - sectionU qR ⟨0, hm⟩) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j.1 j.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum0 : ∑ j : Fin m, (((sectionU q j : ℚ) : ℝ) - sectionU qR j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Rat.cast_sum, sum_sectionU_eq_zero hm q, Rat.cast_zero,
      sum_sectionU_eq_zero hm qR, sub_self]
  exact sub_eq_zero.mp ((hconst i.1 i.2).trans
    ((mul_eq_zero.mp (hsum_d.symm.trans hsum0)).resolve_left (Nat.cast_ne_zero.mpr (by omega))))

private theorem secantPoint_ratCast {m : ℕ} (s t v : Fin m → ℚ) (i : Fin m) :
    ((secantPoint s t v i : ℚ) : ℝ) =
      secantPoint (fun j ↦ (s j : ℝ)) (fun j ↦ (t j : ℝ)) (fun j ↦ (v j : ℝ)) i := by
  simp only [secantPoint_apply, secantLambda_def, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_pow]

private noncomputable def projFiberPair {K : Type*} [Field K] {m : ℕ}
    (v : Fin m → K) (a b : Fin m) (w : Fin m → K) : Fin m → K :=
  let r1 : K := ∑ i : Fin m, w i; let r2 : K := ∑ i : Fin m, w i * v i
  w + ((r1 * v b - r2) / (v a - v b)) • Pi.single a 1 +
    ((r2 - r1 * v a) / (v a - v b)) • Pi.single b 1

private theorem projFiberPair_mem {K : Type*} [Field K] {m : ℕ} {v : Fin m → K} {a b : Fin m}
    (hv : v a ≠ v b) (w : Fin m → K) : projFiberPair v a b w ∈ fiberSubspace v := by
  have hsub : v a - v b ≠ 0 := sub_ne_zero.mpr hv
  rw [mem_fiberSubspace_iff]; simp only [projFiberPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_one]; field_simp [hsub]; ring
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hsub]; ring

private theorem projFiberPair_self {K : Type*} [Field K] {m : ℕ} {v : Fin m → K} {a b : Fin m}
    {w : Fin m → K} (hw : w ∈ fiberSubspace v) : projFiberPair v a b w = w := by
  rw [mem_fiberSubspace_iff] at hw; simp [projFiberPair, hw.1, hw.2]

private theorem projFiberPair_ratCast {m : ℕ} (qv : Fin m → ℚ) (a b : Fin m) (qw : Fin m → ℚ)
    (i : Fin m) : ((projFiberPair qv a b qw i : ℚ) : ℝ) =
      projFiberPair (fun j ↦ (qv j : ℝ)) a b (fun j ↦ (qw j : ℝ)) i := by
  simp only [projFiberPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_sub, Rat.cast_sum, Pi.single_apply]; split_ifs <;> simp

private theorem continuousAt_sum_univ {α : Type*} [TopologicalSpace α] {n : ℕ}
    (f : Fin n → α → ℝ) {x₀ : α} (hf : ∀ j, ContinuousAt (f j) x₀) :
    ContinuousAt (fun x ↦ ∑ j : Fin n, f j x) x₀ := by
  rw [show (fun x ↦ ∑ j : Fin n, f j x) = ∑ j : Fin n, f j by ext x; simp]
  exact Finset.sum_induction f (fun g ↦ ContinuousAt g x₀)
    (fun _ _ ha hb ↦ ha.add hb) continuousAt_const fun j _ ↦ hf j

private theorem continuousAt_projFiberPair {m : ℕ} {v₀ : Fin m → ℝ} {a b : Fin m}
    (hv : v₀ a ≠ v₀ b) (t₀ : Fin m → ℝ) :
    ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ projFiberPair p.1 a b p.2) (v₀, t₀) := by
  rw [continuousAt_pi]; intro i
  let hfst := fun j ↦ ((continuous_apply j).comp continuous_fst).continuousAt (x := (v₀, t₀))
  let hsnd := fun j ↦ ((continuous_apply j).comp continuous_snd).continuousAt (x := (v₀, t₀))
  have h1 := continuousAt_sum_univ _ hsnd
  have h2 := continuousAt_sum_univ _ fun j ↦ (hsnd j).mul (hfst j)
  have hca := (hfst a).sub (hfst b)
  dsimp only [projFiberPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((hsnd i).add ((((h1.mul (hfst b)).sub h2).div hca
    (sub_ne_zero.mpr hv)).mul continuousAt_const)).add
    (((h2.sub (h1.mul (hfst a))).div hca (sub_ne_zero.mpr hv)).mul continuousAt_const)

private theorem continuousAt_secantPoint_comp {α : Type*} [TopologicalSpace α] {m : ℕ}
    {s t v : α → Fin m → ℝ} {x₀ : α}
    (hs : ContinuousAt s x₀) (ht : ContinuousAt t x₀) (hv : ContinuousAt v x₀)
    (hq : ∑ i : Fin m, t x₀ i ^ 2 * v x₀ i ≠ 0) :
    ContinuousAt (fun x ↦ secantPoint (s x) (t x) (v x)) x₀ := by
  have hsi := fun i ↦ (continuousAt_pi.mp hs) i; have hti := fun i ↦ (continuousAt_pi.mp ht) i
  have hvi := fun i ↦ (continuousAt_pi.mp hv) i
  have hlam : ContinuousAt (fun x ↦ secantLambda (s x) (t x) (v x)) x₀ := by
    simp only [secantLambda_def]
    exact (continuousAt_const.mul (continuousAt_sum_univ _ fun i ↦
      ((hsi i).mul (hti i)).mul (hvi i))).div
      (continuousAt_sum_univ _ fun i ↦ ((hti i).pow 2).mul (hvi i)) hq
  rw [continuousAt_pi]; intro i; simp only [secantPoint_apply]; exact (hsi i).add (hlam.mul (hti i))

private theorem mem_closure_affineOrbit_case4b {m : ℕ} (hm : 1 ≤ m)
    {u₀ v₀ : Fin m → ℝ} (huv₀ : IsPTEUV u₀ v₀) (hv₀ : v₀ ≠ 0)
    (hq : ∑ i : Fin m, (u₀ i - sectionU v₀ i) ^ 2 * v₀ i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
      (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  have hv_sum : ∑ i : Fin m, v₀ i = 0 := (isPTEUV_iff.mp huv₀).2.1
  obtain ⟨a, b, hab⟩ := exists_ne_of_sum_zero_of_ne_zero hv_sum hv₀
  let s₀ : Fin m → ℝ := sectionU v₀; let t₀ : Fin m → ℝ := fun i ↦ u₀ i - s₀ i
  have ht₀_mem : t₀ ∈ fiberSubspace v₀ :=
    sub_mem_fiberSubspace_of_isPTEUV huv₀ (isPTEUV_sectionU hv_sum)
  have hu₀_eq : secantPoint s₀ t₀ v₀ = u₀ := secantPoint_sub_eq huv₀ (isPTEUV_sectionU hv_sum) hq
  let g : (Fin m → ℝ) × (Fin m → ℝ) → Fin m → ℝ := fun p ↦ projFiberPair p.1 a b p.2
  have hg_val : g (v₀, t₀) = t₀ := projFiberPair_self ht₀_mem
  have hg_cont : ContinuousAt g (v₀, t₀) := continuousAt_projFiberPair hab t₀
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp
    (continuousAt_secantPoint_comp ((continuous_sectionU m).continuousAt.comp continuousAt_fst)
      hg_cont continuousAt_fst (by simpa [hg_val] using hq)) δ hδ
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp (continuousAt_sum_univ
    (fun i (p : (Fin m → ℝ) × (Fin m → ℝ)) ↦ g p i ^ 2 * p.1 i) fun i ↦
      (((continuousAt_pi.mp hg_cont) i).pow 2).mul ((continuous_apply i).continuousAt.comp
        continuousAt_fst)) |∑ i : Fin m, t₀ i ^ 2 * v₀ i| (abs_pos.mpr hq)
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := Metric.continuousAt_iff.mp
    ((((continuous_apply a).comp continuous_fst).sub
      ((continuous_apply b).comp continuous_fst)).continuousAt :
      ContinuousAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 a - p.1 b) (v₀, t₀))
    |v₀ a - v₀ b| (abs_pos.mpr (sub_ne_zero.mpr hab))
  let η : ℝ := min (min δ η₁) (min η₂ η₃)
  have hη : 0 < η := lt_min (lt_min hδ hη₁_pos) (lt_min hη₂_pos hη₃_pos)
  obtain ⟨qv, hqv_sum, hqv_lt⟩ := exists_rat_sum_zero_abs_sub_lt hm hv_sum hη
  choose qw hqw_lt using fun i : Fin m ↦ exists_rat_abs_sub_lt (t₀ i) η hη
  let qvR : Fin m → ℝ := fun i ↦ (qv i : ℝ); let qwR : Fin m → ℝ := fun i ↦ (qw i : ℝ)
  have hdist_lt : dist (qvR, qwR) (v₀, t₀) < η := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη, dist_pi_lt_iff hη]
    exact ⟨fun i ↦ by simpa [Real.dist_eq, qvR] using hqv_lt i,
      fun i ↦ by simpa [Real.dist_eq, qwR] using hqw_lt i⟩
  have hqv_ab : qv a ≠ qv b := fun heq ↦ by
    have hlt := hη₃ (hdist_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    change dist (qvR a - qvR b) (v₀ a - v₀ b) < |v₀ a - v₀ b| at hlt
    rw [show qvR a - qvR b = 0 by simp [qvR, heq], Real.dist_eq, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  let qt : Fin m → ℚ := projFiberPair qv a b qw
  have hqt_sq : ∑ i : Fin m, qt i ^ 2 * qv i ≠ 0 := fun h0 ↦ by
    have hcast0 : ∑ i : Fin m, g (qvR, qwR) i ^ 2 * qvR i = 0 := by
      simpa [g, qt, qvR, qwR, projFiberPair_ratCast] using congrArg (Rat.cast : ℚ → ℝ) h0
    have hlt := hη₂ (hdist_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hcast0, Real.dist_eq, zero_sub, abs_neg] at hlt; simp [hg_val] at hlt
  let qu : Fin m → ℚ := secantPoint (sectionU qv) qt qv
  refine ⟨qu, qv, isPTEUV_secantPoint (isPTEUV_sectionU hqv_sum) (projFiberPair_mem hqv_ab qw)
    hqt_sq, fun i ↦ ?_, fun i ↦ (hqv_lt i).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hdistF := hη₁ (hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  change dist (secantPoint (sectionU qvR) (g (qvR, qwR)) qvR)
    (secantPoint (sectionU v₀) (g (v₀, t₀)) v₀) < δ at hdistF
  rw [hg_val, hu₀_eq] at hdistF
  have hcast : ((qu i : ℚ) : ℝ) = secantPoint (sectionU qvR) (g (qvR, qwR)) qvR i := by
    simp only [qu, secantPoint_ratCast, show (fun j ↦ ((sectionU qv j : ℚ) : ℝ)) = sectionU qvR
      from funext fun j ↦ sectionU_ratCast hm qv j,
      show (fun j ↦ (qt j : ℝ)) = g (qvR, qwR) from
        funext fun j ↦ projFiberPair_ratCast qv a b qw j]; rfl
  rw [hcast, ← Real.dist_eq]; exact (dist_le_pi_dist _ u₀ i).trans_lt hdistF

private theorem mem_closure_affineOrbit_case4c_i {m : ℕ} (hm : 1 ≤ m)
    {u₀ v₀ : Fin m → ℝ} (huv₀ : IsPTEUV u₀ v₀) (hv₀ : v₀ ≠ 0)
    (ht2 : ∑ i : Fin m, (u₀ i - sectionU v₀ i) ^ 2 * v₀ i = 0)
    (hst : ∑ i : Fin m, sectionU v₀ i * (u₀ i - sectionU v₀ i) * v₀ i = 0)
    {w : Fin m → ℝ} (hw_mem : w ∈ fiberSubspace v₀)
    (hwu : ∑ i : Fin m, u₀ i * w i * v₀ i = 0)
    (hwt : ∑ i : Fin m, (u₀ i - sectionU v₀ i) * w i * v₀ i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
      (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  let s₀ : Fin m → ℝ := sectionU v₀; let t₀ : Fin m → ℝ := fun i ↦ u₀ i - s₀ i
  let Bt : ℝ := ∑ i : Fin m, t₀ i * w i * v₀ i; let Bw : ℝ := ∑ i : Fin m, w i ^ 2 * v₀ i
  have hBt : Bt ≠ 0 := hwt
  let M : ℝ := 1 + Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦
    |2 * Bt * w i - Bw * t₀ i|
  have hM_pos : 0 < M := pos_one_add_sup' hm (fun i ↦ 2 * Bt * w i - Bw * t₀ i)
  let ε : ℝ := min (|Bt| / (|Bw| + 1)) ((δ * |Bt|) / (4 * M))
  have hε_pos : 0 < ε :=
    lt_min (div_pos (abs_pos.mpr hBt) (by positivity))
      (div_pos (mul_pos hδ (abs_pos.mpr hBt)) (by positivity))
  have hden_gt : |Bt| < |2 * Bt + ε * Bw| := by
    have hlt : ε * |Bw| < |Bt| := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans_lt
        (abs_mul_div_add_one_lt Bw (abs_pos.mpr hBt))
    have htri := abs_add_le (2 * Bt + ε * Bw) (-(ε * Bw))
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_mul, abs_of_pos hε_pos,
      show |(2 : ℝ)| = 2 by norm_num] at htri; linarith
  have hden_ne : 2 * Bt + ε * Bw ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hden_gt; linarith [abs_pos.mpr hBt]
  let tε : Fin m → ℝ := fun i ↦ t₀ i + ε * w i
  have htε_mem : tε ∈ fiberSubspace v₀ :=
    (fiberSubspace v₀).add_mem (sub_mem_fiberSubspace_of_isPTEUV huv₀
      (isPTEUV_sectionU (isPTEUV_iff.mp huv₀).2.1)) ((fiberSubspace v₀).smul_mem ε hw_mem)
  have hstε : ∑ i : Fin m, s₀ i * tε i * v₀ i = -ε * Bt := by
    have hsw : ∑ i : Fin m, s₀ i * w i * v₀ i = -Bt := by
      rw [show ∑ i : Fin m, s₀ i * w i * v₀ i =
          (∑ i, u₀ i * w i * v₀ i) - ∑ i, t₀ i * w i * v₀ i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [t₀]; ring,
        hwu, zero_sub]
    rw [show ∑ i : Fin m, s₀ i * tε i * v₀ i =
        (∑ i, s₀ i * t₀ i * v₀ i) + ε * ∑ i, s₀ i * w i * v₀ i by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [tε]; ring, hst, hsw]; ring
  have htε2 : ∑ i : Fin m, tε i ^ 2 * v₀ i = ε * (2 * Bt + ε * Bw) := by
    rw [show ∑ i : Fin m, tε i ^ 2 * v₀ i = (∑ i, t₀ i ^ 2 * v₀ i) +
        2 * ε * (∑ i, t₀ i * w i * v₀ i) + ε ^ 2 * (∑ i, w i ^ 2 * v₀ i) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [tε]; ring, ht2]; dsimp [Bt, Bw]; ring
  have htε2_ne : ∑ i : Fin m, tε i ^ 2 * v₀ i ≠ 0 := by
    rw [htε2]; exact mul_ne_zero hε_pos.ne' hden_ne
  let uε : Fin m → ℝ := secantPoint s₀ tε v₀
  have hlam : secantLambda s₀ tε v₀ = (2 * Bt) / (2 * Bt + ε * Bw) := by
    rw [secantLambda_def, hstε, htε2]; field_simp [hε_pos.ne', hden_ne]
  have huε_sq_eq : ∑ i : Fin m, (uε i - s₀ i) ^ 2 * v₀ i =
      secantLambda s₀ tε v₀ ^ 2 * ∑ i : Fin m, tε i ^ 2 * v₀ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [uε, secantPoint_apply]; ring
  have huε_sq : ∑ i : Fin m, (uε i - s₀ i) ^ 2 * v₀ i ≠ 0 := by
    rw [huε_sq_eq]; exact mul_ne_zero (pow_ne_zero 2 (by
      rw [hlam]; exact div_ne_zero (mul_ne_zero (by norm_num) hBt) hden_ne)) htε2_ne
  have huε_lt : ∀ i : Fin m, |uε i - u₀ i| < δ / 2 := fun i ↦ by
    have hdiff : uε i - u₀ i = ε * (2 * Bt * w i - Bw * t₀ i) / (2 * Bt + ε * Bw) := by
      rw [show u₀ i = s₀ i + t₀ i by dsimp [t₀]; ring]
      simp only [uε, secantPoint_apply, hlam, tε]; field_simp [hden_ne]; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hε_pos]
    have hnum_lt : ε * |2 * Bt * w i - Bw * t₀ i| ≤ ((δ * |Bt|) / (4 * M)) * M :=
      mul_le_mul (min_le_right _ _) (by
        linarith [Finset.le_sup' (fun j : Fin m ↦ |2 * Bt * w j - Bw * t₀ j|) (Finset.mem_univ i)])
        (abs_nonneg _) (by positivity)
    have h1 := div_le_div₀ (by positivity) hnum_lt (abs_pos.mpr hBt) hden_gt.le
    rw [show ((δ * |Bt|) / (4 * M) * M) / |Bt| = δ / 4 by
      field_simp [hM_pos.ne', abs_ne_zero.mpr hBt]] at h1; linarith
  obtain ⟨qu, qv, hquv, hqu_lt, hqv_lt⟩ := mem_closure_affineOrbit_case4b hm
    (isPTEUV_secantPoint (isPTEUV_sectionU (isPTEUV_iff.mp huv₀).2.1) htε_mem htε2_ne)
    hv₀ huε_sq (half_pos hδ)
  exact ⟨qu, qv, hquv,
    fun i ↦ by linarith [abs_sub_le (qu i : ℝ) (uε i) (u₀ i), hqu_lt i, huε_lt i],
    fun i ↦ (hqv_lt i).trans (half_lt_self hδ)⟩

private theorem mem_closure_affineOrbit_case4c_even_alt {m : ℕ} (hm4 : 4 ≤ m)
    {u₀ v₀ : Fin m → ℝ} (hu_sum : ∑ i : Fin m, u₀ i = 0) (hv_sum : ∑ i : Fin m, v₀ i = 0)
    (huv_sum : ∑ i : Fin m, u₀ i * v₀ i = 0) (hu_sq : ∑ i : Fin m, u₀ i ^ 2 * v₀ i = 0)
    (hv₀_ne : ∀ i : Fin m, v₀ i ≠ 0) (hu₀ : u₀ ≠ 0) (hs0 : sectionU v₀ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
      (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  have hm1 : 1 ≤ m := by omega
  have heven : Even m := by
    rcases Nat.even_or_odd m with hev | hodd
    · exact hev
    · exfalso; have h0 := (sectionU_eq_zero_iff_of_odd hodd hv_sum).mp hs0
      exact hv₀_ne ⟨0, hm1⟩ (congrFun h0 _)
  obtain ⟨k, hk_m⟩ := heven; have hk2 : 2 ≤ k := by omega
  let ePair : Fin k × Fin 2 ≃ Fin m :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by have := i.2; omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun p ↦ by ext <;> dsimp <;> have := p.2.2 <;> omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  have hsum_pair : ∀ {R : Type} [CommRing R] (f : Fin m → R),
      ∑ i : Fin m, f i = ∑ j : Fin k, (f (ePair (j, 0)) + f (ePair (j, 1))) := fun f ↦ by
    rw [← ePair.sum_comp f, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ Fin.sum_univ_two _
  let c₀ : ℝ := v₀ ⟨0, hm1⟩; have hc₀ : c₀ ≠ 0 := hv₀_ne ⟨0, hm1⟩
  have hv₀_alt : ∀ i : Fin m, v₀ i = c₀ * (-1 : ℝ) ^ i.1 := fun i ↦ by
    have := (sectionU_eq_zero_iff hm1).mp hs0 i; linarith
  let i₀ : Fin m := ⟨0, hm1⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩; let i₃ : Fin m := ⟨3, by omega⟩
  have hex : (∃ e : Fin m, e.1 % 2 = 0 ∧ u₀ e ≠ u₀ i₀) ∨
      (∃ o : Fin m, o.1 % 2 = 1 ∧ u₀ o ≠ u₀ i₁) := by
    by_contra! h; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_j : ∀ j, u₀ (ePair (j, 0)) = u₀ i₀ := fun j ↦ h.1 _ (by dsimp [ePair]; omega)
    have ho_j : ∀ j, u₀ (ePair (j, 1)) = u₀ i₁ := fun j ↦ h.2 _ (by dsimp [ePair]; omega)
    have hv_ej : ∀ j, v₀ (ePair (j, 0)) = c₀ := fun j ↦ by
      rw [hv₀_alt, Even.neg_one_pow (Nat.even_iff.mpr (by dsimp [ePair]; omega)), mul_one]
    have hv_oj : ∀ j, v₀ (ePair (j, 1)) = -c₀ := fun j ↦ by
      rw [hv₀_alt, Odd.neg_one_pow (Nat.odd_iff.mpr (by dsimp [ePair]; omega)), mul_neg_one]
    have h1 : (k : ℝ) * (u₀ i₀ + u₀ i₁) = 0 := by
      simpa only [he_j, ho_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using (hsum_pair u₀).symm.trans hu_sum
    have h2 : (k : ℝ) * c₀ * (u₀ i₀ - u₀ i₁) = 0 := by
      have hs := (hsum_pair (fun i ↦ u₀ i * v₀ i)).symm.trans huv_sum
      simp only [he_j, ho_j, hv_ej, hv_oj, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hs; linarith
    have hsum_ab := (mul_eq_zero.mp h1).resolve_left hk0
    have hsub_ab := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk0 hc₀)
    exact hu₀ (funext fun i ↦ by
      rw [Pi.zero_apply]; rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi
      · rw [h.1 i hi]; linarith
      · rw [h.2 i hi]; linarith)
  have hpm : ∀ x y : ℝ, x ≠ 0 → ∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧ x - (σ : ℝ) * y ≠ 0 := by
    intro x y hx; by_cases h : x - y = 0
    · exact ⟨-1, Or.inr rfl, fun h' ↦ hx (by norm_num at h'; linarith)⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hindices : ∃ (e₁ e₂ o₁ o₂ : Fin m) (σ : ℚ), e₁.1 % 2 = 0 ∧ e₂.1 % 2 = 0 ∧
      e₁ ≠ e₂ ∧ o₁.1 % 2 = 1 ∧ o₂.1 % 2 = 1 ∧ o₁ ≠ o₂ ∧
      (σ = 1 ∨ σ = -1) ∧ (u₀ e₁ - u₀ e₂) - (σ : ℝ) * (u₀ o₁ - u₀ o₂) ≠ 0 := by
    rcases hex with ⟨e, he_ev, he_ne⟩ | ⟨o, ho_od, ho_ne⟩
    · obtain ⟨σ, hσ, hne⟩ := hpm (u₀ e - u₀ i₀) (u₀ i₁ - u₀ i₃) (sub_ne_zero.mpr he_ne)
      exact ⟨e, i₀, i₁, i₃, σ, he_ev, by simp [i₀], fun h ↦ he_ne (by rw [h]),
        by simp [i₁], by simp [i₃], by simp [i₁, i₃, Fin.ext_iff], hσ, hne⟩
    · obtain ⟨σ, hσ, hne⟩ := hpm (u₀ o - u₀ i₁) (u₀ i₀ - u₀ i₂) (sub_ne_zero.mpr ho_ne)
      refine ⟨i₀, i₂, o, i₁, σ, by simp [i₀], by simp [i₂], by simp [i₀, i₂, Fin.ext_iff],
        ho_od, by simp [i₁], fun h ↦ ho_ne (by rw [h]), hσ, fun h ↦ hne ?_⟩
      rcases hσ with rfl | rfl <;> (simp only [Rat.cast_one, Rat.cast_neg] at h ⊢; linarith)
  obtain ⟨e₁, e₂, o₁, o₂, σ, he₁, he₂, he12, ho₁, ho₂, ho12, hσ, hform_ne⟩ := hindices
  obtain ⟨qc, hqc_ne, hqc_lt⟩ := exists_rat_ne_zero_abs_sub_lt c₀ δ hδ
  let qv : Fin m → ℚ := fun i ↦ qc * (-1 : ℚ) ^ i.1
  let qvR : Fin m → ℝ := fun i ↦ (qv i : ℝ)
  have hqv_alt : ∀ i : Fin m, qvR i = (qc : ℝ) * (-1 : ℝ) ^ i.1 := fun i ↦ by simp [qvR, qv]
  have hqv_e : ∀ x : Fin m, x.1 % 2 = 0 → qv x = qc := fun x hx ↦ by
    simp [qv, Even.neg_one_pow (Nat.even_iff.mpr hx)]
  have hqv_o : ∀ x : Fin m, x.1 % 2 = 1 → qv x = -qc := fun x hx ↦ by
    simp [qv, Odd.neg_one_pow (Nat.odd_iff.mpr hx)]
  have hqv_sum : ∑ i : Fin m, qv i = 0 := by
    rw [hsum_pair]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hqv_e _ (by dsimp [ePair]; omega), hqv_o _ (by dsimp [ePair]; omega)]; ring
  have hqv_cube : ∑ i : Fin m, qv i ^ 3 = 0 := by
    rw [hsum_pair]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hqv_e _ (by dsimp [ePair]; omega), hqv_o _ (by dsimp [ePair]; omega)]; ring
  let p : Fin m → ℚ := fun i ↦ (if i = e₁ then 1 else 0) + (if i = e₂ then -1 else 0) +
    (if i = o₁ then σ else 0) + (if i = o₂ then -σ else 0)
  have hne_eo : ∀ x y : Fin m, x.1 % 2 = 0 → y.1 % 2 = 1 → x ≠ y := fun _ _ _ _ h ↦ by
    subst h; omega
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin : ∀ {R : Type} [CommRing R] (c₁ c₂ c₃ c₄ : R) (f : Fin m → R),
      ∑ i : Fin m, f i * ((if i = e₁ then c₁ else 0) + (if i = e₂ then c₂ else 0) +
        (if i = o₁ then c₃ else 0) + (if i = o₂ then c₄ else 0)) =
      f e₁ * c₁ + f e₂ * c₂ + f o₁ * c₃ + f o₂ * c₄ := fun _ _ _ _ _ ↦ by
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hp_sq : ∀ i : Fin m, p i ^ 2 = (if i = e₁ then 1 else 0) +
      (if i = e₂ then 1 else 0) + (if i = o₁ then σ ^ 2 else 0) +
      (if i = o₂ then σ ^ 2 else 0) := fun i ↦ by
    by_cases h1 : i = e₁
    · simp [p, h1, he12, hne_eo e₁ o₁ he₁ ho₁, hne_eo e₁ o₂ he₁ ho₂]
    by_cases h2 : i = e₂
    · simp [p, h2, he12.symm, hne_eo e₂ o₁ he₂ ho₁, hne_eo e₂ o₂ he₂ ho₂]
    by_cases h3 : i = o₁
    · simp [p, h3, (hne_eo e₁ o₁ he₁ ho₁).symm, (hne_eo e₂ o₁ he₂ ho₁).symm, ho12]
    by_cases h4 : i = o₂
    · simp [p, h4, (hne_eo e₁ o₂ he₁ ho₂).symm, (hne_eo e₂ o₂ he₂ ho₂).symm, ho12.symm]
    simp [p, h1, h2, h3, h4]
  have hp2_qv : ∑ i : Fin m, p i ^ 2 * qv i = 0 := by
    simp_rw [mul_comm (p _ ^ 2), hp_sq]; rw [hlin (1 : ℚ) 1 (σ ^ 2) (σ ^ 2) qv,
      hqv_e e₁ he₁, hqv_e e₂ he₂, hqv_o o₁ ho₁, hqv_o o₂ ho₂, hσ2]; ring
  have hp_pte : IsPTEUV p qv := by
    refine isPTEUV_iff.mpr ⟨by simp [p, Finset.sum_add_distrib], hqv_sum, ?_, ?_⟩
    · simp_rw [mul_comm (p _), p]; rw [hlin (1 : ℚ) (-1) σ (-σ) qv,
        hqv_e e₁ he₁, hqv_e e₂ he₂, hqv_o o₁ ho₁, hqv_o o₂ ho₂]; ring
    · rw [Finset.sum_add_distrib, hqv_cube, add_zero]
      simp_rw [mul_assoc (3 : ℚ)]; rw [← Finset.mul_sum, hp2_qv, mul_zero]
  let pR : Fin m → ℝ := fun i ↦ (p i : ℝ); let t₀' : Fin m → ℝ := fun i ↦ u₀ i - pR i
  have hqv_scale : ∀ i : Fin m, qvR i = ((qc : ℝ) / c₀) * v₀ i := fun i ↦ by
    rw [hqv_alt i, hv₀_alt i]; field_simp [hc₀]
  have ht₀'_mem : t₀' ∈ fiberSubspace qvR := (fiberSubspace qvR).sub_mem
    (mem_fiberSubspace_iff.mpr ⟨hu_sum, by
      simp_rw [hqv_scale, ← mul_assoc, mul_comm (u₀ _), mul_assoc, ← Finset.mul_sum,
        huv_sum, mul_zero]⟩)
    (mem_fiberSubspace_iff.mpr (by
      rcases isPTEUV_iff.mp hp_pte with ⟨hp1, -, hpv, -⟩
      exact ⟨by simpa [pR, Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) hp1,
        by simpa [pR, qvR, Rat.cast_sum, Rat.cast_mul] using
          congrArg (Rat.cast : ℚ → ℝ) hpv⟩))
  have hBp : ∑ i : Fin m, u₀ i * pR i * qvR i =
      (qc : ℝ) * ((u₀ e₁ - u₀ e₂) - (σ : ℝ) * (u₀ o₁ - u₀ o₂)) := by
    have hpR_eq : ∀ i : Fin m, pR i = (if i = e₁ then (1 : ℝ) else 0) +
        (if i = e₂ then -1 else 0) + (if i = o₁ then (σ : ℝ) else 0) +
        (if i = o₂ then -(σ : ℝ) else 0) := fun i ↦ by
      dsimp only [pR, p]; simp only [Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ),
        Rat.cast_one, Rat.cast_neg, Rat.cast_zero]
    simp_rw [mul_right_comm (u₀ _) (pR _) (qvR _), hpR_eq]
    rw [hlin (1 : ℝ) (-1) (σ : ℝ) (-(σ : ℝ)) (fun i ↦ u₀ i * qvR i)]
    simp only [qvR, hqv_e e₁ he₁, hqv_e e₂ he₂, hqv_o o₁ ho₁, hqv_o o₂ ho₂, Rat.cast_neg]; ring
  have hsum_p2q : ∑ i : Fin m, pR i ^ 2 * qvR i = 0 := by
    simpa [pR, qvR, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using
      congrArg (Rat.cast : ℚ → ℝ) hp2_qv
  have hsum_u2q : ∑ i : Fin m, u₀ i ^ 2 * qvR i = 0 := by
    simp_rw [hqv_scale, ← mul_assoc, mul_comm (u₀ _ ^ 2), mul_assoc, ← Finset.mul_sum,
      hu_sq, mul_zero]
  have ht₀'_sq : ∑ i : Fin m, t₀' i ^ 2 * qvR i =
      -2 * (qc : ℝ) * ((u₀ e₁ - u₀ e₂) - (σ : ℝ) * (u₀ o₁ - u₀ o₂)) := by
    rw [show ∑ i : Fin m, t₀' i ^ 2 * qvR i = (∑ i, u₀ i ^ 2 * qvR i) -
        2 * (∑ i, u₀ i * pR i * qvR i) + ∑ i, pR i ^ 2 * qvR i by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [t₀']; ring,
      hsum_u2q, hsum_p2q, hBp]; ring
  have hqcR : (qc : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hqc_ne
  have ht₀'_sq_ne : ∑ i : Fin m, t₀' i ^ 2 * qvR i ≠ 0 := by
    rw [ht₀'_sq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hqcR) hform_ne
  have hsec_eq : secantPoint pR t₀' qvR = u₀ := by
    have hpt : ∑ i : Fin m, pR i * t₀' i * qvR i =
        (qc : ℝ) * ((u₀ e₁ - u₀ e₂) - (σ : ℝ) * (u₀ o₁ - u₀ o₂)) := by
      rw [show ∑ i : Fin m, pR i * t₀' i * qvR i =
          (∑ i, u₀ i * pR i * qvR i) - ∑ i, pR i ^ 2 * qvR i by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [t₀']; ring, hBp, hsum_p2q, sub_zero]
    have hlam : secantLambda pR t₀' qvR = 1 := by
      rw [secantLambda_def, hpt, ht₀'_sq]; field_simp [hqcR, hform_ne]
    ext i; simp only [secantPoint_apply, hlam, one_mul, t₀']; ring
  have hqv01 : qv i₀ ≠ qv i₁ := fun heq ↦ hqc_ne (by
    have h0 := hqv_e i₀ (by simp [i₀]); have h1 := hqv_o i₁ (by simp [i₁])
    rw [heq, h1] at h0; linarith)
  let g : (Fin m → ℝ) → Fin m → ℝ := fun w ↦ projFiberPair qvR i₀ i₁ w
  have hg_val : g t₀' = t₀' := projFiberPair_self ht₀'_mem
  have hg_cont : ContinuousAt g t₀' :=
    (continuousAt_projFiberPair (Rat.cast_injective.ne hqv01) t₀').comp
      (f := fun w : Fin m → ℝ ↦ (qvR, w)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp (continuousAt_secantPoint_comp
    (s := fun _ ↦ pR) (v := fun _ ↦ qvR) continuousAt_const hg_cont continuousAt_const
    (by simpa [hg_val] using ht₀'_sq_ne)) δ hδ
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp (continuousAt_sum_univ
    (fun i w ↦ g w i ^ 2 * qvR i) fun i ↦
      (((continuousAt_pi.mp hg_cont) i).pow 2).mul continuousAt_const)
    |∑ i : Fin m, t₀' i ^ 2 * qvR i| (abs_pos.mpr ht₀'_sq_ne)
  choose qw hqw_lt using
    fun i : Fin m ↦ exists_rat_abs_sub_lt (t₀' i) (min η₁ η₂) (lt_min hη₁_pos hη₂_pos)
  let qwR : Fin m → ℝ := fun i ↦ (qw i : ℝ)
  have hdist_w : dist qwR t₀' < min η₁ η₂ :=
    (dist_pi_lt_iff (lt_min hη₁_pos hη₂_pos)).mpr fun i ↦ by rw [Real.dist_eq]; exact hqw_lt i
  let qt : Fin m → ℚ := projFiberPair qv i₀ i₁ qw
  have hqt_sq : ∑ i : Fin m, qt i ^ 2 * qv i ≠ 0 := fun h0 ↦ by
    have hcast0 : ∑ i : Fin m, g qwR i ^ 2 * qvR i = 0 := by
      simpa [g, qt, qvR, qwR, projFiberPair_ratCast] using congrArg (Rat.cast : ℚ → ℝ) h0
    have hlt := hη₂ (hdist_w.trans_le (min_le_right _ _))
    rw [hcast0, Real.dist_eq, zero_sub, abs_neg] at hlt; simp [hg_val] at hlt
  refine ⟨secantPoint p qt qv, qv,
    isPTEUV_secantPoint hp_pte (projFiberPair_mem hqv01 qw) hqt_sq, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hdistF := hη₁ (hdist_w.trans_le (min_le_left _ _)); rw [hg_val, hsec_eq] at hdistF
    have hcast : ((secantPoint p qt qv i : ℚ) : ℝ) = secantPoint pR (g qwR) qvR i := by
      simp only [secantPoint_ratCast, show (fun j ↦ (qt j : ℝ)) = g qwR from
        funext fun j ↦ projFiberPair_ratCast qv i₀ i₁ qw j]; rfl
    rw [hcast, ← Real.dist_eq]; exact (dist_le_pi_dist _ u₀ i).trans_lt hdistF
  · change |qvR i - v₀ i| < δ
    rw [hqv_alt i, hv₀_alt i, ← sub_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact hqc_lt

private theorem mem_closure_affineOrbit_case4c_scale {m : ℕ} (hm4 : 4 ≤ m)
    {u₀ v₀ : Fin m → ℝ} (hv_ne0 : v₀ ≠ 0) (hv_sum : ∑ i : Fin m, v₀ i = 0)
    (hv_cube : ∑ i : Fin m, v₀ i ^ 3 = 0) {c : ℝ}
    (hu_eq_cs : ∀ i : Fin m, u₀ i = c * sectionU v₀ i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
      (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  have hm1 : 1 ≤ m := by omega
  let s₀ : Fin m → ℝ := sectionU v₀
  let ε_s : ℝ := min ((δ / 2) / (|c| + 1)) 1
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (continuous_sectionU m).continuousAt
    ε_s (lt_min (div_pos (half_pos hδ) (by positivity)) one_pos)
  let M_s : ℝ := 1 + Finset.sup' Finset.univ ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ fun i ↦ |s₀ i|
  have hMs_pos : 0 < M_s := pos_one_add_sup' hm1 s₀
  obtain ⟨qc, hqc_lt⟩ :=
    exists_rat_abs_sub_lt c ((δ / 2) / M_s) (div_pos (half_pos hδ) hMs_pos)
  obtain ⟨qv, -, hqv1, hqv3, hqv_lt⟩ :=
    exists_rat_coneBase_abs_sub_lt hm4 hv_ne0 hv_sum hv_cube (lt_min hδ hη_pos)
  let qvR : Fin m → ℝ := fun i ↦ (qv i : ℝ)
  refine ⟨fun i ↦ qc * sectionU qv i, qv,
    isPTEUV_smul_of_sum_cube_zero (isPTEUV_sectionU hqv1) hqv3 qc, fun i ↦ ?_,
    fun i ↦ (hqv_lt i).trans_le (min_le_left _ _)⟩
  have hs_i : |sectionU qvR i - s₀ i| < ε_s :=
    (dist_le_pi_dist (sectionU qvR) s₀ i).trans_lt (hη ((dist_pi_lt_iff hη_pos).mpr fun j ↦ by
      simpa [Real.dist_eq, qvR] using (hqv_lt j).trans_le (min_le_right _ _)))
  have hs_bd : |sectionU qvR i| < M_s := by
    have hle := Finset.le_sup' (fun j : Fin m ↦ |s₀ j|) (Finset.mem_univ i)
    have htri := abs_add_le (sectionU qvR i - s₀ i) (s₀ i); rw [sub_add_cancel] at htri
    linarith [hs_i.trans_le (min_le_right _ _)]
  have h1 := abs_mul_lt_of_bound hMs_pos (half_pos hδ) hqc_lt hs_bd
  have h2 := abs_mul_lt_of_add_one (half_pos hδ) (hs_i.le.trans (min_le_left _ _))
  rw [show ((qc * sectionU qv i : ℚ) : ℝ) - u₀ i =
      ((qc : ℝ) - c) * sectionU qvR i + c * (sectionU qvR i - s₀ i) by
    rw [Rat.cast_mul, sectionU_ratCast hm1 qv i, hu_eq_cs i]; ring]
  linarith [abs_add_le (((qc : ℝ) - c) * sectionU qvR i) (c * (sectionU qvR i - s₀ i))]

private theorem mem_closure_affineOrbit_case4c_ii {m : ℕ} (hm4 : 4 ≤ m)
    {u₀ v₀ : Fin m → ℝ} (huv₀ : IsPTEUV u₀ v₀) (hv₀_ne : ∀ i : Fin m, v₀ i ≠ 0)
    (ht2 : ∑ i : Fin m, (u₀ i - sectionU v₀ i) ^ 2 * v₀ i = 0)
    (hno_w : ∀ w ∈ fiberSubspace v₀, (∑ i : Fin m, u₀ i * w i * v₀ i = 0) →
      (∑ i : Fin m, (u₀ i - sectionU v₀ i) * w i * v₀ i = 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
      (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  have hm1 : 1 ≤ m := by omega
  have hv_ne0 : v₀ ≠ 0 := fun h ↦ hv₀_ne ⟨0, hm1⟩ (congrFun h _)
  rcases isPTEUV_iff.mp huv₀ with ⟨hu_sum, hv_sum, huv_sum, hu4⟩
  let s₀ : Fin m → ℝ := sectionU v₀; let t₀ : Fin m → ℝ := fun i ↦ u₀ i - s₀ i
  by_cases hu₀ : u₀ = 0
  · obtain ⟨qv, -, hqv1, hqv3, hqv_lt⟩ :=
      exists_rat_coneBase_abs_sub_lt hm4 hv_ne0 hv_sum (by simpa [hu₀] using hu4) hδ
    exact ⟨0, qv, (isPTEUV_zero_u_iff qv).mpr ⟨hqv1, hqv3⟩, fun i ↦ by simpa [hu₀] using hδ, hqv_lt⟩
  · by_cases ht₀ : t₀ = 0
    · have hu_eq_s : u₀ = s₀ := funext fun i ↦ sub_eq_zero.mp (congrFun ht₀ i)
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (continuous_sectionU m).continuousAt δ hδ
      obtain ⟨qv, hqv_sum, hqv_lt⟩ := exists_rat_sum_zero_abs_sub_lt hm1 hv_sum (lt_min hδ hη_pos)
      let qvR : Fin m → ℝ := fun i ↦ (qv i : ℝ)
      refine ⟨sectionU qv, qv, isPTEUV_sectionU hqv_sum, fun i ↦ ?_,
        fun i ↦ (hqv_lt i).trans_le (min_le_left _ _)⟩
      have hs_dist := hη ((dist_pi_lt_iff hη_pos).mpr fun j ↦ by
        simpa [Real.dist_eq, qvR] using (hqv_lt j).trans_le (min_le_right _ _))
      rw [sectionU_ratCast hm1 qv i, hu_eq_s]
      exact (dist_le_pi_dist (sectionU qvR) (sectionU v₀) i).trans_lt hs_dist
    · have hu₀_mem : u₀ ∈ fiberSubspace v₀ := mem_fiberSubspace_iff.mpr ⟨hu_sum, huv_sum⟩
      have ht₀_mem : t₀ ∈ fiberSubspace v₀ :=
        sub_mem_fiberSubspace_of_isPTEUV huv₀ (isPTEUV_sectionU hv_sum)
      have hnd := nondegenerate_fiberSubspaceBilinForm hm1 hv_sum hv₀_ne
      obtain ⟨w₁, hw₁⟩ :
          ∃ w₁ : fiberSubspace v₀, fiberSubspaceBilinForm v₀ ⟨u₀, hu₀_mem⟩ w₁ ≠ 0 := by
        by_contra! hzero; exact hu₀ (congrArg Subtype.val (hnd.1 ⟨u₀, hu₀_mem⟩ hzero))
      let a :=
        fiberSubspaceBilinForm v₀ ⟨t₀, ht₀_mem⟩ w₁ / fiberSubspaceBilinForm v₀ ⟨u₀, hu₀_mem⟩ w₁
      have ht_eq_a : t₀ = a • u₀ := by
        refine congrArg Subtype.val (sub_eq_zero.mp (hnd.1 (⟨t₀, ht₀_mem⟩ - a • ⟨u₀, hu₀_mem⟩)
          fun w ↦ ?_))
        let w' : fiberSubspace v₀ := fiberSubspaceBilinForm v₀ ⟨u₀, hu₀_mem⟩ w₁ • w -
          fiberSubspaceBilinForm v₀ ⟨u₀, hu₀_mem⟩ w • w₁
        have hBw'_u : ∑ i : Fin m, u₀ i * w'.1 i * v₀ i = 0 := by
          simpa [fiberSubspaceBilinForm_apply, mul_comm, mul_left_comm, mul_assoc] using
            show fiberSubspaceBilinForm v₀ ⟨u₀, hu₀_mem⟩ w' = 0 by
              simp only [w', map_sub, map_smul, smul_eq_mul]; ring
        have hBw'_t : fiberSubspaceBilinForm v₀ ⟨t₀, ht₀_mem⟩ w' = 0 := by
          simpa [fiberSubspaceBilinForm_apply, t₀, s₀, mul_comm, mul_left_comm, mul_assoc] using
            hno_w w'.1 w'.2 hBw'_u
        simp only [w', map_sub, map_smul, smul_eq_mul] at hBw'_t
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a]
        field_simp [hw₁]; linear_combination hBw'_t
      have ha0 : a ≠ 0 := fun ha ↦ ht₀ (by simp [ht_eq_a, ha])
      have hu_sq : ∑ i : Fin m, u₀ i ^ 2 * v₀ i = 0 := by
        have hti : ∀ i, a * u₀ i = u₀ i - sectionU v₀ i := fun i ↦ (congrFun ht_eq_a i).symm
        have heq : a ^ 2 * ∑ i : Fin m, u₀ i ^ 2 * v₀ i = 0 := by
          rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun i _ ↦ by
            rw [show a ^ 2 * (u₀ i ^ 2 * v₀ i) = (a * u₀ i) ^ 2 * v₀ i by ring, hti i]).trans ht2
        exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 ha0)
      have hv_cube : ∑ i : Fin m, v₀ i ^ 3 = 0 := by
        have hsplit : 3 * ∑ i : Fin m, u₀ i ^ 2 * v₀ i + ∑ i : Fin m, v₀ i ^ 3 = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; simpa [mul_assoc] using hu4
        rwa [hu_sq, mul_zero, zero_add] at hsplit
      by_cases ha1 : a = 1
      · have hs0 : s₀ = 0 := by
          ext i; have hti := congrFun ht_eq_a i; simp only [t₀, ha1, one_smul] at hti
          change s₀ i = 0; linear_combination -hti
        exact mem_closure_affineOrbit_case4c_even_alt hm4 hu_sum hv_sum huv_sum hu_sq
          hv₀_ne hu₀ hs0 hδ
      · have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        have hu_eq_cs : ∀ i : Fin m, u₀ i = (1 - a)⁻¹ * s₀ i := fun i ↦ by
          have hti := congrFun ht_eq_a i; simp only [t₀, Pi.smul_apply, smul_eq_mul] at hti
          field_simp [h1a]; linear_combination hti
        exact mem_closure_affineOrbit_case4c_scale hm4 hv_ne0 hv_sum hv_cube hu_eq_cs hδ

private theorem mem_closure_affineOrbit_approx :
    ∀ {m : ℕ}, 4 ≤ m → ∀ {u₀ v₀ : Fin m → ℝ}, IsPTEUV u₀ v₀ →
      ∀ δ : ℝ, 0 < δ → ∃ qu qv : Fin m → ℚ, IsPTEUV qu qv ∧
        (∀ i : Fin m, |(qu i : ℝ) - u₀ i| < δ) ∧ (∀ i : Fin m, |(qv i : ℝ) - v₀ i| < δ) := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm4 u₀ v₀ huv₀ δ hδ; have hm1 : 1 ≤ m := by omega
    by_cases hv0 : v₀ = 0
    · obtain ⟨qu, hqu_sum, hqu_lt⟩ :=
        exists_rat_sum_zero_abs_sub_lt hm1 ((isPTEUV_zero_v_iff u₀).mp (hv0 ▸ huv₀)) hδ
      exact ⟨qu, 0, (isPTEUV_zero_v_iff qu).mpr hqu_sum, hqu_lt, fun i ↦ by simpa [hv0] using hδ⟩
    · by_cases hv_deg : ∃ i : Fin m, v₀ i = 0
      · obtain ⟨hr2, hr_lt, e, u_r, v_r, b, hu_rv_r, -, hxy_rel, hv_not⟩ :=
          degenerate_fiber_reduction huv₀ hv0 hv_deg
        let r := (vSupport v₀).card; let S := vSupport v₀
        let x_r : Fin r → ℝ := fromUVX u_r v_r; let y_r : Fin r → ℝ := fromUVY u_r v_r
        obtain ⟨qx₀, qy₀, hxy₀, hqx₀, hqy₀⟩ : ∃ qx₀ qy₀ : Fin r → ℚ, IsDegreeThreePTE qx₀ qy₀ ∧
            (∀ j : Fin r, |(qx₀ j : ℝ) - x_r j| < δ / 8) ∧
            (∀ j : Fin r, |(qy₀ j : ℝ) - y_r j| < δ / 8) := by
          by_cases hr3 : r ≤ 3
          · have hpte_r : IsPTE 3 x_r y_r := by
              rw [← isDegreeThreePTE_def]; exact (isPTEUV_iff_isDegreeThreePTE_fromUV.mp hu_rv_r).1
            obtain ⟨σ, hσ⟩ := exists_perm_of_isPTE_of_le hr3 hpte_r
            choose qx₀ hqx₀ using
              fun j : Fin r ↦ exists_rat_abs_sub_lt (x_r j) (δ / 8) (by positivity)
            refine ⟨qx₀, qx₀ ∘ σ,
              by rw [isDegreeThreePTE_def]; exact (IsPTE.refl 3 qx₀).perm (.refl _) σ,
              hqx₀, fun j ↦ by simpa [show y_r j = x_r (σ j) from congrFun hσ j] using hqx₀ (σ j)⟩
          · obtain ⟨qu_r, qv_r, hquv_r, hqu_r, hqv_r⟩ :=
              ih r hr_lt (by omega) hu_rv_r (δ / 16) (by positivity)
            refine ⟨fromUVX qu_r qv_r, fromUVY qu_r qv_r,
              (isPTEUV_iff_isDegreeThreePTE_fromUV.mp hquv_r).1,
              fun j ↦ by simpa [fromUVX_apply, Rat.cast_add, x_r] using
                abs_sub_add_lt (hqu_r j) (hqv_r j) (by linarith),
              fun j ↦ by simpa [fromUVY_apply, Rat.cast_sub, y_r] using
                abs_sub_sub_lt (hqu_r j) (hqv_r j) (by linarith)⟩
        obtain ⟨qb, hqb⟩ := exists_rat_abs_sub_lt b (δ / 8) (by positivity)
        choose qc hqc using fun i : Fin m ↦ exists_rat_abs_sub_lt (u₀ i) (δ / 4) (by positivity)
        let qx₁ : Fin r → ℚ := fun j ↦ qx₀ j + qb; let qy₁ : Fin r → ℚ := fun j ↦ qy₀ j + qb
        let qu := liftSupportU S e qx₁ qy₁ qc; let qv := liftSupportV S e qx₁ qy₁
        refine ⟨qu, qv, isPTEUV_liftSupport hm1 S e (hxy₀.shift qb) qc, fun i ↦ ?_, fun i ↦ ?_⟩
        · let rawQ : (Fin r → ℚ) → Fin m → ℝ :=
            fun f k ↦ if hk : k ∈ S then (f (e.symm ⟨k, hk⟩) : ℝ) else (qc k : ℝ)
          let rawR : (Fin m → ℝ) → Fin m → ℝ :=
            fun f k ↦ if hk : k ∈ S then f (e (e.symm ⟨k, hk⟩)).1 else u₀ k
          have hdr : ∀ (fq : Fin r → ℚ) (fr : Fin r → ℝ) (f0 : Fin m → ℝ),
              (∀ j, |(fq j : ℝ) - fr j| < δ / 8) → (∀ j, f0 (e j).1 = fr j + b) →
              ∀ k : Fin m, |rawQ (fun j ↦ fq j + qb) k - rawR f0 k| < δ / 4 :=
              fun fq fr f0 hfq hrel k ↦ by
            by_cases hk : k ∈ S
            · simp only [rawQ, rawR, hk, ↓reduceDIte, Rat.cast_add, hrel]
              exact abs_sub_add_lt (hfq (e.symm ⟨k, hk⟩)) hqb (by linarith)
            · simp only [rawQ, rawR, hk, ↓reduceDIte]; exact hqc k
          have hdx := hdr qx₀ x_r (fromUVX u₀ v₀) hqx₀ (fun j ↦ (hxy_rel j).1)
          have hdy := hdr qy₀ y_r (fromUVY u₀ v₀) hqy₀ (fun j ↦ (hxy_rel j).2)
          have hqu_eq : (qu i : ℝ) =
              (rawQ qx₁ i + rawQ qy₁ i) / 2 - (∑ k : Fin m, rawQ qx₁ k) / (m : ℝ) := by
            have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun (liftSupportU_def S e qx₁ qy₁ qc) i)
            simp only [toU_apply, Rat.cast_add, Rat.cast_div, Rat.cast_neg, Rat.cast_sum,
              Rat.cast_natCast, apply_dite (Rat.cast : ℚ → ℝ)] at h; rw [h]; ring
          have hu₀_eq : u₀ i = (rawR (fromUVX u₀ v₀) i + rawR (fromUVY u₀ v₀) i) / 2 -
              (∑ k : Fin m, rawR (fromUVX u₀ v₀) k) / (m : ℝ) := by
            have h := congrArg (fun f : Fin m → ℝ ↦ f i)
              ((liftSupport_restrict_eq huv₀ e).1.symm.trans (liftSupportU_def S e _ _ u₀))
            simp only [toU_apply] at h; rw [h]; ring
          have hsum_lt : |(∑ k : Fin m, rawQ qx₁ k) / (m : ℝ) -
                (∑ k : Fin m, rawR (fromUVX u₀ v₀) k) / (m : ℝ)| < δ / 4 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [← sub_div, abs_div, abs_of_pos hm_pos, div_lt_iff₀ hm_pos, ← Finset.sum_sub_distrib]
            have hlt_sum := (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
              fun k _ ↦ hdx k).trans_eq (by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
            linarith [Finset.abs_sum_le_sum_abs
              (fun k ↦ rawQ qx₁ k - rawR (fromUVX u₀ v₀) k) Finset.univ]
          rw [hqu_eq, hu₀_eq]
          exact abs_sub_sub_lt (abs_avg_add_lt (hdx i) (hdy i)) hsum_lt (by linarith)
        · by_cases hi : i ∈ S
          · have hqv_eq : (qv i : ℝ) =
                ((qx₁ (e.symm ⟨i, hi⟩) : ℝ) - (qy₁ (e.symm ⟨i, hi⟩) : ℝ)) / 2 := by
              have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun (liftSupportV_def S e qx₁ qy₁) i)
              simpa [qv, hi, qx₁, qy₁] using h
            have hv₀_eq : v₀ i = (x_r (e.symm ⟨i, hi⟩) - y_r (e.symm ⟨i, hi⟩)) / 2 := by
              have h := congrArg (fun f : Fin m → ℝ ↦ f i)
                ((liftSupport_restrict_eq huv₀ e).2.symm.trans (liftSupportV_def S e _ _))
              simp only [hi, ↓reduceDIte, (hxy_rel (e.symm ⟨i, hi⟩)).1,
                (hxy_rel (e.symm ⟨i, hi⟩)).2] at h; rw [h]; ring
            rw [hqv_eq, hv₀_eq]
            have h1 := abs_avg_sub_lt (hqx₀ (e.symm ⟨i, hi⟩)) (hqy₀ (e.symm ⟨i, hi⟩))
            rw [show ((qx₁ (e.symm ⟨i, hi⟩) : ℝ) - (qy₁ (e.symm ⟨i, hi⟩) : ℝ)) / 2 =
                ((qx₀ (e.symm ⟨i, hi⟩) : ℝ) - (qy₀ (e.symm ⟨i, hi⟩) : ℝ)) / 2 by
              simp [qx₁, qy₁]]; linarith
          · dsimp only [qv]; rw [liftSupportV_apply_notMem S e qx₁ qy₁ hi, Rat.cast_zero,
              hv_not i hi, sub_self, abs_zero]; exact hδ
      · push Not at hv_deg
        rcases (isPTEUV_classification_from_sectionU huv₀).2 with ⟨hq_ne, -⟩ | ⟨ht2, hst, -⟩
        · exact mem_closure_affineOrbit_case4b hm1 huv₀ hv0 hq_ne hδ
        · by_cases hw : ∃ w ∈ fiberSubspace v₀, (∑ i : Fin m, u₀ i * w i * v₀ i = 0) ∧
              (∑ i : Fin m, (u₀ i - sectionU v₀ i) * w i * v₀ i ≠ 0)
          · obtain ⟨w, hw_mem, hwu, hwt⟩ := hw
            exact mem_closure_affineOrbit_case4c_i hm1 huv₀ hv0 ht2 hst hw_mem hwu hwt hδ
          · push Not at hw; exact mem_closure_affineOrbit_case4c_ii hm4 huv₀ hv_deg ht2 hw hδ

/-- **Euclidean density of rational points on $X_m$** (`millicharge.tex`, Footnote 5 & line 277):
for $m \ge 4$, $\mathbb{Q}$-points are Euclidean-dense in $X_m(\mathbb{R})$. -/
theorem dense_ratPoints_affineOrbitPointSet_euclidean {m : ℕ} (hm4 : 4 ≤ m) :
    affineOrbitPointSet ℝ m ⊆ closure (ratToRealProj '' affineOrbitPointSet ℚ m) := by
  intro P hP; rw [← P.mk_rep]
  let u₀ : Fin m → ℝ := fun i ↦ P.rep (uCoord i); let v₀ : Fin m → ℝ := fun i ↦ P.rep (vCoord i)
  have huv₀ : IsPTEUV u₀ v₀ := (mem_affineOrbitPointSet_mk_iff u₀ v₀
    (by rw [show joinUV u₀ v₀ = P.rep from joinUV_split P.rep]; exact P.rep_ne_zero)).mp
      (by simpa [u₀, v₀, joinUV_split, Projectivization.mk_rep] using hP)
  refine mem_closure_mk_of_forall_delta P.rep_ne_zero fun δ hδ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp P.rep_ne_zero
  obtain ⟨qu, qv, hquv, hqu_lt, hqv_lt⟩ :=
    mem_closure_affineOrbit_approx hm4 huv₀ (min δ |P.rep k₀|) (lt_min hδ (abs_pos.mpr hk₀))
  have hcoord : ∀ (r : ℝ), min δ |P.rep k₀| ≤ r → ∀ k : Fin (2 * m),
      |((joinUV qu qv k : ℚ) : ℝ) - P.rep k| < r := fun r hr k ↦ by
    by_cases hk : k.1 < m
    · rw [show k = uCoord ⟨k.1, hk⟩ from Fin.ext (val_uCoord ⟨k.1, hk⟩).symm]
      simpa [u₀] using (hqu_lt ⟨k.1, hk⟩).trans_le hr
    · rw [show k = vCoord ⟨k.1 - m, by omega⟩ from Fin.ext (by rw [val_vCoord]; dsimp; omega)]
      simpa [v₀] using (hqv_lt ⟨k.1 - m, by omega⟩).trans_le hr
  have hq_ne : joinUV qu qv ≠ 0 := fun h ↦ by
    have hlt := hcoord |P.rep k₀| (min_le_right _ _) k₀
    rw [h, Pi.zero_apply, Rat.cast_zero, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  exact ⟨fun k ↦ ((joinUV qu qv k : ℚ) : ℝ), hcoord δ (min_le_left _ _),
    fun h ↦ hq_ne (funext fun k ↦ Rat.cast_eq_zero.mp (congrFun h k)),
    ⟨Projectivization.mk ℚ (joinUV qu qv) hq_ne,
      (mem_affineOrbitPointSet_mk_iff qu qv hq_ne).mpr hquv, ratToRealProj_mk (joinUV qu qv) hq_ne⟩⟩

/-- Subtype `Dense` formulation of `dense_ratPoints_affineOrbitPointSet_euclidean`. -/
theorem dense_subtype_ratPoints_affineOrbitPointSet_euclidean {m : ℕ} (hm4 : 4 ≤ m) :
    Dense {P : affineOrbitPointSet ℝ m | P.1 ∈ ratToRealProj '' affineOrbitPointSet ℚ m} :=
  dense_subtype_of_subset_closure Projectivization.instTopologicalSpace
    ratToRealProj_affineOrbitPointSet_subset (dense_ratPoints_affineOrbitPointSet_euclidean hm4)

/-- **Projective Zariski density of rational points on $X_m$** (`millicharge.tex`, Footnote 5 &
line 277): for $m \ge 4$, $\mathbb{Q}$-points are dense in $X_m(\mathbb{R})$ with respect to
`Projectivization.projZariskiTopology`. -/
theorem dense_ratPoints_affineOrbitPointSet_projZariski {m : ℕ} (hm4 : 4 ≤ m) :
    affineOrbitPointSet ℝ m ⊆
      @closure (ℙ ℝ (Fin (2 * m) → ℝ)) (Projectivization.projZariskiTopology ℝ (Fin (2 * m)))
        (ratToRealProj '' affineOrbitPointSet ℚ m) :=
  (dense_ratPoints_affineOrbitPointSet_euclidean hm4).trans (closure_subset_projZariskiClosure _)

/-- Subtype `Dense` formulation of `dense_ratPoints_affineOrbitPointSet_projZariski`. -/
theorem dense_subtype_ratPoints_affineOrbitPointSet_projZariski {m : ℕ} (hm4 : 4 ≤ m) :
    @Dense (affineOrbitPointSet ℝ m)
      (@instTopologicalSpaceSubtype (ℙ ℝ (Fin (2 * m) → ℝ))
        (fun P ↦ P ∈ affineOrbitPointSet ℝ m)
        (Projectivization.projZariskiTopology ℝ (Fin (2 * m))))
      {P : affineOrbitPointSet ℝ m | P.1 ∈ ratToRealProj '' affineOrbitPointSet ℚ m} :=
  dense_subtype_of_subset_closure (Projectivization.projZariskiTopology ℝ (Fin (2 * m)))
    ratToRealProj_affineOrbitPointSet_subset (dense_ratPoints_affineOrbitPointSet_projZariski hm4)

end AffineOrbitDensity

end Papers.arxiv_2610_26092

end
