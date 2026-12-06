module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18736.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bhatia--Šemrl Characterization of Birkhoff--James Orthogonality

This module formalizes the Bhatia--Šemrl characterization of Birkhoff--James orthogonality for
bounded linear operators on a complex Hilbert space $\mathcal{H}$: for $A, T \in
\mathcal{B}(\mathcal{H})$, $A \perp_B T$ if and only if there exists a norming sequence $(x_n)$
for $A$ such that $\lim_{n \to \infty} \langle A x_n, T x_n \rangle = 0$.

## Main declarations

* `birkhoffOrth_iff_exists_normingSeq`: characterization of `BirkhoffOrth A T` via norming
  sequences for nontrivial Hilbert spaces.
* `birkhoffOrth_iff_exists_normingSeq_of_ne_zero`: characterization of `BirkhoffOrth A T` for
  any nonzero operator $A \neq 0$ (which automatically forces $\mathcal{H}$ to be nontrivial).
* `subsingleton_birkhoffOrth_not_exists_normingSeq`: degenerate $\mathcal{H} = \{0\}$
  counterexample showing `birkhoffOrth_iff_exists_normingSeq` requires `[Nontrivial H]` at
  $A = 0$.

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`):
  - Section 2, Lemma 2.1 (`Manuscript.tex:204-208`).

## Formalization Notes

* Lemma 2.1 (`Manuscript.tex:204-208`) states the norming-sequence characterization for all
  $A, T \in \mathcal{B}(\mathcal{H})$ without excluding $\mathcal{H} = \{0\}$. When
  $\mathcal{H} = \{0\}$ (`[Subsingleton H]`), $A = T = 0$ satisfies $0 \perp_B 0$, while no unit
  vector (and hence no norming sequence) exists in $\mathcal{H}$
  (`subsingleton_birkhoffOrth_not_exists_normingSeq`). For nonzero $A \neq 0$, nontriviality holds
  automatically (`birkhoffOrth_iff_exists_normingSeq_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

section Helpers

private theorem exists_unit_vec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ∃ x : H, ‖x‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨(‖v‖⁻¹ : ℂ) • v, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (norm_pos_iff.mpr hv), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem norm_add_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) (c : ℂ) :
    ‖u + c • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (c * ⟪u, v⟫_ℂ).re + ‖c‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← Complex.ofReal_inj]
  push_cast
  have h1 : (‖u + c • v‖ : ℂ) ^ 2 = ⟪u + c • v, u + c • v⟫_ℂ := by simp
  have h2 : (‖u‖ : ℂ) ^ 2 = ⟪u, u⟫_ℂ := by simp
  have h3 : (‖c‖ : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2 = ⟪c • v, c • v⟫_ℂ := by
    have hv : (‖v‖ : ℂ) ^ 2 = ⟪v, v⟫_ℂ := by simp
    have hc : (‖c‖ : ℂ) ^ 2 = starRingEnd ℂ c * c := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc, hv]
  have hcross : ⟪u, c • v⟫_ℂ + ⟪c • v, u⟫_ℂ = (2 * (c * ⟪u, v⟫_ℂ).re : ℝ) := by
    rw [inner_smul_right, inner_smul_left, ← inner_conj_symm v u,
      ← map_mul (starRingEnd ℂ) c ⟪u, v⟫_ℂ, Complex.add_conj]
  rw [h1, h2, h3, inner_add_left, inner_add_right, inner_add_right]
  push_cast at hcross ⊢
  linear_combination hcross

private theorem birkhoffOrth_of_normingSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A T : H →L[ℂ] H} {x : ℕ → H}
    (hx : IsNormingSeq A x)
    (hinner : Tendsto (fun n ↦ ⟪A (x n), T (x n)⟫_ℂ) atTop (𝓝 0)) :
    BirkhoffOrth A T := by
  rw [isNormingSeq_iff] at hx
  rw [birkhoffOrth_iff]
  intro c
  have hsq : Tendsto (fun n ↦ ‖A (x n)‖ ^ 2 + 2 * (c * ⟪A (x n), T (x n)⟫_ℂ).re)
      atTop (𝓝 (‖A‖ ^ 2 + 2 * (c * 0).re)) := by
    refine (hx.2.pow 2).add (Tendsto.const_mul 2 ?_)
    exact Complex.continuous_re.continuousAt.tendsto.comp (hinner.const_mul c)
  simp only [mul_zero, Complex.zero_re, add_zero] at hsq
  have hle : ∀ n, ‖A (x n)‖ ^ 2 + 2 * (c * ⟪A (x n), T (x n)⟫_ℂ).re ≤ ‖A + c • T‖ ^ 2 := by
    intro n
    have h1 : ‖A (x n)‖ ^ 2 + 2 * (c * ⟪A (x n), T (x n)⟫_ℂ).re ≤
        ‖(A + c • T) (x n)‖ ^ 2 := by
      simp only [add_apply, smul_apply]
      rw [norm_add_smul_sq]
      have : 0 ≤ ‖c‖ ^ 2 * ‖T (x n)‖ ^ 2 := by positivity
      linarith
    have h2 : ‖(A + c • T) (x n)‖ ^ 2 ≤ ‖A + c • T‖ ^ 2 := by
      have h3 : ‖(A + c • T) (x n)‖ ≤ ‖A + c • T‖ := by
        simpa [hx.1 n] using (A + c • T).le_opNorm (x n)
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    linarith
  have hlim : ‖A‖ ^ 2 ≤ ‖A + c • T‖ ^ 2 :=
    le_of_tendsto_of_tendsto' hsq tendsto_const_nhds hle
  nlinarith [norm_nonneg A, norm_nonneg (A + c • T)]

private def approxInnerSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A T : H →L[ℂ] H) (δ : ℝ) : Set ℂ :=
  { z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ ‖A‖ ^ 2 - δ ≤ ‖A x‖ ^ 2 ∧ z = ⟪A x, T x⟫_ℂ }

private theorem exists_unit_norm_gt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖A‖) :
    ∃ x : H, ‖x‖ = 1 ∧ r < ‖A x‖ := by
  by_contra! hall
  have hop : ‖A‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound A hr0 fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hu : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hy), inv_mul_cancel₀ hyn]
      have hle := hall (((‖y‖⁻¹ : ℝ) : ℂ) • y) hu
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hy)] at hle
      rw [mul_comm]
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hle
  linarith

private theorem approxInnerSet_nonempty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (A T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    (approxInnerSet A T δ).Nonempty := by
  by_cases hA : ‖A‖ ^ 2 ≤ δ
  · obtain ⟨x, hx⟩ := exists_unit_vec H
    exact ⟨⟪A x, T x⟫_ℂ, x, hx, by nlinarith [sq_nonneg ‖A x‖], rfl⟩
  · push Not at hA
    have hApos : 0 < ‖A‖ := by nlinarith [norm_nonneg A]
    set r := Real.sqrt (‖A‖ ^ 2 - δ)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr : r < ‖A‖ := by
      rw [Real.sqrt_lt' hApos]
      linarith
    obtain ⟨x, hx1, hxr⟩ := exists_unit_norm_gt A hr0 hr
    refine ⟨⟪A x, T x⟫_ℂ, x, hx1, ?_, rfl⟩
    have hsq : r ^ 2 < ‖A x‖ ^ 2 := pow_lt_pow_left₀ hxr hr0 (by norm_num)
    have hr_sq : r ^ 2 = ‖A‖ ^ 2 - δ := Real.sq_sqrt (by linarith)
    linarith

private def hopfVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₁ e₂ : H) (u : ℂ × ℂ) : H :=
  u.1 • e₁ + u.2 • e₂

private theorem hopfVec_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) (u : ℂ × ℂ) :
    ‖hopfVec e₁ e₂ u‖ ^ 2 = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  unfold hopfVec
  have h12 : ⟪u.1 • e₁, u.2 • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hadd : u.1 • e₁ + u.2 • e₂ = u.1 • e₁ + (1 : ℂ) • (u.2 • e₂) := by simp
  rw [hadd, norm_add_smul_sq, one_mul, h12, Complex.zero_re, norm_one, one_pow, one_mul,
    norm_smul, norm_smul, he₁, he₂, mul_one, mul_one]
  ring

private noncomputable def hopfMap (u : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (‖u.1‖ ^ 2 - ‖u.2‖ ^ 2,
   2 * (u.1 * starRingEnd ℂ u.2).re,
   2 * (u.1 * starRingEnd ℂ u.2).im)

private def sphereNormSq (r : ℝ × ℝ × ℝ) : ℝ :=
  r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2

private theorem hopfMap_sphere {u : ℂ × ℂ} (hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1) :
    sphereNormSq (hopfMap u) = 1 := by
  unfold sphereNormSq hopfMap
  have hnsq : (u.1 * starRingEnd ℂ u.2).re ^ 2 + (u.1 * starRingEnd ℂ u.2).im ^ 2 =
      ‖u.1‖ ^ 2 * ‖u.2‖ ^ 2 := by
    have h1 : (u.1 * starRingEnd ℂ u.2).re ^ 2 + (u.1 * starRingEnd ℂ u.2).im ^ 2 =
        Complex.normSq (u.1 * starRingEnd ℂ u.2) := by
      rw [Complex.normSq_apply]
      ring
    rw [h1, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith

private noncomputable def hopfInv (r : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  if r.1 = -1 then ((0 : ℂ), (1 : ℂ))
  else
    let s := Real.sqrt ((1 + r.1) / 2)
    ((s : ℂ), ⟨r.2.1 / (2 * s), -r.2.2 / (2 * s)⟩)

private theorem hopfInv_norm_sq {r : ℝ × ℝ × ℝ} (hr : sphereNormSq r = 1) :
    ‖(hopfInv r).1‖ ^ 2 + ‖(hopfInv r).2‖ ^ 2 = 1 := by
  unfold hopfInv sphereNormSq at *
  split_ifs with h1
  · simp
  · dsimp only
    have hr1 : -1 < r.1 := by
      have : r.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg r.2.1, sq_nonneg r.2.2]
      have : -1 ≤ r.1 := by nlinarith
      exact lt_of_le_of_ne this (Ne.symm h1)
    set s := Real.sqrt ((1 + r.1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = (1 + r.1) / 2 := Real.sq_sqrt (by linarith)
    have hn1 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn2 : ‖(⟨r.2.1 / (2 * s), -r.2.2 / (2 * s)⟩ : ℂ)‖ ^ 2 =
        (r.2.1 / (2 * s)) ^ 2 + (-r.2.2 / (2 * s)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hn1, hn2]
    have h4s : 4 * s ^ 2 ≠ 0 := by nlinarith
    field_simp
    nlinarith

private theorem hopfMap_hopfInv {r : ℝ × ℝ × ℝ} (hr : sphereNormSq r = 1) :
    hopfMap (hopfInv r) = r := by
  rcases r with ⟨r₁, r₂, r₃⟩
  unfold hopfInv hopfMap sphereNormSq at *
  split_ifs with h1
  · subst h1
    have hr2 : r₂ = 0 := by nlinarith [sq_nonneg r₂, sq_nonneg r₃]
    have hr3 : r₃ = 0 := by nlinarith [sq_nonneg r₂, sq_nonneg r₃]
    simp [hr2, hr3]
  · dsimp only
    have hr1 : -1 < r₁ := by
      have : r₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg r₂, sq_nonneg r₃]
      have : -1 ≤ r₁ := by nlinarith
      exact lt_of_le_of_ne this (Ne.symm h1)
    set s := Real.sqrt ((1 + r₁) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = (1 + r₁) / 2 := Real.sq_sqrt (by linarith)
    have hn1 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn2 : ‖(⟨r₂ / (2 * s), -r₃ / (2 * s)⟩ : ℂ)‖ ^ 2 =
        (r₂ / (2 * s)) ^ 2 + (-r₃ / (2 * s)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hprod : ((s : ℂ) * starRingEnd ℂ ⟨r₂ / (2 * s), -r₃ / (2 * s)⟩) =
        ⟨r₂ / 2, r₃ / 2⟩ := by
      apply Complex.ext <;> simp <;> field_simp
    ext
    · dsimp only
      rw [hn1, hn2]
      have h4s : 4 * s ^ 2 ≠ 0 := by nlinarith
      field_simp
      nlinarith
    · dsimp only
      rw [hprod]
      ring
    · dsimp only
      rw [hprod]
      ring

private noncomputable def hopfConst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₁ e₂ : H) (B : H →L[ℂ] H) : ℂ :=
  (⟪e₁, B e₁⟫_ℂ + ⟪e₂, B e₂⟫_ℂ) / 2

private noncomputable def hopfLin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₁ e₂ : H) (B : H →L[ℂ] H) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun r :=
    (r.1 : ℂ) * ((⟪e₁, B e₁⟫_ℂ - ⟪e₂, B e₂⟫_ℂ) / 2) +
    (r.2.1 : ℂ) * ((⟪e₁, B e₂⟫_ℂ + ⟪e₂, B e₁⟫_ℂ) / 2) +
    (r.2.2 : ℂ) * (Complex.I * (⟪e₂, B e₁⟫_ℂ - ⟪e₁, B e₂⟫_ℂ) / 2)
  map_add' r s := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
    ring
  map_smul' c r := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring

private theorem inner_hopfVec_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₁ e₂ : H) (B : H →L[ℂ] H) {u : ℂ × ℂ} (hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1) :
    ⟪hopfVec e₁ e₂ u, B (hopfVec e₁ e₂ u)⟫_ℂ =
      hopfConst e₁ e₂ B + hopfLin e₁ e₂ B (hopfMap u) := by
  unfold hopfVec hopfConst hopfLin hopfMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have huc : (‖u.1‖ : ℂ) ^ 2 + (‖u.2‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  have hu1 : starRingEnd ℂ u.1 * u.1 = ((1 + (‖u.1‖ ^ 2 - ‖u.2‖ ^ 2)) / 2 : ℝ) := by
    have h := Complex.mul_conj u.1
    rw [mul_comm, Complex.normSq_eq_norm_sq] at h
    push_cast at h ⊢
    field_simp
    linear_combination 2 * h + huc
  have hu2 : starRingEnd ℂ u.2 * u.2 = ((1 - (‖u.1‖ ^ 2 - ‖u.2‖ ^ 2)) / 2 : ℝ) := by
    have h := Complex.mul_conj u.2
    rw [mul_comm, Complex.normSq_eq_norm_sq] at h
    push_cast at h ⊢
    field_simp
    linear_combination 2 * h + huc
  set w := u.1 * starRingEnd ℂ u.2
  have hw12 : starRingEnd ℂ u.1 * u.2 =
      ((w.re : ℂ) - (w.im : ℂ) * Complex.I) := by
    have hw : starRingEnd ℂ w = starRingEnd ℂ u.1 * u.2 := by
      simp [w, mul_comm]
    conv_lhs => rw [← hw, ← Complex.re_add_im w]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hw21 : starRingEnd ℂ u.2 * u.1 =
      ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
    have hw : w = starRingEnd ℂ u.2 * u.1 := by simp [w, mul_comm]
    conv_lhs => rw [← hw, ← Complex.re_add_im w]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  push_cast at hu1 hu2 ⊢
  linear_combination ⟪e₁, B e₁⟫_ℂ * hu1 + ⟪e₂, B e₂⟫_ℂ * hu2 +
    ⟪e₁, B e₂⟫_ℂ * hw12 + ⟪e₂, B e₁⟫_ℂ * hw21

private theorem cauchy_schwarz_three (r s : ℝ × ℝ × ℝ) :
    (r.1 * s.1 + r.2.1 * s.2.1 + r.2.2 * s.2.2) ^ 2 ≤
      sphereNormSq r * sphereNormSq s := by
  unfold sphereNormSq
  nlinarith [sq_nonneg (r.1 * s.2.1 - r.2.1 * s.1),
    sq_nonneg (r.1 * s.2.2 - r.2.2 * s.1),
    sq_nonneg (r.2.1 * s.2.2 - r.2.2 * s.2.1)]

private theorem sphereNormSq_convex_le_one {p₁ p₂ : ℝ × ℝ × ℝ}
    (hp₁ : sphereNormSq p₁ = 1) (hp₂ : sphereNormSq p₂ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sphereNormSq (a • p₁ + b • p₂) ≤ 1 := by
  have hcs := cauchy_schwarz_three p₁ p₂
  rw [hp₁, hp₂, mul_one] at hcs
  have hdot : p₁.1 * p₂.1 + p₁.2.1 * p₂.2.1 + p₁.2.2 * p₂.2.2 ≤ 1 := by nlinarith
  have hab0 : 0 ≤ 2 * a * b := by positivity
  unfold sphereNormSq at hp₁ hp₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hexp :
      (a * p₁.1 + b * p₂.1) ^ 2 + (a * p₁.2.1 + b * p₂.2.1) ^ 2 +
        (a * p₁.2.2 + b * p₂.2.2) ^ 2 =
      a ^ 2 * (p₁.1 ^ 2 + p₁.2.1 ^ 2 + p₁.2.2 ^ 2) +
        b ^ 2 * (p₂.1 ^ 2 + p₂.2.1 ^ 2 + p₂.2.2 ^ 2) +
        2 * a * b * (p₁.1 * p₂.1 + p₁.2.1 * p₂.2.1 + p₁.2.2 * p₂.2.2) := by ring
  rw [hexp, hp₁, hp₂]
  nlinarith

private theorem exists_ker_hopfLin_ne_zero (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ) :
    ∃ v : ℝ × ℝ × ℝ, L v = 0 ∧ v ≠ 0 := by
  by_contra! hall
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hall v (LinearMap.mem_ker.mp hv)
  have hker : Module.finrank ℝ (LinearMap.ker L) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hrank := L.finrank_range_add_finrank_ker
  rw [hker, add_zero] at hrank
  have hdom : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
    simp [Module.finrank_prod, Module.finrank_self]
  have hcod : Module.finrank ℝ (LinearMap.range L) ≤ 2 := by
    calc Module.finrank ℝ (LinearMap.range L)
        ≤ Module.finrank ℝ ℂ := Submodule.finrank_le _
      _ = 2 := by simp [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod]
  linarith

private theorem exists_sphere_ray {p v : ℝ × ℝ × ℝ}
    (hp : sphereNormSq p ≤ 1) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ sphereNormSq (p + s • v) = 1 := by
  have hvpos : 0 < sphereNormSq v := by
    unfold sphereNormSq
    rcases v with ⟨v₁, v₂, v₃⟩
    have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 ∨ v₃ ≠ 0 := by
      by_contra! h
      exact hv (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    rcases hne with h1 | h2 | h3
    · have : 0 < v₁ ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg v₂, sq_nonneg v₃]
    · have : 0 < v₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg v₁, sq_nonneg v₃]
    · have : 0 < v₃ ^ 2 := sq_pos_of_ne_zero h3
      nlinarith [sq_nonneg v₁, sq_nonneg v₂]
  set g : ℝ → ℝ := fun s ↦ sphereNormSq (p + s • v) - 1
  have hg_cont : Continuous g := by
    unfold g sphereNormSq
    fun_prop
  have hg0 : g 0 ≤ 0 := by
    simp [g, hp]
  set d := p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2
  set S := (2 * |d| + 2) / sphereNormSq v + 1
  have hS_pos : 0 ≤ S := by positivity
  have hgS : 0 ≤ g S := by
    have hquad : sphereNormSq (p + S • v) =
        sphereNormSq p + 2 * S * d + S ^ 2 * sphereNormSq v := by
      unfold sphereNormSq d
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hp0 : 0 ≤ sphereNormSq p := by
      unfold sphereNormSq
      positivity
    have hSd : -|d| ≤ d := neg_abs_le d
    have hS_ge : (2 * |d| + 2) ≤ S * sphereNormSq v := by
      have : S * sphereNormSq v = (2 * |d| + 2) + sphereNormSq v := by
        unfold S
        field_simp [ne_of_gt hvpos]
      linarith
    have hS_ge1 : 1 ≤ S := by
      have : 0 ≤ (2 * |d| + 2) / sphereNormSq v := by positivity
      linarith
    dsimp only [g]
    nlinarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g S) := ⟨hg0, hgS⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hS_pos hg_cont.continuousOn hmem
  exact ⟨s, hs.1, sub_eq_zero.mp hgs⟩

private theorem approxInnerSet_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A T : H →L[ℂ] H) (δ : ℝ) :
    Convex ℝ (approxInnerSet A T δ) := by
  rintro z₁ ⟨x₁, hx₁, hAx₁, rfl⟩ z₂ ⟨x₂, hx₂, hAx₂, rfl⟩ a b ha hb hab
  by_cases hdep : ∃ c : ℂ, x₂ = c • x₁
  · obtain ⟨c, rfl⟩ := hdep
    have hc : ‖c‖ = 1 := by
      rw [norm_smul, hx₁, mul_one] at hx₂
      exact hx₂
    have hcc : starRingEnd ℂ c * c = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    have hz_eq : ⟪A (c • x₁), T (c • x₁)⟫_ℂ = ⟪A x₁, T x₁⟫_ℂ := by
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
    rw [hz_eq, ← add_smul, hab, one_smul]
    exact ⟨x₁, hx₁, hAx₁, rfl⟩
  · push Not at hdep
    set e₁ := x₁
    set y := x₂ - ⟪e₁, x₂⟫_ℂ • e₁
    have hy0 : y ≠ 0 := by
      intro hy
      exact hdep ⟪e₁, x₂⟫_ℂ (sub_eq_zero.mp hy)
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set e₂ := (‖y‖⁻¹ : ℂ) • y
    have he₁ : ‖e₁‖ = 1 := hx₁
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hyn, inv_mul_cancel₀ (ne_of_gt hyn)]
    have horth : ⟪e₁, e₂⟫_ℂ = 0 := by
      have he₁1 : ⟪e₁, e₁⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [he₁]
      rw [inner_smul_right]
      dsimp only [y]
      rw [inner_sub_right, inner_smul_right, he₁1]
      ring
    set u₁ : ℂ × ℂ := (1, 0)
    set u₂ : ℂ × ℂ := (⟪e₁, x₂⟫_ℂ, (‖y‖ : ℂ))
    have hv₁ : hopfVec e₁ e₂ u₁ = x₁ := by
      simp [hopfVec, u₁, e₁]
    have hv₂ : hopfVec e₁ e₂ u₂ = x₂ := by
      dsimp only [hopfVec, u₂, e₂]
      rw [← mul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hyn)), one_smul]
      simp [y]
    have hu₁ : ‖u₁.1‖ ^ 2 + ‖u₁.2‖ ^ 2 = 1 := by simp [u₁]
    have hu₂ : ‖u₂.1‖ ^ 2 + ‖u₂.2‖ ^ 2 = 1 := by
      rw [← hopfVec_norm_sq he₁ he₂ horth u₂, hv₂, hx₂, one_pow]
    set B_T := A.adjoint.comp T
    set B_A := A.adjoint.comp A
    have hinner_T : ∀ w : H, ⟪A w, T w⟫_ℂ = ⟪w, B_T w⟫_ℂ := fun w ↦ by
      simp [B_T, ContinuousLinearMap.adjoint_inner_right]
    have hinner_A : ∀ w : H, ‖A w‖ ^ 2 = (⟪w, B_A w⟫_ℂ).re := fun w ↦ by
      have h1 : ⟪A w, A w⟫_ℂ = ⟪w, B_A w⟫_ℂ := by
        simp [B_A, ContinuousLinearMap.adjoint_inner_right]
      rw [← h1]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (A w)).symm
    obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := exists_ker_hopfLin_ne_zero (hopfLin e₁ e₂ B_T)
    set L_A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := Complex.reLm.comp (hopfLin e₁ e₂ B_A)
    set v : ℝ × ℝ × ℝ := if 0 ≤ L_A v₀ then v₀ else -v₀
    have hv_ne : v ≠ 0 := by
      dsimp only [v]
      split_ifs <;> simp [hv₀_ne]
    have hv_ker : hopfLin e₁ e₂ B_T v = 0 := by
      dsimp only [v]
      split_ifs
      · exact hv₀_ker
      · rw [map_neg, hv₀_ker, neg_zero]
    have hv_LA : 0 ≤ L_A v := by
      dsimp only [v]
      split_ifs with h
      · exact h
      · rw [map_neg]
        linarith
    set p := a • hopfMap u₁ + b • hopfMap u₂
    have hp : sphereNormSq p ≤ 1 :=
      sphereNormSq_convex_le_one (hopfMap_sphere hu₁) (hopfMap_sphere hu₂) ha hb hab
    obtain ⟨s, hs0, hspv⟩ := exists_sphere_ray hp hv_ne
    set r := p + s • v
    set u := hopfInv r
    have hu : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 := hopfInv_norm_sq hspv
    have hhopf_u : hopfMap u = r := hopfMap_hopfInv hspv
    set x := hopfVec e₁ e₂ u
    refine ⟨x, ?_, ?_, ?_⟩
    · have : ‖x‖ ^ 2 = 1 := by rw [hopfVec_norm_sq he₁ he₂ horth u, hu]
      nlinarith [norm_nonneg x]
    · rw [hinner_A x, inner_hopfVec_eq e₁ e₂ B_A hu, hhopf_u]
      have hre : (hopfConst e₁ e₂ B_A + hopfLin e₁ e₂ B_A r).re =
          (hopfConst e₁ e₂ B_A).re + L_A r := rfl
      rw [hre]
      have hLA_r : L_A r = a * L_A (hopfMap u₁) + b * L_A (hopfMap u₂) + s * L_A v := by
        simp only [r, p, map_add, map_smul, smul_eq_mul]
      have hAx1_eq : ‖A x₁‖ ^ 2 = (hopfConst e₁ e₂ B_A).re + L_A (hopfMap u₁) := by
        rw [← hv₁, hinner_A, inner_hopfVec_eq e₁ e₂ B_A hu₁]
        rfl
      have hAx2_eq : ‖A x₂‖ ^ 2 = (hopfConst e₁ e₂ B_A).re + L_A (hopfMap u₂) := by
        rw [← hv₂, hinner_A, inner_hopfVec_eq e₁ e₂ B_A hu₂]
        rfl
      have hconst_split : (hopfConst e₁ e₂ B_A).re =
          a * (hopfConst e₁ e₂ B_A).re + b * (hopfConst e₁ e₂ B_A).re := by
        rw [← add_mul, hab, one_mul]
      rw [hLA_r]
      have h0 : 0 ≤ s * L_A v := mul_nonneg hs0 hv_LA
      nlinarith
    · rw [hinner_T x, inner_hopfVec_eq e₁ e₂ B_T hu, hhopf_u]
      have hLT_r : hopfLin e₁ e₂ B_T r =
          a • hopfLin e₁ e₂ B_T (hopfMap u₁) + b • hopfLin e₁ e₂ B_T (hopfMap u₂) := by
        simp only [r, p, map_add, map_smul, hv_ker, smul_zero, add_zero]
      have hz1_eq : ⟪A x₁, T x₁⟫_ℂ = hopfConst e₁ e₂ B_T + hopfLin e₁ e₂ B_T (hopfMap u₁) := by
        rw [← hv₁, hinner_T, inner_hopfVec_eq e₁ e₂ B_T hu₁]
      have hz2_eq : ⟪A x₂, T x₂⟫_ℂ = hopfConst e₁ e₂ B_T + hopfLin e₁ e₂ B_T (hopfMap u₂) := by
        rw [← hv₂, hinner_T, inner_hopfVec_eq e₁ e₂ B_T hu₂]
      rw [hLT_r, hz1_eq, hz2_eq, smul_add, smul_add]
      have hc_split : (a + b) • hopfConst e₁ e₂ B_T = hopfConst e₁ e₂ B_T := by
        rw [hab, one_smul]
      conv_rhs => rw [← hc_split, add_smul]
      abel

private theorem zero_mem_closure_approxInnerSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A T : H →L[ℂ] H}
    (horth : BirkhoffOrth A T) (hA : A ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℂ) ∈ closure (approxInnerSet A T δ) := by
  by_contra h0
  have hne := approxInnerSet_nonempty A T hδ
  have hconv := (approxInnerSet_convex A T δ).closure
  obtain ⟨f, u, hfu0, hfu⟩ := geometric_hahn_banach_point_closed hconv isClosed_closure h0
  rw [map_zero] at hfu0
  set w : ℂ := ⟨f 1, f Complex.I⟩
  have hfz : ∀ z : ℂ, f z = (starRingEnd ℂ w * z).re := by
    intro z
    have hdecomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp [w, smul_eq_mul, Complex.mul_re]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw
    obtain ⟨z₀, hz₀⟩ := hne
    have h1 := hfu z₀ (subset_closure hz₀)
    rw [hfz z₀, hw] at h1
    simp at h1
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  set M := Real.sqrt (max 0 (‖A‖ ^ 2 - δ))
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM_lt : M < ‖A‖ := by
    rw [Real.sqrt_lt' hA_pos]
    exact max_lt (sq_pos_of_pos hA_pos) (by linarith)
  set t1 := (‖A‖ - M) / (2 * (‖w‖ * ‖T‖ + 1))
  set t2 := u / (‖w‖ ^ 2 * ‖T‖ ^ 2 + 1)
  set t := min t1 t2
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  set c : ℂ := ((-t : ℝ) : ℂ) * starRingEnd ℂ w
  have hc_norm : ‖c‖ = t * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      Complex.norm_conj]
  set r := max ((‖A‖ + M) / 2) (Real.sqrt (max 0 (‖A‖ ^ 2 - t * u)))
  have hr0 : 0 ≤ r := le_trans (by positivity) (le_max_left _ _)
  have hr_lt : r < ‖A‖ := by
    refine max_lt (by linarith) ?_
    rw [Real.sqrt_lt' hA_pos]
    exact max_lt (sq_pos_of_pos hA_pos) (by nlinarith)
  have hop : ‖A + c • T‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound (A + c • T) hr0 fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · set x := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hx1 : ‖x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hy), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      have hx_le : ‖(A + c • T) x‖ ≤ r := by
        by_cases hAx : ‖A x‖ ^ 2 < ‖A‖ ^ 2 - δ
        · have hAxM : ‖A x‖ ≤ M := by
            have : ‖A x‖ ≤ Real.sqrt (‖A x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).ge
            exact this.trans (Real.sqrt_le_sqrt (le_max_of_le_right hAx.le))
          have ht_le1 : t * (‖w‖ * ‖T‖) ≤ (‖A‖ - M) / 2 := by
            have ht1 : t ≤ t1 := min_le_left _ _
            have hpos1 : 0 < ‖w‖ * ‖T‖ + 1 := by positivity
            have : t * (‖w‖ * ‖T‖ + 1) ≤ (‖A‖ - M) / 2 := by
              calc t * (‖w‖ * ‖T‖ + 1) ≤ t1 * (‖w‖ * ‖T‖ + 1) := by gcongr
                _ = (‖A‖ - M) / 2 := by
                  dsimp only [t1]
                  field_simp [ne_of_gt hpos1]
            nlinarith
          have hTx : ‖T x‖ ≤ ‖T‖ := by simpa [hx1] using T.le_opNorm x
          calc ‖(A + c • T) x‖ = ‖A x + c • T x‖ := by simp
            _ ≤ ‖A x‖ + ‖c • T x‖ := norm_add_le _ _
            _ = ‖A x‖ + ‖c‖ * ‖T x‖ := by rw [norm_smul]
            _ ≤ M + (t * ‖w‖) * ‖T‖ := by rw [hc_norm]; gcongr
            _ ≤ (‖A‖ + M) / 2 := by linarith
            _ ≤ r := le_max_left _ _
        · push Not at hAx
          have hz_mem : ⟪A x, T x⟫_ℂ ∈ approxInnerSet A T δ := ⟨x, hx1, hAx, rfl⟩
          have hfz_gt : u < (starRingEnd ℂ w * ⟪A x, T x⟫_ℂ).re := by
            rw [← hfz]
            exact hfu _ (subset_closure hz_mem)
          have hcz_re : (c * ⟪A x, T x⟫_ℂ).re = -t * (starRingEnd ℂ w * ⟪A x, T x⟫_ℂ).re := by
            dsimp only [c]
            rw [← Complex.real_smul, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
          have ht_le2 : t * (‖w‖ ^ 2 * ‖T‖ ^ 2) ≤ u := by
            have ht2 : t ≤ t2 := min_le_right _ _
            have hpos2 : 0 < ‖w‖ ^ 2 * ‖T‖ ^ 2 + 1 := by positivity
            have : t * (‖w‖ ^ 2 * ‖T‖ ^ 2 + 1) ≤ u := by
              calc t * (‖w‖ ^ 2 * ‖T‖ ^ 2 + 1) ≤ t2 * (‖w‖ ^ 2 * ‖T‖ ^ 2 + 1) := by gcongr
                _ = u := by
                  dsimp only [t2]
                  exact div_mul_cancel₀ _ (ne_of_gt hpos2)
            nlinarith
          have hAx2 : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by simpa [hx1] using A.le_opNorm x) 2
          have hTx : ‖T x‖ ≤ ‖T‖ := by simpa [hx1] using T.le_opNorm x
          have hsq : ‖(A + c • T) x‖ ^ 2 ≤ max 0 (‖A‖ ^ 2 - t * u) := by
            simp only [add_apply, smul_apply]
            rw [norm_add_smul_sq, hcz_re, hc_norm]
            have hTx2 : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTx 2
            have ht2_le : t ^ 2 * ‖w‖ ^ 2 * ‖T x‖ ^ 2 ≤ t * u := by
              calc t ^ 2 * ‖w‖ ^ 2 * ‖T x‖ ^ 2
                  ≤ t ^ 2 * ‖w‖ ^ 2 * ‖T‖ ^ 2 := by gcongr
                _ = t * (t * (‖w‖ ^ 2 * ‖T‖ ^ 2)) := by ring
                _ ≤ t * u := by gcongr
            exact le_max_of_le_right (by nlinarith)
          have hsqrt : ‖(A + c • T) x‖ ≤ Real.sqrt (max 0 (‖A‖ ^ 2 - t * u)) := by
            calc ‖(A + c • T) x‖ = Real.sqrt (‖(A + c • T) x‖ ^ 2) :=
                  (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (max 0 (‖A‖ ^ 2 - t * u)) := Real.sqrt_le_sqrt hsq
          exact hsqrt.trans (le_max_right _ _)
      have hy_eq : y = ((‖y‖ : ℝ) : ℂ) • x := by
        simp [x, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)]
      calc ‖(A + c • T) y‖ = ‖(A + c • T) (((‖y‖ : ℝ) : ℂ) • x)‖ := by
            conv_lhs => rw [hy_eq]
        _ = ‖y‖ * ‖(A + c • T) x‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg y)]
        _ ≤ ‖y‖ * r := by gcongr
        _ = r * ‖y‖ := mul_comm _ _
  rw [birkhoffOrth_iff] at horth
  linarith [horth c]

private theorem exists_normingSeq_of_birkhoffOrth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {A T : H →L[ℂ] H}
    (horth : BirkhoffOrth A T) :
    ∃ x : ℕ → H, IsNormingSeq A x ∧
      Tendsto (fun n ↦ ⟪A (x n), T (x n)⟫_ℂ) atTop (𝓝 0) := by
  by_cases hA : A = 0
  · obtain ⟨x₀, hx₀⟩ := exists_unit_vec H
    refine ⟨fun _ ↦ x₀, ?_, ?_⟩
    · rw [isNormingSeq_iff]
      refine ⟨fun _ ↦ hx₀, ?_⟩
      simp [hA]
    · simp [hA]
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hstep : ∀ n : ℕ, ∃ xn : H, ‖xn‖ = 1 ∧
        ‖A‖ ^ 2 - ‖A‖ ^ 2 / (n + 2 : ℝ) ≤ ‖A xn‖ ^ 2 ∧
        ‖⟪A xn, T xn⟫_ℂ‖ < 1 / (n + 1 : ℝ) := by
      intro n
      have hδ : 0 < ‖A‖ ^ 2 / (n + 2 : ℝ) := by positivity
      have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
      have h0 := zero_mem_closure_approxInnerSet horth hA hδ
      rw [Metric.mem_closure_iff] at h0
      obtain ⟨z, ⟨xn, hxn1, hAxn, rfl⟩, hdist⟩ := h0 (1 / (n + 1 : ℝ)) hε
      rw [dist_zero_left] at hdist
      exact ⟨xn, hxn1, hAxn, hdist⟩
    choose x hx1 hAx hinner using hstep
    refine ⟨x, ?_, ?_⟩
    · rw [isNormingSeq_iff]
      refine ⟨hx1, ?_⟩
      have hsq_tendsto : Tendsto (fun n ↦ ‖A (x n)‖ ^ 2) atTop (𝓝 (‖A‖ ^ 2)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun n ↦ hAx n) (fun n ↦ ?_)
        · have hdiv : Tendsto (fun n : ℕ ↦ ‖A‖ ^ 2 / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hdiv
        · have hle : ‖A (x n)‖ ≤ ‖A‖ := by simpa [hx1 n] using A.le_opNorm (x n)
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hsqrt := (Real.continuous_sqrt.tendsto (‖A‖ ^ 2)).comp hsq_tendsto
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun _ ↦ norm_nonneg _) (fun n ↦ (hinner n).le)

end Helpers

section MainTheorems

/-- **Bhatia--Šemrl Theorem**: For bounded linear operators $A, T \in \mathcal{B}(H)$
on a complex Hilbert space $H$, $A \perp_B T$ if and only if there exists a norming sequence
$(x_n)$ for $A$ such that $\lim_{n \to \infty} \langle A x_n, T x_n \rangle = 0$. -/
theorem birkhoffOrth_iff_exists_normingSeq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (A T : H →L[ℂ] H) :
    BirkhoffOrth A T ↔
      ∃ x : ℕ → H, IsNormingSeq A x ∧
        Tendsto (fun n ↦ ⟪A (x n), T (x n)⟫_ℂ) atTop (𝓝 0) :=
  ⟨exists_normingSeq_of_birkhoffOrth, fun ⟨_, hx, hi⟩ ↦ birkhoffOrth_of_normingSeq hx hi⟩

/-- **Bhatia--Šemrl Theorem for nonzero operators**: When $A \neq 0$, nontriviality of $H$ holds
automatically, so $A \perp_B T$ if and only if there exists a norming sequence $(x_n)$ for $A$
with $\lim_{n \to \infty} \langle A x_n, T x_n \rangle = 0$. -/
theorem birkhoffOrth_iff_exists_normingSeq_of_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : A ≠ 0) (T : H →L[ℂ] H) :
    BirkhoffOrth A T ↔
      ∃ x : ℕ → H, IsNormingSeq A x ∧
        Tendsto (fun n ↦ ⟪A (x n), T (x n)⟫_ℂ) atTop (𝓝 0) := by
  have : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hA (Subsingleton.elim A 0)
  exact birkhoffOrth_iff_exists_normingSeq A T

/-- **Degenerate case (Lemma 2.1 when $\mathcal{H} = \{0\}$)**: When $\mathcal{H}$ is
subsingleton, every pair $A, T \in \mathcal{B}(\mathcal{H})$ satisfies $A \perp_B T$, yet no unit
vector (and hence no norming sequence) exists in $\mathcal{H}$. -/
theorem subsingleton_birkhoffOrth_not_exists_normingSeq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Subsingleton H]
    (A T : H →L[ℂ] H) :
    BirkhoffOrth A T ∧
      ¬ ∃ x : ℕ → H, IsNormingSeq A x ∧
        Tendsto (fun n ↦ ⟪A (x n), T (x n)⟫_ℂ) atTop (𝓝 0) := by
  constructor
  · rw [birkhoffOrth_iff]
    intro c
    rw [Subsingleton.elim A 0, Subsingleton.elim T 0]
    simp
  · rintro ⟨x, hx, _⟩
    have hnorm : ‖x 0‖ = 1 := ((isNormingSeq_iff A x).mp hx).1 0
    have hx0 : x 0 = 0 := Subsingleton.elim (x 0) 0
    rw [hx0, norm_zero] at hnorm
    exact zero_ne_one hnorm

end MainTheorems

end Papers.arxiv_2606_18736
