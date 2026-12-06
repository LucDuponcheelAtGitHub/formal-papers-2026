module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Nyman–Beurling Kernels and Zeta Functionals in Hardy Space

This module formalizes Section 1 of Juan Manzur and Waleed Noor,
*"A Hardy-space operator acting on $\zeta$-zeros"* (`arXiv:2610.03568v1`), building directly on
`PaperLib.HardySpace.noorLog`, `PaperLib.HardySpace.noorSpan`, and
`PaperLib.HardySpace.riemannHypothesis_of_noorSpan_topologicalClosure_eq_top` from
`PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog`:

1. `diskFunction_noorLog_geomSum`: the finite geometric-sum disk-function form
   $h_k(z) = (1 - z)^{-1} \log((1 + z + \cdots + z^{k-1}) / k)$ on $|z| < 1$ (`main.tex:45`).
2. `zetaKernel`: the Riesz reproducing kernels $k_s \in H^2$ for $\mathrm{Re}\,s > 1/2$
   (Equation B) and their partial coefficient sums (Equation 19).
3. `zetaFunctional`: the bounded linear functionals $\Lambda^{(s)} = \langle k_s, \cdot \rangle$,
   the evaluation formulas `inner_zetaKernel_noorLog` and `zetaFunctional_noorLog` (Equation C),
   and the orthogonality equivalence `zetaKernel_mem_orthogonal_iff` (Equation D).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2610_03568

/-! ### 1. Geometric-Sum Disk Formula for `PaperLib.HardySpace.noorLog` -/

/-- On the open unit disk `‖z‖ < 1`, the disk function of `PaperLib.HardySpace.noorLog k`
(`k ≥ 2`) equals `(1 - z)⁻¹ * log ((1 + z + ⋯ + z^{k-1}) / k)`. -/
theorem diskFunction_noorLog_geomSum {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    (PaperLib.HardySpace.noorLog k).diskFunction z =
      (1 - z)⁻¹ * Complex.log ((∑ r ∈ Finset.range k, z ^ r) / (k : ℂ)) := by
  rw [PaperLib.HardySpace.diskFunction_noorLog (by omega : 1 ≤ k) hz]
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hgeom : (∑ r ∈ Finset.range k, z ^ r) = (1 - z ^ k) / (1 - z) := by
    rw [geom_sum_eq hz1, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hgeom, div_div, mul_comm (1 - z)]

/-! ### 2. The Zeta Reproducing Kernels `k_s` -/

private def zetaKernelCoeff (s : ℂ) : ℕ → ℂ
  | 0 => -(1 / starRingEnd ℂ s)
  | j + 1 =>
    -(1 / starRingEnd ℂ s) *
      (((j + 2 : ℂ) ^ (1 - starRingEnd ℂ s)) - ((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s)))

private lemma norm_nat_cpow_succ_sub_le {w : ℂ} (hw : w.re < 1) (j : ℕ) :
    ‖((j + 2 : ℂ) ^ w) - ((j + 1 : ℂ) ^ w)‖ ≤ ‖w‖ * ((j + 1 : ℕ) : ℝ) ^ (w.re - 1) := by
  let a : ℝ := ((j + 1 : ℕ) : ℝ)
  let b : ℝ := ((j + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast Nat.le_succ (j + 1)
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) (Set.Icc a b) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact ((Complex.hasStrictDerivAt_cpow_const (c := w)
      (Or.inl (by exact_mod_cast ht_pos : 0 < (t : ℂ).re))).hasDerivAt).comp_ofReal.hasDerivWithinAt
  have hf_bound : ∀ t ∈ Set.Icc a b, ‖w * (t : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * a ^ (w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (w - 1).re = w.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by linarith))
      (norm_nonneg w)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf_bound
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    have hdiff : b - a = 1 := by dsimp only [a, b]; push_cast; ring
    rw [hdiff, Real.norm_of_nonneg zero_le_one]
  rw [hba, mul_one] at hmvt
  have hfb : (b : ℂ) ^ w = (j + 2 : ℂ) ^ w := by dsimp only [b]; push_cast; ring_nf
  have hfa : (a : ℂ) ^ w = (j + 1 : ℂ) ^ w := by dsimp only [a]; push_cast; ring_nf
  rwa [hfb, hfa] at hmvt

private lemma memℓp_zetaKernelCoeff {s : ℂ} (hs : 1 / 2 < s.re) :
    Memℓp (zetaKernelCoeff s) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  set w : ℂ := 1 - starRingEnd ℂ s
  have hw_re1 : w.re < 1 := by simp [w]; linarith
  let C : ℝ := (‖1 / starRingEnd ℂ s‖ * ‖w‖) ^ 2
  have hdom : Summable fun j : ℕ ↦ C * (((j + 1 : ℕ) : ℝ) ^ (2 * s.re))⁻¹ :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s.re)).comp_injective
      (fun a b h ↦ by omega)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hdom
  simp only [zetaKernelCoeff, norm_neg, norm_mul]
  have hb := norm_nat_cpow_succ_sub_le hw_re1 j
  have hpow_eq : ((j + 1 : ℕ) : ℝ) ^ (w.re - 1) = (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
    have hre : w.re - 1 = -s.re := by simp [w]
    rw [hre, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [hpow_eq] at hb
  have hprod : ‖1 / starRingEnd ℂ s‖ * ‖((j + 2 : ℂ) ^ w) - ((j + 1 : ℂ) ^ w)‖ ≤
      (‖1 / starRingEnd ℂ s‖ * ‖w‖) * (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
    calc ‖1 / starRingEnd ℂ s‖ * ‖((j + 2 : ℂ) ^ w) - ((j + 1 : ℂ) ^ w)‖
        ≤ ‖1 / starRingEnd ℂ s‖ * (‖w‖ * (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (‖1 / starRingEnd ℂ s‖ * ‖w‖) * (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by ring
  calc (‖1 / starRingEnd ℂ s‖ * ‖((j + 2 : ℂ) ^ w) - ((j + 1 : ℂ) ^ w)‖) ^ 2
      ≤ ((‖1 / starRingEnd ℂ s‖ * ‖w‖) * (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod 2
    _ = C * (((j + 1 : ℕ) : ℝ) ^ (2 * s.re))⁻¹ := by
        dsimp only [C]
        rw [mul_pow, inv_pow, ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ s.re),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        ring_nf

/-- The Riesz reproducing kernel $k_s \in H^2$ for $\mathrm{Re}\,s > 1/2$, and `0` outside that
half-plane. -/
def zetaKernel (s : ℂ) : TauCeti.HardySpace :=
  if hs : 1 / 2 < s.re then
    TauCeti.hardyBasis.repr.symm ⟨zetaKernelCoeff s, memℓp_zetaKernelCoeff hs⟩
  else 0

/-- The zeroth Hardy basis coordinate of `zetaKernel s` for `1 / 2 < s.re`. -/
@[simp]
theorem hardyBasis_repr_zetaKernel_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    TauCeti.hardyBasis.repr (zetaKernel s) 0 = -(1 / starRingEnd ℂ s) := by
  have hs' : 2⁻¹ < s.re := by simpa using hs
  simp [zetaKernel, hs', zetaKernelCoeff]

/-- The `(j + 1)`-st Hardy basis coordinate of `zetaKernel s` for `1 / 2 < s.re`. -/
@[simp]
theorem hardyBasis_repr_zetaKernel_succ {s : ℂ} (hs : 1 / 2 < s.re) (j : ℕ) :
    TauCeti.hardyBasis.repr (zetaKernel s) (j + 1) =
      -(1 / starRingEnd ℂ s) *
        (((j + 2 : ℂ) ^ (1 - starRingEnd ℂ s)) - ((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s))) := by
  have hs' : 2⁻¹ < s.re := by simpa using hs
  simp [zetaKernel, hs', zetaKernelCoeff]

/-- The disk function representation of `zetaKernel s` on `‖z‖ < 1` for `1 / 2 < s.re`. -/
theorem zetaKernel_diskFunction {s : ℂ} (hs : 1 / 2 < s.re) {z : ℂ} (hz : ‖z‖ < 1) :
    (zetaKernel s).diskFunction z =
      -(1 / starRingEnd ℂ s) -
        (1 / starRingEnd ℂ s) *
          ∑' j : ℕ,
            (((j + 2 : ℂ) ^ (1 - starRingEnd ℂ s)) - ((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s))) *
              z ^ (j + 1) := by
  have hsum := ((zetaKernel s).hasSum_diskFunction hz).summable
  rw [(zetaKernel s).diskFunction_def, Summable.tsum_eq_zero_add hsum]
  simp only [pow_zero, mul_one, ← TauCeti.hardyBasis_repr, hardyBasis_repr_zetaKernel_zero hs,
    hardyBasis_repr_zetaKernel_succ hs]
  have hfactor :
      (∑' j : ℕ,
        -(1 / starRingEnd ℂ s) *
          (((j + 2 : ℂ) ^ (1 - starRingEnd ℂ s)) - ((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s))) *
          z ^ (j + 1)) =
        -(1 / starRingEnd ℂ s) *
          ∑' j : ℕ,
            (((j + 2 : ℂ) ^ (1 - starRingEnd ℂ s)) - ((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s))) *
              z ^ (j + 1) := by
    rw [← tsum_mul_left]; congr 1 with j; ring
  rw [hfactor]; ring

/-- Partial sum of the first `j + 1` Hardy coefficients of `zetaKernel s`. -/
theorem sum_hardyBasis_repr_zetaKernel {s : ℂ} (hs : 1 / 2 < s.re) (j : ℕ) :
    ∑ m ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr (zetaKernel s) m =
      -((j + 1 : ℂ) ^ (1 - starRingEnd ℂ s)) / starRingEnd ℂ s := by
  induction j with
  | zero => simp [hardyBasis_repr_zetaKernel_zero hs]; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, hardyBasis_repr_zetaKernel_succ hs j]
    have hcast : ((j + 1 : ℕ) : ℂ) + 1 = (j + 2 : ℂ) := by push_cast; ring
    rw [hcast]; ring

/-- The kernel `zetaKernel s` is nonzero throughout the half-plane `1 / 2 < s.re`. -/
theorem zetaKernel_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : zetaKernel s ≠ 0 := by
  intro h0
  have hrep : TauCeti.hardyBasis.repr (zetaKernel s) 0 = 0 := by rw [h0, map_zero]; rfl
  rw [hardyBasis_repr_zetaKernel_zero hs] at hrep
  have hs0 : starRingEnd ℂ s ≠ 0 := fun hsc ↦ by
    have : s.re = 0 := by simpa using congrArg Complex.re hsc
    linarith
  exact one_div_ne_zero hs0 (neg_eq_zero.mp hrep)

/-! ### 3. The Zeta Functionals `\Lambda^{(s)}` and Equations C & D -/

/-- The bounded linear functional $\Lambda^{(s)} = \langle k_s, \cdot \rangle$ on
`TauCeti.HardySpace`. -/
def zetaFunctional (s : ℂ) : TauCeti.HardySpace →L[ℂ] ℂ :=
  innerSL ℂ (zetaKernel s)

/-- Unfolded definition of `zetaFunctional`. -/
theorem zetaFunctional_def (s : ℂ) :
    zetaFunctional s = innerSL ℂ (zetaKernel s) := by
  unfold zetaFunctional; rfl

/-- Evaluation of `zetaFunctional s` on a Hardy-space element. -/
@[simp]
theorem zetaFunctional_apply (s : ℂ) (x : TauCeti.HardySpace) :
    zetaFunctional s x = ⟪zetaKernel s, x⟫_ℂ := by
  unfold zetaFunctional; rfl

private lemma conj_nat_cpow_one_sub_conj (n : ℕ) (s : ℂ) :
    starRingEnd ℂ (((n + 1 : ℂ)) ^ (1 - starRingEnd ℂ s)) = (n + 1 : ℂ) ^ (1 - s) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
  have harg : ((((n + 1 : ℕ) : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
  have hconj := Complex.conj_cpow (((n + 1 : ℕ) : ℝ) : ℂ) (1 - s) harg
  simp only [Complex.conj_ofReal, map_sub, map_one] at hconj
  rw [hcast, ← hconj]

private lemma inner_zetaKernel_eq_tsum {s : ℂ} (hs : 1 / 2 < s.re) (x : TauCeti.HardySpace) :
    ⟪zetaKernel s, x⟫_ℂ =
      -(1 / s) * TauCeti.hardyBasis.repr x 0 +
        ∑' j : ℕ,
          -(1 / s) * (((j + 2 : ℂ) ^ (1 - s)) - ((j + 1 : ℂ) ^ (1 - s))) *
            TauCeti.hardyBasis.repr x (j + 1) := by
  have hsum : Summable fun n : ℕ ↦
      ⟪TauCeti.hardyBasis.repr (zetaKernel s) n, TauCeti.hardyBasis.repr x n⟫_ℂ :=
    lp.summable_inner _ _
  rw [← TauCeti.hardyBasis.repr.inner_map_map, lp.inner_eq_tsum, Summable.tsum_eq_zero_add hsum]
  simp only [RCLike.inner_apply, hardyBasis_repr_zetaKernel_zero hs,
    hardyBasis_repr_zetaKernel_succ hs, map_neg, map_div₀, map_one, map_mul,
    starRingEnd_self_apply]
  rw [mul_comm (TauCeti.hardyBasis.repr x 0 : ℂ)]
  congr 1
  refine tsum_congr (α := ℂ) (β := ℕ) fun j ↦ ?_
  have hcast2 : ((j : ℂ) + 2) = (((j + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
  rw [mul_comm (TauCeti.hardyBasis.repr x (j + 1) : ℂ), map_sub,
    conj_nat_cpow_one_sub_conj j s, hcast2, conj_nat_cpow_one_sub_conj (j + 1) s]

private lemma noorLogCoeff_succ_sub {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    PaperLib.HardySpace.noorLogCoeff k (j + 1) - PaperLib.HardySpace.noorLogCoeff k j =
      if k ∣ (j + 1) then (1 - (k : ℝ)) / ((j + 1 : ℕ) : ℝ) else 1 / ((j + 1 : ℕ) : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  rw [PaperLib.HardySpace.noorLogCoeff_of_ne_zero hk0 (j + 1),
    PaperLib.HardySpace.noorLogCoeff_of_ne_zero hk0 j]
  have hIcc1 : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc1, Finset.sum_insert (by simp)]
  by_cases hdvd : k ∣ (j + 1)
  · simp only [hdvd, ↓reduceIte]
    have hdiv : (j + 1) / k = j / k + 1 := Nat.succ_div_of_dvd hdvd
    have hIcc2 : Finset.Icc 1 ((j + 1) / k) = insert ((j + 1) / k) (Finset.Icc 1 (j / k)) := by
      ext x; rw [hdiv]; simp only [Finset.mem_Icc, Finset.mem_insert]
      generalize j / k = q; omega
    obtain ⟨m, hm⟩ := hdvd
    have hm_eq : (j + 1) / k = m := by rw [hm, Nat.mul_div_cancel_left m (by omega)]
    have hcast : (((j + 1) / k : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [hm_eq, hm, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk0)]
    have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [hIcc2, Finset.sum_insert (by rw [hdiv]; simp), hcast, inv_div]
    field_simp [hj1_ne]; ring
  · simp only [hdvd, ↓reduceIte]
    rw [Nat.succ_div_of_not_dvd hdvd, one_div]; ring

private lemma inner_zetaKernel_noorLog_of_one_lt_re
    {s : ℂ} (hs : 1 < s.re) {k : ℕ} (hk : 2 ≤ k) :
    ⟪zetaKernel s, PaperLib.HardySpace.noorLog k⟫_ℂ =
      -(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1) := by
  have hs_half : 1 / 2 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← TauCeti.hardyBasis.repr.inner_map_map, lp.inner_eq_tsum]
  have hsummable :
      Summable fun j : ℕ ↦
        ⟪TauCeti.hardyBasis.repr (zetaKernel s) j,
          TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j⟫_ℂ :=
    lp.summable_inner _ _
  let B : ℕ → ℂ := fun j ↦ -((j + 1 : ℂ) ^ (1 - s)) / s
  let a : ℕ → ℂ := fun j ↦ (PaperLib.HardySpace.noorLogCoeff k j : ℂ)
  have ha_rep : ∀ j : ℕ, TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j = a j :=
    fun j ↦ PaperLib.HardySpace.hardyBasis_repr_noorLog k j
  have hB_sum : ∀ j : ℕ,
      ∑ m ∈ Finset.range (j + 1),
        starRingEnd ℂ (TauCeti.hardyBasis.repr (zetaKernel s) m) = B j := fun j ↦ by
    rw [← map_sum, sum_hardyBasis_repr_zetaKernel hs_half j, map_div₀, map_neg,
      conj_nat_cpow_one_sub_conj, starRingEnd_self_apply]
  have hpartial : ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1),
        ⟪TauCeti.hardyBasis.repr (zetaKernel s) j,
          TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j⟫_ℂ =
        B N * a N - ∑ j ∈ Finset.range N, B j * (a (j + 1) - a j) := by
    intro N
    induction N with
    | zero =>
      have h0 := hB_sum 0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton] at h0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, RCLike.inner_apply, ha_rep 0,
        Finset.range_zero, Finset.sum_empty, sub_zero]
      rw [h0]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hdiff : starRingEnd ℂ (TauCeti.hardyBasis.repr (zetaKernel s) (N + 1)) =
          B (N + 1) - B N := by
        have h1 := hB_sum (N + 1)
        rw [Finset.sum_range_succ, hB_sum N] at h1
        linear_combination h1
      rw [RCLike.inner_apply, ha_rep (N + 1), hdiff]
      ring
  have hterm_diff : ∀ j : ℕ,
      -B j * (a (j + 1) - a j) =
        (1 / s) * (if k ∣ (j + 1) then (1 - (k : ℂ)) / ((j + 1 : ℂ) ^ s)
          else 1 / ((j + 1 : ℂ) ^ s)) := by
    intro j
    have ha_diff : a (j + 1) - a j =
        if k ∣ (j + 1) then (1 - (k : ℂ)) / (j + 1 : ℂ) else 1 / (j + 1 : ℂ) := by
      dsimp only [a]
      rw [← Complex.ofReal_sub, noorLogCoeff_succ_sub hk j]
      split_ifs <;> push_cast <;> ring
    have hj1_ne : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos j).ne'
    have hcpow_id : (j + 1 : ℂ) ^ (1 - s) / (j + 1 : ℂ) = 1 / ((j + 1 : ℂ) ^ s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hj1_ne, Complex.cpow_one, Complex.cpow_neg]
      field_simp [hj1_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hj1_ne)]
    dsimp only [B]; rw [ha_diff]
    split_ifs
    · calc -(-((j + 1 : ℂ) ^ (1 - s)) / s) * ((1 - (k : ℂ)) / (j + 1 : ℂ))
          = (1 / s) * ((1 - (k : ℂ)) * ((j + 1 : ℂ) ^ (1 - s) / (j + 1 : ℂ))) := by ring
        _ = (1 / s) * ((1 - (k : ℂ)) / ((j + 1 : ℂ) ^ s)) := by rw [hcpow_id]; ring
    · calc -(-((j + 1 : ℂ) ^ (1 - s)) / s) * (1 / (j + 1 : ℂ))
          = (1 / s) * ((j + 1 : ℂ) ^ (1 - s) / (j + 1 : ℂ)) := by ring
        _ = (1 / s) * (1 / ((j + 1 : ℂ) ^ s)) := by rw [hcpow_id]
  have hlim_BN : Tendsto (fun N : ℕ ↦ B N * a N) atTop (𝓝 0) := by
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖B N‖ = (((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) / ‖s‖ := fun N ↦ by
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hcast : (N + 1 : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        dsimp only [B]; rw [norm_div, norm_neg, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp
      simp_rw [hnorm]
      have hpow : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ (1 - s.re))) atTop (𝓝 0) := by
        refine ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun N ↦ ?_
        dsimp only [Function.comp_def]
        congr 1
        ring
      simpa using hpow.div_const ‖s‖
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun N : ℕ ↦ ‖a N‖ ^ 2) atTop (𝓝 0) := by
        have hmem := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
          (lp.memℓp (TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k)))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, ha_rep] at hmem
        exact hmem.tendsto_atTop_zero
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    simpa using hB_lim.mul ha_lim
  have hzeta_sum : HasSum (fun j : ℕ ↦ 1 / (j + 1 : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum_nat : Summable fun n : ℕ ↦ 1 / (n : ℂ) ^ s :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have hsum_succ : Summable fun j : ℕ ↦ 1 / (j + 1 : ℂ) ^ s := by
      refine (hsum_nat.comp_injective Nat.succ_injective).congr fun j ↦ ?_
      simp [Nat.cast_succ]
    exact hsum_succ.hasSum
  have hmult_sum :
      HasSum (fun j : ℕ ↦ if k ∣ (j + 1) then (k : ℂ) / (j + 1 : ℂ) ^ s else 0)
        ((k : ℂ) ^ (1 - s) * riemannZeta s) := by
    let g : ℕ → ℕ := fun m ↦ k * (m + 1) - 1
    have hginj : Function.Injective g := fun x y h ↦ by
      dsimp only [g] at h
      have hx : 1 ≤ k * (x + 1) := Nat.mul_pos (by omega) (Nat.succ_pos x)
      have hy : 1 ≤ k * (y + 1) := Nat.mul_pos (by omega) (Nat.succ_pos y)
      have hxy : k * (x + 1) = k * (y + 1) := by omega
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) hxy)
    have hsupp : ∀ j : ℕ, j ∉ Set.range g →
        (if k ∣ (j + 1) then (k : ℂ) / (j + 1 : ℂ) ^ s else 0) = 0 := by
      intro j hj
      refine ite_eq_right_iff.mpr fun hdvd ↦ False.elim ?_
      rcases hdvd with ⟨m, hm⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm
      · refine hj ⟨m - 1, ?_⟩
        dsimp only [g]; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0), ← hm]; omega
    rw [← Function.Injective.hasSum_iff hginj hsupp]
    have hterm_m :
        ((fun j : ℕ ↦ if k ∣ (j + 1) then (k : ℂ) / (j + 1 : ℂ) ^ s else 0) ∘ g) =
          fun m : ℕ ↦ (k : ℂ) ^ (1 - s) * (1 / (m + 1 : ℂ) ^ s) := by
      ext m
      dsimp only [Function.comp_def]
      have hg1 : g m + 1 = k * (m + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos m))
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨m + 1, hg1⟩))]
      have hcast : (g m + 1 : ℂ) = ((k : ℝ) : ℂ) * ((m + 1 : ℝ) : ℂ) := by
        have : ((g m + 1 : ℕ) : ℂ) = ((k * (m + 1) : ℕ) : ℂ) := congrArg Nat.cast hg1
        simpa [Nat.cast_add, Nat.cast_mul] using this
      rw [hcast, Complex.mul_cpow_ofReal_nonneg hk_pos.le (by positivity : (0 : ℝ) ≤ m + 1)]
      have hcpow_k : (k : ℂ) ^ (1 - s) = (k : ℂ) / ((k : ℂ) ^ s) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hk_ne, Complex.cpow_one, Complex.cpow_neg]
        ring
      have hm_cast : ((m + 1 : ℝ) : ℂ) = (m + 1 : ℂ) := by push_cast; ring
      rw [hm_cast, hcpow_k, div_eq_mul_inv, div_eq_mul_inv]
      simp only [Complex.ofReal_natCast]
      ring
    rw [hterm_m]
    exact hzeta_sum.mul_left ((k : ℂ) ^ (1 - s))
  have hdiff_sum :
      HasSum (fun j : ℕ ↦ -B j * (a (j + 1) - a j))
        (-(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1)) := by
    have h1 : HasSum (fun j : ℕ ↦ (1 / s) * (1 / (j + 1 : ℂ) ^ s -
        (if k ∣ (j + 1) then (k : ℂ) / (j + 1 : ℂ) ^ s else 0)))
        ((1 / s) * (riemannZeta s - (k : ℂ) ^ (1 - s) * riemannZeta s)) :=
      (hzeta_sum.sub hmult_sum).mul_left (1 / s)
    have hfun :
        (fun j : ℕ ↦ (1 / s) * (1 / (j + 1 : ℂ) ^ s -
          (if k ∣ (j + 1) then (k : ℂ) / (j + 1 : ℂ) ^ s else 0))) =
          fun j : ℕ ↦ -B j * (a (j + 1) - a j) := by
      ext j; rw [hterm_diff j]; split_ifs <;> ring
    have hrhs : (1 / s) * (riemannZeta s - (k : ℂ) ^ (1 - s) * riemannZeta s) =
        -(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1) := by ring
    rwa [hfun, hrhs] at h1
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦ B N * a N - ∑ j ∈ Finset.range N, B j * (a (j + 1) - a j))
        atTop (𝓝 (-(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1))) := by
    have hlim_sub := hlim_BN.add hdiff_sum.tendsto_sum_nat
    have hlim_sub' :
        Tendsto (fun N : ℕ ↦ B N * a N + ∑ j ∈ Finset.range N, -B j * (a (j + 1) - a j))
          atTop (𝓝 (-(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1))) := by
      simpa only [zero_add] using hlim_sub
    refine hlim_sub'.congr' (Eventually.of_forall fun N ↦ ?_)
    simp only [sub_eq_add_neg, Finset.sum_neg_distrib, neg_mul]
  have hlim_lhs :
      Tendsto
        (fun N : ℕ ↦
          ∑ j ∈ Finset.range (N + 1),
            ⟪TauCeti.hardyBasis.repr (zetaKernel s) j,
              TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j⟫_ℂ)
        atTop
        (𝓝 (∑' j : ℕ,
          ⟪TauCeti.hardyBasis.repr (zetaKernel s) j,
            TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j⟫_ℂ)) :=
    hsummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simp_rw [hpartial] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma analyticOnNhd_inner_zetaKernel_noorLog {k : ℕ} (hk : 2 ≤ k) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ⟪zetaKernel s, PaperLib.HardySpace.noorLog k⟫_ℂ)
      {s : ℂ | 1 / 2 < s.re} := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s₀ hs₀
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [show 1 / 2 < s₀.re from hs₀]
  let σ₀ : ℝ := 1 / 2 + δ
  have hσ₀ : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith
  let a : ℕ → ℂ := fun j ↦ TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog k) j
  let g : ℕ → ℂ → ℂ := fun j s ↦
    -(1 / s) * (((j + 2 : ℂ) ^ (1 - s)) - ((j + 1 : ℂ) ^ (1 - s))) * a (j + 1)
  let C_a : ℝ := 2 * (k : ℝ)
  let M : ℝ := (1 / σ₀) * (1 + (‖s₀‖ + δ + 1)) * C_a
  let u : ℕ → ℝ := fun j ↦ M * (((j + 1 : ℕ) : ℝ) ^ (σ₀ + 1))⁻¹
  have hu_sum : Summable u :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ₀ + 1)).comp_injective
      (fun a b h ↦ by omega)).mul_left M
  have hbound : ∀ j : ℕ, ∀ s ∈ Metric.ball s₀ δ, ‖g j s‖ ≤ u j := by
    intro j s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have hre1' := (abs_le.mp (hre_diff.trans hs.le)).1
    have hs_re : σ₀ ≤ s.re := by dsimp only [σ₀, δ] at hre1' ⊢; linarith
    have hs_norm_ge : σ₀ ≤ ‖s‖ := (by linarith : σ₀ ≤ s.re).trans (Complex.re_le_norm s)
    have hs_norm_le : ‖s‖ ≤ ‖s₀‖ + δ + 1 := by
      have h1 : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_insert' s s₀
      linarith [hs.le]
    have hdiff_le := norm_nat_cpow_succ_sub_le (w := 1 - s) (by simp; linarith) j
    have hre1 : (1 - s).re - 1 = -s.re := by simp
    rw [hre1, Real.rpow_neg (Nat.cast_nonneg _)] at hdiff_le
    have hj1_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos j)
    have hpow_mono : (((j + 1 : ℕ) : ℝ) ^ s.re)⁻¹ ≤ (((j + 1 : ℕ) : ℝ) ^ σ₀)⁻¹ := by
      gcongr
    have ha_le : ‖a (j + 1)‖ ≤ C_a * (((j + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹ := by
      have han : ‖a (j + 1)‖ = |PaperLib.HardySpace.noorLogCoeff k (j + 1)| := by
        simp [a, PaperLib.HardySpace.hardyBasis_repr_noorLog]
      rw [han, Real.rpow_one]
      have hbd := PaperLib.HardySpace.abs_noorLogCoeff_le k (j + 1)
      have hden_le : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hinv : (((j + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ ((j + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hden_le
      calc |PaperLib.HardySpace.noorLogCoeff k (j + 1)|
          ≤ (2 * (k : ℝ)) / (((j + 1 : ℕ) : ℝ) + 1) := by simpa [Nat.cast_add] using hbd
        _ = C_a * (((j + 1 : ℕ) : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ C_a * ((j + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h1s_le : ‖1 - s‖ ≤ 1 + (‖s₀‖ + δ + 1) := by
      calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by simp
        _ ≤ 1 + (‖s₀‖ + δ + 1) := by linarith
    have hinv_s : ‖-(1 / s)‖ ≤ 1 / σ₀ := by
      rw [norm_neg, norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) hs_norm_ge
    dsimp only [g, u, M]
    rw [norm_mul, norm_mul]
    calc ‖-(1 / s)‖ * ‖((j + 2 : ℂ) ^ (1 - s)) - ((j + 1 : ℂ) ^ (1 - s))‖ * ‖a (j + 1)‖
        ≤ (1 / σ₀) * (‖1 - s‖ * (((j + 1 : ℕ) : ℝ) ^ σ₀)⁻¹) *
            (C_a * (((j + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) := by
          gcongr
          exact hdiff_le.trans (mul_le_mul_of_nonneg_left hpow_mono (norm_nonneg _))
      _ ≤ (1 / σ₀) * ((1 + (‖s₀‖ + δ + 1)) * (((j + 1 : ℕ) : ℝ) ^ σ₀)⁻¹) *
            (C_a * (((j + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) := by
          gcongr
      _ = (1 / σ₀) * (1 + (‖s₀‖ + δ + 1)) * C_a *
            ((((j + 1 : ℕ) : ℝ) ^ σ₀)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) := by ring
      _ = (1 / σ₀) * (1 + (‖s₀‖ + δ + 1)) * C_a *
            (((j + 1 : ℕ) : ℝ) ^ (σ₀ + 1))⁻¹ := by
          rw [← mul_inv, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.succ_pos j))]
  have hg_diff : ∀ j : ℕ, DifferentiableOn ℂ (g j) (Metric.ball s₀ δ) := by
    intro j s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have hre1' := (abs_le.mp (hre_diff.trans hs.le)).1
    have hs0 : s ≠ 0 := fun h ↦ by
      simp [h] at hre1'; dsimp only [δ] at hre1'; linarith [show 1 / 2 < s₀.re from hs₀]
    have hj2_ne : (j + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
    have hj1_ne : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ -(1 / z)) s :=
      ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hs0).neg
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (j + 2 : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl hj2_ne))
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ (j + 1 : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl hj1_ne))
    exact ((hd1.mul (hd2.sub hd3)).mul_const (a (j + 1))).differentiableWithinAt
  have htu : TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦ ∑ j ∈ Finset.range N, g j s)
      (fun s : ℂ ↦ ∑' j : ℕ, g j s) atTop (Metric.ball s₀ δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact tendsto_finset_range.eventually
      ((Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hu_sum hbound)) ε hε)
  have htsum_diff : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' j : ℕ, g j s) (Metric.ball s₀ δ) :=
    htu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun N ↦
      DifferentiableOn.fun_sum fun j _ ↦ hg_diff j) isOpen_ball
  have h0_diff : DifferentiableAt ℂ (fun s : ℂ ↦ -(1 / s) * a 0) s₀ := by
    have hs0 : s₀ ≠ 0 := fun h ↦ by simp [h] at hs₀; linarith
    exact (((differentiableAt_const (1 : ℂ)).div differentiableAt_id hs0).neg).mul_const (a 0)
  have htot_diff :
      DifferentiableAt ℂ (fun s : ℂ ↦ -(1 / s) * a 0 + ∑' j : ℕ, g j s) s₀ :=
    h0_diff.add (htsum_diff.differentiableAt (Metric.ball_mem_nhds s₀ hδ))
  have heq_on : Set.EqOn (fun s : ℂ ↦ ⟪zetaKernel s, PaperLib.HardySpace.noorLog k⟫_ℂ)
      (fun s : ℂ ↦ -(1 / s) * a 0 + ∑' j : ℕ, g j s) (Metric.ball s₀ δ) := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa using Complex.abs_re_le_norm (s - s₀)
    have hre1' := (abs_le.mp (hre_diff.trans hs.le)).1
    have hs_half : 1 / 2 < s.re := by
      dsimp only [δ] at hre1'; linarith [show 1 / 2 < s₀.re from hs₀]
    exact inner_zetaKernel_eq_tsum hs_half (PaperLib.HardySpace.noorLog k)
  exact (htot_diff.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s₀ hδ) heq_on)).differentiableWithinAt

private lemma isPreconnected_halfPlane_sdiff_one :
    IsPreconnected ({z : ℂ | 1 / 2 < z.re} \ {1}) := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re} \ {1}
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hseg : ∀ a b : ℂ, 1 / 2 < a.re → 1 / 2 < b.re →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t ≠ 1) → JoinedIn U a b := by
    intro a b ha hb hne
    refine ⟨⟨⟨fun t : unitInterval ↦ AffineMap.lineMap a b (t : ℝ), by fun_prop⟩,
      by simp, by simp⟩, fun t ↦ ?_⟩
    refine ⟨?_, hne t t.2⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hre_line : (AffineMap.lineMap a b (t : ℝ)).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
      simp [AffineMap.lineMap_apply_module]
    change (1 : ℝ) / 2 < (AffineMap.lineMap a b (t : ℝ)).re
    rw [hre_line]
    have h1 : 0 ≤ (1 - (t : ℝ)) * (a.re - (1 : ℝ) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (t : ℝ) * (b.re - (1 : ℝ) / 2) :=
      mul_nonneg ht0 (by linarith)
    have hsum : (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re - (1 : ℝ) / 2 =
        (1 - (t : ℝ)) * (a.re - (1 : ℝ) / 2) + (t : ℝ) * (b.re - (1 : ℝ) / 2) := by ring
    have hpos_sum :
        0 < (1 - (t : ℝ)) * (a.re - (1 : ℝ) / 2) + (t : ℝ) * (b.re - (1 : ℝ) / 2) := by
      rcases eq_or_lt_of_le ht1 with ht1_eq | ht1_lt
      · have h2_pos : 0 < (t : ℝ) * (b.re - (1 : ℝ) / 2) := mul_pos (by linarith) (by linarith)
        linarith
      · have h1_pos : 0 < (1 - (t : ℝ)) * (a.re - (1 : ℝ) / 2) :=
          mul_pos (by linarith) (by linarith)
        linarith
    rw [← hsum] at hpos_sum
    linarith
  have hpath : IsPathConnected U := by
    refine ⟨2, h2U, fun z hz ↦ ?_⟩
    by_cases hzim : z.im = 0
    · have hzre1 : z.re ≠ 1 := fun hre ↦ hz.2 (Complex.ext hre hzim)
      let w : ℂ := 2 + I
      have hj1 : JoinedIn U 2 w :=
        hseg 2 w (by simp only [Complex.re_ofNat]; norm_num)
          (by simp only [w, Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero]; norm_num)
          fun t ht h1 ↦ by
        have him := congrArg Complex.im h1
        simp only [w, AffineMap.lineMap_apply_module, Complex.add_im,
          Complex.im_ofNat, Complex.I_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im] at him
        have ht0 : (t : ℝ) = 0 := by linarith
        rw [ht0, AffineMap.lineMap_apply_zero] at h1
        norm_num at h1
      have hj2 : JoinedIn U w z :=
        hseg w z
          (by simp only [w, Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero]; norm_num)
          hz.1 fun t ht h1 ↦ by
        have him := congrArg Complex.im h1
        simp only [w, AffineMap.lineMap_apply_module, Complex.add_im,
          Complex.im_ofNat, Complex.I_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, hzim] at him
        have ht1 : (t : ℝ) = 1 := by linarith
        rw [ht1, AffineMap.lineMap_apply_one] at h1
        exact hz.2 h1
      exact hj1.trans hj2
    · exact hseg 2 z (by simp only [Complex.re_ofNat]; norm_num) hz.1 fun t ht h1 ↦ by
        have him := congrArg Complex.im h1
        simp only [AffineMap.lineMap_apply_module, Complex.add_im, Complex.im_ofNat,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im] at him
        have ht0 : (t : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hzim
        rw [ht0, AffineMap.lineMap_apply_zero] at h1
        norm_num at h1
  exact hpath.isConnected.isPreconnected

/-- For $\mathrm{Re}\,s > 1/2$ ($s \ne 1$) and $k \ge 2$,
$$\langle k_s, h_k \rangle = -\frac{\zeta(s)}{s}(k^{1 - s} - 1).$$ -/
theorem inner_zetaKernel_noorLog
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    ⟪zetaKernel s, PaperLib.HardySpace.noorLog k⟫_ℂ =
      -(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1) := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have h_an_lhs :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ ⟪zetaKernel z, PaperLib.HardySpace.noorLog k⟫_ℂ) U :=
    (analyticOnNhd_inner_zetaKernel_noorLog hk).mono Set.sdiff_subset
  have h_an_rhs :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ -(riemannZeta z / z) * ((k : ℂ) ^ (1 - z) - 1)) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro z hz
    have hz_half : 1 / 2 < z.re := hz.1
    have hz1 : z ≠ 1 := hz.2
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_half; linarith
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_zeta : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz1
    have hd_cpow : DifferentiableAt ℂ (fun w : ℂ ↦ (k : ℂ) ^ (1 - w)) z :=
      (differentiableAt_id.const_sub 1).const_cpow (Or.inl hk_ne)
    exact (((hd_zeta.div differentiableAt_id hz0).neg).mul
      (hd_cpow.sub (differentiableAt_const 1))).differentiableWithinAt
  have hev :
      (fun z : ℂ ↦ ⟪zetaKernel z, PaperLib.HardySpace.noorLog k⟫_ℂ) =ᶠ[𝓝 (2 : ℂ)]
        fun z : ℂ ↦ -(riemannZeta z / z) * ((k : ℂ) ^ (1 - z) - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact inner_zetaKernel_noorLog_of_one_lt_re hz hk
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  exact h_an_lhs.eqOn_of_preconnected_of_eventuallyEq h_an_rhs
    isPreconnected_halfPlane_sdiff_one h2U hev ⟨hs, hs1⟩

/-- Evaluation of `zetaFunctional s` on `PaperLib.HardySpace.noorLog k`: for $\mathrm{Re}\,s > 1/2$
($s \ne 1$) and $k \ge 2$, $\Lambda^{(s)}(h_k) = -\frac{\zeta(s)}{s}(k^{1 - s} - 1)$. -/
theorem zetaFunctional_noorLog
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    zetaFunctional s (PaperLib.HardySpace.noorLog k) =
      -(riemannZeta s / s) * ((k : ℂ) ^ (1 - s) - 1) := by
  rw [zetaFunctional_apply]
  exact inner_zetaKernel_noorLog hs hs1 hk

/-- For $\mathrm{Re}\,s > 1/2$, $k_s \in \mathcal{N}^\perp \iff \zeta(s) = 0$. -/
theorem zetaKernel_mem_orthogonal_iff {s : ℂ} (hs : 1 / 2 < s.re) :
    zetaKernel s ∈ PaperLib.HardySpace.noorSpanᗮ ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  by_cases hs1 : s = 1
  · subst hs1
    constructor
    · intro horth
      have h2 := (Submodule.mem_orthogonal' _ _).mp horth (PaperLib.HardySpace.noorLog 2)
        (PaperLib.HardySpace.noorLog_mem_noorSpan (by norm_num : 1 ≤ 2))
      have hval : ⟪zetaKernel 1, PaperLib.HardySpace.noorLog 2⟫_ℂ = (Real.log 2 : ℂ) := by
        rw [inner_zetaKernel_eq_tsum (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)]
        have hsum0 :
            (∑' j : ℕ, -(1 / (1 : ℂ)) * (((j + 2 : ℂ) ^ (1 - (1 : ℂ))) -
              ((j + 1 : ℂ) ^ (1 - (1 : ℂ)))) *
              TauCeti.hardyBasis.repr (PaperLib.HardySpace.noorLog 2) (j + 1)) = 0 := by
          simp [sub_self]
        rw [hsum0, add_zero, PaperLib.HardySpace.hardyBasis_repr_noorLog,
          PaperLib.HardySpace.noorLogCoeff_zero_right (by norm_num)]
        simp
      rw [hval, Complex.ofReal_eq_zero] at h2
      exact False.elim ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' h2)
    · intro hz
      exact False.elim (riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re) hz)
  · constructor
    · intro horth
      by_contra hzeta
      have h2_eq := inner_zetaKernel_noorLog hs hs1 (by norm_num : 2 ≤ 2)
      have h3_eq := inner_zetaKernel_noorLog hs hs1 (by norm_num : 2 ≤ 3)
      have h2_zero : ⟪zetaKernel s, PaperLib.HardySpace.noorLog 2⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp horth _
          (PaperLib.HardySpace.noorLog_mem_noorSpan (by norm_num : 1 ≤ 2))
      have h3_zero : ⟪zetaKernel s, PaperLib.HardySpace.noorLog 3⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp horth _
          (PaperLib.HardySpace.noorLog_mem_noorSpan (by norm_num : 1 ≤ 3))
      have hpref : -(riemannZeta s / s) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hzeta hs0)
      have hp2 : (2 : ℂ) ^ (1 - s) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (h2_eq.symm.trans h2_zero)).resolve_left hpref)
      have hp3 : (3 : ℂ) ^ (1 - s) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (h3_eq.symm.trans h3_zero)).resolve_left hpref)
      have hnorm2 : (2 : ℝ) ^ (1 - s.re) = 1 := by
        have h := congrArg norm hp2
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), norm_one] at h
        simpa using h
      have hs_re : s.re = 1 := by
        by_contra hne
        rcases lt_trichotomy 1 s.re with hgt | h_eq | hlt
        · have hlt1 : (2 : ℝ) ^ (1 - s.re) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
          linarith
        · exact hne h_eq.symm
        · have hgt1 : 1 < (2 : ℝ) ^ (1 - s.re) :=
            Real.one_lt_rpow (by norm_num) (by linarith)
          linarith
      have hs_im : s.im ≠ 0 := fun him ↦ hs1 (Complex.ext hs_re him)
      have hexp2 : Complex.exp (((-s.im * Real.log 2 : ℝ) : ℂ) * I) = 1 := by
        have h1s : 1 - s = ((-s.im : ℝ) : ℂ) * I := Complex.ext (by simp [hs_re]) (by simp)
        rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), h1s,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)] at hp2
        convert hp2 using 2
        push_cast
        ring
      have hexp3 : Complex.exp (((-s.im * Real.log 3 : ℝ) : ℂ) * I) = 1 := by
        have h1s : 1 - s = ((-s.im : ℝ) : ℂ) * I := Complex.ext (by simp [hs_re]) (by simp)
        rw [cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), h1s,
          show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)] at hp3
        convert hp3 using 2
        push_cast
        ring
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp2
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp3
      have hm_re : -s.im * Real.log 2 = (m : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero,
          sub_zero] at h
        exact h
      have hn_re : -s.im * Real.log 3 = (n : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero,
          sub_zero] at h
        exact h
      have hcross : (n : ℝ) * Real.log 2 = (m : ℝ) * Real.log 3 := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        calc (n : ℝ) * Real.log 2
            = ((n : ℝ) * (2 * Real.pi)) * Real.log 2 / (2 * Real.pi) := by
              field_simp [hpi]
          _ = (-s.im * Real.log 3) * Real.log 2 / (2 * Real.pi) := by rw [← hn_re]
          _ = (-s.im * Real.log 2) * Real.log 3 / (2 * Real.pi) := by ring
          _ = ((m : ℝ) * (2 * Real.pi)) * Real.log 3 / (2 * Real.pi) := by rw [hm_re]
          _ = (m : ℝ) * Real.log 3 := by field_simp [hpi]
      have hpow_z : (2 : ℝ) ^ (n : ℤ) = (3 : ℝ) ^ (m : ℤ) := by
        have hlog_eq : Real.log ((2 : ℝ) ^ (n : ℤ)) = Real.log ((3 : ℝ) ^ (m : ℤ)) := by
          rw [Real.log_zpow, Real.log_zpow, hcross]
        exact Real.log_injOn_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _) hlog_eq
      have hn_ne : n ≠ 0 := fun hn0 ↦ by
        rw [hn0, Int.cast_zero, zero_mul] at hn_re
        rcases mul_eq_zero.mp hn_re with h | h
        · exact hs_im (neg_eq_zero.mp h)
        · exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' h
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      rcases lt_trichotomy 0 n with hn_pos | rfl | hn_neg
      · have hm_pos : 0 < m := by
          have hn_r : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
          have hm_r : (0 : ℝ) < (m : ℝ) := by nlinarith
          exact Int.cast_pos.mp hm_r
        lift n to ℕ using hn_pos.le
        lift m to ℕ using hm_pos.le
        norm_cast at hpow_z
        have heven : Even (2 ^ n) := Even.pow_of_ne_zero even_two (by omega)
        rw [hpow_z] at heven
        exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide : Odd (3 : ℕ)))) heven
      · exact hn_ne rfl
      · have hm_neg : m < 0 := by
          have hn_r : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn_neg
          have hm_r : (m : ℝ) < 0 := by nlinarith
          exact Int.cast_lt_zero.mp hm_r
        have hpow_pos : (2 : ℝ) ^ (-n) = (3 : ℝ) ^ (-m) := by
          have h1 : ((2 : ℝ) ^ (n : ℤ))⁻¹ = ((3 : ℝ) ^ (m : ℤ))⁻¹ := congrArg Inv.inv hpow_z
          rwa [← zpow_neg, ← zpow_neg] at h1
        obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
        obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
        rw [hn', hm'] at hpow_pos
        norm_cast at hpow_pos
        have heven : Even (2 ^ n') := Even.pow_of_ne_zero even_two (by omega)
        rw [hpow_pos] at heven
        exact (Nat.not_even_iff_odd.mpr (Odd.pow (by decide : Odd (3 : ℕ)))) heven
    · intro hzeta
      rw [PaperLib.HardySpace.noorSpan_def, Submodule.mem_orthogonal']
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨k, hk⟩, rfl⟩ := hy
        rw [inner_zetaKernel_noorLog hs hs1 hk, hzeta, zero_div, neg_zero, zero_mul]
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
      | smul c u _ hu => rw [inner_smul_right, hu, mul_zero]

end Papers.arxiv_2610_03568

end
