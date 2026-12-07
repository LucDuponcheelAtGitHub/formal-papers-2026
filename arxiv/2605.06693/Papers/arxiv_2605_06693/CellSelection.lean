module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v2), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06693.CellSpectrum
public import Papers.arxiv_2605_06693.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-!
# Mixed-Cell Heat Trace Asymptotics and Cubical Minimization

Formalization of Section 8.3 (`sec:mixed-cell-heat-trace`, `prop:heat-trace-cube-selection`) of
`arXiv:2605.06693v2` (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Summability and product factorization of the mixed-cell heat trace
  $K_{\ell_1, \ell_2, a}(t) = \Theta_N(\ell_1; t) \Theta_N(\ell_2; t) \Theta_D(a; t)$.
- Exact Jacobi theta modular transformation identities for $\Theta_N(\ell; t)$ and
  $\Theta_D(\ell; t)$, yielding small-$t$ remainders $O_\ell(t^r)$ for every $r \in \mathbb{R}$.
- Small-$t$ asymptotic expansion of $K_{\ell_1, \ell_2, a}(t)$ up to $O(t^{-1/2})$ and unique
  cubical minimization of $B(\ell_1, \ell_2, a)$ and $B_{\mathrm{lat}}(\ell_1, \ell_2, a)$ under
  the plate-area constraint $\ell_1 \ell_2 = a^2$ (`heat_trace_cube_selection`).

## Main declarations

- `Papers.arxiv_2605_06693.summable_neumannHeatTerm`, `summable_dirichletHeatTerm`,
  `summable_mixedCellHeatTerm`, `mixedCellHeatTrace_eq_tsum_prod`
- `Papers.arxiv_2605_06693.neumannHeatSum_eq_one_add_dirichletHeatSum`,
  `neumannHeatSum_jacobi_eq`, `dirichletHeatSum_jacobi_eq`,
  `neumannHeatSum_sub_isBigO`, `dirichletHeatSum_sub_isBigO`
- `Papers.arxiv_2605_06693.mixedCellHeatTrace_asymptotic`,
  `mixedCellHeatTrace_asymptotic_area`, `mixedCellSurfaceCoeff_cube`,
  `mixedCellSurfaceCoeff_cube_le`, `mixedCellSurfaceCoeff_eq_cube_iff`,
  `lateralHeatCoeff_cube_le`, `lateralHeatCoeff_eq_cube_iff`, `heat_trace_cube_selection`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v2`):
- Section 8.3: `prop:heat-trace-cube-selection`
  (mixed-cell Neumann/Dirichlet heat-trace expansion and lateral coefficient).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_06693

/-! ### 1. Summability and Product Factorization of the Mixed-Cell Heat Trace -/

/-- Summability of the one-dimensional Neumann heat series for $\ell > 0$ and $t > 0$. -/
theorem summable_neumannHeatTerm {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    Summable (fun m : ℕ ↦ Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * t / ℓ ^ 2)) := by
  have hx : 0 < Real.pi * t / ℓ ^ 2 := by positivity
  have hz := (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hx).summable
  have hcomp : Summable (fun m : ℕ ↦
      Real.exp (-Real.pi * ((m : ℤ) + (0 : ℝ)) ^ 2 * (Real.pi * t / ℓ ^ 2))) :=
    hz.comp_injective Nat.cast_injective
  refine hcomp.congr fun m ↦ ?_
  congr 1
  simp only [Int.cast_natCast, add_zero]
  ring

/-- Summability of the one-dimensional Dirichlet heat series for $\ell > 0$ and $t > 0$. -/
theorem summable_dirichletHeatTerm {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    Summable (fun r : ℕ ↦ Real.exp (-Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * t / ℓ ^ 2)) := by
  simpa using (summable_nat_add_iff 1).mpr (summable_neumannHeatTerm hℓ ht)

/-- Summability of the three-dimensional mixed-cell heat trace over $(m, n, r) \in \mathbb{N}^3$. -/
theorem summable_mixedCellHeatTerm
    {ℓ₁ ℓ₂ a t : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      Real.exp (-t * mixedCellEigenvalue ℓ₁ ℓ₂ a p.1 p.2.1 p.2.2)) := by
  have h1 := summable_neumannHeatTerm hℓ₁ ht
  have h2 := summable_neumannHeatTerm hℓ₂ ht
  have h3 := summable_dirichletHeatTerm ha ht
  have h23 : Summable (fun q : ℕ × ℕ ↦
      Real.exp (-Real.pi ^ 2 * (q.1 : ℝ) ^ 2 * t / ℓ₂ ^ 2) *
        Real.exp (-Real.pi ^ 2 * ((q.2 + 1 : ℕ) : ℝ) ^ 2 * t / a ^ 2)) :=
    h2.mul_of_nonneg h3 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have h123 := h1.mul_of_nonneg h23 (fun _ ↦ Real.exp_nonneg _)
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  refine h123.congr fun p ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, mixedCellEigenvalue_def]
  congr 1
  ring

/-- Factorization of the three-dimensional mixed-cell heat trace as the product of the three
one-dimensional heat sums (`eq:mixed-cell-heat-trace-factorization`). -/
theorem mixedCellHeatTrace_eq_tsum_prod
    {ℓ₁ ℓ₂ a t : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (ht : 0 < t) :
    mixedCellHeatTrace ℓ₁ ℓ₂ a t =
      ∑' p : ℕ × ℕ × ℕ, Real.exp (-t * mixedCellEigenvalue ℓ₁ ℓ₂ a p.1 p.2.1 p.2.2) := by
  have h1 := summable_neumannHeatTerm hℓ₁ ht
  have h2 := summable_neumannHeatTerm hℓ₂ ht
  have h3 := summable_dirichletHeatTerm ha ht
  have h23 : Summable (fun q : ℕ × ℕ ↦
      Real.exp (-Real.pi ^ 2 * (q.1 : ℝ) ^ 2 * t / ℓ₂ ^ 2) *
        Real.exp (-Real.pi ^ 2 * ((q.2 + 1 : ℕ) : ℝ) ^ 2 * t / a ^ 2)) :=
    h2.mul_of_nonneg h3 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have h123 : Summable (fun p : ℕ × ℕ × ℕ ↦
      Real.exp (-Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * t / ℓ₁ ^ 2) *
        (Real.exp (-Real.pi ^ 2 * (p.2.1 : ℝ) ^ 2 * t / ℓ₂ ^ 2) *
          Real.exp (-Real.pi ^ 2 * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2 * t / a ^ 2))) :=
    h1.mul_of_nonneg h23 (fun _ ↦ Real.exp_nonneg _)
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  rw [mixedCellHeatTrace_def, neumannHeatSum_def, neumannHeatSum_def, dirichletHeatSum_def,
    mul_assoc, h2.tsum_mul_tsum h3 h23, h1.tsum_mul_tsum h23 h123]
  refine tsum_congr fun p ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, mixedCellEigenvalue_def]
  congr 1
  ring

/-! ### 2. Jacobi Theta Modular Transformation Identities and Remainder Bounds -/

/-- Relation $\Theta_N(\ell; t) = 1 + \Theta_D(\ell; t)$ for $\ell > 0$ and $t > 0$. -/
theorem neumannHeatSum_eq_one_add_dirichletHeatSum {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    neumannHeatSum ℓ t = 1 + dirichletHeatSum ℓ t := by
  rw [neumannHeatSum_def, dirichletHeatSum_def,
    (summable_neumannHeatTerm hℓ ht).tsum_eq_zero_add]
  simp

private theorem evenKernel_zero_eq_one_add_two_tsum {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.evenKernel 0 x =
      1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
  have hsum := HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) hx
  let f : ℤ → ℝ := fun n ↦ Real.exp (-Real.pi * ((n : ℝ) + (0 : ℝ)) ^ 2 * x)
  have hpos_sum : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) :=
    hsum.summable.comp_injective fun _ _ h ↦ Int.ofNat.inj (add_left_inj (1 : ℤ) |>.mp h)
  have hneg_sum : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hsum.summable.comp_injective fun _ _ h ↦
      Int.ofNat.inj (add_left_inj (1 : ℤ) |>.mp (neg_injective h))
  have hsplit := tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum
  have hsum_f : HasSum f (HurwitzZeta.evenKernel 0 x) := hsum
  rw [hsum_f.tsum_eq] at hsplit
  have h0 : f 0 = 1 := by simp [f]
  have hpos : ∀ n : ℕ,
      f ((n : ℤ) + 1) = Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
    intro n
    dsimp [f]
    congr 1
    push_cast
    ring
  have hneg : ∀ n : ℕ,
      f (-((n : ℤ) + 1)) = Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
    intro n
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [h0] at hsplit
  simp_rw [hpos, hneg] at hsplit
  linarith

/-- Exact Jacobi theta modular transformation identity for the one-dimensional Neumann heat sum
(`eq:theta-neumann-small-t`). -/
theorem neumannHeatSum_jacobi_eq {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    neumannHeatSum ℓ t =
      (ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2 +
        (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t) := by
  set x : ℝ := Real.pi * t / ℓ ^ 2
  have hx : 0 < x := by positivity
  have hinvx : 1 / x = ℓ ^ 2 / (Real.pi * t) := by
    simp only [x]
    field_simp
  have hdir_rel : HurwitzZeta.evenKernel 0 x = 1 + 2 * dirichletHeatSum ℓ t := by
    rw [evenKernel_zero_eq_one_add_two_tsum hx, dirichletHeatSum_def]
    congr 2
    refine tsum_congr fun n ↦ ?_
    congr 1
    simp only [x]
    ring
  have hfe : HurwitzZeta.evenKernel 0 x =
      (1 / x ^ (1 / 2 : ℝ)) * HurwitzZeta.evenKernel 0 (1 / x) := by
    rw [HurwitzZeta.evenKernel_functional_equation 0 x,
      ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
  have hdual : HurwitzZeta.evenKernel 0 (1 / x) =
      1 + 2 * ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t) := by
    rw [evenKernel_zero_eq_one_add_two_tsum (one_div_pos.mpr hx)]
    congr 2
    refine tsum_congr fun n ↦ ?_
    congr 1
    rw [hinvx]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hpref : 1 / x ^ (1 / 2 : ℝ) = (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_x : x ^ (1 / 2 : ℝ) = (Real.sqrt Real.pi * t ^ (1 / 2 : ℝ)) / ℓ := by
      simp only [x]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hℓ.le, Real.sqrt_eq_rpow t]
    rw [hsqrt_x, Real.rpow_neg ht.le]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have ht_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp
  have hnd := neumannHeatSum_eq_one_add_dirichletHeatSum hℓ ht
  rw [hfe, hdual, hpref] at hdir_rel
  have hhalf : (1 / 2 : ℝ) * ((ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ))) =
      (ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by ring
  linarith

/-- Exact Jacobi theta modular transformation identity for the one-dimensional Dirichlet heat sum
(`eq:theta-dirichlet-small-t`). -/
theorem dirichletHeatSum_jacobi_eq {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    dirichletHeatSum ℓ t =
      (ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) - 1 / 2 +
        (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t) := by
  have h := neumannHeatSum_jacobi_eq hℓ ht
  rw [neumannHeatSum_eq_one_add_dirichletHeatSum hℓ ht] at h
  linarith

private theorem tsum_theta_dual_le {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (ht_le : t ≤ ℓ ^ 2) :
    0 ≤ (∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t)) ∧
      (∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t)) ≤
        (1 - Real.exp (-1))⁻¹ * Real.exp (-ℓ ^ 2 / t) := by
  set q : ℝ := Real.exp (-ℓ ^ 2 / t)
  have hq_nonneg : 0 ≤ q := Real.exp_nonneg _
  have harg_le : -ℓ ^ 2 / t ≤ -1 := by
    rw [div_le_iff₀ ht]
    nlinarith
  have hq_le : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr harg_le
  have hq_lt_one : q < 1 := lt_of_le_of_lt hq_le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hgeom : Summable (fun n : ℕ ↦ q * q ^ n) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left q
  have hterm_le : ∀ n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t) ≤ q * q ^ n := by
    intro n
    have hpow : q ^ n = Real.exp ((n : ℝ) * (-ℓ ^ 2 / t)) := by
      simp only [q, ← Real.exp_nat_mul]
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcoeff : 0 ≤ ℓ ^ 2 / t := by positivity
    have hmul : ((n : ℝ) + 1) * (ℓ ^ 2 / t) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (ℓ ^ 2 / t) :=
      mul_le_mul_of_nonneg_right hn hcoeff
    linarith [show -((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t =
      -(((n + 1 : ℕ) : ℝ) ^ 2 * (ℓ ^ 2 / t)) by ring,
      show -ℓ ^ 2 / t + (n : ℝ) * (-ℓ ^ 2 / t) = -(((n : ℝ) + 1) * (ℓ ^ 2 / t)) by ring]
  have hsum : Summable (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hterm_le hgeom
  refine ⟨tsum_nonneg fun _ ↦ Real.exp_nonneg _, ?_⟩
  calc
    (∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t))
      ≤ ∑' n : ℕ, q * q ^ n := hsum.tsum_le_tsum hterm_le hgeom
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
    _ = (1 - q)⁻¹ * q := mul_comm _ _
    _ ≤ (1 - Real.exp (-1))⁻¹ * q := by
        have hpos1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos1 (by linarith)) hq_nonneg

private theorem isBigO_rpow_mul_exp_neg_div_nhdsGT_zero
    {c : ℝ} (hc : 0 < c) (s r : ℝ) :
    (fun t : ℝ ↦ t ^ s * Real.exp (-c / t)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ r := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s + r) c hc
  have hcomp : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (-s + r) * Real.exp (-c * t⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hlim.comp tendsto_inv_nhdsGT_zero
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖t ^ s * Real.exp (-c / t)‖ ≤ 1 * ‖t ^ r‖ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
      (tendsto_order.mp hcomp).2 1 zero_lt_one] with t ht_mem ht_lt
    rcases ht_mem with ⟨ht_pos, _⟩
    have hrew : (t⁻¹) ^ (-s + r) * Real.exp (-c * t⁻¹) =
        (t ^ s * Real.exp (-c / t)) / t ^ r := by
      rw [Real.inv_rpow ht_pos.le, show -s + r = r - s by ring, Real.rpow_sub ht_pos,
        inv_div, ← div_eq_mul_inv (-c) t, div_mul_eq_mul_div]
    rw [hrew] at ht_lt
    have hnonneg : 0 ≤ t ^ s * Real.exp (-c / t) :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le s) (Real.exp_nonneg _)
    have hr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hr_pos.le, one_mul]
    exact (div_le_one hr_pos).mp ht_lt.le
  exact isBigO_iff.mpr ⟨1, hbound⟩

/-- Small-$t$ asymptotic remainder bound for the one-dimensional Neumann heat sum:
$\Theta_N(\ell; t) = \frac{\ell}{2\sqrt{\pi}} t^{-1/2} + \frac{1}{2} + O_\ell(t^r)$ as
$t \downarrow 0$ for any real exponent $r$. -/
theorem neumannHeatSum_sub_isBigO {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    (fun t : ℝ ↦ neumannHeatSum ℓ t -
        ((ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ r := by
  have hexp := isBigO_rpow_mul_exp_neg_div_nhdsGT_zero (sq_pos_of_pos hℓ) (-(1 / 2 : ℝ)) r
  set C : ℝ := (ℓ / Real.sqrt Real.pi) * (1 - Real.exp (-1))⁻¹
  have hC : 0 ≤ C := by
    have hpos1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hle : (fun t : ℝ ↦ neumannHeatSum ℓ t -
      ((ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-ℓ ^ 2 / t) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos hℓ)] with t ⟨ht_pos, ht_lt⟩
    rw [neumannHeatSum_jacobi_eq hℓ ht_pos]
    have hsub : ((ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2 +
        (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t)) -
        ((ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2) =
        (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t) := by ring
    rw [hsub]
    rcases tsum_theta_dual_le hℓ ht_pos ht_lt.le with ⟨hsum_nonneg, hsum_le⟩
    have hpref_nonneg : 0 ≤ (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
      have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg hpref_nonneg hsum_nonneg),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_nonneg _))]
    calc
      (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 * ℓ ^ 2 / t)
        ≤ (ℓ / Real.sqrt Real.pi) * t ^ (-(1 / 2 : ℝ)) *
            ((1 - Real.exp (-1))⁻¹ * Real.exp (-ℓ ^ 2 / t)) :=
          mul_le_mul_of_nonneg_left hsum_le hpref_nonneg
      _ = C * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-ℓ ^ 2 / t)) := by
          simp only [C]
          ring
  exact hle.trans hexp

/-- Small-$t$ asymptotic remainder bound for the one-dimensional Dirichlet heat sum:
$\Theta_D(\ell; t) = \frac{\ell}{2\sqrt{\pi}} t^{-1/2} - \frac{1}{2} + O_\ell(t^r)$ as
$t \downarrow 0$ for any real exponent $r$. -/
theorem dirichletHeatSum_sub_isBigO {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    (fun t : ℝ ↦ dirichletHeatSum ℓ t -
        ((ℓ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) - 1 / 2)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ r := by
  refine (neumannHeatSum_sub_isBigO hℓ r).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [neumannHeatSum_eq_one_add_dirichletHeatSum hℓ ht]
  ring

/-! ### 3. Short-Time Heat Trace Expansion and Cubical Minimization -/

private theorem rpow_neg_half_mul_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-1 : ℝ) := by
  rw [← Real.rpow_add ht]
  norm_num

private theorem rpow_neg_half_cubed {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_add ht, ← Real.rpow_add ht]
  norm_num

private theorem sqrt_pi_cubed :
    (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) =
      8 * Real.pi ^ (3 / 2 : ℝ) := by
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  calc
    (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi)
      = 8 * (Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi) := by ring
    _ = 8 * (Real.pi * Real.sqrt Real.pi) := by rw [hpi]

private theorem sqrt_pi_sq :
    (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * 2 = 8 * Real.pi := by
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc
    (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * 2
      = 8 * Real.sqrt Real.pi ^ 2 := by ring
    _ = 8 * Real.pi := by rw [hpi]

private theorem one_isBigO_rpow_neg_half :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht_pos, ht_lt⟩
  rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), one_mul]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht_lt.le (by norm_num)

private theorem isBigO_mul_rpow {f g : ℝ → ℝ} {p q r : ℝ} (hpqr : p + q = r)
    (hf : f =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ p)
    (hg : g =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ q) :
    (fun t : ℝ ↦ f t * g t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ r := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht_pos, _⟩
  rw [← Real.rpow_add ht_pos, hpqr]

/-- Short-time asymptotic expansion of the mixed-cell heat trace
(`eq:mixed-cell-heat-trace-expansion`):
$$K_{\ell_1,\ell_2,a}(t) = \frac{\ell_1 \ell_2 a}{8\pi^{3/2}} t^{-3/2} +
\frac{a(\ell_1 + \ell_2) - \ell_1 \ell_2}{8\pi} t^{-1} + O_{\ell_1,\ell_2,a}(t^{-1/2})$$
as $t \downarrow 0$. -/
theorem mixedCellHeatTrace_asymptotic
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) :
    (fun t : ℝ ↦ mixedCellHeatTrace ℓ₁ ℓ₂ a t -
        (ℓ₁ * ℓ₂ * a / (8 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) -
        ((a * (ℓ₁ + ℓ₂) - ℓ₁ * ℓ₂) / (8 * Real.pi)) * t ^ (-1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
  set L₁ : ℝ → ℝ := fun t ↦ (ℓ₁ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2
  set L₂ : ℝ → ℝ := fun t ↦ (ℓ₂ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2
  set L₃ : ℝ → ℝ := fun t ↦ (a / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) - 1 / 2
  set E₁ : ℝ → ℝ := fun t ↦ neumannHeatSum ℓ₁ t - L₁ t
  set E₂ : ℝ → ℝ := fun t ↦ neumannHeatSum ℓ₂ t - L₂ t
  set E₃ : ℝ → ℝ := fun t ↦ dirichletHeatSum a t - L₃ t
  have hE₁_half : E₁ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) :=
    neumannHeatSum_sub_isBigO hℓ₁ (1 / 2 : ℝ)
  have hE₂_half : E₂ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) :=
    neumannHeatSum_sub_isBigO hℓ₂ (1 / 2 : ℝ)
  have hE₃_half : E₃ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) :=
    dirichletHeatSum_sub_isBigO ha (1 / 2 : ℝ)
  have hE₁_zero : E₁ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    neumannHeatSum_sub_isBigO hℓ₁ (0 : ℝ)
  have hE₂_zero : E₂ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    neumannHeatSum_sub_isBigO hℓ₂ (0 : ℝ)
  have hE₃_zero : E₃ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    dirichletHeatSum_sub_isBigO ha (0 : ℝ)
  have hE₁_neg_half : E₁ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    neumannHeatSum_sub_isBigO hℓ₁ (-(1 / 2 : ℝ))
  have hhalf_O : (fun _ : ℝ ↦ (1 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    (one_isBigO_rpow_neg_half.const_mul_left (1 / 2 : ℝ)).congr'
      (by filter_upwards with _; ring) EventuallyEq.rfl
  have hL₁ : L₁ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    ((isBigO_refl _ _).const_mul_left _).add hhalf_O
  have hL₂ : L₂ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    ((isBigO_refl _ _).const_mul_left _).add hhalf_O
  have hL₃ : L₃ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    ((isBigO_refl _ _).const_mul_left _).sub hhalf_O
  have hL_prod :
      (fun t : ℝ ↦ L₁ t * L₂ t * L₃ t -
        (ℓ₁ * ℓ₂ * a / (8 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) -
        ((a * (ℓ₁ + ℓ₂) - ℓ₁ * ℓ₂) / (8 * Real.pi)) * t ^ (-1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
    refine (((isBigO_refl _ _).const_mul_left
        ((a - ℓ₁ - ℓ₂) / (8 * Real.sqrt Real.pi))).sub
      (one_isBigO_rpow_neg_half.const_mul_left (1 / 8 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht_pos, _⟩
    simp only [L₁, L₂, L₃]
    have hexp_expand :
        ((ℓ₁ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2) *
          ((ℓ₂ / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) + 1 / 2) *
          ((a / (2 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) - 1 / 2) =
        (ℓ₁ * ℓ₂ * a / ((2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) *
          (2 * Real.sqrt Real.pi))) *
          (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) +
        ((a * (ℓ₁ + ℓ₂) - ℓ₁ * ℓ₂) / ((2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * 2)) *
          (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) +
        ((a - ℓ₁ - ℓ₂) / (8 * Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) - 1 / 8 := by
      have hsq_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      field_simp
      ring
    rw [hexp_expand, sqrt_pi_cubed, sqrt_pi_sq, rpow_neg_half_cubed ht_pos,
      rpow_neg_half_mul_self ht_pos]
    ring
  have hE₁L₂ : (fun t : ℝ ↦ E₁ t * L₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    isBigO_mul_rpow (by norm_num) hE₁_half hL₂
  have hL₁E₂ : (fun t : ℝ ↦ L₁ t * E₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    isBigO_mul_rpow (by norm_num) hL₁ hE₂_half
  have hL₁L₂ : (fun t : ℝ ↦ L₁ t * L₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-1 : ℝ) :=
    isBigO_mul_rpow (by norm_num) hL₁ hL₂
  have hE₁E₂ : (fun t : ℝ ↦ E₁ t * E₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (0 : ℝ) :=
    isBigO_mul_rpow (by norm_num) hE₁_zero hE₂_zero
  have hE₁L₂_0 : (fun t : ℝ ↦ E₁ t * L₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁_zero hL₂
  have hL₁E₂_0 : (fun t : ℝ ↦ L₁ t * E₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hL₁ hE₂_zero
  have hE₁E₂_neg : (fun t : ℝ ↦ E₁ t * E₂ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁_neg_half hE₂_zero
  have h123_1 : (fun t : ℝ ↦ E₁ t * L₂ t * L₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁L₂ hL₃
  have h123_2 : (fun t : ℝ ↦ L₁ t * E₂ t * L₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hL₁E₂ hL₃
  have h123_3 : (fun t : ℝ ↦ L₁ t * L₂ t * E₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hL₁L₂ hE₃_half
  have h123_4 : (fun t : ℝ ↦ E₁ t * E₂ t * L₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁E₂ hL₃
  have h123_5 : (fun t : ℝ ↦ E₁ t * L₂ t * E₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁L₂_0 hE₃_zero
  have h123_6 : (fun t : ℝ ↦ L₁ t * E₂ t * E₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hL₁E₂_0 hE₃_zero
  have h123_7 : (fun t : ℝ ↦ E₁ t * E₂ t * E₃ t) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
    isBigO_mul_rpow (by norm_num) hE₁E₂_neg hE₃_zero
  have h_rem :
      (fun t : ℝ ↦ mixedCellHeatTrace ℓ₁ ℓ₂ a t - L₁ t * L₂ t * L₃ t) =O[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
    refine ((((((h123_1.add h123_2).add h123_3).add h123_4).add h123_5).add h123_6).add
      h123_7).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    have hN1 : neumannHeatSum ℓ₁ t = L₁ t + E₁ t := by simp only [E₁]; ring
    have hN2 : neumannHeatSum ℓ₂ t = L₂ t + E₂ t := by simp only [E₂]; ring
    have hD3 : dirichletHeatSum a t = L₃ t + E₃ t := by simp only [E₃]; ring
    rw [mixedCellHeatTrace_def, hN1, hN2, hD3]
    ring
  refine (h_rem.add hL_prod).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  ring

/-- Short-time asymptotic expansion under the plate-area constraint $\ell_1 \ell_2 = a^2$
(`eq:mixed-cell-heat-trace-expansion-area`):
$$K_{\ell_1,\ell_2,a}(t) = \frac{a^3}{8\pi^{3/2}} t^{-3/2} + B(\ell_1,\ell_2,a) t^{-1} +
O_{\ell_1,\ell_2,a}(t^{-1/2})$$
as $t \downarrow 0$. -/
theorem mixedCellHeatTrace_asymptotic_area
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    (fun t : ℝ ↦ mixedCellHeatTrace ℓ₁ ℓ₂ a t -
        (a ^ 3 / (8 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) -
        mixedCellSurfaceCoeff ℓ₁ ℓ₂ a * t ^ (-1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
  have h := mixedCellHeatTrace_asymptotic hℓ₁ hℓ₂ ha
  rw [mixedCellSurfaceCoeff_def]
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [harea]
  ring

/-- Value of the surface heat-trace coefficient on the cubical cell (`eq:B-cube-value`):
$B(a, a, a) = a^2 / (8\pi)$. -/
theorem mixedCellSurfaceCoeff_cube (a : ℝ) :
    mixedCellSurfaceCoeff a a a = a ^ 2 / (8 * Real.pi) := by
  rw [mixedCellSurfaceCoeff_def]
  ring

/-- Cubical minimization of the surface heat-trace coefficient $B(\ell_1, \ell_2, a)$ under
$\ell_1 \ell_2 = a^2$ (`prop:heat-trace-cube-selection`). -/
theorem mixedCellSurfaceCoeff_cube_le
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    mixedCellSurfaceCoeff a a a ≤ mixedCellSurfaceCoeff ℓ₁ ℓ₂ a := by
  rw [mixedCellSurfaceCoeff_cube, mixedCellSurfaceCoeff_def]
  have hamgm : 2 * a ≤ ℓ₁ + ℓ₂ := by
    have hsq : 0 ≤ (ℓ₁ - ℓ₂) ^ 2 := sq_nonneg _
    have hsum_sq : (2 * a) ^ 2 ≤ (ℓ₁ + ℓ₂) ^ 2 := by
      nlinarith
    nlinarith
  have hpi : 0 < 8 * Real.pi := by positivity
  refine div_le_div_of_nonneg_right ?_ hpi.le
  nlinarith

/-- Uniqueness of the cubical minimizer of $B(\ell_1, \ell_2, a)$ under $\ell_1 \ell_2 = a^2$
(`prop:heat-trace-cube-selection`). -/
theorem mixedCellSurfaceCoeff_eq_cube_iff
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    mixedCellSurfaceCoeff ℓ₁ ℓ₂ a = mixedCellSurfaceCoeff a a a ↔ ℓ₁ = a ∧ ℓ₂ = a := by
  constructor
  · intro heq
    rw [mixedCellSurfaceCoeff_def, mixedCellSurfaceCoeff_cube] at heq
    have hpi_ne : 8 * Real.pi ≠ 0 := by positivity
    have hnum : a * (ℓ₁ + ℓ₂) - a ^ 2 = a ^ 2 := by
      have hmul := congrArg (· * (8 * Real.pi)) heq
      field_simp at hmul
      nlinarith
    have hsum : ℓ₁ + ℓ₂ = 2 * a := by
      have : a * (ℓ₁ + ℓ₂) = a * (2 * a) := by linarith
      exact mul_left_cancel₀ ha.ne' this
    have hdiff_sq : (ℓ₁ - ℓ₂) ^ 2 = 0 := by nlinarith
    have hdiff : ℓ₁ = ℓ₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    subst hdiff
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Cubical minimization of the artificial lateral boundary heat-trace coefficient
$B_{\mathrm{lat}}(\ell_1, \ell_2, a) = a(\ell_1 + \ell_2) / (8\pi)$ under $\ell_1 \ell_2 = a^2$
(`eq:lateral-heat-coefficient`, `prop:heat-trace-cube-selection`). -/
theorem lateralHeatCoeff_cube_le
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    lateralHeatCoeff a a a ≤ lateralHeatCoeff ℓ₁ ℓ₂ a := by
  have h := mixedCellSurfaceCoeff_cube_le hℓ₁ hℓ₂ ha harea
  rw [mixedCellSurfaceCoeff_def, mixedCellSurfaceCoeff_def] at h
  rw [lateralHeatCoeff_def, lateralHeatCoeff_def]
  have hpi : 0 < 8 * Real.pi := by positivity
  have hnum := (div_le_div_iff_of_pos_right hpi).mp h
  exact (div_le_div_iff_of_pos_right hpi).mpr (by linarith)

/-- Uniqueness of the cubical minimizer of $B_{\mathrm{lat}}(\ell_1, \ell_2, a)$ under
$\ell_1 \ell_2 = a^2$ (`prop:heat-trace-cube-selection`). -/
theorem lateralHeatCoeff_eq_cube_iff
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    lateralHeatCoeff ℓ₁ ℓ₂ a = lateralHeatCoeff a a a ↔ ℓ₁ = a ∧ ℓ₂ = a := by
  rw [← mixedCellSurfaceCoeff_eq_cube_iff hℓ₁ hℓ₂ ha harea,
    lateralHeatCoeff_def, lateralHeatCoeff_def,
    mixedCellSurfaceCoeff_def, mixedCellSurfaceCoeff_def]
  have hpi_ne : 8 * Real.pi ≠ 0 := by positivity
  constructor
  · intro heq
    have hmul := congrArg (· * (8 * Real.pi)) heq
    field_simp at hmul
    congr 1
    nlinarith
  · intro heq
    have hmul := congrArg (· * (8 * Real.pi)) heq
    field_simp at hmul
    congr 1
    nlinarith

/-- Proposition `prop:heat-trace-cube-selection` (Short-time heat trace and cubical minimization):
combines the small-$t$ asymptotic expansion of $K_{\ell_1,\ell_2,a}(t)$ under $\ell_1 \ell_2 = a^2$
with the unique cubical minimization of $B(\ell_1, \ell_2, a)$ and
$B_{\mathrm{lat}}(\ell_1, \ell_2, a)$. -/
theorem heat_trace_cube_selection
    {ℓ₁ ℓ₂ a : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ha : 0 < a) (harea : ℓ₁ * ℓ₂ = a ^ 2) :
    ((fun t : ℝ ↦ mixedCellHeatTrace ℓ₁ ℓ₂ a t -
        (a ^ 3 / (8 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) -
        mixedCellSurfaceCoeff ℓ₁ ℓ₂ a * t ^ (-1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) ∧
      mixedCellSurfaceCoeff a a a ≤ mixedCellSurfaceCoeff ℓ₁ ℓ₂ a ∧
      (mixedCellSurfaceCoeff ℓ₁ ℓ₂ a = mixedCellSurfaceCoeff a a a ↔ ℓ₁ = a ∧ ℓ₂ = a) ∧
      mixedCellSurfaceCoeff a a a = a ^ 2 / (8 * Real.pi) ∧
      lateralHeatCoeff a a a ≤ lateralHeatCoeff ℓ₁ ℓ₂ a ∧
      (lateralHeatCoeff ℓ₁ ℓ₂ a = lateralHeatCoeff a a a ↔ ℓ₁ = a ∧ ℓ₂ = a) :=
  ⟨mixedCellHeatTrace_asymptotic_area hℓ₁ hℓ₂ ha harea,
    mixedCellSurfaceCoeff_cube_le hℓ₁ hℓ₂ ha harea,
    mixedCellSurfaceCoeff_eq_cube_iff hℓ₁ hℓ₂ ha harea,
    mixedCellSurfaceCoeff_cube a,
    lateralHeatCoeff_cube_le hℓ₁ hℓ₂ ha harea,
    lateralHeatCoeff_eq_cube_iff hℓ₁ hℓ₂ ha harea⟩

end Papers.arxiv_2605_06693
