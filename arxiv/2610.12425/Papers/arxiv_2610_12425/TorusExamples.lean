module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12425.MainTheorem
public import Papers.arxiv_2610_12425.TorusL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Irrational Shear on `𝕋²` (Example 1)

Formalizes Example 1 (`(2.1)`) of Section 2 of Alain-Sol Sznitman and Klaus Widmayer,
*On Large Drift Enhancement for the Relaxation Time of Averages* (`arXiv:2610.12425`, 2026):

On `L2ZeroTorus2 = L²_0(𝕋²; ℝ)` with its real trigonometric orthonormal Hilbert basis
`torus2FourierBasis` (constructed in `TorusL2`), we instantiate `AbstractSetup` for `D = Δ`
and `B = ∂_x + α ∂_y` (`α > 0`, `Irrational α`), prove PDE bridge theorems connecting `D` and `B`
to classical `(2πℤ)²`-periodic `C²` functions via integration by parts, and prove `(2.1)`:
the relaxation time of averages vanishes as `a → ∞` (`lim_{a → ∞} \overline{τ}_{rel}(a) = 0`),
whereas the `L²`-relaxation time remains uniformly bounded away from zero
(`inf_{a ≥ 0} τ_{rel}(a) > 0`).

## Main declarations

- `Papers.arxiv_2610_12425.torus2Eigenval`, `shearFreq2`, `torus2ShearSeq`, `torus2ShearOp`,
  `torus2ShearSetup`: `AbstractSetup` for `Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)`.
- `Papers.arxiv_2610_12425.partialX`, `partialY`, `laplacian2D`, `shearDeriv2D`, `liftTorus2`,
  `liftTorus2Zero`, `liftTorus2Zero_memH2`, `torus2ShearSetup_D_eq_laplacian2D`,
  `torus2ShearSetup_B_eq_shearDeriv2D`: PDE bridge for `(2πℤ)²`-periodic `C²` functions.
- `Papers.arxiv_2610_12425.torus2ShearSetup_ker_trivial`,
  `Papers.arxiv_2610_12425.torus2Shear_tendsto_relaxationTimeAvg`,
  `Papers.arxiv_2610_12425.torus2Shear_inf_relaxationTime_pos`: equation `(2.1)`.

## Source correspondence

- Equation `(2.1)`: `torus2Shear_tendsto_relaxationTimeAvg`, `torus2Shear_inf_relaxationTime_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace Papers.arxiv_2610_12425

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

local instance instIsProbabilityMeasureHaarTorus1' : IsProbabilityMeasure haarTorus1 :=
  isProbabilityMeasure_haarTorus1

local instance instIsProbabilityMeasureHaarTorus2' : IsProbabilityMeasure haarTorus2 :=
  isProbabilityMeasure_haarTorus2

local instance instCompleteSpaceL2ZeroTorus2' : CompleteSpace L2ZeroTorus2 :=
  isClosed_L2ZeroTorus2Submodule.completeSpace_coe

/-! ### Example 1: Irrational Shear `∂_x + α ∂_y` on `𝕋²` `(2.1)` -/

/-- Laplacian eigenvalue `λ_m = |k_{m/2}|²` for the real Fourier mode `m` on `𝕋²`
(`m = 2n` cosine mode, `m = 2n + 1` sine mode). -/
@[expose] def torus2Eigenval (m : ℕ) : ℝ :=
  (shellIndex2 (m / 2) + 1 : ℝ)

lemma torus2Eigenval_eq_norm_sq (m : ℕ) :
    torus2Eigenval m = ((freq2 (m / 2)).1 : ℝ) ^ 2 + ((freq2 (m / 2)).2 : ℝ) ^ 2 := by
  have h : (((freq2 (m / 2)).1.natAbs ^ 2 + (freq2 (m / 2)).2.natAbs ^ 2 : ℕ) : ℤ) =
      ((shellIndex2 (m / 2) + 1 : ℕ) : ℤ) := by exact_mod_cast freq2_norm_sq (m / 2)
  simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq, Nat.cast_one] at h
  have hR : (((freq2 (m / 2)).1 ^ 2 + (freq2 (m / 2)).2 ^ 2 : ℤ) : ℝ) =
      (((shellIndex2 (m / 2) : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hR; exact hR.symm

lemma torus2Eigenval_zero_pos : 0 < torus2Eigenval 0 := by
  dsimp [torus2Eigenval]; exact Nat.cast_add_one_pos _

lemma torus2Eigenval_monotone : Monotone torus2Eigenval := by
  intro a b hab; dsimp [torus2Eigenval]; gcongr; exact shellIndex2_mono (Nat.div_le_div_right hab)

lemma torus2Eigenval_tendsto : Tendsto torus2Eigenval atTop atTop := by
  have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop := by
    rw [tendsto_atTop]; intro B; exact Filter.eventually_atTop.mpr ⟨2 * B, fun m hm ↦ by omega⟩
  exact tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop.comp (shellIndex2_tendsto.comp hdiv))

/-- Angular frequency `ω_n = k_{n,1} + α k_{n,2}` of the shear `∂_x + α ∂_y` on mode `n`. -/
@[expose] def shearFreq2 (α : ℝ) (n : ℕ) : ℝ :=
  ((freq2 n).1 : ℝ) + α * ((freq2 n).2 : ℝ)

lemma shearFreq2_ne_zero {α : ℝ} (hα : Irrational α) (n : ℕ) : shearFreq2 α n ≠ 0 := by
  intro h0; have hk := freq2_ne_zero n
  by_cases hk2 : (freq2 n).2 = 0
  · simp only [shearFreq2, hk2, Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at h0
    exact hk (Prod.ext h0 hk2)
  · have hq : (α : ℝ) = (-((freq2 n).1 : ℝ)) / ((freq2 n).2 : ℝ) := by
      rw [eq_div_iff (Int.cast_ne_zero.mpr hk2)]
      linarith [show ((freq2 n).1 : ℝ) + α * ((freq2 n).2 : ℝ) = 0 from h0]
    exact hα ⟨(-(freq2 n).1 : ℚ) / ((freq2 n).2 : ℚ), by push_cast; exact hq.symm⟩

lemma shearFreq2_sq_le (α : ℝ) (n : ℕ) :
    (shearFreq2 α n) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (2 * n) := by
  have hev : torus2Eigenval (2 * n) = ((freq2 n).1 : ℝ) ^ 2 + ((freq2 n).2 : ℝ) ^ 2 := by
    simpa [Nat.mul_div_right _ two_pos] using torus2Eigenval_eq_norm_sq (2 * n)
  rw [hev, shearFreq2]; nlinarith [sq_nonneg (α * ((freq2 n).1 : ℝ) - ((freq2 n).2 : ℝ))]

/-- Fourier coefficient sequence of `B = ∂_x + α ∂_y` on `L²_0(𝕋²)`:
on mode `n`, `2n ↦ ω_n c_{2n+1}` and `2n+1 ↦ -ω_n c_{2n}` via `torus2FourierBasis.repr`. -/
@[expose] def torus2ShearSeq (α : ℝ) (u : L2ZeroTorus2) (m : ℕ) : ℝ :=
  if Even m then shearFreq2 α (m / 2) * torus2FourierBasis.repr u (m + 1)
  else -shearFreq2 α (m / 2) * torus2FourierBasis.repr u (m - 1)

lemma torus2ShearSeq_mem_lp (α : ℝ) (u : L2ZeroTorus2)
    (hu : memH1 torus2Eigenval torus2FourierBasis u) :
    Memℓp (torus2ShearSeq α u) 2 := by
  rw [memℓp_gen_iff (ENNReal.toReal_pos (by norm_num) (by norm_num))]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hdom : Summable (fun m : ℕ ↦ (1 + α ^ 2) *
      (torus2Eigenval (m + 1) * (torus2FourierBasis.repr u (m + 1)) ^ 2 +
      torus2Eigenval (m - 1) * (torus2FourierBasis.repr u (m - 1)) ^ 2)) :=
    (((summable_nat_add_iff 1).mpr hu).add (by rwa [← summable_nat_add_iff 1])).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hdom
  have hev_nonneg : ∀ j, 0 ≤ torus2Eigenval j := fun j ↦
    (eigenval_pos torus2Eigenval_zero_pos torus2Eigenval_monotone j).le
  by_cases hm : Even m
  · simp only [torus2ShearSeq, hm, ↓reduceIte, mul_pow]
    have hev_eq : torus2Eigenval (2 * (m / 2)) = torus2Eigenval m := by
      dsimp [torus2Eigenval]; rw [Nat.mul_div_right _ two_pos]
    have hle1 : (shearFreq2 α (m / 2)) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (m + 1) :=
      (shearFreq2_sq_le α (m / 2)).trans (by
        rw [hev_eq]
        exact mul_le_mul_of_nonneg_left (torus2Eigenval_monotone (Nat.le_succ m)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (torus2FourierBasis.repr u (m + 1)))
    have hnonneg2 := mul_nonneg (hev_nonneg (m - 1)) (sq_nonneg (torus2FourierBasis.repr u (m - 1)))
    have ha : (0 : ℝ) ≤ 1 + α ^ 2 := by positivity
    nlinarith
  · simp only [torus2ShearSeq, hm, ↓reduceIte, mul_pow, neg_sq]
    have hev_odd : torus2Eigenval (2 * (m / 2)) = torus2Eigenval (m - 1) := by
      dsimp [torus2Eigenval]
      have hm_mod : m % 2 = 1 := Nat.not_even_iff.mp hm
      have hdiv : m / 2 = (m - 1) / 2 := by omega
      rw [Nat.mul_div_right _ two_pos, hdiv]
    have hle1 : (shearFreq2 α (m / 2)) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (m - 1) :=
      (shearFreq2_sq_le α (m / 2)).trans (by rw [hev_odd])
    have hmul := mul_le_mul_of_nonneg_right hle1 (sq_nonneg (torus2FourierBasis.repr u (m - 1)))
    have hnonneg2 := mul_nonneg (hev_nonneg (m + 1)) (sq_nonneg (torus2FourierBasis.repr u (m + 1)))
    have ha : (0 : ℝ) ≤ 1 + α ^ 2 := by positivity
    nlinarith

/-- The skew-symmetric drift operator `B = ∂_x + α ∂_y : H¹ →ₗ[ℝ] L²_0(𝕋²)` on `𝕋²`. -/
@[expose] def torus2ShearOp (α : ℝ) :
    h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis →ₗ[ℝ]
      L2ZeroTorus2 where
  toFun u := torus2FourierBasis.repr.symm ⟨torus2ShearSeq α u.1, torus2ShearSeq_mem_lp α u.1 u.2⟩
  map_add' u v := by
    apply torus2FourierBasis.repr.injective
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.coeFn_add, Pi.add_apply, torus2ShearSeq, Submodule.coe_add, map_add]
    split_ifs <;> ring
  map_smul' r u := by
    apply torus2FourierBasis.repr.injective
    simp only [RingHom.id_apply, map_smul, LinearIsometryEquiv.apply_symm_apply]
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torus2ShearSeq, Submodule.coe_smul,
      map_smul]
    split_ifs <;> ring

@[simp]
lemma repr_torus2ShearOp (α : ℝ)
    (u : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis) (m : ℕ) :
    torus2FourierBasis.repr (torus2ShearOp α u) m = torus2ShearSeq α u.1 m := by
  simp [torus2ShearOp]

private lemma sum_range_pair (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i = ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]

private lemma torus2Shear_tsum_pair {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) := by
  have heven : Summable (fun n ↦ f (2 * n)) := hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun n ↦ f (2 * n + 1)) := hf.comp_injective (fun a b h ↦ by omega)
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlim1 : Tendsto (fun N ↦ ∑ i ∈ Finset.range (2 * N), f i) atTop (𝓝 (∑' m, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp hmul2
  have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1))) atTop
      (𝓝 (∑' n, (f (2 * n) + f (2 * n + 1)))) :=
    (heven.add hodd).hasSum.tendsto_sum_nat
  simp_rw [sum_range_pair] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma torus2ShearOp_antisymm (α : ℝ)
    (u v : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis) :
    ⟪torus2ShearOp α u, (v : L2ZeroTorus2)⟫_ℝ = -⟪(u : L2ZeroTorus2), torus2ShearOp α v⟫_ℝ := by
  rw [inner_eq_tsum_repr torus2FourierBasis, inner_eq_tsum_repr torus2FourierBasis]
  simp only [repr_torus2ShearOp]
  have hs1 : Summable (fun m ↦ torus2ShearSeq α u.1 m * torus2FourierBasis.repr v.1 m) :=
    (lp.summable_inner (f := torus2FourierBasis.repr (torus2ShearOp α u))
      (g := torus2FourierBasis.repr v.1)).congr fun m ↦ by simp [repr_torus2ShearOp, mul_comm]
  have hs2 : Summable (fun m ↦ torus2FourierBasis.repr u.1 m * torus2ShearSeq α v.1 m) :=
    (lp.summable_inner (f := torus2FourierBasis.repr u.1)
      (g := torus2FourierBasis.repr (torus2ShearOp α v))).congr fun m ↦ by
      simp [repr_torus2ShearOp, mul_comm]
  rw [torus2Shear_tsum_pair hs1, torus2Shear_tsum_pair hs2, ← tsum_neg]
  congr 1 with n
  have he : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [torus2ShearSeq, he, ho, ↓reduceIte, Nat.mul_div_right _ two_pos,
    Nat.add_sub_cancel, hdiv]
  ring

lemma torus2ShearOp_bound (α : ℝ)
    (u : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis) :
    ‖torus2ShearOp α u‖ ≤ Real.sqrt (1 + α ^ 2) *
      normH1 torus2Eigenval torus2FourierBasis (u : L2ZeroTorus2) := by
  have hc_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu2 : Summable (fun m : ℕ ↦ torus2Eigenval m * (torus2FourierBasis.repr u.1 m) ^ 2) := u.2
  have hsq : ‖torus2ShearOp α u‖ ^ 2 ≤
      (Real.sqrt (1 + α ^ 2) *
        normH1 torus2Eigenval torus2FourierBasis (u : L2ZeroTorus2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      normH1_sq torus2Eigenval_zero_pos torus2Eigenval_monotone,
      norm_sq_eq_tsum_repr torus2FourierBasis]
    simp only [repr_torus2ShearOp, normSqH1_def]
    have hs1 : Summable (fun m ↦ (torus2ShearSeq α u.1 m) ^ 2) :=
      (lp.summable_inner (f := torus2FourierBasis.repr (torus2ShearOp α u))
        (g := torus2FourierBasis.repr (torus2ShearOp α u))).congr fun m ↦ by
        simp [repr_torus2ShearOp, sq]
    have h1 := torus2Shear_tsum_pair hs1
    have h2 := torus2Shear_tsum_pair hu2
    rw [h1, h2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · have he : Even (2 * n) := even_two_mul n
      have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
      have hdiv : (2 * n + 1) / 2 = n := by omega
      have hev_pair : torus2Eigenval (2 * n + 1) = torus2Eigenval (2 * n) := by
        dsimp [torus2Eigenval]; rw [hdiv, Nat.mul_div_right _ two_pos]
      simp only [torus2ShearSeq, he, ho, ↓reduceIte, Nat.mul_div_right _ two_pos,
        Nat.add_sub_cancel, hdiv, hev_pair, mul_pow, neg_sq]
      nlinarith [shearFreq2_sq_le α n,
        sq_nonneg (torus2FourierBasis.repr u.1 (2 * n + 1)),
        sq_nonneg (torus2FourierBasis.repr u.1 (2 * n))]
    · exact (hs1.comp_injective (mul_right_injective₀ two_ne_zero)).add
        (hs1.comp_injective (fun a b h ↦ by omega))
    · exact ((hu2.comp_injective (mul_right_injective₀ two_ne_zero)).add
        (hu2.comp_injective (fun a b h ↦ by omega))).mul_left (1 + α ^ 2)
  nlinarith [norm_nonneg (torus2ShearOp α u),
    mul_nonneg hc_pos.le (normH1_nonneg torus2Eigenval torus2FourierBasis (u : L2ZeroTorus2))]

private lemma torus2ShearOp_DB_zero (α : ℝ)
    (u : h2Submodule torus2Eigenval torus2FourierBasis) :
    ⟪diffusionOp torus2Eigenval torus2FourierBasis u,
      torus2ShearOp α
        (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis u)⟫_ℝ = 0 := by
  rw [inner_eq_tsum_repr torus2FourierBasis]
  simp only [repr_diffusionOp, repr_torus2ShearOp, coe_h2ToH1]
  have hs : Summable (fun m ↦
      (-torus2Eigenval m * torus2FourierBasis.repr u.1 m) * torus2ShearSeq α u.1 m) :=
    (lp.summable_inner
      (f := torus2FourierBasis.repr (diffusionOp torus2Eigenval torus2FourierBasis u))
      (g := torus2FourierBasis.repr (torus2ShearOp α
        (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis u)))).congr
      fun m ↦ by simp [repr_diffusionOp, repr_torus2ShearOp]; ring
  refine (torus2Shear_tsum_pair hs).trans ?_
  have hzero : (fun n : ℕ ↦
      (-torus2Eigenval (2 * n) * torus2FourierBasis.repr u.1 (2 * n) *
        torus2ShearSeq α u.1 (2 * n) +
      -torus2Eigenval (2 * n + 1) * torus2FourierBasis.repr u.1 (2 * n + 1) *
        torus2ShearSeq α u.1 (2 * n + 1))) = fun _ ↦ 0 := by
    ext n
    have he : Even (2 * n) := even_two_mul n
    have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hev_pair : torus2Eigenval (2 * n + 1) = torus2Eigenval (2 * n) := by
      dsimp [torus2Eigenval]; rw [hdiv, Nat.mul_div_right _ two_pos]
    simp only [torus2ShearSeq, he, ho, ↓reduceIte, Nat.mul_div_right _ two_pos,
      Nat.add_sub_cancel, hdiv, hev_pair]
    ring
  rw [hzero, tsum_zero]

/-- Complete `AbstractSetup` instance for Example 1 (`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)`). -/
@[expose] def torus2ShearSetup (α : ℝ) : AbstractSetup where
  H := L2ZeroTorus2
  eigenval := torus2Eigenval
  eigenval_zero_pos := torus2Eigenval_zero_pos
  eigenval_monotone := torus2Eigenval_monotone
  eigenval_tendsto := torus2Eigenval_tendsto
  basis := torus2FourierBasis
  B := torus2ShearOp α
  B_antisymm := torus2ShearOp_antisymm α
  c₁ := Real.sqrt (1 + α ^ 2)
  c₁_pos := Real.sqrt_pos.mpr (by positivity)
  B_bound_H1 := torus2ShearOp_bound α
  c₂ := 1
  c₂_pos := zero_lt_one
  DB_bound u := by
    rw [torus2ShearOp_DB_zero α u, abs_zero, one_mul]
    exact normSqH1_nonneg torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis u.1

/-! ### PDE Bridge for `(2πℤ)²`-Periodic `C²` Functions on `ℝ × ℝ` -/

/-- First partial derivative `∂_x φ` on `ℝ × ℝ`. -/
@[expose] def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ φ (x, p.2)) p.1

/-- Second partial derivative `∂_y φ` on `ℝ × ℝ`. -/
@[expose] def partialY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ φ (p.1, y)) p.2

/-- Classical Laplacian `Δ φ = ∂_x² φ + ∂_y² φ` on `ℝ × ℝ`. -/
@[expose] def laplacian2D (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX φ) p + partialY (partialY φ) p

/-- Classical shear derivative `(∂_x + α ∂_y) φ` on `ℝ × ℝ`. -/
@[expose] def shearDeriv2D (α : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX φ p + α * partialY φ p

private lemma periodic_int_mul_fst {φ : ℝ × ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y)) (x y : ℝ) (m : ℤ) :
    φ (x + m * (2 * Real.pi), y) = φ (x, y) := by
  have h : Function.Periodic (fun s ↦ φ (s, y)) (2 * Real.pi) := fun s ↦ hper₁ s y
  simpa [zsmul_eq_mul] using h.zsmul m x

private lemma periodic_int_mul_snd {φ : ℝ × ℝ → ℝ}
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) (n : ℤ) :
    φ (x, y + n * (2 * Real.pi)) = φ (x, y) := by
  have h : Function.Periodic (fun t ↦ φ (x, t)) (2 * Real.pi) := fun t ↦ hper₂ x t
  simpa [zsmul_eq_mul] using h.zsmul n y

/-- Descend a `(2πℤ)²`-periodic continuous function `φ : ℝ × ℝ → ℝ` to `C(𝕋², ℝ)`. -/
@[expose] def liftTorus2 (φ : ℝ × ℝ → ℝ) (hcont : Continuous φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) : C(Torus2, ℝ) where
  toFun p := Quotient.liftOn₂ p.1 p.2 (fun x y ↦ φ (x, y)) (by
    intro x₁ y₁ x₂ y₂ hx hy
    change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) x₁ x₂ at hx
    change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) y₁ y₂ at hy
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hx hy
    obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy
    have hx2 : x₂ = x₁ + m * (2 * Real.pi) := by
      have : -x₁ + x₂ = m * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hm.symm
      linarith
    have hy2 : y₂ = y₁ + n * (2 * Real.pi) := by
      have : -y₁ + y₂ = n * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hn.symm
      linarith
    rw [hx2, hy2, periodic_int_mul_fst hper₁, periodic_int_mul_snd hper₂])
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → Torus1) ((↑) : ℝ → Torus1)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]; exact hcont

@[simp]
lemma liftTorus2_coe (φ : ℝ × ℝ → ℝ) (hcont : Continuous φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) :
    liftTorus2 φ hcont hper₁ hper₂ ((x : Torus1), (y : Torus1)) = φ (x, y) := rfl

private lemma intervalIntegral_periodic_ibp {u v u' v' : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi))
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hu'_cont : Continuous u') (hv'_cont : Continuous v') :
    ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v' x = -∫ x in (0 : ℝ)..(2 * Real.pi), u' x * v x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (hu'_cont.intervalIntegrable 0 (2 * Real.pi)) (hv'_cont.intervalIntegrable 0 (2 * Real.pi))
  have hu0 : u (2 * Real.pi) = u 0 := by simpa using hu_per 0
  have hv0 : v (2 * Real.pi) = v 0 := by simpa using hv_per 0
  rw [hibp, hu0, hv0, sub_self, zero_sub]

private lemma intervalIntegral_periodic_deriv_eq_zero {u u' : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi))
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu'_cont : Continuous u') :
    ∫ x in (0 : ℝ)..(2 * Real.pi), u' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hu x)
    (hu'_cont.intervalIntegrable 0 (2 * Real.pi))]
  have hu0 : u (2 * Real.pi) = u 0 := by simpa using hu_per 0
  rw [hu0, sub_self]

private lemma partialX_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    partialX φ p = fderiv ℝ φ p (1, 0) := by
  have h1 : HasFDerivAt (fun x : ℝ ↦ (x, p.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hd := ((hφ p).hasFDerivAt.comp p.1 h1).hasDerivAt
  simpa [partialX, Function.comp_def] using hd.deriv

private lemma partialY_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    partialY φ p = fderiv ℝ φ p (0, 1) := by
  have h1 : HasFDerivAt (fun y : ℝ ↦ (p.1, y))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := ((hφ p).hasFDerivAt.comp p.2 h1).hasDerivAt
  simpa [partialY, Function.comp_def] using hd.deriv

private lemma contDiff_partialX {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (partialX φ) := by
  rw [show partialX φ = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext (partialX_eq_fderiv (hφ.differentiable (by decide)))]
  exact (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private lemma contDiff_partialY {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (partialY φ) := by
  rw [show partialY φ = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext (partialY_eq_fderiv (hφ.differentiable (by decide)))]
  exact (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private lemma continuous_partialX_one {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (partialX φ) := by
  rw [show partialX φ = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext (partialX_eq_fderiv (hφ.differentiable (by decide)))]
  exact (hφ.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
    continuous_const

private lemma continuous_partialY_one {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (partialY φ) := by
  rw [show partialY φ = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext (partialY_eq_fderiv (hφ.differentiable (by decide)))]
  exact (hφ.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
    continuous_const

private lemma partialX_per1 {φ : ℝ × ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y)) (x y : ℝ) :
    partialX φ (x + 2 * Real.pi, y) = partialX φ (x, y) := by
  dsimp [partialX]; rw [← deriv_comp_add_const (fun s ↦ φ (s, y)) (2 * Real.pi) x]
  congr 1; ext s; exact hper₁ s y

private lemma partialX_per2 {φ : ℝ × ℝ → ℝ}
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) :
    partialX φ (x, y + 2 * Real.pi) = partialX φ (x, y) := by
  dsimp [partialX]; congr 1; ext s; exact hper₂ s y

private lemma partialY_per1 {φ : ℝ × ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y)) (x y : ℝ) :
    partialY φ (x + 2 * Real.pi, y) = partialY φ (x, y) := by
  dsimp [partialY]; congr 1; ext t; exact hper₁ x t

private lemma partialY_per2 {φ : ℝ × ℝ → ℝ}
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) :
    partialY φ (x, y + 2 * Real.pi) = partialY φ (x, y) := by
  dsimp [partialY]; rw [← deriv_comp_add_const (fun t ↦ φ (x, t)) (2 * Real.pi) y]
  congr 1; ext t; exact hper₂ x t

private lemma hasDerivAt_partialX_slice {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (y x : ℝ) :
    HasDerivAt (fun s ↦ φ (s, y)) (partialX φ (x, y)) x := by
  have h1 : HasFDerivAt (fun s : ℝ ↦ (s, y)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hd := (((hφ.differentiable (by decide)) (x, y)).hasFDerivAt.comp x h1).hasDerivAt
  rw [partialX_eq_fderiv (hφ.differentiable (by decide))]
  simpa [Function.comp_def] using hd

private lemma hasDerivAt_partialY_slice {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t ↦ φ (x, t)) (partialY φ (x, y)) y := by
  have h1 : HasFDerivAt (fun t : ℝ ↦ (x, t))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hd := (((hφ.differentiable (by decide)) (x, y)).hasFDerivAt.comp y h1).hasDerivAt
  rw [partialY_eq_fderiv (hφ.differentiable (by decide))]
  simpa [Function.comp_def] using hd

private lemma periodic_cos_slice (k : ℤ × ℤ) (y : ℝ) :
    Function.Periodic (fun x ↦ Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) (2 * Real.pi) := by
  intro x; dsimp only
  rw [show (k.1 : ℝ) * (x + 2 * Real.pi) + (k.2 : ℝ) * y =
    ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + k.1 * (2 * Real.pi) by ring]
  simpa [mul_comm] using Real.cos_add_int_mul_two_pi ((k.1 : ℝ) * x + (k.2 : ℝ) * y) k.1

private lemma periodic_sin_slice (k : ℤ × ℤ) (y : ℝ) :
    Function.Periodic (fun x ↦ Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) (2 * Real.pi) := by
  intro x; dsimp only
  rw [show (k.1 : ℝ) * (x + 2 * Real.pi) + (k.2 : ℝ) * y =
    ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + k.1 * (2 * Real.pi) by ring]
  simpa [mul_comm] using Real.sin_add_int_mul_two_pi ((k.1 : ℝ) * x + (k.2 : ℝ) * y) k.1

private lemma periodic_cos_sliceY (k : ℤ × ℤ) (x : ℝ) :
    Function.Periodic (fun y ↦ Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) (2 * Real.pi) := by
  intro y; dsimp only
  rw [show (k.1 : ℝ) * x + (k.2 : ℝ) * (y + 2 * Real.pi) =
    ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + k.2 * (2 * Real.pi) by ring]
  simpa [mul_comm] using Real.cos_add_int_mul_two_pi ((k.1 : ℝ) * x + (k.2 : ℝ) * y) k.2

private lemma periodic_sin_sliceY (k : ℤ × ℤ) (x : ℝ) :
    Function.Periodic (fun y ↦ Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) (2 * Real.pi) := by
  intro y; dsimp only
  rw [show (k.1 : ℝ) * x + (k.2 : ℝ) * (y + 2 * Real.pi) =
    ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + k.2 * (2 * Real.pi) by ring]
  simpa [mul_comm] using Real.sin_add_int_mul_two_pi ((k.1 : ℝ) * x + (k.2 : ℝ) * y) k.2

private def boxMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))

private lemma boxMeasure_isFinite : IsFiniteMeasure boxMeasure :=
  Measure.prod.instIsFiniteMeasure _ _

private lemma integrable_boxMeasure {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable G boxMeasure := by
  have hint : IntegrableOn G (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) volume :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  change Integrable G ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
    (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
  rw [Measure.prod_restrict]
  exact hint

private lemma box_integral_eq_prod (G : ℝ × ℝ → ℝ) (hG : Continuous G) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G (x, y) =
      ∫ p : ℝ × ℝ, G p ∂boxMeasure := by
  have := boxMeasure_isFinite
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact (integral_prod G (integrable_boxMeasure hG)).symm

private lemma swap_box_integral (G : ℝ × ℝ → ℝ) (hG : Continuous G) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G (x, y) =
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), G (x, y) := by
  have := boxMeasure_isFinite
  rw [box_integral_eq_prod G hG]
  change ∫ z : ℝ × ℝ, G z ∂((volume.restrict _).prod (volume.restrict _)) = _
  rw [integral_prod_symm G (integrable_boxMeasure hG)]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma box_ibp_cos_partialX {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hper₁ : ∀ x y : ℝ, ψ (x + 2 * Real.pi, y) = ψ (x, y)) (k : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX ψ (x, y) =
      (k.1 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := by
  have hc_px := continuous_partialX_one hψ
  have hc1 : Continuous (fun p : ℝ × ℝ ↦
      Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX ψ p) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2)).mul
      hc_px
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * ψ p) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2)).mul
      hψ.continuous
  rw [swap_box_integral _ hc1]
  have h1d : ∀ y, ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX ψ (x, y) =
      (k.1 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := fun y ↦ by
    have hd : ∀ x, HasDerivAt (fun s ↦ Real.cos ((k.1 : ℝ) * s + (k.2 : ℝ) * y))
        (-(k.1 : ℝ) * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) x := fun x ↦ by
      have hlin : HasDerivAt (fun s ↦ (k.1 : ℝ) * s + (k.2 : ℝ) * y) ((k.1 : ℝ) * 1) x :=
        ((hasDerivAt_id x).const_mul (k.1 : ℝ)).add_const ((k.2 : ℝ) * y)
      simpa [mul_one, mul_comm] using hlin.cos
    rw [intervalIntegral_periodic_ibp (periodic_cos_slice k y) (fun x ↦ hper₁ x y) hd
      (fun x ↦ hasDerivAt_partialX_slice hψ y x) (by fun_prop)
      (hc_px.comp (continuous_id.prodMk continuous_const))]
    have hfun : (fun x ↦ (-(k.1 : ℝ) * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) * ψ (x, y)) =
        fun x ↦ -(k.1 : ℝ) * (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y)) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_const_mul]; ring
  simp_rw [h1d, intervalIntegral.integral_const_mul]
  rw [← swap_box_integral _ hc2]

private lemma box_ibp_sin_partialX {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hper₁ : ∀ x y : ℝ, ψ (x + 2 * Real.pi, y) = ψ (x, y)) (k : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX ψ (x, y) =
      -(k.1 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := by
  have hc_px := continuous_partialX_one hψ
  have hc1 : Continuous (fun p : ℝ × ℝ ↦
      Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX ψ p) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2)).mul
      hc_px
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * ψ p) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2)).mul
      hψ.continuous
  rw [swap_box_integral _ hc1]
  have h1d : ∀ y, ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX ψ (x, y) =
      -(k.1 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := fun y ↦ by
    have hd : ∀ x, HasDerivAt (fun s ↦ Real.sin ((k.1 : ℝ) * s + (k.2 : ℝ) * y))
        ((k.1 : ℝ) * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) x := fun x ↦ by
      have hlin : HasDerivAt (fun s ↦ (k.1 : ℝ) * s + (k.2 : ℝ) * y) ((k.1 : ℝ) * 1) x :=
        ((hasDerivAt_id x).const_mul (k.1 : ℝ)).add_const ((k.2 : ℝ) * y)
      simpa [mul_one, mul_comm] using hlin.sin
    rw [intervalIntegral_periodic_ibp (periodic_sin_slice k y) (fun x ↦ hper₁ x y) hd
      (fun x ↦ hasDerivAt_partialX_slice hψ y x) (by fun_prop)
      (hc_px.comp (continuous_id.prodMk continuous_const))]
    have hfun : (fun x ↦ ((k.1 : ℝ) * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) * ψ (x, y)) =
        fun x ↦ (k.1 : ℝ) * (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y)) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_const_mul]; ring
  simp_rw [h1d, intervalIntegral.integral_const_mul]
  rw [← swap_box_integral _ hc2]

private lemma box_ibp_cos_partialY {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hper₂ : ∀ x y : ℝ, ψ (x, y + 2 * Real.pi) = ψ (x, y)) (k : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY ψ (x, y) =
      (k.2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := by
  have hc_py := continuous_partialY_one hψ
  have h1d : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY ψ (x, y) =
      (k.2 : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := fun x ↦ by
    have hd : ∀ y, HasDerivAt (fun t ↦ Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * t))
        (-(k.2 : ℝ) * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) y := fun y ↦ by
      have hlin : HasDerivAt (fun t ↦ (k.1 : ℝ) * x + (k.2 : ℝ) * t) (0 + (k.2 : ℝ) * 1) y :=
        (hasDerivAt_const y ((k.1 : ℝ) * x)).add ((hasDerivAt_id y).const_mul (k.2 : ℝ))
      simpa [zero_add, mul_one, mul_comm] using hlin.cos
    rw [intervalIntegral_periodic_ibp (periodic_cos_sliceY k x) (fun y ↦ hper₂ x y) hd
      (fun y ↦ hasDerivAt_partialY_slice hψ x y) (by fun_prop)
      (hc_py.comp (continuous_const.prodMk continuous_id))]
    have hfun : (fun y ↦ (-(k.2 : ℝ) * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) * ψ (x, y)) =
        fun y ↦ -(k.2 : ℝ) * (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y)) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul]; ring
  simp_rw [h1d, intervalIntegral.integral_const_mul]

private lemma box_ibp_sin_partialY {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hper₂ : ∀ x y : ℝ, ψ (x, y + 2 * Real.pi) = ψ (x, y)) (k : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY ψ (x, y) =
      -(k.2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := by
  have hc_py := continuous_partialY_one hψ
  have h1d : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY ψ (x, y) =
      -(k.2 : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y) := fun x ↦ by
    have hd : ∀ y, HasDerivAt (fun t ↦ Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * t))
        ((k.2 : ℝ) * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) y := fun y ↦ by
      have hlin : HasDerivAt (fun t ↦ (k.1 : ℝ) * x + (k.2 : ℝ) * t) (0 + (k.2 : ℝ) * 1) y :=
        (hasDerivAt_const y ((k.1 : ℝ) * x)).add ((hasDerivAt_id y).const_mul (k.2 : ℝ))
      simpa [zero_add, mul_one, mul_comm] using hlin.sin
    rw [intervalIntegral_periodic_ibp (periodic_sin_sliceY k x) (fun y ↦ hper₂ x y) hd
      (fun y ↦ hasDerivAt_partialY_slice hψ x y) (by fun_prop)
      (hc_py.comp (continuous_const.prodMk continuous_id))]
    have hfun : (fun y ↦ ((k.2 : ℝ) * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y)) * ψ (x, y)) =
        fun y ↦ (k.2 : ℝ) * (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * ψ (x, y)) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul]; ring
  simp_rw [h1d, intervalIntegral.integral_const_mul]

/-- Embed a zero-mean `(2πℤ)²`-periodic continuous function `φ : ℝ × ℝ → ℝ` into `L²_0(𝕋²; ℝ)`. -/
@[expose] def liftTorus2Zero (φ : ℝ × ℝ → ℝ) (hcont : Continuous φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) : L2ZeroTorus2 :=
  ⟨(liftTorus2 φ hcont hper₁ hper₂).toLp 2 haarTorus2 ℝ, by
    rw [mem_L2ZeroTorus2Submodule_iff,
      integral_congr_ae (ContinuousMap.coeFn_toLp haarTorus2 _), integral_Torus2_eq]
    simp_rw [liftTorus2_coe]
    rw [hmean, mul_zero]⟩

lemma continuous_laplacian2D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (laplacian2D φ) :=
  (continuous_partialX_one (contDiff_partialX hφ)).add
    (continuous_partialY_one (contDiff_partialY hφ))

lemma laplacian2D_per1 {φ : ℝ × ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y)) (x y : ℝ) :
    laplacian2D φ (x + 2 * Real.pi, y) = laplacian2D φ (x, y) := by
  dsimp [laplacian2D]; rw [partialX_per1 (partialX_per1 hper₁), partialY_per1 (partialY_per1 hper₁)]

lemma laplacian2D_per2 {φ : ℝ × ℝ → ℝ}
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) :
    laplacian2D φ (x, y + 2 * Real.pi) = laplacian2D φ (x, y) := by
  dsimp [laplacian2D]; rw [partialX_per2 (partialX_per2 hper₂), partialY_per2 (partialY_per2 hper₂)]

lemma continuous_shearDeriv2D (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (shearDeriv2D α φ) :=
  (contDiff_partialX hφ).continuous.add (continuous_const.mul (contDiff_partialY hφ).continuous)

lemma shearDeriv2D_per1 (α : ℝ) {φ : ℝ × ℝ → ℝ}
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y)) (x y : ℝ) :
    shearDeriv2D α φ (x + 2 * Real.pi, y) = shearDeriv2D α φ (x, y) := by
  dsimp [shearDeriv2D]; rw [partialX_per1 hper₁, partialY_per1 hper₁]

lemma shearDeriv2D_per2 (α : ℝ) {φ : ℝ × ℝ → ℝ}
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) (x y : ℝ) :
    shearDeriv2D α φ (x, y + 2 * Real.pi) = shearDeriv2D α φ (x, y) := by
  dsimp [shearDeriv2D]; rw [partialX_per2 hper₂, partialY_per2 hper₂]

lemma laplacian2D_mean_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), laplacian2D φ (x, y) = 0 := by
  have hpx := contDiff_partialX hφ; have hpy := contDiff_partialY hφ
  have hc_xx := continuous_partialX_one hpx; have hc_yy := continuous_partialY_one hpy
  have hx0 : ∀ y, ∫ x in (0 : ℝ)..(2 * Real.pi), partialX (partialX φ) (x, y) = 0 := fun y ↦
    intervalIntegral_periodic_deriv_eq_zero (fun x ↦ partialX_per1 hper₁ x y)
      (fun x ↦ hasDerivAt_partialX_slice hpx y x)
      (hc_xx.comp (continuous_id.prodMk continuous_const))
  have hy0 : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi), partialY (partialY φ) (x, y) = 0 := fun x ↦
    intervalIntegral_periodic_deriv_eq_zero (fun y ↦ partialY_per2 hper₂ x y)
      (fun y ↦ hasDerivAt_partialY_slice hpy x y)
      (hc_yy.comp (continuous_const.prodMk continuous_id))
  rw [box_integral_eq_prod _ (continuous_laplacian2D hφ)]
  change ∫ p : ℝ × ℝ, (partialX (partialX φ) p + partialY (partialY φ) p) ∂boxMeasure = 0
  rw [integral_add (integrable_boxMeasure hc_xx) (integrable_boxMeasure hc_yy),
    ← box_integral_eq_prod _ hc_xx, ← box_integral_eq_prod _ hc_yy,
    swap_box_integral _ hc_xx]
  simp_rw [hx0, hy0, intervalIntegral.integral_zero, add_zero]

lemma shearDeriv2D_mean_zero (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), shearDeriv2D α φ (x, y) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hc_x := continuous_partialX_one hφ1; have hc_y := continuous_partialY_one hφ1
  have hx0 : ∀ y, ∫ x in (0 : ℝ)..(2 * Real.pi), partialX φ (x, y) = 0 := fun y ↦
    intervalIntegral_periodic_deriv_eq_zero (fun x ↦ hper₁ x y)
      (fun x ↦ hasDerivAt_partialX_slice hφ1 y x)
      (hc_x.comp (continuous_id.prodMk continuous_const))
  have hy0 : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi), partialY φ (x, y) = 0 := fun x ↦
    intervalIntegral_periodic_deriv_eq_zero (fun y ↦ hper₂ x y)
      (fun y ↦ hasDerivAt_partialY_slice hφ1 x y)
      (hc_y.comp (continuous_const.prodMk continuous_id))
  rw [box_integral_eq_prod _ (continuous_shearDeriv2D α hφ)]
  change ∫ p : ℝ × ℝ, (partialX φ p + (fun q ↦ α * partialY φ q) p) ∂boxMeasure = 0
  rw [integral_add (f := partialX φ) (g := fun q ↦ α * partialY φ q)
    (integrable_boxMeasure hc_x) (integrable_boxMeasure (continuous_const.mul hc_y))]
  change (∫ p : ℝ × ℝ, partialX φ p ∂boxMeasure) +
      (∫ p : ℝ × ℝ, α * partialY φ p ∂boxMeasure) = 0
  rw [integral_const_mul, ← box_integral_eq_prod _ hc_x, ← box_integral_eq_prod _ hc_y,
    swap_box_integral _ hc_x]
  simp_rw [hx0, hy0, intervalIntegral.integral_zero, mul_zero, add_zero]

private lemma box_integral_add_mul {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (c : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (F (x, y) + c * G (x, y))) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F (x, y)) +
      c * (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G (x, y)) := by
  rw [box_integral_eq_prod (fun p ↦ F p + c * G p) (hF.add (continuous_const.mul hG))]
  change ∫ p : ℝ × ℝ, (F p + (fun q ↦ c * G q) p) ∂boxMeasure = _
  rw [integral_add (f := F) (g := fun q ↦ c * G q)
    (integrable_boxMeasure hF) (integrable_boxMeasure (continuous_const.mul hG))]
  change (∫ p : ℝ × ℝ, F p ∂boxMeasure) + (∫ p : ℝ × ℝ, c * G p ∂boxMeasure) = _
  rw [integral_const_mul, ← box_integral_eq_prod F hF, ← box_integral_eq_prod G hG]

private lemma repr_liftTorus2Zero_laplacian2D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) (m : ℕ) :
    torus2FourierBasis.repr
        (liftTorus2Zero (laplacian2D φ) (continuous_laplacian2D hφ)
          (laplacian2D_per1 hper₁) (laplacian2D_per2 hper₂)
          (laplacian2D_mean_zero hφ hper₁ hper₂)) m =
      -torus2Eigenval m *
        torus2FourierBasis.repr (liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean) m := by
  have hpx := contDiff_partialX hφ; have hpy := contDiff_partialY hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hc_xx := continuous_partialX_one hpx; have hc_yy := continuous_partialY_one hpy
  rw [torus2FourierBasis.repr_apply_apply, torus2FourierBasis.repr_apply_apply,
    torus2Eigenval_eq_norm_sq m]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv, coe_torus2FourierBasis, torus2BasisVec_two_mul, Submodule.coe_inner,
      Submodule.coe_inner, coe_cosModeZero]
    rw [cosModeLp_eq_toLp]
    dsimp [liftTorus2Zero]
    rw [inner_toLp_real_eq, inner_toLp_real_eq]
    simp only [← ContinuousMap.mul_apply]
    rw [integral_Torus2_eq, integral_Torus2_eq]
    simp only [ContinuousMap.mul_apply, cosModeFun_coe, liftTorus2_coe]
    set k := freq2 n
    have hsplit :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt 2 * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * laplacian2D φ (x, y)) =
        Real.sqrt 2 *
          ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX (partialX φ) (x, y)) +
            (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY (partialY φ) (x, y))) := by
      have hfactor : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
            Real.sqrt 2 * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * laplacian2D φ (x, y) =
          Real.sqrt 2 * ∫ y in (0 : ℝ)..(2 * Real.pi),
            (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX (partialX φ) (x, y) +
             1 * (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY (partialY φ) (x, y))) :=
        fun x ↦ by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; dsimp [laplacian2D]; ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]
      congr 1
      have hcA : Continuous (fun p : ℝ × ℝ ↦
          Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX (partialX φ) p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos _).mul hc_xx
      have hcB : Continuous (fun p : ℝ × ℝ ↦
          Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialY (partialY φ) p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos _).mul hc_yy
      simpa [one_mul] using box_integral_add_mul hcA hcB 1
    rw [hsplit, box_ibp_cos_partialX hpx (partialX_per1 hper₁) k,
      box_ibp_sin_partialX hφ1 hper₁ k, box_ibp_cos_partialY hpy (partialY_per2 hper₂) k,
      box_ibp_sin_partialY hφ1 hper₂ k]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, coe_torus2FourierBasis, torus2BasisVec_two_mul_add_one, Submodule.coe_inner,
      Submodule.coe_inner, coe_sinModeZero]
    rw [sinModeLp_eq_toLp]
    dsimp [liftTorus2Zero]
    rw [inner_toLp_real_eq, inner_toLp_real_eq]
    simp only [← ContinuousMap.mul_apply]
    rw [integral_Torus2_eq, integral_Torus2_eq]
    simp only [ContinuousMap.mul_apply, sinModeFun_coe, liftTorus2_coe]
    set k := freq2 n
    have hsplit :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt 2 * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * laplacian2D φ (x, y)) =
        Real.sqrt 2 *
          ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX (partialX φ) (x, y)) +
            (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY (partialY φ) (x, y))) := by
      have hfactor : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
            Real.sqrt 2 * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * laplacian2D φ (x, y) =
          Real.sqrt 2 * ∫ y in (0 : ℝ)..(2 * Real.pi),
            (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX (partialX φ) (x, y) +
             1 * (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY (partialY φ) (x, y))) :=
        fun x ↦ by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; dsimp [laplacian2D]; ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]
      congr 1
      have hcA : Continuous (fun p : ℝ × ℝ ↦
          Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX (partialX φ) p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin _).mul hc_xx
      have hcB : Continuous (fun p : ℝ × ℝ ↦
          Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialY (partialY φ) p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin _).mul hc_yy
      simpa [one_mul] using box_integral_add_mul hcA hcB 1
    rw [hsplit, box_ibp_sin_partialX hpx (partialX_per1 hper₁) k,
      box_ibp_cos_partialX hφ1 hper₁ k, box_ibp_sin_partialY hpy (partialY_per2 hper₂) k,
      box_ibp_cos_partialY hφ1 hper₂ k]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma repr_liftTorus2Zero_shearDeriv2D (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) (m : ℕ) :
    torus2FourierBasis.repr
        (liftTorus2Zero (shearDeriv2D α φ) (continuous_shearDeriv2D α hφ)
          (shearDeriv2D_per1 α hper₁) (shearDeriv2D_per2 α hper₂)
          (shearDeriv2D_mean_zero α hφ hper₁ hper₂)) m =
      torus2ShearSeq α (liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean) m := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hc_x := continuous_partialX_one hφ1; have hc_y := continuous_partialY_one hφ1
  rw [torus2FourierBasis.repr_apply_apply]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · simp only [torus2ShearSeq, even_two_mul n, ↓reduceIte, Nat.mul_div_right _ two_pos,
      torus2FourierBasis.repr_apply_apply, coe_torus2FourierBasis, torus2BasisVec_two_mul,
      torus2BasisVec_two_mul_add_one, Submodule.coe_inner, coe_cosModeZero, coe_sinModeZero]
    rw [cosModeLp_eq_toLp, sinModeLp_eq_toLp]
    dsimp [liftTorus2Zero]
    rw [inner_toLp_real_eq, inner_toLp_real_eq]
    simp only [← ContinuousMap.mul_apply]
    rw [integral_Torus2_eq, integral_Torus2_eq]
    simp only [ContinuousMap.mul_apply, cosModeFun_coe, sinModeFun_coe, liftTorus2_coe]
    set k := freq2 n
    have hsplit :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt 2 * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * shearDeriv2D α φ (x, y)) =
        Real.sqrt 2 *
          ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX φ (x, y)) +
            α * (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY φ (x, y))) := by
      have hfactor : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
            Real.sqrt 2 * Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * shearDeriv2D α φ (x, y) =
          Real.sqrt 2 * ∫ y in (0 : ℝ)..(2 * Real.pi),
            (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX φ (x, y) +
             α * (Real.cos ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY φ (x, y))) := fun x ↦ by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; dsimp [shearDeriv2D]; ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]
      congr 1
      have hcA : Continuous (fun p : ℝ × ℝ ↦
          Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX φ p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos _).mul hc_x
      have hcB : Continuous (fun p : ℝ × ℝ ↦
          Real.cos ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialY φ p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.cos _).mul hc_y
      exact box_integral_add_mul hcA hcB α
    rw [hsplit, box_ibp_cos_partialX hφ1 hper₁ k, box_ibp_cos_partialY hφ1 hper₂ k]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; dsimp [shearFreq2, k]; ring
  · have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [torus2ShearSeq, ho, ↓reduceIte, hdiv, Nat.add_sub_cancel,
      torus2FourierBasis.repr_apply_apply, coe_torus2FourierBasis, torus2BasisVec_two_mul,
      torus2BasisVec_two_mul_add_one, Submodule.coe_inner, coe_cosModeZero, coe_sinModeZero]
    rw [cosModeLp_eq_toLp, sinModeLp_eq_toLp]
    dsimp [liftTorus2Zero]
    rw [inner_toLp_real_eq, inner_toLp_real_eq]
    simp only [← ContinuousMap.mul_apply]
    rw [integral_Torus2_eq, integral_Torus2_eq]
    simp only [ContinuousMap.mul_apply, cosModeFun_coe, sinModeFun_coe, liftTorus2_coe]
    set k := freq2 n
    have hsplit :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt 2 * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * shearDeriv2D α φ (x, y)) =
        Real.sqrt 2 *
          ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX φ (x, y)) +
            α * (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
              Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY φ (x, y))) := by
      have hfactor : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi),
            Real.sqrt 2 * Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * shearDeriv2D α φ (x, y) =
          Real.sqrt 2 * ∫ y in (0 : ℝ)..(2 * Real.pi),
            (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialX φ (x, y) +
             α * (Real.sin ((k.1 : ℝ) * x + (k.2 : ℝ) * y) * partialY φ (x, y))) := fun x ↦ by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; dsimp [shearDeriv2D]; ring
      simp_rw [hfactor, intervalIntegral.integral_const_mul]
      congr 1
      have hcA : Continuous (fun p : ℝ × ℝ ↦
          Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialX φ p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin _).mul hc_x
      have hcB : Continuous (fun p : ℝ × ℝ ↦
          Real.sin ((k.1 : ℝ) * p.1 + (k.2 : ℝ) * p.2) * partialY φ p) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sin _).mul hc_y
      exact box_integral_add_mul hcA hcB α
    rw [hsplit, box_ibp_sin_partialX hφ1 hper₁ k, box_ibp_sin_partialY hφ1 hper₂ k]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; dsimp [shearFreq2, k]; ring

/-- Every zero-mean `(2πℤ)²`-periodic `C²` function `φ : ℝ × ℝ → ℝ` embeds into `H²` of
`torus2ShearSetup α`. -/
theorem liftTorus2Zero_memH2 (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) :
    liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean ∈ (torus2ShearSetup α).H2 := by
  change memH2 torus2Eigenval torus2FourierBasis
    (liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean)
  let g := liftTorus2Zero (laplacian2D φ) (continuous_laplacian2D hφ)
    (laplacian2D_per1 hper₁) (laplacian2D_per2 hper₂) (laplacian2D_mean_zero hφ hper₁ hper₂)
  refine (summable_repr_sq torus2FourierBasis g).congr fun m ↦ ?_
  change (torus2FourierBasis.repr g m) ^ 2 = _
  rw [repr_liftTorus2Zero_laplacian2D hφ hper₁ hper₂ hmean m]; ring

/-- PDE bridge for the diffusion operator: `(torus2ShearSetup α).D` sends the `L²_0(𝕋²)` class of
a zero-mean `(2πℤ)²`-periodic `C²` function `φ` to the `L²_0(𝕋²)` class of
`Δ φ = ∂_x² φ + ∂_y² φ`. -/
theorem torus2ShearSetup_D_eq_laplacian2D (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) :
    (torus2ShearSetup α).D
        ⟨liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean,
          liftTorus2Zero_memH2 α hφ hper₁ hper₂ hmean⟩ =
      liftTorus2Zero (laplacian2D φ) (continuous_laplacian2D hφ)
        (laplacian2D_per1 hper₁) (laplacian2D_per2 hper₂)
        (laplacian2D_mean_zero hφ hper₁ hper₂) := by
  apply torus2FourierBasis.repr.injective; refine lp.ext (funext fun m ↦ ?_)
  change torus2FourierBasis.repr (diffusionOp torus2Eigenval torus2FourierBasis
    ⟨liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean,
      liftTorus2Zero_memH2 α hφ hper₁ hper₂ hmean⟩) m = _
  rw [repr_diffusionOp, repr_liftTorus2Zero_laplacian2D hφ hper₁ hper₂ hmean m]

/-- PDE bridge for the shear drift: `(torus2ShearSetup α).B ∘ (torus2ShearSetup α).toH1` sends
the `L²_0(𝕋²)` class of a zero-mean `(2πℤ)²`-periodic `C²` function `φ` to the `L²_0(𝕋²)` class
of `(∂_x + α ∂_y) φ`. -/
theorem torus2ShearSetup_B_eq_shearDeriv2D (α : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper₁ : ∀ x y : ℝ, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hper₂ : ∀ x y : ℝ, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), φ (x, y) = 0) :
    (torus2ShearSetup α).B
        ((torus2ShearSetup α).toH1
          ⟨liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean,
            liftTorus2Zero_memH2 α hφ hper₁ hper₂ hmean⟩) =
      liftTorus2Zero (shearDeriv2D α φ) (continuous_shearDeriv2D α hφ)
        (shearDeriv2D_per1 α hper₁) (shearDeriv2D_per2 α hper₂)
        (shearDeriv2D_mean_zero α hφ hper₁ hper₂) := by
  apply torus2FourierBasis.repr.injective; refine lp.ext (funext fun m ↦ ?_)
  change torus2FourierBasis.repr (torus2ShearOp α
    (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone torus2FourierBasis
      ⟨liftTorus2Zero φ hφ.continuous hper₁ hper₂ hmean,
        liftTorus2Zero_memH2 α hφ hper₁ hper₂ hmean⟩)) m = _
  rw [repr_torus2ShearOp, coe_h2ToH1, repr_liftTorus2Zero_shearDeriv2D α hφ hper₁ hper₂ hmean m]

/-! ### Main Theorems for Example 1 `(2.1)` -/

/-- For irrational `α`, the only `f ∈ H¹` solving `(∂_x + α ∂_y) f = 0` is `f = 0`. -/
theorem torus2ShearSetup_ker_trivial {α : ℝ} (hα : Irrational α)
    (f : (torus2ShearSetup α).H1) (hB : (torus2ShearSetup α).B f = 0) : f = 0 := by
  change torus2ShearOp α f = 0 at hB
  refine Subtype.ext ?_; change f.1 = (0 : L2ZeroTorus2)
  apply torus2FourierBasis.repr.injective; rw [map_zero]; refine lp.ext (funext fun m ↦ ?_)
  simp only [lp.coeFn_zero, Pi.zero_apply]
  have hrep : ∀ j, torus2ShearSeq α f.1 j = 0 := fun j ↦ by
    have h0 := congr_arg (fun v : L2ZeroTorus2 ↦ torus2FourierBasis.repr v j) hB
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply] at h0
    exact (repr_torus2ShearOp α f j).symm.trans h0
  by_cases he : Even m
  · rcases he with ⟨n, rfl⟩; rw [← two_mul]
    have h1 := hrep (2 * n + 1)
    have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [torus2ShearSeq, ho, ↓reduceIte, hdiv, Nat.add_sub_cancel, neg_eq_zero,
      mul_eq_zero] at h1
    exact h1.resolve_left (shearFreq2_ne_zero hα n)
  · have h1 := hrep (m - 1)
    have he' : Even (m - 1) := by rw [Nat.even_iff] at he ⊢; omega
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at he)
    simp only [torus2ShearSeq, he', ↓reduceIte, hm1, mul_eq_zero] at h1
    exact h1.resolve_left (shearFreq2_ne_zero hα ((m - 1) / 2))

/-- **Example 1 (`(2.1)`, part 1)**: For irrational `α`, the relaxation time of averages for
`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)` vanishes as `a → ∞`. -/
theorem torus2Shear_tendsto_relaxationTimeAvg {α : ℝ} (hα : Irrational α) :
    Tendsto (torus2ShearSetup α).relaxationTimeAvg atTop (𝓝 0) :=
  (torus2ShearSetup α).tendsto_relaxationTimeAvg_atTop_iff.mpr (torus2ShearSetup_ker_trivial hα)

/-- Explicit rotated fundamental mode `ψ(t)` solving `(d/dt) ψ = (D + a B) ψ` with `ψ(0) = e_0`. -/
private def torus2Mode0Orbit (α a t : ℝ) : L2ZeroTorus2 :=
  Real.exp (-torus2Eigenval 0 * t) •
    (Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0 -
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1)

private lemma torus2Mode0Orbit_norm (α a t : ℝ) :
    ‖torus2Mode0Orbit α a t‖ = Real.exp (-torus2Eigenval 0 * t) := by
  dsimp [torus2Mode0Orbit]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have horth : ⟪Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0,
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right,
      torus2FourierBasis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero, mul_zero]
  have hpyth : ‖Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0 -
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, horth, mul_zero, sub_zero, norm_smul, norm_smul,
      torus2FourierBasis.orthonormal.1 0, torus2FourierBasis.orthonormal.1 1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have h1 : ‖Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0 -
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1‖ = 1 := by
    nlinarith [norm_nonneg (Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0 -
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1)]
  change Real.exp (-torus2Eigenval 0 * t) *
    ‖Real.cos (a * shearFreq2 α 0 * t) • torus2FourierBasis 0 -
      Real.sin (a * shearFreq2 α 0 * t) • torus2FourierBasis 1‖ = _
  rw [h1, mul_one]

private lemma torus2Basis_memH2 (i : ℕ) :
    memH2 torus2Eigenval torus2FourierBasis (torus2FourierBasis i) := by
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  have hji : j ≠ i := Finset.notMem_singleton.mp hj
  have hr : torus2FourierBasis.repr (torus2FourierBasis i) j = 0 := by
    rw [torus2FourierBasis.repr_self, lp.single_apply]; simp [hji.symm]
  simp only [hr, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]

private lemma torus2Mode0Orbit_memH2 (α a t : ℝ) :
    memH2 torus2Eigenval torus2FourierBasis (torus2Mode0Orbit α a t) :=
  (h2Submodule torus2Eigenval torus2FourierBasis).smul_mem _
    ((h2Submodule torus2Eigenval torus2FourierBasis).sub_mem
      ((h2Submodule torus2Eigenval torus2FourierBasis).smul_mem _ (torus2Basis_memH2 0))
      ((h2Submodule torus2Eigenval torus2FourierBasis).smul_mem _ (torus2Basis_memH2 1)))

private lemma torus2Mode0Orbit_deriv_eq_L (α a t : ℝ) :
    HasDerivAt (torus2Mode0Orbit α a)
      ((torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩) t := by
  let lam0 := torus2Eigenval 0; let omega0 := shearFreq2 α 0
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam0 * s)) (-lam0 * Real.exp (-lam0 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam0)).exp
  have hd_cos : HasDerivAt (fun s ↦ Real.cos (a * omega0 * s))
      (-(a * omega0) * Real.sin (a * omega0 * t)) t := by
    simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id t).const_mul (a * omega0)).cos
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (a * omega0 * s))
      ((a * omega0) * Real.cos (a * omega0 * t)) t := by
    simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id t).const_mul (a * omega0)).sin
  have hd_vec := (hd_cos.smul_const (torus2FourierBasis 0)).sub
    (hd_sin.smul_const (torus2FourierBasis 1))
  refine ((hd_exp.smul hd_vec).congr_deriv (add_comm _ _)).congr_deriv ?_
  symm
  change ((torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩ :
    L2ZeroTorus2) = _
  apply torus2FourierBasis.repr.injective; refine lp.ext (funext fun m ↦ ?_)
  have hL_apply : torus2FourierBasis.repr
        ((torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩) m =
      -(torus2Eigenval m * torus2FourierBasis.repr (torus2Mode0Orbit α a t) m) +
        a * torus2ShearSeq α (torus2Mode0Orbit α a t) m := by
    change torus2FourierBasis.repr (diffusionOp torus2Eigenval torus2FourierBasis
          ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩ +
        a • torus2ShearOp α (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone
          torus2FourierBasis ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩)) m = _
    rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      repr_diffusionOp, repr_torus2ShearOp]; simp only [coe_h2ToH1]; ring
  rw [hL_apply]
  have hev1 : torus2Eigenval 1 = lam0 := rfl
  have hb0 : ∀ k, torus2FourierBasis.repr (torus2FourierBasis 0) k = if k = 0 then 1 else 0 :=
    fun k ↦ by rw [torus2FourierBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm]
  have hb1 : ∀ k, torus2FourierBasis.repr (torus2FourierBasis 1) k = if k = 1 then 1 else 0 :=
    fun k ↦ by rw [torus2FourierBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm]
  simp only [torus2ShearSeq, torus2Mode0Orbit, map_add, map_sub, map_smul, lp.coeFn_add,
    lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb0, hb1]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [lam0, omega0]; ring
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp [lam0, omega0, hev1]; ring
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk0 : k ≠ 0 := by omega
        have hk1 : k + k ≠ 1 := by omega
        simp [Even.add_self k, hk0, hk1]
      · have hk0 : k ≠ 0 := by omega
        simp [Nat.not_even_two_mul_add_one k, hk0]

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ) (hg : ∀ k, Continuous (g k)) (K : ℕ) :
    Continuous (fun s ↦ ∑ k ∈ Finset.range K, g k s) := by
  induction K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | succ K ih => simp only [Finset.sum_range_succ]; exact ih.add (hg K)

private lemma abstractSetup_generator_apply_eq_L (S : AbstractSetup) (a : ℝ) (u : S.H2)
    (hmem : (u : S.H) ∈ (S.semigroup a).toStronglyContinuousSemigroup.generator.domain) :
    ((S.semigroup a).toStronglyContinuousSemigroup.generator ⟨(u : S.H), hmem⟩ : S.H) =
      S.L a u := by
  have hgen := S.semigroup_generator_eq a; revert hmem; rw [hgen]; intro _; rfl

private lemma abstractSetup_orbit_eq_of_memH2 (S : AbstractSetup) (a : ℝ) {ψ : ℝ → S.H}
    (hψ_mem : ∀ t : ℝ, memH2 S.eigenval S.basis (ψ t)) (hψ0 : ψ 0 = S.basis 0)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (S.L a ⟨ψ t, hψ_mem t⟩) t) {t : ℝ} (ht : 0 ≤ t) :
    S.orbit a (S.basis 0) t = ψ t := by
  let e₀ : S.H2 := ⟨S.basis 0, by rw [← hψ0]; exact hψ_mem 0⟩
  let diff : ℝ → S.H := fun s ↦ S.orbit a (e₀ : S.H) s - ψ s
  have horb_H2 : ∀ s : ℝ, 0 ≤ s → memH2 S.eigenval S.basis (S.orbit a (e₀ : S.H) s) :=
    fun s hs ↦ S.orbit_memH2_of_memH2 a e₀ hs
  have hdiff_H2 : ∀ s : ℝ, 0 ≤ s → memH2 S.eigenval S.basis (diff s) :=
    fun s hs ↦ S.H2.sub_mem (horb_H2 s hs) (hψ_mem s)
  have hcl := (S.semigroup a).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
    ⟨(e₀ : S.H), by
      rw [← (S.semigroup a).toStronglyContinuousSemigroup.generator_domain,
        S.semigroup_generator_eq, S.generatorOp_domain]
      exact e₀.2⟩
  have hd_diff : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t), HasDerivWithinAt diff
      (S.L a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs).1⟩) (Set.Icc 0 t) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := (Set.mem_Icc.mp hs).1
    have h1 := (hcl.hasDerivWithinAt hs0).mono
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    have hgen := abstractSetup_generator_apply_eq_L S a
      ⟨S.orbit a (e₀ : S.H) s, horb_H2 s hs0⟩ (hcl.mem_domain hs0)
    have horb_d : HasDerivWithinAt (fun r ↦ S.orbit a (e₀ : S.H) r)
        (S.L a ⟨S.orbit a (e₀ : S.H) s, horb_H2 s hs0⟩) (Set.Icc 0 t) s := by
      have h1' : HasDerivWithinAt (fun r ↦ S.orbit a (e₀ : S.H) r)
          ((S.semigroup a).toStronglyContinuousSemigroup.generator
            ⟨S.orbit a (e₀ : S.H) s, hcl.mem_domain hs0⟩ : S.H) (Set.Icc 0 t) s := h1
      rwa [hgen] at h1'
    convert horb_d.sub (hψ_deriv s).hasDerivWithinAt using 1; rw [← map_sub]; rfl
  have hd_norm : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t), HasDerivWithinAt (fun r ↦ ‖diff r‖ ^ 2)
      (2 * ⟪diff s, S.L a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs).1⟩⟫_ℝ) (Set.Icc 0 t) s :=
    fun s hs ↦ by simpa [real_inner_self_eq_norm_sq, two_mul, real_inner_comm] using
      (hd_diff s hs).inner ℝ (hd_diff s hs)
  have hanti : AntitoneOn (fun s ↦ ‖diff s‖ ^ 2) (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hd_norm s hs).continuousWithinAt)
      (fun s hs ↦ ((hd_norm s (interior_subset hs)).mono interior_subset).differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs
    rw [← derivWithin_of_isOpen isOpen_interior hs,
      ((hd_norm s hs').mono interior_subset).derivWithin (isOpen_interior.uniqueDiffOn s hs)]
    have hinner := S.inner_L_self a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs').1⟩
    rw [real_inner_comm] at hinner
    have hnonneg : 0 ≤ normSqH1 S.eigenval S.basis (diff s) := tsum_nonneg fun k ↦
      mul_nonneg (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone k).le (sq_nonneg _)
    linarith
  have h0 : ‖diff 0‖ ^ 2 = 0 := by
    have : diff 0 = 0 := by dsimp [diff, e₀]; rw [S.orbit_zero, hψ0, sub_self]
    simp [this]
  have hle : ‖diff t‖ ^ 2 ≤ 0 := by
    simpa [h0] using hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (diff t)])
    (norm_nonneg _)))

private theorem abstractSetup_relaxationTime_ge_inv_eigenval_zero (S : AbstractSetup)
    (a : ℝ) {ψ : ℝ → S.H} (hψ_mem : ∀ t : ℝ, memH2 S.eigenval S.basis (ψ t))
    (hψ0 : ψ 0 = S.basis 0) (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (S.L a ⟨ψ t, hψ_mem t⟩) t)
    (hψ_norm : ∀ t : ℝ, ‖ψ t‖ = Real.exp (-S.eigenval 0 * t)) :
    1 / S.eigenval 0 ≤ S.relaxationTime a := by
  let lam0 := S.eigenval 0; have hlam0_pos : 0 < lam0 := S.eigenval_zero_pos
  have hnonempty :
      ({t : ℝ | 0 ≤ t ∧ ‖(S.semigroup a).realOperator t‖ ≤ (Real.exp 1)⁻¹}).Nonempty := by
    let t₀ : ℝ := Real.exp 2 / lam0
    have ht₀_pos : 0 < t₀ := div_pos (Real.exp_pos 2) hlam0_pos
    refine ⟨t₀, ht₀_pos.le, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : S.H := ‖f‖⁻¹ • f; have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hf0
      have hcoord_cont : ∀ k : ℕ, Continuous (fun s ↦ (S.basis.repr (S.orbit a u s) k) ^ 2) :=
        fun k ↦ ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp
          (S.basis.repr.continuous.comp (S.continuous_orbit a u))).pow 2
      have hK_bound : ∀ K : ℕ, (∫ s in (0 : ℝ)..t₀,
          S.eigenval 0 * ∑ k ∈ Finset.range K, (S.basis.repr (S.orbit a u s) k) ^ 2) ≤ 1 / 2 :=
        fun K ↦ (intervalIntegral.integral_mono_on ht₀_pos.le
          ((continuous_const.mul (continuous_range_sum _ hcoord_cont K)).intervalIntegrable 0 t₀)
          ((continuous_range_sum _ (fun k ↦ continuous_const.mul (hcoord_cont k))
            K).intervalIntegrable 0 t₀)
          fun s _ ↦ by
            simp only [Pi.mul_apply]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (S.eigenval_monotone (Nat.zero_le k)) (sq_nonneg _)).trans
          (S.integral_normSqH1_orbit_le a hu_norm ht₀_pos.le K)
      have hpart_lim : ∀ s : ℝ, Tendsto (fun K : ℕ ↦
          S.eigenval 0 * ∑ k ∈ Finset.range K, (S.basis.repr (S.orbit a u s) k) ^ 2)
          atTop (𝓝 (S.eigenval 0 * ‖S.orbit a u s‖ ^ 2)) := fun s ↦ by
        rw [norm_sq_eq_tsum_repr S.basis]
        exact ((summable_repr_sq S.basis _).hasSum.tendsto_sum_nat).const_mul _
      have hdom : ∀ K : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) t₀,
          ‖S.eigenval 0 * ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2‖ ≤ S.eigenval 0 := fun K s _ ↦ by
        have hnonneg : 0 ≤ S.eigenval 0 * ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2 :=
          mul_nonneg hlam0_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        have hsum_le : ∑ k ∈ Finset.range K, (S.basis.repr (S.orbit a u s) k) ^ 2 ≤ 1 := by
          calc ∑ k ∈ Finset.range K, (S.basis.repr (S.orbit a u s) k) ^ 2
              ≤ ∑' k, (S.basis.repr (S.orbit a u s) k) ^ 2 :=
                Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _)
                  (summable_repr_sq S.basis _)
            _ = ‖S.orbit a u s‖ ^ 2 := (norm_sq_eq_tsum_repr S.basis _).symm
            _ ≤ 1 := by
                have := S.norm_orbit_le a u s; rw [hu_norm] at this
                nlinarith [norm_nonneg (S.orbit a u s)]
        nlinarith
      have hint_lim : Tendsto (fun K : ℕ ↦ ∫ s in (0 : ℝ)..t₀,
          S.eigenval 0 * ∑ k ∈ Finset.range K, (S.basis.repr (S.orbit a u s) k) ^ 2)
          atTop (𝓝 (∫ s in (0 : ℝ)..t₀, S.eigenval 0 * ‖S.orbit a u s‖ ^ 2)) := by
        simp_rw [intervalIntegral.integral_of_le ht₀_pos.le]
        exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ S.eigenval 0)
          (fun K ↦ (continuous_const.mul
            (continuous_range_sum _ hcoord_cont K)).aestronglyMeasurable)
          intervalIntegrable_const.1
          (fun K ↦ MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc (hdom K))
          (Eventually.of_forall hpart_lim)
      have hint_le : (∫ s in (0 : ℝ)..t₀, S.eigenval 0 * ‖S.orbit a u s‖ ^ 2) ≤ 1 / 2 :=
        le_of_tendsto' hint_lim hK_bound
      have hmono : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
          lam0 * ‖S.orbit a u t₀‖ ^ 2 ≤ S.eigenval 0 * ‖S.orbit a u s‖ ^ 2 := fun s hs ↦ by
        have hcomp : S.orbit a u t₀ =
            (S.semigroup a).realOperator (t₀ - s) (S.orbit a u s) := by
          calc S.orbit a u t₀ = (S.semigroup a).realOperator (t₀ - s + s) u := by
                rw [S.orbit_def, sub_add_cancel]
            _ = (S.semigroup a).realOperator (t₀ - s) (S.orbit a u s) :=
                (S.semigroup a).toStronglyContinuousSemigroup.realOperator_add_apply
                  (t₀ - s) s (sub_nonneg.mpr (Set.mem_Icc.mp hs).2) (Set.mem_Icc.mp hs).1 u
        have hnorm_le : ‖S.orbit a u t₀‖ ≤ ‖S.orbit a u s‖ := by
          rw [hcomp]
          have hco : ‖(S.semigroup a).realOperator (t₀ - s)‖ ≤ 1 :=
            (S.semigroup a).contracting_real (t₀ - s)
          exact (((S.semigroup a).realOperator (t₀ - s)).le_opNorm (S.orbit a u s)).trans
            (by simpa using mul_le_mul_of_nonneg_right hco (norm_nonneg (S.orbit a u s)))
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hlam0_pos.le
      have hint_int : IntervalIntegrable (fun s ↦ S.eigenval 0 * ‖S.orbit a u s‖ ^ 2)
          MeasureTheory.volume 0 t₀ :=
        (continuous_const.mul ((S.continuous_orbit a u).norm.pow 2)).intervalIntegrable 0 t₀
      have hint_const := intervalIntegral.integral_mono_on ht₀_pos.le
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := lam0 * ‖S.orbit a u t₀‖ ^ 2))
        hint_int hmono
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_const
      have hfinal := hint_const.trans hint_le
      have ht₀_lam : t₀ * lam0 = Real.exp 2 := div_mul_cancel₀ _ hlam0_pos.ne'
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      have hprod : Real.exp 2 * ‖S.orbit a u t₀‖ ^ 2 ≤ 1 / 2 := by
        calc Real.exp 2 * ‖S.orbit a u t₀‖ ^ 2 = t₀ * (lam0 * ‖S.orbit a u t₀‖ ^ 2) := by
              rw [← ht₀_lam]; ring
          _ ≤ 1 / 2 := hfinal
      have hu_sq : ‖S.orbit a u t₀‖ ^ 2 ≤ ((Real.exp 1)⁻¹) ^ 2 := by
        rw [hexp2] at hprod
        have hle1 : (Real.exp 1) ^ 2 * ‖S.orbit a u t₀‖ ^ 2 ≤ 1 := by linarith
        calc ‖S.orbit a u t₀‖ ^ 2
            = ((Real.exp 1)⁻¹) ^ 2 * ((Real.exp 1) ^ 2 * ‖S.orbit a u t₀‖ ^ 2) := by
                rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_pow, one_mul]
          _ ≤ ((Real.exp 1)⁻¹) ^ 2 * 1 := by gcongr
          _ = ((Real.exp 1)⁻¹) ^ 2 := mul_one _
      have hu_le : ‖S.orbit a u t₀‖ ≤ (Real.exp 1)⁻¹ := by
        have h1 : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr (Real.exp_pos 1).le
        nlinarith [norm_nonneg (S.orbit a u t₀)]
      have horb_scale : (S.semigroup a).realOperator t₀ f = ‖f‖ • S.orbit a u t₀ := by
        rw [S.orbit_def]; dsimp [u]
        rw [map_smul, smul_smul, mul_inv_cancel₀ hfnorm_pos.ne', one_smul]
      rw [horb_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hfnorm_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_le hfnorm_pos.le
  refine le_csInf hnonempty fun t ⟨ht_nonneg, ht_bound⟩ ↦ ?_
  have he_norm : ‖S.basis 0‖ = 1 := S.basis.orthonormal.1 0
  have horb_le : ‖S.orbit a (S.basis 0) t‖ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (((S.semigroup a).realOperator t).le_opNorm _).trans
      (by simpa [he_norm] using mul_le_mul_of_nonneg_right ht_bound (norm_nonneg (S.basis 0)))
  rw [abstractSetup_orbit_eq_of_memH2 S a hψ_mem hψ0 hψ_deriv ht_nonneg, hψ_norm] at horb_le
  rw [div_le_iff₀ hlam0_pos]; linarith [Real.exp_le_exp.mp horb_le]

/-- **Example 1 (`(2.1)`, part 2)**: For every `α : ℝ`, the `L²`-relaxation time `τ_{rel}(a)` of
`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)` is uniformly bounded away from zero
(`inf_{a ≥ 0} τ_{rel}(a) > 0`). -/
theorem torus2Shear_inf_relaxationTime_pos (α : ℝ) (a : ℝ) :
    1 / torus2Eigenval 0 ≤ (torus2ShearSetup α).relaxationTime a :=
  abstractSetup_relaxationTime_ge_inv_eigenval_zero (torus2ShearSetup α) a
    (torus2Mode0Orbit_memH2 α a)
    (by simp only [torus2Mode0Orbit, mul_zero, Real.exp_zero, one_smul, Real.cos_zero,
          Real.sin_zero, zero_smul, sub_zero]; rfl)
    (torus2Mode0Orbit_deriv_eq_L α a)
    (torus2Mode0Orbit_norm α a)

end Papers.arxiv_2610_12425
