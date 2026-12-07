module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Analysis.Fourier.HadamardLacunary
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition

/-!
# Crystal Hamiltonians, Floquet Functions, Schrödinger Evolution, and Spectral Measures

Foundational objects from §1.1–1.2 and §1.4–1.5 of Leclerc–Sabri–Sahlsten,
*Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace Papers.arxiv_2608_27326

local notation "ℓ¹" => lp (fun _ : ℤ ↦ ℂ) 1
local notation "ℓ²" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ∞" => lp (fun _ : ℤ ↦ ℂ) ⊤

/-! ### 1. Crystal weights -/

/-- Hopping weight vector `w : ℤ → ℝ` for a 1D crystal: nonnegative, even, and summable. -/
@[ext] structure CrystalWeights where
  /-- Hopping weights indexed by `ℤ`. -/
  w : ℤ → ℝ
  /-- Nonnegativity of crystal weights. -/
  nonneg : ∀ k : ℤ, 0 ≤ w k
  /-- Reflection symmetry `w (-k) = w k`. -/
  even : ∀ k : ℤ, w (-k) = w k
  /-- Absolute summability on `ℤ`. -/
  summable : Summable w

namespace CrystalWeights

attribute [nolint defsWithUnderscore] CrystalWeights.w

/-- Absolute values of crystal weights are summable. -/
theorem summable_abs (W : CrystalWeights) : Summable (fun k : ℤ ↦ |W.w k|) := by
  simpa only [abs_of_nonneg (W.nonneg _)] using W.summable
/-- Total `ℓ¹` mass `∑' k : ℤ, W.w k` of crystal weights. -/
@[nolint defsWithUnderscore]
def l1Norm (W : CrystalWeights) : ℝ := ∑' k : ℤ, W.w k
/-- Definitional identity for `CrystalWeights.l1Norm`. -/
theorem l1Norm_def (W : CrystalWeights) : W.l1Norm = ∑' k : ℤ, W.w k := by rw [l1Norm]
/-- The `ℓ¹` mass of crystal weights is nonnegative. -/
theorem l1Norm_nonneg (W : CrystalWeights) : 0 ≤ W.l1Norm := tsum_nonneg W.nonneg
/-- Every individual weight is bounded above by the `ℓ¹` mass. -/
theorem w_le_l1Norm (W : CrystalWeights) (k : ℤ) : W.w k ≤ W.l1Norm :=
  W.summable.le_tsum k (fun j _ ↦ W.nonneg j)
/-- A crystal has non-constant Floquet symbol iff some nonzero hopping weight is positive. -/
@[nolint defsWithUnderscore]
def IsNonConstant (W : CrystalWeights) : Prop := ∃ k : ℤ, k ≠ 0 ∧ 0 < W.w k
/-- Unfolding identity for `CrystalWeights.IsNonConstant`. -/
theorem isNonConstant_def (W : CrystalWeights) :
    W.IsNonConstant = (∃ k : ℤ, k ≠ 0 ∧ 0 < W.w k) := by rw [IsNonConstant]
/-- Equivalence characterization of `CrystalWeights.IsNonConstant`. -/
@[simp] theorem isNonConstant_iff (W : CrystalWeights) :
    W.IsNonConstant ↔ ∃ k : ℤ, k ≠ 0 ∧ 0 < W.w k := by rw [IsNonConstant]
/-- A crystal is locally finite if only finitely many hopping weights are nonzero. -/
@[nolint defsWithUnderscore]
def IsLocallyFinite (W : CrystalWeights) : Prop := Set.Finite {k : ℤ | W.w k ≠ 0}
/-- Unfolding identity for `CrystalWeights.IsLocallyFinite`. -/
theorem isLocallyFinite_def (W : CrystalWeights) :
    W.IsLocallyFinite = Set.Finite {k : ℤ | W.w k ≠ 0} := by rw [IsLocallyFinite]
/-- Equivalence characterization of `CrystalWeights.IsLocallyFinite`. -/
@[simp] theorem isLocallyFinite_iff (W : CrystalWeights) :
    W.IsLocallyFinite ↔ Set.Finite {k : ℤ | W.w k ≠ 0} := by rw [IsLocallyFinite]
/-- A crystal has exponentially decaying weights if `W.w k ≤ C * exp (-c * |k|)` (`C, c > 0`). -/
@[nolint defsWithUnderscore]
def HasExpDecay (W : CrystalWeights) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℤ, W.w k ≤ C * Real.exp (-c * |(k : ℝ)|)
/-- Unfolding identity for `CrystalWeights.HasExpDecay`. -/
theorem hasExpDecay_def (W : CrystalWeights) : W.HasExpDecay =
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℤ, W.w k ≤ C * Real.exp (-c * |(k : ℝ)|)) := by
  rw [HasExpDecay]
/-- Equivalence characterization of `CrystalWeights.HasExpDecay`. -/
@[simp] theorem hasExpDecay_iff (W : CrystalWeights) : W.HasExpDecay ↔
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℤ, W.w k ≤ C * Real.exp (-c * |(k : ℝ)|) := by
  rw [HasExpDecay]
/-- Degenerate purely on-site weights `w = δ₀` (giving `H_w = I`). -/
@[nolint defsWithUnderscore]
def onSiteOne : CrystalWeights where
  w := (Pi.single (0 : ℤ) (1 : ℝ) : ℤ → ℝ)
  nonneg k := by by_cases hk : k = 0 <;> simp [hk]
  even k := by by_cases hk : k = 0 <;> simp [hk]
  summable := summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦
    Pi.single_eq_of_ne (M := fun _ : ℤ ↦ ℝ) (by simpa using hk) (1 : ℝ)
/-- Evaluation of `CrystalWeights.onSiteOne`. -/
@[simp] theorem onSiteOne_w (k : ℤ) :
    onSiteOne.w k = (Pi.single (0 : ℤ) (1 : ℝ) : ℤ → ℝ) k := by rw [onSiteOne]
/-- Nearest-neighbor discrete Laplacian weights `w(±1) = 1`, `w k = 0` otherwise
(`CCrystals.tex:70`). -/
@[nolint defsWithUnderscore]
def discreteLaplacian : CrystalWeights where
  w k := if k = 1 ∨ k = -1 then 1 else 0
  nonneg k := by split_ifs <;> norm_num
  even k := by
    have hiff : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by omega
    simp only [hiff]
  summable := summable_of_ne_finset_zero (s := {(1 : ℤ), (-1 : ℤ)}) fun k hk ↦ by
    have hne : ¬(k = 1 ∨ k = -1) := by simpa [Finset.mem_insert, Finset.mem_singleton] using hk
    simp [hne]
/-- Evaluation of `CrystalWeights.discreteLaplacian`. -/
@[simp] theorem discreteLaplacian_w (k : ℤ) :
    discreteLaplacian.w k = if k = 1 ∨ k = -1 then 1 else 0 := by rw [discreteLaplacian]
/-- Non-degenerate joint witness: `CrystalWeights.discreteLaplacian` is non-constant, locally
finite, exponentially decaying, and has eventually decreasing nonnegative integer weights. -/
theorem discreteLaplacian_witness :
    discreteLaplacian.IsNonConstant ∧ discreteLaplacian.IsLocallyFinite ∧
      discreteLaplacian.HasExpDecay ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, discreteLaplacian.w (n + 1 : ℕ) ≤ discreteLaplacian.w (n : ℕ)) := by
  refine ⟨⟨1, one_ne_zero, by simp⟩,
    (Finset.finite_toSet {(1 : ℤ), (-1 : ℤ)}).subset fun k hk ↦ ?_,
    ⟨Real.exp 1, 1, Real.exp_pos 1, zero_lt_one, fun k ↦ ?_⟩,
    ⟨1, fun n hn ↦ ?_⟩⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hne
    exact hk (by simp [discreteLaplacian_w, hne])
  · by_cases hk : k = 1 ∨ k = -1
    · have hk_abs : |(k : ℝ)| = 1 := by rcases hk with rfl | rfl <;> norm_num
      simp only [discreteLaplacian_w, hk, ↓reduceIte, hk_abs, neg_mul, one_mul]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · simp only [discreteLaplacian_w, hk, ↓reduceIte]
      positivity
  · have hn1 : ((n + 1 : ℕ) : ℤ) ≠ 1 ∧ ((n + 1 : ℕ) : ℤ) ≠ -1 := by omega
    simp only [discreteLaplacian_w, hn1.1, hn1.2, or_self, ↓reduceIte]
    exact discreteLaplacian.nonneg _

end CrystalWeights

/-! ### 2. Crystal Hamiltonian `H_w` on `ℓ²(ℤ)` -/

private lemma shift_memℓp {p : ℝ≥0∞} (k : ℤ) (u : lp (fun _ : ℤ ↦ ℂ) p) :
    Memℓp (fun n : ℤ ↦ u (n + k)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · simpa [Memℓp, memℓp_zero_iff] using
      ((memℓp_zero_iff.mp u.2).preimage (Equiv.addRight k).injective.injOn)
  · obtain ⟨C, hC⟩ := memℓp_infty_iff.mp u.2
    exact memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨n + k, rfl⟩⟩
  · exact (memℓp_gen_iff hp).mpr (((Equiv.addRight k).summable_iff).mpr ((memℓp_gen_iff hp).mp u.2))
private def shiftLinearIsometry (k : ℤ) : ℓ² →ₗᵢ[ℂ] ℓ² where
  toFun u := ⟨fun n ↦ u (n + k), shift_memℓp k u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg u) ?_; dsimp only
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2 u]
    exact (Equiv.addRight k).tsum_eq fun n ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal
private lemma norm_smul_shift_le (W : CrystalWeights) (k : ℤ) :
    ‖(W.w k : ℂ) • (shiftLinearIsometry k).toContinuousLinearMap‖ ≤ W.w k := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (W.nonneg k)]
  exact mul_le_of_le_one_right (W.nonneg k) (LinearIsometry.norm_toContinuousLinearMap_le _)
private lemma crystal_op_norm_summable (W : CrystalWeights) :
    Summable (fun k : ℤ ↦ ‖(W.w k : ℂ) • (shiftLinearIsometry k).toContinuousLinearMap‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_smul_shift_le W) W.summable
private lemma crystal_op_summable (W : CrystalWeights) :
    Summable (fun k : ℤ ↦ (W.w k : ℂ) • (shiftLinearIsometry k).toContinuousLinearMap) :=
  Summable.of_norm (crystal_op_norm_summable W)
/-- The crystal Hamiltonian `H_w : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)` with `(H_w u)(n) = ∑' k, w_k u(n + k)`. -/
@[nolint defsWithUnderscore]
def crystalOp (W : CrystalWeights) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ∑' k : ℤ, (W.w k : ℂ) • (shiftLinearIsometry k).toContinuousLinearMap
/-- Pointwise evaluation formula `(H_w u)(n) = ∑' k, w_k u(n + k)`. -/
theorem crystalOp_apply (W : CrystalWeights) (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    crystalOp W u n = ∑' k : ℤ, (W.w k : ℂ) * u (n + k) := by
  rw [crystalOp]; exact ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 n).comp
    (ContinuousLinearMap.apply ℂ _ u)).map_tsum (crystal_op_summable W)
/-- Matrix entry evaluation of `crystalOp W` on `lp.single 2 n 1`. -/
theorem crystalOp_apply_single (W : CrystalWeights) (n m : ℤ) :
    crystalOp W (lp.single 2 n (1 : ℂ)) m = (W.w (n - m) : ℂ) := by
  rw [crystalOp_apply, tsum_eq_single (n - m) fun k hk ↦ by
    simp [lp.single_apply, show m + k ≠ n by omega]]; simp [lp.single_apply]
/-- Operator norm bound `‖H_w‖ ≤ ‖w‖_{ℓ¹}`. -/
theorem opNorm_crystalOp_le (W : CrystalWeights) : ‖crystalOp W‖ ≤ W.l1Norm :=
  (norm_tsum_le_tsum_norm (crystal_op_norm_summable W)).trans
    ((crystal_op_norm_summable W).tsum_le_tsum (norm_smul_shift_le W) W.summable)
/-- The crystal Hamiltonian `H_w` is self-adjoint on `ℓ²(ℤ)`. -/
theorem isSelfAdjoint_crystalOp (W : CrystalWeights) : IsSelfAdjoint (crystalOp W) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  have hL (a b : ℓ²) :
      ⟪a, crystalOp W b⟫_ℂ = ∑' k : ℤ, (W.w k : ℂ) * ⟪a, shiftLinearIsometry k b⟫_ℂ := by
    let L : (ℓ² →L[ℂ] ℓ²) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ _ b)
    change L (crystalOp W) = _; rw [crystalOp, L.map_tsum (crystal_op_summable W)]; simp [L]
  have hish (k : ℤ) (a b : ℓ²) :
      ⟪a, shiftLinearIsometry k b⟫_ℂ = ⟪shiftLinearIsometry (-k) a, b⟫_ℂ := by
    simp only [lp.inner_eq_tsum]; exact (tsum_congr fun m ↦ show ⟪a m, b (m + k)⟫_ℂ =
      ⟪a (m + k + -k), b (m + k)⟫_ℂ by rw [add_neg_cancel_right]).trans
        ((Equiv.addRight k).tsum_eq fun m ↦ ⟪a (m + -k), b m⟫_ℂ)
  change ⟪crystalOp W u, v⟫_ℂ = ⟪u, crystalOp W v⟫_ℂ
  rw [← inner_conj_symm (crystalOp W u) v, hL v u]
  change RCLike.conjCLE (∑' k : ℤ, (W.w k : ℂ) * ⟪v, shiftLinearIsometry k u⟫_ℂ) = _
  rw [RCLike.conjCLE.map_tsum, hL u v]; exact ((Equiv.neg ℤ).tsum_eq _).symm.trans
    (tsum_congr fun k ↦ by simp [W.even k, Complex.conj_ofReal, inner_conj_symm, hish])

/-! ### 3. Floquet function `h_w` -/

/-- Floquet function `h_w(θ) = ∑' k : ℤ, w_k cos(2π k θ)` associated with crystal weights `W`. -/
@[nolint defsWithUnderscore]
def floquetFun (W : CrystalWeights) (θ : ℝ) : ℝ :=
  ∑' k : ℤ, W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ)
/-- Pointwise unfolding identity for `floquetFun`. -/
theorem floquetFun_apply (W : CrystalWeights) (θ : ℝ) :
    floquetFun W θ = ∑' k : ℤ, W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by rw [floquetFun]
/-- Function-level unfolding identity for `floquetFun`. -/
theorem floquetFun_def (W : CrystalWeights) :
    floquetFun W = fun θ ↦ ∑' k : ℤ, W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ) :=
  funext (floquetFun_apply W)
private lemma norm_exp_two_pi (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I *
    ((2 * Real.pi * (k : ℝ) * θ : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal]
private lemma integral_Ioc_norm_le_const {f : ℝ → ℂ} {C : ℝ} (hC : ∀ θ, ‖f θ‖ ≤ C) :
    ∫ θ in Set.Ioc (0 : ℝ) 1, ‖f θ‖ ≤ C := (integral_mono_of_nonneg
  (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ hC)).trans_eq (by simp)
private lemma norm_mul_le_of_abs_le_one {w x : ℝ} (hw : 0 ≤ w) (hx : |x| ≤ 1) : ‖w * x‖ ≤ w := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]; exact mul_le_of_le_one_right hw hx
private lemma floquet_term_norm_le (W : CrystalWeights) (k : ℤ) (θ : ℝ) :
    ‖W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ)‖ ≤ W.w k :=
  norm_mul_le_of_abs_le_one (W.nonneg k) (Real.abs_cos_le_one _)
/-- The Floquet function `floquetFun W` is `1`-periodic. -/
theorem floquetFun_periodic (W : CrystalWeights) : Function.Periodic (floquetFun W) 1 := fun θ ↦ by
  simp only [floquetFun_apply]; exact tsum_congr fun k ↦ by rw [show 2 * Real.pi * (k : ℝ) * (θ + 1)
    = 2 * Real.pi * (k : ℝ) * θ + (k : ℤ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
/-- The Floquet function `floquetFun W` is continuous on `ℝ`. -/
theorem floquetFun_continuous (W : CrystalWeights) : Continuous (floquetFun W) :=
  floquetFun_def W ▸ continuous_tsum (fun k ↦ by fun_prop) W.summable (floquet_term_norm_le W)
/-- The Floquet function `floquetFun W` is even. -/
theorem floquetFun_even (W : CrystalWeights) (θ : ℝ) : floquetFun W (-θ) = floquetFun W θ := by
  simp only [floquetFun_apply]; exact tsum_congr fun k ↦ by rw [mul_neg, Real.cos_neg]
/-- Reflection symmetry `h_w(1 - θ) = h_w(θ)` on `[0, 1]`. -/
theorem floquetFun_symm_one (W : CrystalWeights) (θ : ℝ) :
    floquetFun W (1 - θ) = floquetFun W θ :=
  (neg_add_eq_sub θ 1 ▸ floquetFun_periodic W (-θ)).trans (floquetFun_even W θ)
/-- At `θ = 0`, `floquetFun W 0 = W.l1Norm`. -/
theorem floquetFun_zero_eq_l1Norm (W : CrystalWeights) : floquetFun W 0 = W.l1Norm := by
  simpa [CrystalWeights.l1Norm_def] using floquetFun_apply W 0
/-- Uniform bound `|floquetFun W θ| ≤ W.l1Norm`. -/
theorem abs_floquetFun_le (W : CrystalWeights) (θ : ℝ) : |floquetFun W θ| ≤ W.l1Norm := by
  have hsum := Summable.of_norm_bounded W.summable (floquet_term_norm_le W · θ)
  rw [floquetFun_apply, ← Real.norm_eq_abs]; exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum (floquet_term_norm_le W · θ) W.summable)
/-- The Floquet function attains its global maximum at `θ = 0`. -/
theorem floquetFun_le_zero (W : CrystalWeights) (θ : ℝ) : floquetFun W θ ≤ floquetFun W 0 :=
  (le_abs_self _).trans ((abs_floquetFun_le W θ).trans_eq (floquetFun_zero_eq_l1Norm W).symm)
/-- Complex Fourier series identity `(floquetFun W θ : ℂ) = ∑' k : ℤ, w_k e^{2π i k θ}`. -/
theorem ofReal_floquetFun_eq_tsum (W : CrystalWeights) (θ : ℝ) : (floquetFun W θ : ℂ) =
    ∑' k : ℤ, (W.w k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have hc := Summable.of_norm_bounded W.summable (floquet_term_norm_le W · θ)
  have hs : Summable fun k : ℤ ↦ W.w k * Real.sin (2 * Real.pi * (k : ℝ) * θ) :=
    Summable.of_norm_bounded W.summable
      fun k ↦ norm_mul_le_of_abs_le_one (W.nonneg k) (Real.abs_sin_le_one _)
  have hs0 : ∑' k : ℤ, W.w k * Real.sin (2 * Real.pi * (k : ℝ) * θ) = 0 := by
    have hneg : ∑' k : ℤ, W.w k * Real.sin (2 * Real.pi * (k : ℝ) * θ) =
        -∑' k : ℤ, W.w k * Real.sin (2 * Real.pi * (k : ℝ) * θ) := ((Equiv.neg ℤ).tsum_eq
      _).symm.trans ((tsum_congr fun k ↦ by simp [W.even k]).trans tsum_neg); linarith
  have heq (k : ℤ) : (W.w k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.ofRealCLM (W.w k * Real.cos (2 * Real.pi * (k : ℝ) * θ)) +
        Complex.ofRealCLM (W.w k * Real.sin (2 * Real.pi * (k : ℝ) * θ)) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) = ((2 * Real.pi * (k : ℝ) * θ : ℝ)
      : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Complex.ofRealCLM_apply]; ring
  simp_rw [heq]; rw [(Complex.ofRealCLM.summable hc).tsum_add ((Complex.ofRealCLM.summable
    hs).mul_right _), tsum_mul_right, ← Complex.ofRealCLM.map_tsum hc,
    ← Complex.ofRealCLM.map_tsum hs, hs0]; simp [floquetFun_apply]
/-- Continuous representative of `floquetFun W` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
def floquetFunCircle (W : CrystalWeights) : C(AddCircle (1 : ℝ), ℝ) where
  toFun := (floquetFun_periodic W).lift
  continuous_toFun := continuous_coinduced_dom.mpr (floquetFun_continuous W)
/-- Definitional identity for `floquetFunCircle`. -/
theorem floquetFunCircle_def (W : CrystalWeights) :
    (floquetFunCircle W : AddCircle (1 : ℝ) → ℝ) = (floquetFun_periodic W).lift := by
  rw [floquetFunCircle]; rfl
/-- Evaluation of `floquetFunCircle W` at a real residue class. -/
@[simp] theorem floquetFunCircle_coe (W : CrystalWeights) (θ : ℝ) :
    floquetFunCircle W (θ : AddCircle (1 : ℝ)) = floquetFun W θ := by
  rw [floquetFunCircle_def, Function.Periodic.lift_coe]
private lemma integral_exp_two_pi_mul_int (m : ℤ) :
    (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [integral_exp_mul_complex (by simp [hm, Real.pi_ne_zero, Complex.I_ne_zero]),
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
      show 2 * (Real.pi : ℂ) * Complex.I * m = m * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm
/-- The `k`-th Fourier coefficient of `floquetFun W` on `[0, 1]` equals `W.w k`. -/
theorem fourierCoeff_floquetFun (W : CrystalWeights) (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) *
      (floquetFun W θ : ℂ)) = (W.w k : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun j θ ↦ (W.w j : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (θ : ℂ))
  have hF_sum : Summable (fun j : ℤ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, ‖F j θ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ integral_Ioc_norm_le_const fun θ ↦ (by dsimp only [F]; rw [norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (W.nonneg j), norm_exp_two_pi, mul_one])) W.summable
  have hint : (∫ θ in Set.Ioc (0 : ℝ) 1, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) *
      (θ : ℂ))) * (floquetFun W θ : ℂ)) = ∫ θ in Set.Ioc (0 : ℝ) 1, ∑' j : ℤ, F j θ :=
    setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (by
      rw [ofReal_floquetFun_eq_tsum, ← tsum_mul_left]; exact tsum_congr fun j ↦ (by
        dsimp only [F]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring))
  rw [intervalIntegral.integral_of_le zero_le_one, hint, ← integral_tsum_of_summable_integral_norm
    (fun _ ↦ Continuous.integrableOn_Ioc (by fun_prop)) hF_sum, tsum_eq_single k fun j hj ↦ (by
      dsimp only [F]; rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_exp_two_pi_mul_int (j - k)]; simp [sub_ne_zero.mpr hj])]; simp [F]
/-- `floquetFun W` is non-constant on `ℝ` iff `W` has a positive off-diagonal weight. -/
theorem floquetFun_nonconstant_iff (W : CrystalWeights) :
    (∃ θ₁ θ₂ : ℝ, floquetFun W θ₁ ≠ floquetFun W θ₂) ↔ W.IsNonConstant := by
  refine ⟨fun ⟨θ₁, θ₂, hne⟩ ↦ by_contra fun hnc ↦ ?_, fun ⟨k, hk0, hwk⟩ ↦ by_contra fun hc ↦ ?_⟩
  · have hz : ∀ k ≠ 0, W.w k = 0 := fun k hk ↦
      by_contra fun h ↦ hnc ⟨k, hk, lt_of_le_of_ne (W.nonneg k) (Ne.symm h)⟩
    have hc (θ : ℝ) : floquetFun W θ = W.w 0 := by
      rw [floquetFun_apply, tsum_eq_single (0 : ℤ)] <;> simp_all
    exact hne ((hc θ₁).trans (hc θ₂).symm)
  · push Not at hc; have hfc := fourierCoeff_floquetFun W k
    rw [show (∫ θ in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) *
        (floquetFun W θ : ℂ)) = (floquetFun W 0 : ℂ) * ∫ θ in (0 : ℝ)..1, Complex.exp
          (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ)) by
      simp_rw [fun θ ↦ congrArg Complex.ofReal (hc θ 0), mul_comm _ (floquetFun W 0 : ℂ),
        intervalIntegral.integral_const_mul]; congr 2; ext θ; congr 2; push_cast; ring,
      integral_exp_two_pi_mul_int (-k)] at hfc
    simp only [neg_eq_zero, hk0, ↓reduceIte, mul_zero] at hfc
    linarith [Complex.ofReal_injective hfc.symm]

/-! ### 4. Weierstrass and lacunary crystals -/

/-- Generalized Weierstrass series `W_{μ,λ}^{(φ)}(θ) = ∑' j : ℕ, μ^j φ(λ^j θ)`. -/
@[nolint defsWithUnderscore]
def weierstrassFun (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (θ : ℝ) : ℝ :=
  ∑' j : ℕ, μ ^ j * φ ((lam ^ j : ℕ) * θ)
/-- Pointwise unfolding identity for `weierstrassFun`. -/
theorem weierstrassFun_apply (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (θ : ℝ) :
    weierstrassFun φ μ lam θ = ∑' j : ℕ, μ ^ j * φ ((lam ^ j : ℕ) * θ) := by rw [weierstrassFun]
/-- Function-level unfolding identity for `weierstrassFun`. -/
theorem weierstrassFun_def (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) :
    weierstrassFun φ μ lam = fun θ ↦ ∑' j : ℕ, μ ^ j * φ ((lam ^ j : ℕ) * θ) :=
  funext (weierstrassFun_apply φ μ lam)
private lemma exists_bound_of_continuous_periodic {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφp : Function.Periodic φ 1) : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M :=
  let ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hφc.abs).bddAbove
  ⟨M, fun x ↦ let ⟨y, hy, hyx⟩ := hφp.exists_mem_Ico₀ zero_lt_one x
    hyx ▸ hM ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩⟩
private lemma weierstrass_term_norm_le {φ : ℝ → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    (μ : ℝ) (lam j : ℕ) (θ : ℝ) : ‖μ ^ j * φ ((lam ^ j : ℕ) * θ)‖ ≤ M * |μ| ^ j := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hφ _) (pow_nonneg (abs_nonneg μ) j)
/-- Autosimilarity `W_{μ,λ}(θ) = φ(θ) + μ W_{μ,λ}(λ θ)` for bounded `φ` and `|μ| < 1`. -/
theorem weierstrassFun_autosimilar_of_bdd {φ : ℝ → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    {μ : ℝ} (hμ : |μ| < 1) (lam : ℕ) (θ : ℝ) :
    weierstrassFun φ μ lam θ = φ θ + μ * weierstrassFun φ μ lam ((lam : ℝ) * θ) := by
  have hsum := Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg μ) hμ).mul_left
    M) (weierstrass_term_norm_le hφ μ lam · θ)
  rw [weierstrassFun_apply, hsum.tsum_eq_zero_add, weierstrassFun_apply, ← tsum_mul_left]
  simp only [pow_zero, Nat.cast_one, one_mul]; congr 1; refine tsum_congr fun j ↦ ?_
  rw [pow_succ', mul_assoc]; congr 1; congr 2; push_cast; rw [pow_succ]; ring
/-- Autosimilarity `W_{μ,λ}(θ) = φ(θ) + μ W_{μ,λ}(λ θ)` for continuous `1`-periodic `φ`. -/
theorem weierstrassFun_autosimilar {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφp : Function.Periodic φ 1) {μ : ℝ} (hμ : |μ| < 1) (lam : ℕ) (θ : ℝ) :
    weierstrassFun φ μ lam θ = φ θ + μ * weierstrassFun φ μ lam ((lam : ℝ) * θ) :=
  weierstrassFun_autosimilar_of_bdd
    (exists_bound_of_continuous_periodic hφc hφp).choose_spec hμ lam θ
/-- Continuity of `weierstrassFun φ μ lam` for continuous `1`-periodic `φ` and `|μ| < 1`. -/
theorem weierstrassFun_continuous {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφp : Function.Periodic φ 1) {μ : ℝ} (hμ : |μ| < 1) (lam : ℕ) :
    Continuous (weierstrassFun φ μ lam) := by
  obtain ⟨M, hM⟩ := exists_bound_of_continuous_periodic hφc hφp; rw [weierstrassFun_def]
  exact continuous_tsum (fun j ↦ by fun_prop) ((summable_geometric_of_lt_one (abs_nonneg μ)
    hμ).mul_left M) (weierstrass_term_norm_le hM μ lam)
/-- Periodicity `Function.Periodic (weierstrassFun φ μ lam) 1` when `φ` is `1`-periodic. -/
theorem weierstrassFun_periodic {φ : ℝ → ℝ} (hφp : Function.Periodic φ 1) (μ : ℝ) (lam : ℕ) :
    Function.Periodic (weierstrassFun φ μ lam) 1 := fun θ ↦ by
  simp only [weierstrassFun_apply]; exact tsum_congr fun j ↦ by
    rw [show ((lam ^ j : ℕ) : ℝ) * (θ + 1) =
      ((lam ^ j : ℕ) : ℝ) * θ + ((lam ^ j : ℕ) : ℝ) * 1 by ring, hφp.nat_mul]
private def lacunaryWeight (n : ℕ → ℕ) (μ : ℕ → ℝ) (k : ℤ) : ℝ :=
  ((Finset.range (k.natAbs + 1)).filter fun j ↦ n j = k.natAbs).sum μ
private lemma lacunaryWeight_apply_of_eq {n : ℕ → ℕ} (hn : StrictMono n) (μ : ℕ → ℝ) {k : ℤ}
    {j : ℕ} (hj : n j = k.natAbs) : lacunaryWeight n μ k = μ j :=
  Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hj ▸ hn.id_le j)), hj⟩) fun _ hi hij ↦
      absurd (hn.injective ((Finset.mem_filter.mp hi).2.trans hj.symm)) hij
private lemma lacunaryWeight_apply_of_notMem {n : ℕ → ℕ} (μ : ℕ → ℝ) {k : ℤ}
    (hk : k.natAbs ∉ Set.range n) : lacunaryWeight n μ k = 0 := by
  rw [lacunaryWeight, Finset.filter_eq_empty_iff.mpr (fun j _ hj ↦ hk ⟨j, hj⟩), Finset.sum_empty]
private lemma tsum_lacunaryWeight_mul (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 1 ≤ n 0)
    (μ : ℕ → ℝ) (f : ℤ → ℝ) (hf1 : Summable fun j ↦ μ j * f (n j))
    (hf2 : Summable fun j ↦ μ j * f (-(n j : ℤ))) :
    Summable (fun k : ℤ ↦ lacunaryWeight n μ k * f k) ∧ ∑' k : ℤ, lacunaryWeight n μ k * f k =
      (∑' j : ℕ, μ j * f (n j)) + ∑' j : ℕ, μ j * f (-(n j : ℤ)) := by
  let e : ℕ ⊕ ℕ → ℤ := Sum.elim (fun j ↦ (n j : ℤ)) (fun j ↦ -(n j : ℤ))
  have hpos (j : ℕ) : 0 < n j := hn0.trans (hn.monotone j.zero_le)
  have he : Function.Injective e := by
    rintro (i | i) (j | j) hxy <;> dsimp [e] at hxy
    · exact congrArg _ (hn.injective (Int.ofNat.inj hxy))
    · have := hpos i; have := hpos j; omega
    · have := hpos i; have := hpos j; omega
    · exact congrArg _ (hn.injective (Int.ofNat.inj (neg_inj.mp hxy)))
  let g : ℤ → ℝ := fun k ↦ lacunaryWeight n μ k * f k
  have hsupp : Function.support g ⊆ Set.range e := fun k hk ↦ by_contra fun hnot ↦ hk <| by
    have : k.natAbs ∉ Set.range n := fun ⟨j, hj⟩ ↦ (Int.natAbs_eq k).elim
      (fun h ↦ hnot ⟨Sum.inl j, by dsimp [e]; rw [hj, ← h]⟩)
      fun h ↦ hnot ⟨Sum.inr j, by dsimp [e]; rw [hj, ← h]⟩
    simp [g, lacunaryWeight_apply_of_notMem μ this]
  have hl (j : ℕ) : g (e (Sum.inl j)) = μ j * f (n j) := by
    dsimp [g, e]; rw [lacunaryWeight_apply_of_eq hn μ (Int.natAbs_natCast (n j)).symm]
  have hr (j : ℕ) : g (e (Sum.inr j)) = μ j * f (-(n j : ℤ)) := by dsimp [g, e]; rw
    [lacunaryWeight_apply_of_eq hn μ ((Int.natAbs_neg (n j)).trans (Int.natAbs_natCast _)).symm]
  have h1 : Summable ((g ∘ e) ∘ Sum.inl) := by simpa [Function.comp_def, hl] using hf1
  have h2 : Summable ((g ∘ e) ∘ Sum.inr) := by simpa [Function.comp_def, hr] using hf2
  exact ⟨(he.summable_iff fun k hk ↦ not_not.mp fun h ↦ hk (hsupp h)).mp (Summable.sum _ h1 h2),
    (he.tsum_eq hsupp).symm.trans ((h1.tsum_sum h2).trans (by simp [hl, hr]))⟩
section
variable (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 1 ≤ n 0)
  (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j) (hμsum : Summable μ)
/-- Lacunary crystal weights with `w (± n j) = μ j` and `w k = 0` otherwise. -/
@[nolint defsWithUnderscore]
def lacunaryCrystalWeights : CrystalWeights where
  w := lacunaryWeight n μ
  nonneg _ := Finset.sum_nonneg fun j _ ↦ hμ0 j
  even _ := by simp only [lacunaryWeight, Int.natAbs_neg]
  summable := by simpa only [mul_one] using (tsum_lacunaryWeight_mul n hn hn0 μ (fun _ ↦ 1)
    (by simpa using hμsum) (by simpa using hμsum)).1
/-- Evaluation of `lacunaryCrystalWeights` at `+n j`. -/
@[simp] theorem lacunaryCrystalWeights_apply_pos (j : ℕ) :
    (lacunaryCrystalWeights n hn hn0 μ hμ0 hμsum).w (n j : ℤ) = μ j := by
  rw [lacunaryCrystalWeights]; exact lacunaryWeight_apply_of_eq hn μ (Int.natAbs_natCast _).symm
/-- Evaluation of `lacunaryCrystalWeights` at `-n j`. -/
@[simp] theorem lacunaryCrystalWeights_apply_neg (j : ℕ) :
    (lacunaryCrystalWeights n hn hn0 μ hμ0 hμsum).w (-(n j : ℤ)) = μ j := by
  rw [CrystalWeights.even, lacunaryCrystalWeights_apply_pos]
/-- Evaluation of `lacunaryCrystalWeights` at `0`. -/
@[simp] theorem lacunaryCrystalWeights_apply_zero :
    (lacunaryCrystalWeights n hn hn0 μ hμ0 hμsum).w 0 = 0 := by
  rw [lacunaryCrystalWeights]; exact lacunaryWeight_apply_of_notMem μ fun ⟨i, hi⟩ ↦ by
    have := hn0.trans (hn.monotone i.zero_le); simp only [Int.natAbs_zero] at hi; omega
/-- Evaluation of `lacunaryCrystalWeights` off the symmetric lacunary spectrum. -/
theorem lacunaryCrystalWeights_apply_of_notMem {k : ℤ} (hk : k.natAbs ∉ Set.range n) :
    (lacunaryCrystalWeights n hn hn0 μ hμ0 hμsum).w k = 0 := by
  rw [lacunaryCrystalWeights]; exact lacunaryWeight_apply_of_notMem μ hk
/-- Floquet function of a lacunary crystal: `h(θ) = 2 ∑' j, μ_j cos(2π n_j θ)`. -/
theorem floquetFun_lacunaryCrystalWeights (θ : ℝ) :
    floquetFun (lacunaryCrystalWeights n hn hn0 μ hμ0 hμsum) θ =
      2 * ∑' j : ℕ, μ j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) := by
  have hsum : Summable (fun j : ℕ ↦ μ j * Real.cos (2 * Real.pi * (n j : ℝ) * θ)) :=
    Summable.of_norm_bounded hμsum fun j ↦ norm_mul_le_of_abs_le_one (hμ0 j) (Real.abs_cos_le_one _)
  rw [floquetFun_apply]; change ∑' k : ℤ, lacunaryWeight n μ k * Real.cos (2 * Real.pi * k * θ) = _
  rw [(tsum_lacunaryWeight_mul n hn hn0 μ (fun k ↦ Real.cos (2 * Real.pi * (k : ℝ) * θ))
    (by simpa using hsum) (by simpa [Real.cos_neg] using hsum)).2]
  simp only [Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg, ← two_mul]
end
/-- Constructor for `lacunaryCrystalWeights` from an `AddCircle.IsHadamardLacunary` sequence. -/
@[nolint defsWithUnderscore]
def lacunaryCrystalWeightsOfHadamard {q : ℝ} {n : ℕ → ℕ} (hn : AddCircle.IsHadamardLacunary q n)
    (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j) (hμsum : Summable μ) : CrystalWeights :=
  lacunaryCrystalWeights n hn.strictMono hn.one_le_zero μ hμ0 hμsum
private lemma strictMono_pow_of_two_le {lam : ℕ} (hlam : 2 ≤ lam) :
    StrictMono (fun j : ℕ ↦ lam ^ j) := strictMono_nat_of_lt_succ fun j ↦ by
  have : 0 < lam ^ j := Nat.pow_pos (by omega); rw [pow_succ]; nlinarith
section
variable (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (lam : ℕ) (hlam : 2 ≤ lam)
/-- Weierstrass crystal weights `w (± λ^j) = μ^j` for `0 ≤ μ < 1` and `λ ≥ 2`. -/
@[nolint defsWithUnderscore]
def weierstrassCrystalWeights : CrystalWeights :=
  lacunaryCrystalWeights (fun j ↦ lam ^ j) (strictMono_pow_of_two_le hlam) (by simp)
    (fun j ↦ μ ^ j) (fun j ↦ pow_nonneg hμ0 j) (summable_geometric_of_lt_one hμ0 hμ1)
/-- Evaluation of `weierstrassCrystalWeights` at `+λ^j`. -/
@[simp] theorem weierstrassCrystalWeights_apply_pow (j : ℕ) :
    (weierstrassCrystalWeights μ hμ0 hμ1 lam hlam).w (lam ^ j : ℤ) = μ ^ j := by
  rw [weierstrassCrystalWeights]; convert lacunaryCrystalWeights_apply_pos _ _ _ _ _ _ j; norm_cast
/-- Evaluation of `weierstrassCrystalWeights` at `-λ^j`. -/
@[simp] theorem weierstrassCrystalWeights_apply_neg_pow (j : ℕ) :
    (weierstrassCrystalWeights μ hμ0 hμ1 lam hlam).w (-(lam ^ j : ℤ)) = μ ^ j := by
  rw [CrystalWeights.even, weierstrassCrystalWeights_apply_pow]
/-- Evaluation of `weierstrassCrystalWeights` off `±λ^j`. -/
theorem weierstrassCrystalWeights_apply_of_notMem {k : ℤ}
    (hk : k.natAbs ∉ Set.range (fun j : ℕ ↦ lam ^ j)) :
    (weierstrassCrystalWeights μ hμ0 hμ1 lam hlam).w k = 0 := by
  rw [weierstrassCrystalWeights]; exact lacunaryCrystalWeights_apply_of_notMem _ _ _ _ _ _ hk
/-- Every Weierstrass crystal has non-constant Floquet function (even for `μ = 0`). -/
theorem weierstrassCrystalWeights_isNonConstant :
    (weierstrassCrystalWeights μ hμ0 hμ1 lam hlam).IsNonConstant :=
  ⟨1, one_ne_zero, by simpa using weierstrassCrystalWeights_apply_pow μ hμ0 hμ1 lam hlam 0 ▸
    zero_lt_one⟩
/-- Floquet function of `weierstrassCrystalWeights μ lam` equals `W_{μ,λ}^{(2 cos(2π ·))}`. -/
theorem floquetFun_weierstrassCrystalWeights (θ : ℝ) :
    floquetFun (weierstrassCrystalWeights μ hμ0 hμ1 lam hlam) θ =
      weierstrassFun (fun x ↦ 2 * Real.cos (2 * Real.pi * x)) μ lam θ := by
  rw [weierstrassCrystalWeights, floquetFun_lacunaryCrystalWeights, weierstrassFun_apply,
    ← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [mul_left_comm (2 : ℝ), mul_assoc]
end

/-! ### 5. Schrödinger evolution, Fourier diagonalization, and dispersive norm -/

/-- Unitary Schrödinger evolution `e^{-i t H_w}` on `ℓ²(ℤ)`. -/
@[nolint defsWithUnderscore]
def schrodingerEvolution (W : CrystalWeights) (t : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • crystalOp W)
/-- Definitional unfolding of `schrodingerEvolution`. -/
theorem schrodingerEvolution_def (W : CrystalWeights) (t : ℝ) :
    schrodingerEvolution W t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • crystalOp W) := by
  rw [schrodingerEvolution]
private lemma crystalOp_pow_apply_single (W : CrystalWeights) :
    ∀ (p : ℕ) (n m : ℤ), ((crystalOp W ^ p) (lp.single 2 n (1 : ℂ))) m =
      ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) *
        (floquetFun W θ : ℂ) ^ p
  | 0, n, m => by simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      lp.single_apply, Pi.single_apply, mul_one, integral_exp_two_pi_mul_int (n - m),
      sub_eq_zero, eq_comm (a := m) (b := n)]
  | p + 1, n, m => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, crystalOp_apply]
    simp_rw [crystalOp_pow_apply_single W p n, intervalIntegral.integral_of_le zero_le_one]
    let F : ℤ → ℝ → ℂ := fun k θ ↦ ((W.w k : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      ((-k : ℤ) : ℂ) * (θ : ℂ))) * (Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) *
        (θ : ℂ)) * (floquetFun W θ : ℂ) ^ p)
    have hF_sum : Summable (fun k : ℤ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, ‖F k θ‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ integral_Ioc_norm_le_const fun θ ↦ (by
          simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (W.nonneg k),
            norm_exp_two_pi, mul_one, one_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            (abs_floquetFun_le W θ) p) (W.nonneg k))) (W.summable.mul_right _)
    simp_rw [show ∀ k : ℤ, (W.w k : ℂ) * ∫ θ in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi *
        Complex.I * ((n - (m + k) : ℤ) : ℂ) * (θ : ℂ)) * (floquetFun W θ : ℂ) ^ p =
        ∫ θ in Set.Ioc (0 : ℝ) 1, F k θ from fun k ↦ (by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      dsimp [F]; rw [mul_assoc (W.w k : ℂ), ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      congr 3; push_cast; ring)]
    rw [integral_tsum_of_summable_integral_norm
      (fun _ ↦ Continuous.integrableOn_Ioc (by have := floquetFun_continuous W; fun_prop))
      hF_sum]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hfl : (∑' k : ℤ, (W.w k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) *
        (θ : ℂ))) = (floquetFun W θ : ℂ) := ofReal_floquetFun_eq_tsum W θ ▸
      ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun k ↦ by simp [W.even k])
    dsimp only [F]; rw [tsum_mul_right, hfl, pow_succ']; ring
/-- Matrix entry formula: `⟪δ_m, e^{-i t H_w} δ_n⟫ = ∫_0^1 e^{2π i (n - m) θ} e^{-i t h_w(θ)} dθ`.
-/
theorem schrodingerEvolution_matrix_entry (W : CrystalWeights) (t : ℝ) (m n : ℤ) :
    inner ℂ (lp.single 2 m (1 : ℂ)) (schrodingerEvolution W t (lp.single 2 n (1 : ℂ))) =
      ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))) := by
  rw [lp.inner_single_left]; simp only [RCLike.inner_apply, map_one, mul_one]
  let ev : (ℓ² →L[ℂ] ℓ²) →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m).comp
    (ContinuousLinearMap.apply ℂ _ (lp.single 2 n (1 : ℂ)))
  change ev (schrodingerEvolution W t) = _; rw [schrodingerEvolution_def,
    NormedSpace.exp_eq_tsum ℂ, ev.map_tsum (NormedSpace.expSeries_summable' _)]
  let G : ℕ → ℝ → ℂ := fun p θ ↦ Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) *
    (θ : ℂ)) * (((Nat.factorial p : ℂ)⁻¹ * (-(Complex.I * (t : ℂ))) ^ p) *
      (floquetFun W θ : ℂ) ^ p)
  have hG_sum : Summable (fun p : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) 1, ‖G p θ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ integral_Ioc_norm_le_const fun θ ↦ (by
        dsimp [G]; simp only [norm_mul, norm_inv, norm_pow, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_natCast, Complex.norm_real, norm_exp_two_pi]
        rw [inv_mul_eq_div, div_mul_eq_mul_div, ← mul_pow, Real.norm_eq_abs]
        gcongr; exact abs_floquetFun_le W θ)) (Real.summable_pow_div_factorial (|t| * W.l1Norm))
  simp_rw [show ∀ p : ℕ, ev ((Nat.factorial p : ℂ)⁻¹ • ((-(Complex.I * (t : ℂ)) •
      crystalOp W) ^ p)) = ∫ θ in Set.Ioc (0 : ℝ) 1, G p θ from fun p ↦ (by
    rw [smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    change (Nat.factorial p : ℂ)⁻¹ * (-(Complex.I * (t : ℂ))) ^ p *
        ((crystalOp W ^ p) (lp.single 2 n (1 : ℂ)) m) = _
    rw [crystalOp_pow_apply_single, intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp [G]; ring)]
  rw [integral_tsum_of_summable_integral_norm
    (fun _ ↦ Continuous.integrableOn_Ioc (by have := floquetFun_continuous W; fun_prop)) hG_sum,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  dsimp [G]; rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  congr 1; exact tsum_congr fun p ↦ by rw [smul_eq_mul, mul_assoc, ← mul_pow]; congr 2; ring
/-- Coordinate evaluation of `schrodingerEvolution W t` on `lp.single 2 n 1`. -/
theorem schrodingerEvolution_apply_single (W : CrystalWeights) (t : ℝ) (m n : ℤ) :
    schrodingerEvolution W t (lp.single 2 n (1 : ℂ)) m =
      ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))) := by
  simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using
    schrodingerEvolution_matrix_entry W t m n
private def lp1ToLp2 : ℓ¹ →L[ℂ] ℓ² :=
  (lp.linearMapOfLE ℂ (fun _ : ℤ ↦ ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mkContinuous 1 fun u ↦ by
    rw [one_mul]; refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun s ↦ ?_
    have h1 : ∑ i ∈ s, ‖u i‖ ≤ ‖u‖ := by
      simpa using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) u s
    simp_rw [lp.coe_linearMapOfLE_apply, show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num,
      Real.rpow_natCast, sq]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm
      one_ne_zero u i) (norm_nonneg _)).trans ((Finset.mul_sum ..).symm.trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
/-- Schrödinger propagator viewed as a bounded operator `ℓ¹(ℤ) →L[ℂ] ℓ∞(ℤ)`. -/
@[nolint defsWithUnderscore]
def expOpL1ToLinfty (W : CrystalWeights) (t : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ((lp.linearMapOfLE ℂ (fun _ : ℤ ↦ ℂ) le_top).mkContinuous 1 fun u ↦ by
    rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg u) fun n ↦ by
      rw [lp.coe_linearMapOfLE_apply]; exact lp.norm_apply_le_norm (by norm_num) u n).comp
    ((schrodingerEvolution W t).comp lp1ToLp2)
/-- Coordinate evaluation of `expOpL1ToLinfty W t` on `lp.single 1 n 1`. -/
@[simp] theorem expOpL1ToLinfty_apply_single (W : CrystalWeights) (t : ℝ) (n m : ℤ) :
    expOpL1ToLinfty W t (lp.single 1 n (1 : ℂ)) m =
      schrodingerEvolution W t (lp.single 2 n (1 : ℂ)) m := by
  have h12 : lp1ToLp2 (lp.single 1 n (1 : ℂ)) = lp.single 2 n (1 : ℂ) := by ext k; simp [lp1ToLp2]
  rw [show expOpL1ToLinfty W t (lp.single 1 n (1 : ℂ)) m =
    schrodingerEvolution W t (lp1ToLp2 (lp.single 1 n (1 : ℂ))) m from rfl, h12]
private lemma norm_oscInt_le_one (W : CrystalWeights) (t : ℝ) (k : ℤ) :
    ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)))‖ ≤ 1 :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ by
    rw [norm_mul, norm_exp_two_pi, show -(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)) =
      Complex.I * ((-(t * floquetFun W θ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]).trans_eq (by simp)
private lemma bddAbove_oscInt (W : CrystalWeights) (t : ℝ) :
    BddAbove (Set.range fun n : ℤ ↦ ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
      (n : ℂ) * (θ : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)))‖) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_oscInt_le_one W t n⟩
/-- Dispersive norm identity:
`‖e^{-i t H_w}‖_{ℓ¹ → ℓ∞} = ⨆ n : ℤ, ‖∫_0^1 e^{2π i n θ} e^{-i t h_w(θ)} dθ‖`. -/
theorem opNorm_expOpL1ToLinfty_eq_iSup (W : CrystalWeights) (t : ℝ) :
    ‖expOpL1ToLinfty W t‖ =
      ⨆ n : ℤ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)))‖ := by
  let A : ℤ → ℂ := fun k ↦ ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
    (θ : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦
      norm_nonneg _) fun u ↦ lp.norm_le_of_forall_le
      (mul_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg u)) fun m ↦ ?_)
    (ciSup_le fun k ↦ ?_)
  · let evm : ℓ¹ →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) ⊤ m).comp (expOpL1ToLinfty W t)
    have hsum : HasSum (fun n : ℤ ↦ u n * A (n - m)) ((expOpL1ToLinfty W t u) m) :=
      ((lp.hasSum_single (E := fun _ : ℤ ↦ ℂ) ENNReal.one_ne_top u).map evm
        evm.continuous).congr_fun fun n ↦ by
      change u n * A (n - m) = evm (lp.single 1 n (u n))
      rw [show lp.single (E := fun _ : ℤ ↦ ℂ) 1 n (u n) = u n • lp.single 1 n (1 : ℂ) by
        rw [← lp.single_smul, smul_eq_mul, mul_one], evm.map_smul, smul_eq_mul]
      congr 1; exact (expOpL1ToLinfty_apply_single W t n m ▸
        schrodingerEvolution_apply_single W t m n).symm
    have h1 : Summable fun n : ℤ ↦ ‖u n‖ := by simpa using (lp.memℓp u).summable (by norm_num)
    have hsn : Summable fun n : ℤ ↦ ‖u n‖ * ‖A (n - m)‖ := Summable.of_nonneg_of_le (fun _ ↦ by
      positivity) (fun n ↦ mul_le_of_le_one_right (norm_nonneg _) (norm_oscInt_le_one W t _)) h1
    have hn : Summable fun n : ℤ ↦ ‖u n * A (n - m)‖ := by simpa only [norm_mul] using hsn
    have hsup := hsn.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_oscInt W t) (n - m)) (norm_nonneg _)) (h1.mul_right _)
    rw [tsum_mul_right, show ∑' n : ℤ, ‖u n‖ = ‖u‖ by simpa using (lp.norm_rpow_eq_tsum
      (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) u).symm, mul_comm ‖u‖] at hsup
    exact (show ‖(expOpL1ToLinfty W t u) m‖ ≤ ∑' n : ℤ, ‖u n‖ * ‖A (n - m)‖ by
      simpa only [norm_mul, hsum.tsum_eq] using norm_tsum_le_tsum_norm hn).trans hsup
  · let δ : ℓ¹ := lp.single 1 k (1 : ℂ)
    have hk : A k = (expOpL1ToLinfty W t δ) 0 := by
      dsimp only [δ]; rw [expOpL1ToLinfty_apply_single, schrodingerEvolution_apply_single, sub_zero]
    exact (hk ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (expOpL1ToLinfty W t δ) 0).trans <| by
      simpa [δ, lp.norm_single zero_lt_one] using (expOpL1ToLinfty W t).le_opNorm δ
/-- Conjugate/positive-phase dispersive norm identity:
`‖e^{-i t H_w}‖_{ℓ¹ → ℓ∞} = ⨆ n : ℤ, ‖∫_0^1 e^{2π i n θ} e^{i t h_w(θ)} dθ‖`. -/
theorem opNorm_expOpL1ToLinfty_eq_iSup_pos (W : CrystalWeights) (t : ℝ) :
    ‖expOpL1ToLinfty W t‖ =
      ⨆ n : ℤ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))‖ := by
  have hconj (n : ℤ) : star (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
      ((-n : ℤ) : ℂ) * (θ : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ)) := by
    change conj _ = _; rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]; simp only [map_mul, map_neg,
      Int.cast_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]; congr 2 <;> ring
  have hbdd2 : BddAbove (Set.range fun n : ℤ ↦ ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi *
      Complex.I * (n : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ) *
        (floquetFun W θ : ℂ))‖) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; simpa only [← hconj n, norm_star] using norm_oscInt_le_one W t (-n)⟩
  rw [opNorm_expOpL1ToLinfty_eq_iSup]
  refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_)
  · have h := le_ciSup hbdd2 (-n); rwa [← hconj (-n), norm_star, neg_neg] at h
  · simpa only [← hconj n, norm_star] using le_ciSup (bddAbove_oscInt W t) (-n)
/-- Symmetry of the dispersive norm under time reversal: `‖e^{i t H_w}‖ = ‖e^{-i t H_w}‖`. -/
theorem opNorm_expOpL1ToLinfty_neg (W : CrystalWeights) (t : ℝ) :
    ‖expOpL1ToLinfty W (-t)‖ = ‖expOpL1ToLinfty W t‖ := by
  rw [opNorm_expOpL1ToLinfty_eq_iSup, opNorm_expOpL1ToLinfty_eq_iSup_pos]
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
/-- The diagonal entry `|⟪δ₀, e^{-i t H_w} δ₀⟫|` is bounded above by the dispersive norm. -/
theorem norm_inner_delta0_le_opNorm_expOpL1ToLinfty (W : CrystalWeights) (t : ℝ) :
    ‖inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ))
        (schrodingerEvolution W t (lp.single 2 (0 : ℤ) (1 : ℂ)))‖ ≤ ‖expOpL1ToLinfty W t‖ := by
  rw [schrodingerEvolution_matrix_entry, opNorm_expOpL1ToLinfty_eq_iSup]
  simpa using le_ciSup (bddAbove_oscInt W t) (0 : ℤ)

/-! ### 6. Spectral measure and absolute continuity bridge -/

/-- Scalar spectral measure of `H_w` at `δ₀ = lp.single 2 0 1`. -/
@[nolint defsWithUnderscore]
def spectralMeasure (W : CrystalWeights) : Measure ℝ :=
  ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).diag (lp.single 2 (0 : ℤ) (1 : ℂ))
/-- Definitional unfolding of `spectralMeasure`. -/
theorem spectralMeasure_def (W : CrystalWeights) : spectralMeasure W =
    ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).diag
      (lp.single 2 (0 : ℤ) (1 : ℂ)) := by rw [spectralMeasure]
private lemma integrable_exp_mul_I (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by rw [show (t : ℂ) *
    (x : ℂ) * Complex.I = Complex.I * (((t * x : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal])
/-- Characteristic function of `spectralMeasure W` at `-t` equals `⟪δ₀, e^{-i t H_w} δ₀⟫`. -/
theorem charFun_spectralMeasure_neg (W : CrystalWeights) (t : ℝ) :
    MeasureTheory.charFun (spectralMeasure W) (-t) = inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ))
      (schrodingerEvolution W t (lp.single 2 (0 : ℤ) (1 : ℂ))) := by
  let T := crystalOp W; have hT := isSelfAdjoint_crystalOp W; have ha := hT.isStarNormal
  let δ₀ : ℓ² := lp.single 2 (0 : ℤ) (1 : ℂ)
  let g : C(spectrum ℂ T, ℂ) := -(Complex.I * (t : ℂ)) • ((ContinuousMap.id ℂ).restrict _)
  have hcfc : cfcHom ha (NormedSpace.exp g) = schrodingerEvolution W t := by
    rw [NormedSpace.map_exp (cfcHom ha) (cfcHom_continuous ha) g, show cfcHom ha g =
      -(Complex.I * (t : ℂ)) • T from by simp only [g, map_smul, cfcHom_id (R := ℂ) (a := T) ha],
      schrodingerEvolution_def]
  have hinner : inner ℂ δ₀ (schrodingerEvolution W t δ₀) = ∫ z : spectrum ℂ T,
      Complex.exp (-(Complex.I * (t : ℂ) * (z : ℂ))) ∂(T.diagMeasure δ₀) := by
    rw [← hcfc, ← T.integral_diagMeasure_eq_inner_cfcHom δ₀ (NormedSpace.exp g)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      rw [NormedSpace.exp_continuousMap_eq g]; simp [g, Complex.exp_eq_exp_ℂ])
  have hmeas : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [hinner, MeasureTheory.charFun_apply_real, spectralMeasure_def,
    ContinuousLinearMap.realSpectralPVM_diag T hT δ₀, MeasureTheory.integral_map
      hmeas.aemeasurable (integrable_exp_mul_I _ (-t)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  conv_rhs => rw [hT.mem_spectrum_eq_re z.2]
  congr 1; push_cast; ring
/-- `spectralMeasure W` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_spectralMeasure (W : CrystalWeights) :
    IsProbabilityMeasure (spectralMeasure W) := ⟨by rw [spectralMeasure_def,
  TauCeti.ProjValMeasure.diag_univ, ← eNorm_norm, lp.norm_single (by norm_num), norm_one,
  eNorm_one, one_pow]⟩
/-- `spectralMeasure W` is the pushforward of Lebesgue measure on `[0, 1]` under `floquetFun W`. -/
theorem spectralMeasure_eq_map (W : CrystalWeights) :
    spectralMeasure W = (volume.restrict (Set.Icc (0 : ℝ) 1)).map (floquetFun W) := by
  have := isProbabilityMeasure_spectralMeasure W
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Icc]⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hc := charFun_spectralMeasure_neg W (-t); rw [neg_neg] at hc
  rw [hc, schrodingerEvolution_matrix_entry, intervalIntegral.integral_of_le zero_le_one]
  simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    Complex.ofReal_neg, ← integral_Icc_eq_integral_Ioc, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (floquetFun_continuous W).measurable.aemeasurable
      (integrable_exp_mul_I _ t).aestronglyMeasurable]
  exact setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by congr 1; ring
/-- `spectralMeasure W` is compactly supported (contained in `[-W.l1Norm, W.l1Norm]`). -/
theorem isCompact_support_spectralMeasure (W : CrystalWeights) :
    IsCompact (spectralMeasure W).support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support <|
    Measure.support_subset_of_isClosed isClosed_Icc <| by rw [mem_ae_iff, spectralMeasure_eq_map,
      Measure.map_apply (floquetFun_continuous W).measurable measurableSet_Icc.compl,
      show (floquetFun W) ⁻¹' (Set.Icc (-W.l1Norm) W.l1Norm)ᶜ = ∅ by
        ext θ; simp [abs_le.mp (abs_floquetFun_le W θ)],
      Measure.restrict_apply MeasurableSet.empty, Set.empty_inter, measure_empty]
private lemma diag_single_eq_spectralMeasure (W : CrystalWeights) (k : ℤ) :
    ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).diag (lp.single 2 k (1 : ℂ)) =
      spectralMeasure W := by
  let T := crystalOp W; have hT := isSelfAdjoint_crystalOp W; have ha := hT.isStarNormal
  let P := T.realSpectralPVM hT; let Sk := (shiftLinearIsometry (-k)).toContinuousLinearMap
  let δ₀ : ℓ² := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hSk_single : Sk δ₀ = lp.single 2 k (1 : ℂ) := by
    ext m; change lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) (m + (-k)) = _
    by_cases hm : m = k <;> simp [lp.single_apply, hm, show m + (-k) = 0 ↔ m = k by omega]
  have hcomm_T : Commute Sk T := by
    change (ContinuousLinearMap.compL ℂ _ _ _ Sk) (crystalOp W) =
      ((ContinuousLinearMap.compL ℂ _ _ _).flip Sk) (crystalOp W)
    rw [crystalOp, (ContinuousLinearMap.compL ℂ _ _ _ Sk).map_tsum (crystal_op_summable W),
      ((ContinuousLinearMap.compL ℂ _ _ _).flip Sk).map_tsum (crystal_op_summable W)]
    exact tsum_congr fun j ↦ by
      simp only [map_smul, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
      congr 1; ext u n; exact congrArg u (add_right_comm n (-k) j)
  ext B hB; rw [← P.enorm_sq_proj_apply B hB (lp.single 2 k (1 : ℂ)), ← hSk_single,
    spectralMeasure_def, ← P.enorm_sq_proj_apply B hB δ₀]
  have hp := (T.forall_commute_spectralPVM_proj_iff Sk).mpr hcomm_T
    ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' B)
    ((Complex.continuous_re.measurable.comp measurable_subtype_coe) hB)
  rw [show P.proj B hB (Sk δ₀) = Sk (P.proj B hB δ₀) by
    dsimp only [P]; rw [ContinuousLinearMap.realSpectralPVM_proj T hT B hB]
    exact DFunLike.congr_fun hp.symm δ₀]
  exact congrArg (· ^ 2) (LinearIsometry.eNorm_map (shiftLinearIsometry (-k)) _)
private lemma cyclic_single_set (W : CrystalWeights) :
    (Submodule.span ℂ {w : ℓ² | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : ℓ²),
      v ∈ Set.range (fun k : ℤ ↦ lp.single 2 k (1 : ℂ)) ∧
      w = ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).proj B hB v}
      ).topologicalClosure = ⊤ := by
  let P := (crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)
  rw [eq_top_iff]; refine fun u _ ↦ (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((lp.hasSum_single (E := fun _ : ℤ ↦ ℂ) ENNReal.ofNat_ne_top u).congr_fun fun k ↦ by
      rw [← lp.single_smul, smul_eq_mul, mul_one])
    (Filter.Eventually.of_forall fun _ ↦ Submodule.le_topologicalClosure _ (Submodule.sum_mem _
      fun k _ ↦ Submodule.smul_mem _ (u k) (Submodule.subset_span ⟨Set.univ, MeasurableSet.univ,
        lp.single 2 k (1 : ℂ), ⟨k, rfl⟩, by simp⟩)))
/-- If `spectralMeasure W` is absolutely continuous on `U`, then the PVM of `crystalOp W` is
purely absolutely continuous on `U`. -/
theorem isPurelyAbsolutelyContinuousOn_of_spectralMeasure_ac (W : CrystalWeights) {U : Set ℝ}
    (hU : MeasurableSet U) (hac : (spectralMeasure W).restrict U ≪ volume) :
    ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).IsPurelyAbsolutelyContinuousOn U
      := by
  rw [TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff_forall_mem _ (cyclic_single_set W)
    hU]; rintro _ ⟨k, rfl⟩; rw [diag_single_eq_spectralMeasure W k]; exact hac
/-- If `spectralMeasure W` has no atoms, then `crystalOp W` has trivial pure-point subspace. -/
theorem purePointSubspace_eq_bot_of_spectralMeasure_null (W : CrystalWeights)
    (hnull : ∀ y : ℝ, spectralMeasure W {y} = 0) :
    ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).purePointSubspace = ⊥ := by
  let P := (crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)
  change P.purePointSubspace = ⊥; rw [P.purePointSubspace_eq_topologicalClosure_iSup_range]
  simp [fun y ↦ (P.proj_eq_zero_iff_forall_mem_diag_eq_zero (cyclic_single_set W)
    (measurableSet_singleton y)).mpr (by rintro _ ⟨k, rfl⟩; exact
      (diag_single_eq_spectralMeasure W k).symm ▸ hnull y)]
/-- If `floquetFun W` hits `(u, v)` on `[0, 1]`, then `spectralMeasure W (Ioo u v) > 0`. -/
theorem spectralMeasure_pos_of_mem_range_open (W : CrystalWeights) {u v : ℝ} (_huv : u < v)
    (hne : ∃ θ ∈ Set.Icc (0 : ℝ) 1, floquetFun W θ ∈ Set.Ioo u v) :
    0 < spectralMeasure W (Set.Ioo u v) := by
  obtain ⟨θ₀, hθ₀Icc, hθ₀Ioo⟩ := hne; let U : Set ℝ := (floquetFun W) ⁻¹' Set.Ioo u v
  have hUo : IsOpen U := isOpen_Ioo.preimage (floquetFun_continuous W)
  rw [spectralMeasure_eq_map, Measure.map_apply (floquetFun_continuous W).measurable
    measurableSet_Ioo, Measure.restrict_apply ((floquetFun_continuous W).measurable
      measurableSet_Ioo)]
  exact lt_of_lt_of_le ((hUo.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp
    (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1) ▸ hθ₀Icc) U hUo hθ₀Ioo))
    (measure_mono fun x ⟨hxU, hxIoo⟩ ↦ ⟨hxU, Set.Ioo_subset_Icc_self hxIoo⟩)

end Papers.arxiv_2608_27326
