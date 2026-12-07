module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AdS₃ Primary Spectrum, Virasoro Modular S-Matrix, and BTZ Thermodynamics

Formalization of Sections 5.1 and 5.2 (`Multiverse instantons in AdS_3`) of `arXiv:2608.02743v2`
(`erratic_draft_revised.tex`):

* **Section 5.1**: CFT₂ primary partition function via Dedekind `η`, integer partition generating
  function and descendant convolution, Liouville parameterization, Virasoro characters, exact
  Gaussian modular `S`-transformation on the imaginary axis, vacuum modular `S`-matrix, and
  large-`c` Cardy thermodynamics and light-operator suppression.
* **Section 5.2**: Model-independent high-spin regime (`\tilde\beta_L → ∞`), three sub-regimes
  `(i)–(iii)` for `E_R`, energy-spin Jacobian `1 / (8 P \bar P)`, near-extremal BTZ black hole
  thermodynamics matching Cardy entropy and chiral temperatures, and the Case-1 erratum disproof
  and sharp repair for sub-regime `(iii)` and `M_3(J)`.

## Source correspondence

* `erratic_draft_revised.tex`: Sec. 5.1, Sec. 5.2.
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes (Case 1 — repairable discrepancy)

* In `\label{kkk3}` (`erratic_draft_revised.tex:2950`), the large-`c` sub-regime `(iii)`
  asymptotic of `S_1(\bar P) = 4 √2 sinh(2π b \bar P) sinh(2π b⁻¹ \bar P)` at
  `E_R = ℰ_R / c` is printed as `(8π √(3 ℰ_R) / c) sinh(2π √(ℰ_R / 6))`, and in `\label{fdos}`
  (lines 2978, 2984) the corresponding prefactor is set to `M_3(J) = M_2(J)`. Because
  `4 √2 · 2π √(6 ℰ_R) / c = 8π √(12 ℰ_R) / c = 16π √(3 ℰ_R) / c`, the exact leading asymptotic
  is strictly twice the printed expression, giving `M_3(J) = 2 M_2(J)` and restoring exact
  overlap matching with sub-regime `(ii)` as `ℰ_R → ∞`. Formalized in `eq_5_20_erratum` and
  `eq_5_20_repair`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set Asymptotics
open scoped Topology Real PowerSeries PowerSeries.WithPiTopology

/-! ### Private Algebraic and Analytic Helpers -/

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_two_mul_six (x : ℝ) :
    Real.sqrt 2 * Real.sqrt (6 * x) = 2 * Real.sqrt (3 * x) := by
  rw [← Real.sqrt_mul (by norm_num), show 2 * (6 * x) = 4 * (3 * x) by ring,
    Real.sqrt_mul (by norm_num), sqrt_four_eq_two]

private lemma sqrt_six_div_c_mul_inv {c : ℝ} (hc : 0 < c) :
    Real.sqrt (6 / c) * Real.sqrt (c / 6) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show 6 / c * (c / 6) = 1 by field_simp [hc.ne'],
    Real.sqrt_one]

private lemma sqrt_c_div_six_mul_sqrt {c : ℝ} (E : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (c / 6) * Real.sqrt E = Real.sqrt (c * E / 6) := by
  rw [← Real.sqrt_mul (by positivity)]; congr 1; ring

private lemma sqrt_six_div_c_mul_sqrt {c : ℝ} (E : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (6 / c) * Real.sqrt E = Real.sqrt (6 * E / c) := by
  rw [← Real.sqrt_mul (by positivity)]; congr 1; ring

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

private lemma sinh_eq_exp_mul_one_sub (x : ℝ) :
    Real.sinh x = Real.exp x * (1 - Real.exp (-(2 * x))) / 2 := by
  rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show x + -(2 * x) = -x by ring]

private lemma cosh_eq_exp_mul_one_add (x : ℝ) :
    Real.cosh x = Real.exp x * (1 + Real.exp (-(2 * x))) / 2 := by
  rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show x + -(2 * x) = -x by ring]

private lemma exp_neg_sq_mul_cosh (a b x : ℝ) :
    Real.exp (-a * x ^ 2) * Real.cosh (b * x) =
      (Real.exp (-a * x ^ 2 + b * x) + Real.exp (-a * x ^ 2 + (-b) * x)) / 2 := by
  rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; congr 3; ring

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦ (le_max_left b 0).trans <|
    (Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx)⟩

private lemma tendsto_sinh_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2) 1 0 := by
    convert ((Real.hasDerivAt_exp 0).sub
      (by simpa using (hasDerivAt_neg (0 : ℝ)).exp)).div_const (2 : ℝ) using 1; norm_num
  have hd : HasDerivAt Real.sinh 1 0 := h1.congr_of_eventuallyEq (Eventually.of_forall Real.sinh_eq)
  simpa [Real.sinh_zero, div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma tendsto_one_sub_exp_neg {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun c : ℝ ↦ 1 - Real.exp (-f c)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hf))

/-! ### Section 5.1: Primary Partition Function and Descendant Convolution -/

section PrimaryPartitionAndConvolution

/-- Primary partition function `Z_prim(τ, τ̄) = η(τ) η(-τ̄) Z(τ, τ̄)` obtained by quotienting out
holomorphic and antiholomorphic Virasoro descendants via the Dedekind eta function. -/
noncomputable def cft2PrimaryPartition (Z : ℂ → ℂ → ℂ) (τ τbar : ℂ) : ℂ :=
  ModularForm.eta τ * ModularForm.eta (-τbar) * Z τ τbar
theorem cft2PrimaryPartition_def (Z : ℂ → ℂ → ℂ) : cft2PrimaryPartition Z =
    fun τ τbar ↦ ModularForm.eta τ * ModularForm.eta (-τbar) * Z τ τbar := by rfl
@[simp] theorem cft2PrimaryPartition_apply (Z : ℂ → ℂ → ℂ) (τ τbar : ℂ) :
    cft2PrimaryPartition Z τ τbar = ModularForm.eta τ * ModularForm.eta (-τbar) * Z τ τbar := by
  rfl

/-- Recovering the full torus partition function from the primary partition function on the
product of upper and lower half-planes. -/
theorem cft2Partition_eq_div_eta (Z : ℂ → ℂ → ℂ) {τ τbar : ℂ}
    (hτ : τ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hτbar : -τbar ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Z τ τbar = cft2PrimaryPartition Z τ τbar / (ModularForm.eta τ * ModularForm.eta (-τbar)) := by
  simp only [cft2PrimaryPartition_apply]
  field_simp [ModularForm.eta_ne_zero hτ, ModularForm.eta_ne_zero hτbar]

/-- The formal integer partition generating series `∑ p(n) X^n` equals the infinite product
`∏ (1 - X^(i+1))⁻¹` as a formal power series, and its `n`-th coefficient is `p(n)`. -/
theorem cft2PartitionGenFun_hasProd (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalSemiring R] :
    HasProd (fun i : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j))
      (Nat.Partition.partitionSeries R) ∧
      ∀ n : ℕ, (Nat.Partition.partitionSeries R).coeff n = (Fintype.card n.Partition : R) :=
  ⟨Nat.Partition.hasProd_partitionSeries R, Nat.Partition.coeff_partitionSeries R⟩

/-- Analytic non-vanishing and convergence of the Euler denominator `∏ (1 - q^(n+1))` on the
open unit disk `‖q‖ < 1`. -/
theorem cft2EulerProduct_converges_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1)) ∧ (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 :=
  ⟨by simpa using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ),
    TauCeti.tprod_one_sub_pow_ne_zero hq⟩

/-- Full density of states obtained from a primary density of states by convolving with integer
partition multiplicities `p(n) p(n̄)` for holomorphic and antiholomorphic Virasoro descendants. -/
noncomputable def cft2FullDOSConv (ρ_prim : ℝ → ℝ → ℝ) (h hbar : ℝ) : ℝ :=
  ∑' n : ℕ, ∑' nbar : ℕ, (Fintype.card n.Partition : ℝ) *
    (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar)
theorem cft2FullDOSConv_def (ρ_prim : ℝ → ℝ → ℝ) : cft2FullDOSConv ρ_prim = fun h hbar ↦
    ∑' n : ℕ, ∑' nbar : ℕ, (Fintype.card n.Partition : ℝ) *
      (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar) := by rfl
@[simp] theorem cft2FullDOSConv_apply (ρ_prim : ℝ → ℝ → ℝ) (h hbar : ℝ) :
    cft2FullDOSConv ρ_prim h hbar = ∑' n : ℕ, ∑' nbar : ℕ, (Fintype.card n.Partition : ℝ) *
      (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar) := by rfl

/-- If the primary density of states vanishes for negative weights, then the convolved full
density of states vanishes whenever `h < 0` or `h̄ < 0`. -/
theorem cft2FullDOSConv_eq_zero_of_neg {ρ_prim : ℝ → ℝ → ℝ}
    (hsupp : ∀ x y, x < 0 ∨ y < 0 → ρ_prim x y = 0) {h hbar : ℝ} (hneg : h < 0 ∨ hbar < 0) :
    cft2FullDOSConv ρ_prim h hbar = 0 := by
  have ht (n nbar : ℕ) : ρ_prim (h - n) (hbar - nbar) = 0 := hsupp _ _ <| hneg.imp
    (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) nbar])
  simp only [cft2FullDOSConv_apply, ht, mul_zero, tsum_zero]

/-- When the primary density of states is supported on `[0, ∞)²`, the descendant convolution
reduces to a finite double sum over `0 ≤ n ≤ ⌊h⌋₊` and `0 ≤ n̄ ≤ ⌊h̄⌋₊`. -/
theorem cft2FullDOSConv_eq_finset_sum {ρ_prim : ℝ → ℝ → ℝ}
    (hsupp : ∀ x y, x < 0 ∨ y < 0 → ρ_prim x y = 0) (h hbar : ℝ) :
    cft2FullDOSConv ρ_prim h hbar =
      ∑ n ∈ Finset.range (⌊h⌋₊ + 1), ∑ nbar ∈ Finset.range (⌊hbar⌋₊ + 1),
        (Fintype.card n.Partition : ℝ) * (Fintype.card nbar.Partition : ℝ) *
          ρ_prim (h - n) (hbar - nbar) := by
  have hlt {x : ℝ} {k : ℕ} (hk : k ∉ Finset.range (⌊x⌋₊ + 1)) : x - k < 0 := by
    have : (⌊x⌋₊ + 1 : ℝ) ≤ k := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)
    linarith [Nat.lt_floor_add_one x]
  rw [cft2FullDOSConv_apply]
  have hinner (n : ℕ) : (∑' nbar : ℕ, (Fintype.card n.Partition : ℝ) *
      (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar)) =
      ∑ nbar ∈ Finset.range (⌊hbar⌋₊ + 1), (Fintype.card n.Partition : ℝ) *
        (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar) :=
    tsum_eq_sum fun nbar hnbar ↦ by rw [hsupp _ _ (Or.inr (hlt hnbar)), mul_zero]
  simp_rw [hinner]
  exact tsum_eq_sum fun n hn ↦ Finset.sum_eq_zero fun nbar _ ↦ by
    rw [hsupp _ _ (Or.inl (hlt hn)), mul_zero]

private lemma finset_double_sum_ge_and_pos {f : ℕ → ℕ → ℝ} {N M : ℕ}
    (hf : ∀ i j, 0 ≤ f i j) :
    f 0 0 ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (M + 1), f i j ∧
      ∀ i ≤ N, ∀ j ≤ M, 0 < f i j →
        0 < ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (M + 1), f a b :=
  ⟨(Finset.single_le_sum (fun b _ ↦ hf 0 b) (Finset.mem_range.mpr (Nat.succ_pos _))).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b)
        (Finset.mem_range.mpr (Nat.succ_pos _))),
   fun i hi _ hj hij ↦ lt_of_lt_of_le hij
      ((Finset.single_le_sum (fun b _ ↦ hf i b)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))⟩

/-- For a nonnegative primary density of states supported on `[0, ∞)²`, the full density of
states dominates the primary density at every `(h, h̄)`, and strictly exceeds zero whenever any
shifted descendant term `ρ_prim(h - n, h̄ - n̄)` is positive (washing out primary zeros). -/
theorem cft2FullDOSConv_ge_primary_and_washout {ρ_prim : ℝ → ℝ → ℝ}
    (hsupp : ∀ x y, x < 0 ∨ y < 0 → ρ_prim x y = 0)
    (hnonneg : ∀ x y, 0 ≤ ρ_prim x y) (h hbar : ℝ) :
    ρ_prim h hbar ≤ cft2FullDOSConv ρ_prim h hbar ∧
      ((∃ n nbar : ℕ, 0 < ρ_prim (h - n) (hbar - nbar)) →
        0 < cft2FullDOSConv ρ_prim h hbar) := by
  rw [cft2FullDOSConv_eq_finset_sum hsupp h hbar]
  obtain ⟨h0, hpos_sum⟩ := finset_double_sum_ge_and_pos (N := ⌊h⌋₊) (M := ⌊hbar⌋₊)
    (f := fun n nbar ↦ (Fintype.card n.Partition : ℝ) *
      (Fintype.card nbar.Partition : ℝ) * ρ_prim (h - n) (hbar - nbar))
    (fun n nbar ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hnonneg _ _))
  refine ⟨?_, ?_⟩
  · have hcard0 : Fintype.card (0 : ℕ).Partition = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 0, fun p ↦ Subsingleton.elim p _⟩
    rwa [hcard0, Nat.cast_one, one_mul, one_mul, Nat.cast_zero, sub_zero, sub_zero] at h0
  · rintro ⟨n, nbar, hpos⟩
    have hn_le : (n : ℝ) ≤ h := by
      by_contra hgt; push Not at hgt; linarith [hsupp (h - n) (hbar - nbar) (Or.inl (by linarith))]
    have hnb_le : (nbar : ℝ) ≤ hbar := by
      by_contra hgt; push Not at hgt; linarith [hsupp (h - n) (hbar - nbar) (Or.inr (by linarith))]
    have hcard (k : ℕ) : (0 : ℝ) < Fintype.card k.Partition :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete k⟩)
    exact hpos_sum n (Nat.le_floor hn_le) nbar (Nat.le_floor hnb_le)
      (mul_pos (mul_pos (hcard n) (hcard nbar)) hpos)

end PrimaryPartitionAndConvolution

/-! ### Section 5.1 (cont.): Liouville Parameterization and Virasoro Modular S-Matrix -/

section LiouvilleAndVirasoroS

/-- Liouville background charge `Q = √((c - 1) / 6)` satisfying `c = 1 + 6 Q²`. -/
noncomputable def liouvilleQ (c : ℝ) : ℝ := Real.sqrt ((c - 1) / 6)
theorem liouvilleQ_def : liouvilleQ = fun c ↦ Real.sqrt ((c - 1) / 6) := by rfl
@[simp] theorem liouvilleQ_apply (c : ℝ) : liouvilleQ c = Real.sqrt ((c - 1) / 6) := by rfl

/-- Liouville coupling parameter `b = (Q - √(Q² - 4)) / 2` in `(0, 1]` for `c ≥ 25`. -/
noncomputable def liouvilleB (c : ℝ) : ℝ := (liouvilleQ c - Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2
theorem liouvilleB_def :
    liouvilleB = fun c ↦ (liouvilleQ c - Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2 := by rfl
@[simp] theorem liouvilleB_apply (c : ℝ) :
    liouvilleB c = (liouvilleQ c - Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2 := by rfl

/-- Dual Liouville parameter `Q̃ = b⁻¹ - b`. -/
noncomputable def liouvilleQtilde (b : ℝ) : ℝ := b⁻¹ - b
theorem liouvilleQtilde_def : liouvilleQtilde = fun b ↦ b⁻¹ - b := by rfl
@[simp] theorem liouvilleQtilde_apply (b : ℝ) : liouvilleQtilde b = b⁻¹ - b := by rfl

/-- Central charge identity `1 + 6 Q² = c` for `c ≥ 1`. -/
theorem one_add_six_mul_liouvilleQ_sq {c : ℝ} (hc : 1 ≤ c) : 1 + 6 * (liouvilleQ c) ^ 2 = c := by
  rw [liouvilleQ_apply, Real.sq_sqrt (by linarith)]; ring

/-- For `c ≥ 25`, the Liouville background charge satisfies `Q ≥ 2`. -/
theorem liouvilleQ_ge_two {c : ℝ} (hc : 25 ≤ c) : 2 ≤ liouvilleQ c := by
  rw [liouvilleQ_apply]; exact sqrt_four_eq_two.symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- For `c ≥ 1`, `Q² - 4 = (c - 25) / 6`. -/
theorem liouvilleQ_sq_sub_four {c : ℝ} (hc : 1 ≤ c) : (liouvilleQ c) ^ 2 - 4 = (c - 25) / 6 := by
  rw [liouvilleQ_apply, Real.sq_sqrt (by linarith)]; ring

/-- For `c ≥ 25`, the Liouville parameter `b` is strictly positive. -/
theorem liouvilleB_pos {c : ℝ} (hc : 25 ≤ c) : 0 < liouvilleB c := by
  have hQ := liouvilleQ_ge_two hc
  rw [liouvilleB_apply]; linarith [(Real.sqrt_lt' (by linarith)).mpr (by linarith :
    (liouvilleQ c) ^ 2 - 4 < (liouvilleQ c) ^ 2)]

/-- For `c ≥ 25`, `b ≤ 1`. -/
theorem liouvilleB_le_one {c : ℝ} (hc : 25 ≤ c) : liouvilleB c ≤ 1 := by
  have hQ := liouvilleQ_ge_two hc
  rw [liouvilleB_apply]; linarith [Real.le_sqrt (by linarith) (by nlinarith) |>.mpr (by nlinarith :
    (liouvilleQ c - 2) ^ 2 ≤ (liouvilleQ c) ^ 2 - 4)]

/-- For `c ≥ 25`, `b⁻¹ = (Q + √(Q² - 4)) / 2`. -/
theorem liouvilleB_inv_eq {c : ℝ} (hc : 25 ≤ c) :
    (liouvilleB c)⁻¹ = (liouvilleQ c + Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2 := by
  have hsq_nn : 0 ≤ (liouvilleQ c) ^ 2 - 4 := by rw [liouvilleQ_sq_sub_four (by linarith)]; linarith
  refine inv_eq_of_mul_eq_one_right ?_
  rw [liouvilleB_apply, show ((liouvilleQ c - Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2) *
      ((liouvilleQ c + Real.sqrt ((liouvilleQ c) ^ 2 - 4)) / 2) =
      ((liouvilleQ c) ^ 2 - (Real.sqrt ((liouvilleQ c) ^ 2 - 4)) ^ 2) / 4 by ring,
    Real.sq_sqrt hsq_nn]; ring

/-- For `c ≥ 25`, `b + b⁻¹ = Q`. -/
theorem liouvilleB_add_inv {c : ℝ} (hc : 25 ≤ c) :
    liouvilleB c + (liouvilleB c)⁻¹ = liouvilleQ c := by
  rw [liouvilleB_inv_eq hc, liouvilleB_apply]; ring

/-- For `c ≥ 25`, `Q̃ = b⁻¹ - b = √((c - 25) / 6)`. -/
theorem liouvilleQtilde_liouvilleB {c : ℝ} (hc : 25 ≤ c) :
    liouvilleQtilde (liouvilleB c) = Real.sqrt ((c - 25) / 6) := by
  rw [liouvilleQtilde_apply, liouvilleB_inv_eq hc, liouvilleB_apply,
    liouvilleQ_sq_sub_four (by linarith)]; ring

/-- Non-degenerate Virasoro character `χ_P(τ) = exp(2π i τ P²) / η(τ)` on the upper half-plane. -/
noncomputable def virasoroCharacter (P : ℂ) (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ)
theorem virasoroCharacter_def (P : ℂ) : virasoroCharacter P = fun τ : UpperHalfPlane ↦
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ) := by rfl
@[simp] theorem virasoroCharacter_apply (P : ℂ) (τ : UpperHalfPlane) : virasoroCharacter P τ =
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * P ^ 2) / ModularForm.eta (τ : ℂ) := by rfl

/-- Virasoro modular `S`-matrix kernel `S_{P', i p₀} = 2 √2 cosh(4π p₀ P')` for a light primary
of imaginary Liouville momentum `P = i p₀`. -/
noncomputable def virasoroSMatrixLight (P' p₀ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P')
theorem virasoroSMatrixLight_def : virasoroSMatrixLight = fun P' p₀ ↦
    2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P') := by rfl
@[simp] theorem virasoroSMatrixLight_apply (P' p₀ : ℝ) : virasoroSMatrixLight P' p₀ =
    2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P') := by rfl

/-- Virasoro vacuum modular `S`-matrix `S_1(P') = 4 √2 sinh(2π b P') sinh(2π b⁻¹ P')`. -/
noncomputable def virasoroSMatrixId (b P' : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.sinh (2 * Real.pi * b * P') * Real.sinh (2 * Real.pi * b⁻¹ * P')
theorem virasoroSMatrixId_def : virasoroSMatrixId = fun b P' ↦
    4 * Real.sqrt 2 * Real.sinh (2 * Real.pi * b * P') * Real.sinh (2 * Real.pi * b⁻¹ * P') := by
  rfl
@[simp] theorem virasoroSMatrixId_apply (b P' : ℝ) : virasoroSMatrixId b P' =
    4 * Real.sqrt 2 * Real.sinh (2 * Real.pi * b * P') * Real.sinh (2 * Real.pi * b⁻¹ * P') := by
  rfl

/-- Exact hyperbolic identity expressing the vacuum modular `S`-matrix as the difference of two
non-degenerate light-primary kernels at `Q / 2 = (b + b⁻¹) / 2` and `Q̃ / 2 = (b⁻¹ - b) / 2`. -/
theorem virasoroSMatrixId_eq_sub (b P' : ℝ) :
    virasoroSMatrixLight P' ((b + b⁻¹) / 2) - virasoroSMatrixLight P' (liouvilleQtilde b / 2) =
      virasoroSMatrixId b P' := by
  simp only [virasoroSMatrixLight_apply, virasoroSMatrixId_apply, liouvilleQtilde_apply]
  rw [show 4 * Real.pi * ((b + b⁻¹) / 2) * P' = 2 * Real.pi * b⁻¹ * P' + 2 * Real.pi * b * P' by
        ring,
    show 4 * Real.pi * ((b⁻¹ - b) / 2) * P' = 2 * Real.pi * b⁻¹ * P' - 2 * Real.pi * b * P' by
        ring,
    Real.cosh_add, Real.cosh_sub]; ring

/-- Vacuum modular `S`-matrix difference specialized to the Liouville coupling `b(c)`
for `c ≥ 25`. -/
theorem virasoroSMatrixId_liouvilleB_eq_sub {c : ℝ} (hc : 25 ≤ c) (P' : ℝ) :
    virasoroSMatrixLight P' (liouvilleQ c / 2) -
        virasoroSMatrixLight P' (liouvilleQtilde (liouvilleB c) / 2) =
      virasoroSMatrixId (liouvilleB c) P' := by
  rw [← liouvilleB_add_inv hc]; exact virasoroSMatrixId_eq_sub (liouvilleB c) P'

private lemma complex_sqrt_I_mul_ofReal {y : ℝ} (hy : 0 < y) :
    Complex.sqrt (Complex.I * (y : ℂ)) = Complex.sqrt Complex.I * (Real.sqrt y : ℂ) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [_root_.sqrt_eq_exp (mul_ne_zero Complex.I_ne_zero hy_ne),
    _root_.sqrt_eq_exp Complex.I_ne_zero, Complex.log_mul Complex.I_ne_zero hy_ne (by
      simp only [Complex.arg_I, Complex.arg_ofReal_of_nonneg hy.le, add_zero]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩),
    add_div, Complex.exp_add]
  congr 1; rw [← Complex.ofReal_log hy.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp]; congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf

private lemma eta_I_mul_inv {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * (y⁻¹ : ℝ)) =
      (Real.sqrt y : ℂ) * ModularForm.eta (Complex.I * (y : ℂ)) := by
  have hcomp := ModularForm.eta_comp_eq_csqrt_I_inv (show Complex.I * (y : ℂ) ∈
    UpperHalfPlane.upperHalfPlaneSet by simp [UpperHalfPlane.upperHalfPlaneSet, hy])
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hdiv : (-1 : ℂ) / (Complex.I * (y : ℂ)) = Complex.I * (y⁻¹ : ℝ) := by
    push_cast; field_simp [Complex.I_ne_zero, hyc]; rw [Complex.I_sq]
  have hsqrtI : Complex.sqrt Complex.I ≠ 0 := by
    rw [_root_.sqrt_eq_exp Complex.I_ne_zero]; exact Complex.exp_ne_zero _
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hcomp
  rw [hdiv] at hcomp; rw [hcomp, complex_sqrt_I_mul_ofReal hy]; field_simp [hsqrtI]

private lemma exp_neg_mul_sq_add_shift {a b x : ℝ} (ha : a ≠ 0) :
    Real.exp (-a * x ^ 2 + b * x) =
      Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp [ha]; ring

private lemma integrable_exp_neg_mul_sq_add {a b : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + b * x)) := by
  simp_rw [exp_neg_mul_sq_add_shift ha.ne']
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul _

private lemma integrable_exp_neg_mul_sq_mul_cosh {a b : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * Real.cosh (b * x)) := by
  simp_rw [exp_neg_sq_mul_cosh]
  exact ((integrable_exp_neg_mul_sq_add ha).add (integrable_exp_neg_mul_sq_add ha)).div_const 2

private lemma integrableOn_exp_neg_mul_sq_mul_cosh {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun P' : ℝ ↦ Real.exp (-a * P' ^ 2) *
      (2 * Real.sqrt 2 * Real.cosh (b * P'))) (Ioi (0 : ℝ)) :=
  (((integrable_exp_neg_mul_sq_mul_cosh (b := b) ha).const_mul (2 * Real.sqrt 2)).congr
    (Eventually.of_forall fun _ ↦ by ring)).integrableOn

private lemma integral_exp_neg_mul_sq_mul_cosh {a b : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * (2 * Real.sqrt 2 * Real.cosh (b * x)) =
      Real.sqrt 2 * Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hsplit : ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cosh (b * x) =
      2 * ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Real.cosh (b * x) := by
    have h1 := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (integrable_exp_neg_mul_sq_mul_cosh (b := b) ha)
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ Real.exp (-a * x ^ 2) * Real.cosh (b * x))
    simp only [neg_zero, neg_sq, mul_neg, Real.cosh_neg] at hneg
    rw [compl_Ioi, ← hneg] at h1; linarith
  have hadd (c : ℝ) : ∫ x : ℝ, Real.exp (-a * x ^ 2 + c * x) =
      Real.exp (c ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := by
    simp_rw [exp_neg_mul_sq_add_shift ha.ne']
    rw [integral_const_mul,
      integral_sub_right_eq_self (f := fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (c / (2 * a)),
      integral_gaussian]
  have hfull : ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cosh (b * x) =
      Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := by
    simp_rw [exp_neg_sq_mul_cosh]
    rw [integral_div, integral_add (integrable_exp_neg_mul_sq_add ha)
      (integrable_exp_neg_mul_sq_add ha), hadd b, hadd (-b), neg_sq b]; ring
  rw [show (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * (2 * Real.sqrt 2 * Real.cosh (b * x))) =
      fun x ↦ (2 * Real.sqrt 2) * (Real.exp (-a * x ^ 2) * Real.cosh (b * x)) from funext fun _ ↦
      by ring, integral_const_mul, hsplit] at *
  have hI : ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Real.cosh (b * x) =
      Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) / 2 := by linarith
  rw [hI]; ring

private lemma virasoroCharacter_mul_sMatrixLight_imag {y : ℝ} (hy : 0 < y) (p₀ P' : ℝ) :
    virasoroCharacter (P' : ℂ) ⟨Complex.I * (y : ℂ), by simp [hy]⟩ *
      (virasoroSMatrixLight P' p₀ : ℂ) = (ModularForm.eta (Complex.I * (y : ℂ)))⁻¹ *
      ((Real.exp (-(2 * Real.pi * y) * P' ^ 2) *
        (2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P')) : ℝ) : ℂ) := by
  simp only [virasoroCharacter_apply, virasoroSMatrixLight_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) * (P' : ℂ) ^ 2 =
      ((-(2 * Real.pi * y) * P' ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * (P' : ℂ) ^ 2 * Complex.I_sq
  rw [hexp, ← Complex.ofReal_exp, div_eq_mul_inv]; push_cast; ring

/-- Exact Gaussian modular `S`-transformation of a light Virasoro character on the imaginary
axis `τ = i y` (`y > 0`):
`∫_0^∞ χ_{P'}(i y) S_{P', i p₀} dP' = χ_{i p₀}(i / y)`. -/
theorem virasoroCharacter_modular_S_imag {y : ℝ} (hy : 0 < y) (p₀ : ℝ) :
    ∫ P' in Ioi (0 : ℝ), virasoroCharacter (P' : ℂ) ⟨Complex.I * (y : ℂ), by simp [hy]⟩ *
        (virasoroSMatrixLight P' p₀ : ℂ) =
      virasoroCharacter (Complex.I * (p₀ : ℂ))
        ⟨Complex.I * ((y⁻¹ : ℝ) : ℂ), by simp [inv_pos.mpr hy]⟩ := by
  have heta_ne : ModularForm.eta (Complex.I * (y : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simp [UpperHalfPlane.upperHalfPlaneSet, hy])
  simp_rw [virasoroCharacter_mul_sMatrixLight_imag hy p₀]
  have hint := integrableOn_exp_neg_mul_sq_mul_cosh (a := 2 * Real.pi * y)
    (b := 4 * Real.pi * p₀) (by positivity)
  rw [integral_const_mul,
    show (∫ P' in Ioi (0 : ℝ), ((Real.exp (-(2 * Real.pi * y) * P' ^ 2) *
        (2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P')) : ℝ) : ℂ)) =
      ((∫ P' in Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * y) * P' ^ 2) *
        (2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P')) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm hint,
    integral_exp_neg_mul_sq_mul_cosh (by positivity)]
  have hsqrt : Real.sqrt 2 * Real.sqrt (Real.pi / (2 * Real.pi * y)) = (Real.sqrt y)⁻¹ := by
    rw [show Real.pi / (2 * Real.pi * y) = (2 * y)⁻¹ by field_simp [Real.pi_ne_zero, hy.ne'],
      Real.sqrt_inv, Real.sqrt_mul (by norm_num)]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [hsqrt, show (4 * Real.pi * p₀) ^ 2 / (4 * (2 * Real.pi * y)) = 2 * Real.pi * p₀ ^ 2 / y by
    field_simp [Real.pi_ne_zero, hy.ne']; ring]
  simp only [virasoroCharacter_apply, eta_I_mul_inv hy]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((y⁻¹ : ℝ) : ℂ)) *
      (Complex.I * (p₀ : ℂ)) ^ 2 = ((2 * Real.pi * p₀ ^ 2 / y : ℝ) : ℂ) by
    push_cast; linear_combination 2 * (Real.pi : ℂ) * (p₀ : ℂ) ^ 2 * (y : ℂ)⁻¹ *
      ((Complex.I * Complex.I - 1) * Complex.I_sq), ← Complex.ofReal_exp]
  push_cast; field_simp [heta_ne, Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hy)]

/-- Exact Gaussian modular `S`-transformation for the Virasoro vacuum character
`χ_1 = χ_{i Q/2} - χ_{i Q̃/2}` on the imaginary axis `τ = i y` (`y > 0`, `c ≥ 25`). -/
theorem virasoroVacuumCharacter_modular_S_imag {c y : ℝ} (hc : 25 ≤ c) (hy : 0 < y) :
    ∫ P' in Ioi (0 : ℝ), virasoroCharacter (P' : ℂ) ⟨Complex.I * (y : ℂ), by simp [hy]⟩ *
        (virasoroSMatrixId (liouvilleB c) P' : ℂ) =
      virasoroCharacter (Complex.I * (liouvilleQ c / 2 : ℝ))
          ⟨Complex.I * ((y⁻¹ : ℝ) : ℂ), by simp [inv_pos.mpr hy]⟩ -
        virasoroCharacter (Complex.I * (liouvilleQtilde (liouvilleB c) / 2 : ℝ))
          ⟨Complex.I * ((y⁻¹ : ℝ) : ℂ), by simp [inv_pos.mpr hy]⟩ := by
  have hint (p₀ : ℝ) : IntegrableOn (fun P' : ℝ ↦
      virasoroCharacter (P' : ℂ) ⟨Complex.I * (y : ℂ), by simp [hy]⟩ *
        (virasoroSMatrixLight P' p₀ : ℂ)) (Ioi (0 : ℝ)) := by
    simp_rw [virasoroCharacter_mul_sMatrixLight_imag hy p₀]
    have hm : IntegrableOn (fun P' : ℝ ↦ ((Real.exp (-(2 * Real.pi * y) * P' ^ 2) *
        (2 * Real.sqrt 2 * Real.cosh (4 * Real.pi * p₀ * P')) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul_sq_mul_cosh (a := 2 * Real.pi * y) (b := 4 * Real.pi * p₀)
        (by positivity)).ofReal
    exact hm.const_mul _
  simp_rw [← virasoroSMatrixId_liouvilleB_eq_sub hc, Complex.ofReal_sub, mul_sub]
  rw [integral_sub (hint _) (hint _), virasoroCharacter_modular_S_imag hy,
    virasoroCharacter_modular_S_imag hy]

end LiouvilleAndVirasoroS

/-! ### Sections 5.1–5.2: Large-`c` Asymptotics, Sub-regimes (i)–(iii), Erratum & Repair -/

section LargeCAsymptotics

/-- Leading left-moving Cardy microcanonical entropy `S_L = 2π √(c E_L / 6)`. -/
noncomputable def cardyEntropyL (c E_L : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (c * E_L / 6)
theorem cardyEntropyL_def :
    cardyEntropyL = fun c E_L ↦ 2 * Real.pi * Real.sqrt (c * E_L / 6) := by rfl
@[simp] theorem cardyEntropyL_apply (c E_L : ℝ) :
    cardyEntropyL c E_L = 2 * Real.pi * Real.sqrt (c * E_L / 6) := by rfl

/-- Left-moving microcanonical inverse temperature `β_L = π √(c / (6 E_L))`. -/
noncomputable def cardyBetaL (c E_L : ℝ) : ℝ := Real.pi * Real.sqrt (c / (6 * E_L))
theorem cardyBetaL_def :
    cardyBetaL = fun c E_L ↦ Real.pi * Real.sqrt (c / (6 * E_L)) := by rfl
@[simp] theorem cardyBetaL_apply (c E_L : ℝ) :
    cardyBetaL c E_L = Real.pi * Real.sqrt (c / (6 * E_L)) := by rfl

/-- Dual chiral inverse temperature `β̃ = 4π √(6 E / c)`. -/
noncomputable def cardyBetaTilde (c E : ℝ) : ℝ := 4 * Real.pi * Real.sqrt (6 * E / c)
theorem cardyBetaTilde_def :
    cardyBetaTilde = fun c E ↦ 4 * Real.pi * Real.sqrt (6 * E / c) := by rfl
@[simp] theorem cardyBetaTilde_apply (c E : ℝ) :
    cardyBetaTilde c E = 4 * Real.pi * Real.sqrt (6 * E / c) := by rfl

/-- Microcanonical thermodynamic identity `∂S_L / ∂E_L = β_L` for `c > 0` and `E_L > 0`. -/
theorem hasDerivAt_cardyEntropyL {c E_L : ℝ} (hc : 0 < c) (hE : 0 < E_L) :
    HasDerivAt (cardyEntropyL c) (cardyBetaL c E_L) E_L := by
  rw [cardyEntropyL_def, cardyBetaL_apply]
  have h1 : HasDerivAt (fun E : ℝ ↦ c * E / 6) (c / 6) E_L := by
    simpa [id_eq] using ((hasDerivAt_id E_L).const_mul c).div_const 6
  convert (h1.sqrt (by positivity)).const_mul (2 * Real.pi) using 1
  have hsq : Real.sqrt (c * E_L / 6) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq_eq : Real.sqrt (c / (6 * E_L)) * Real.sqrt (c * E_L / 6) = c / 6 := by
    rw [← Real.sqrt_mul (by positivity),
      show c / (6 * E_L) * (c * E_L / 6) = (c / 6) ^ 2 by field_simp [hE.ne'],
      Real.sqrt_sq (by positivity)]
  rw [← hsq_eq]; field_simp [hsq]

/-- Duality relation `β̃_L = 4π² / β_L` for `c > 0` and `E_L > 0`. -/
theorem cardyBetaTilde_eq_four_pi_sq_div {c E_L : ℝ} (hc : 0 < c) (hE : 0 < E_L) :
    cardyBetaTilde c E_L = 4 * Real.pi ^ 2 / cardyBetaL c E_L := by
  simp only [cardyBetaTilde_apply, cardyBetaL_apply]
  have hprod : Real.sqrt (6 * E_L / c) * Real.sqrt (c / (6 * E_L)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 6 * E_L / c * (c / (6 * E_L)) = 1 by field_simp [hc.ne', hE.ne'], Real.sqrt_one]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < c / (6 * E_L)), Real.pi_ne_zero]
  nlinarith [hprod]

private lemma sqrt_one_sub_bound {u : ℝ} (hu1 : u ≤ 1 / 2) :
    |Real.sqrt (1 - u) - (1 - u / 2)| ≤ u ^ 2 := by
  have hsq_ge : 1 / 2 ≤ Real.sqrt (1 - u) :=
    (show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]).trans_le
      (Real.sqrt_le_sqrt (by linarith))
  have hdiff : Real.sqrt (1 - u) - (1 - u / 2) =
      -(u ^ 2 / 4) / (Real.sqrt (1 - u) + (1 - u / 2)) := by
    rw [eq_div_iff (by linarith), show (Real.sqrt (1 - u) - (1 - u / 2)) *
        (Real.sqrt (1 - u) + (1 - u / 2)) = (Real.sqrt (1 - u)) ^ 2 - (1 - u / 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith)]; ring
  rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / 4),
    abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

/-- Large-`c` asymptotic expansion of `b(c)⁻¹`:
`b(c)⁻¹ = √(c / 6) - (13 / 12) √(6 / c) + O(c^(-3/2))`. -/
theorem liouvilleB_inv_sub_asymp_isBigO :
    (fun c : ℝ ↦ (liouvilleB c)⁻¹ - (Real.sqrt (c / 6) - (13 / 12) * Real.sqrt (6 / c)))
      =O[atTop] (fun c : ℝ ↦ c ^ (-(3 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨200, eventually_atTop.mpr ⟨50, fun c hc ↦ ?_⟩⟩
  have hc0 : 0 < c := by linarith
  have hQ : liouvilleQ c = Real.sqrt (c / 6) * Real.sqrt (1 - 1 / c) := by
    rw [liouvilleQ_apply, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc0.ne']
  have hS : Real.sqrt ((liouvilleQ c) ^ 2 - 4) = Real.sqrt (c / 6) * Real.sqrt (1 - 25 / c) := by
    rw [liouvilleQ_sq_sub_four (by linarith), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hc0.ne']
  have h6c : Real.sqrt (6 / c) = (6 / c) * Real.sqrt (c / 6) := by
    nth_rw 1 [show 6 / c = (6 / c) ^ 2 * (c / 6) by field_simp [hc0.ne']]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [liouvilleB_inv_eq (by linarith), hS, hQ, h6c,
    show (Real.sqrt (c / 6) * Real.sqrt (1 - 1 / c) +
        Real.sqrt (c / 6) * Real.sqrt (1 - 25 / c)) / 2 -
      (Real.sqrt (c / 6) - 13 / 12 * (6 / c * Real.sqrt (c / 6))) = Real.sqrt (c / 6) *
      (((Real.sqrt (1 - 1 / c) - (1 - 1 / c / 2)) +
        (Real.sqrt (1 - 25 / c) - (1 - 25 / c / 2))) / 2) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
  have hb1 := sqrt_one_sub_bound (u := 1 / c) (by rw [div_le_iff₀ hc0]; linarith)
  have hb2 := sqrt_one_sub_bound (u := 25 / c) (by rw [div_le_iff₀ hc0]; linarith)
  have hmid : |((Real.sqrt (1 - 1 / c) - (1 - 1 / c / 2)) +
      (Real.sqrt (1 - 25 / c) - (1 - 25 / c / 2))) / 2| ≤ 313 / c ^ 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_add_le (Real.sqrt (1 - 1 / c) - (1 - 1 / c / 2))
      (Real.sqrt (1 - 25 / c) - (1 - 25 / c / 2)),
      show ((1 / c) ^ 2 + (25 / c) ^ 2) / 2 = 313 / c ^ 2 by ring]
  have hpow : Real.sqrt (c / 6) * (313 / c ^ 2) = (313 / Real.sqrt 6) * c ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_div hc0.le, Real.sqrt_eq_rpow, show c ^ ((1 : ℝ) / 2) / Real.sqrt 6 *
      (313 / c ^ 2) = (313 / Real.sqrt 6) * (c ^ ((1 : ℝ) / 2) * (c ^ 2)⁻¹) by ring,
      ← Real.rpow_natCast c 2, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
  have hconst : 313 / Real.sqrt 6 ≤ 200 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith [sqrt_four_eq_two.symm.trans_le (Real.sqrt_le_sqrt (by norm_num : (4 : ℝ) ≤ 6))]
  exact (mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)).trans
    (hpow.le.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hc0.le _)))

/-- Large-`c` asymptotic expansion of `b(c)`: `b(c) = √(6 / c) + O(c^(-3/2))`. -/
theorem liouvilleB_sub_sqrt_isBigO :
    (fun c : ℝ ↦ liouvilleB c - Real.sqrt (6 / c))
      =O[atTop] (fun c : ℝ ↦ c ^ (-(3 : ℝ) / 2)) := by
  have hO1 : (fun c : ℝ ↦ Real.sqrt (c / 6) - (liouvilleB c)⁻¹)
      =O[atTop] (fun c : ℝ ↦ c ^ (-(1 : ℝ) / 2)) := by
    have ha : (fun c : ℝ ↦
        (liouvilleB c)⁻¹ - (Real.sqrt (c / 6) - (13 / 12) * Real.sqrt (6 / c)))
        =O[atTop] (fun c : ℝ ↦ c ^ (-(1 : ℝ) / 2)) :=
      liouvilleB_inv_sub_asymp_isBigO.trans (Asymptotics.isBigO_iff.mpr ⟨1,
        eventually_atTop.mpr ⟨1, fun c hc ↦ by
          simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ c) _),
            one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)⟩⟩)
    have hb : (fun c : ℝ ↦ (13 / 12 : ℝ) * Real.sqrt (6 / c))
        =O[atTop] (fun c : ℝ ↦ c ^ (-(1 : ℝ) / 2)) :=
      Asymptotics.isBigO_iff.mpr ⟨13 / 12 * Real.sqrt 6, eventually_atTop.mpr ⟨1, fun c hc ↦ by
        have hc0 : 0 < c := by linarith
        simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 13 / 12 * √(6 / c)),
          abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
        rw [Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow c, div_eq_mul_inv (Real.sqrt 6),
          show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hc0.le]
        exact le_of_eq (by ring)⟩⟩
    exact (ha.sub hb).neg_left.congr' (Eventually.of_forall fun c ↦ by ring) EventuallyEq.rfl
  have hO2 : (fun c : ℝ ↦ Real.sqrt (6 / c) / (liouvilleB c)⁻¹) =O[atTop] (fun c : ℝ ↦ c⁻¹) :=
    Asymptotics.isBigO_iff.mpr ⟨24, eventually_atTop.mpr ⟨25, fun c hc ↦ by
      have hc0 : 0 < c := by linarith
      have hbpos := liouvilleB_pos hc
      have h24 : Real.sqrt (c / 24) = Real.sqrt (c / 6) / 2 := by
        rw [show c / 24 = (c / 6) / 4 by ring, Real.sqrt_div (by positivity), sqrt_four_eq_two]
      have hq4 : Real.sqrt (c / 6) / 4 ≤ (liouvilleB c)⁻¹ := by
        rw [liouvilleB_inv_eq hc, liouvilleQ_apply]
        linarith [h24.symm.trans_le (Real.sqrt_le_sqrt (by linarith : c / 24 ≤ (c - 1) / 6)),
          Real.sqrt_nonneg ((Real.sqrt ((c - 1) / 6)) ^ 2 - 4)]
      have hratio : Real.sqrt (6 / c) / (Real.sqrt (c / 6) / 4) = 24 / c := by
        rw [div_div_eq_mul_div, Real.sqrt_div (by norm_num), Real.sqrt_div hc0.le]
        field_simp [Real.sqrt_ne_zero'.mpr hc0, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hc0.le]; ring
      simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (inv_nonneg.mpr hbpos.le)), abs_of_nonneg (inv_nonneg.mpr hc0.le)]
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hq4).trans_eq
        (by rw [hratio, div_eq_mul_inv])⟩⟩
  refine (hO2.mul hO1).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
    calc (Real.sqrt (6 / c) / (liouvilleB c)⁻¹) * (Real.sqrt (c / 6) - (liouvilleB c)⁻¹)
        = liouvilleB c * (Real.sqrt (6 / c) * Real.sqrt (c / 6)) -
            Real.sqrt (6 / c) * (liouvilleB c * (liouvilleB c)⁻¹) := by rw [div_inv_eq_mul]; ring
      _ = liouvilleB c - Real.sqrt (6 / c) := by
            rw [sqrt_six_div_c_mul_inv (by linarith), mul_inv_cancel₀ (liouvilleB_pos hc).ne']; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]; norm_num

private lemma tendsto_liouvilleB_mul_sqrt_c :
    Tendsto (fun c : ℝ ↦ liouvilleB c * Real.sqrt c) atTop (𝓝 (Real.sqrt 6)) := by
  have hO : (fun c : ℝ ↦ (liouvilleB c - Real.sqrt (6 / c)) * Real.sqrt c)
      =O[atTop] (fun c : ℝ ↦ c ^ (-(1 : ℝ))) := by
    refine (liouvilleB_sub_sqrt_isBigO.mul
      (isBigO_refl (fun c : ℝ ↦ Real.sqrt c) atTop)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]; norm_num
  have ht : Tendsto (fun c : ℝ ↦ Real.sqrt 6 + (liouvilleB c - Real.sqrt (6 / c)) * Real.sqrt c)
      atTop (𝓝 (Real.sqrt 6)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := Real.sqrt 6)).add
      (hO.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num)))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  rw [sub_mul, show Real.sqrt (6 / c) * Real.sqrt c = Real.sqrt 6 by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc.ne']]; ring

private lemma tendsto_b_mul_sqrt_alpha_c {α : ℝ} (hα : 0 < α) (k : ℝ) :
    Tendsto (fun c : ℝ ↦ k * Real.pi * liouvilleB c * Real.sqrt (α * c))
      atTop (𝓝 (k * Real.pi * Real.sqrt (6 * α))) := by
  have ht := tendsto_liouvilleB_mul_sqrt_c.const_mul (k * Real.pi * Real.sqrt α)
  rw [show k * Real.pi * Real.sqrt α * Real.sqrt 6 = k * Real.pi * Real.sqrt (6 * α) by
    rw [mul_assoc, ← Real.sqrt_mul hα.le, mul_comm α 6]] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _
  rw [Real.sqrt_mul hα.le]; ring

private lemma tendsto_liouvilleB_inv_mul_sqrt_c_sub (α : ℝ) (hα : 0 < α) :
    Tendsto (fun c : ℝ ↦ 2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c) -
        (cardyEntropyL c (α * c) - (13 / 24) * cardyBetaTilde c (α * c))) atTop (𝓝 0) := by
  have hO : (fun c : ℝ ↦ 2 * Real.pi * ((liouvilleB c)⁻¹ -
        (Real.sqrt (c / 6) - (13 / 12) * Real.sqrt (6 / c))) * Real.sqrt (α * c))
      =O[atTop] (fun c : ℝ ↦ c ^ (-(1 : ℝ))) := by
    refine ((liouvilleB_inv_sub_asymp_isBigO.const_mul_left (2 * Real.pi)).mul
      (isBigO_refl (fun c : ℝ ↦ Real.sqrt (α * c)) atTop)).trans
      (Asymptotics.isBigO_iff.mpr ⟨Real.sqrt α, eventually_atTop.mpr ⟨1, fun c hc ↦ ?_⟩⟩)
    have hc0 : 0 < c := by linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _),
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hα.le, Real.sqrt_eq_rpow c]
    rw [mul_left_comm, show c ^ (-(3 : ℝ) / 2) * c ^ ((1 : ℝ) / 2) = c ^ (-(1 : ℝ)) by
      rw [← Real.rpow_add hc0]; norm_num]
  refine (hO.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  simp only [cardyEntropyL_apply, cardyBetaTilde_apply]
  rw [← sqrt_c_div_six_mul_sqrt (α * c) hc.le, ← sqrt_six_div_c_mul_sqrt (α * c) hc.le]; ring

/-- Sub-regime `(i)` leading asymptotic of the Virasoro vacuum modular `S`-matrix:
`S_1^(i)(c, E) = 2 √2 exp(-(13/24) β̃) sinh(β̃ / 2) exp(S_L)`. -/
noncomputable def virasoroSMatrixIdSubI (c E : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.exp (-(13 / 24) * cardyBetaTilde c E) *
    Real.sinh (cardyBetaTilde c E / 2) * Real.exp (cardyEntropyL c E)
theorem virasoroSMatrixIdSubI_def : virasoroSMatrixIdSubI = fun c E ↦ 2 * Real.sqrt 2 *
    Real.exp (-(13 / 24) * cardyBetaTilde c E) * Real.sinh (cardyBetaTilde c E / 2) *
      Real.exp (cardyEntropyL c E) := by rfl
@[simp] theorem virasoroSMatrixIdSubI_apply (c E : ℝ) : virasoroSMatrixIdSubI c E =
    2 * Real.sqrt 2 * Real.exp (-(13 / 24) * cardyBetaTilde c E) *
      Real.sinh (cardyBetaTilde c E / 2) * Real.exp (cardyEntropyL c E) := by rfl

/-- Large-`c` asymptotic equivalence in sub-regime `(i)` (`E = α c`, `α > 0`):
`S_1(√(α c)) / S_1^(i)(c, α c) → 1` as `c → ∞`. -/
theorem virasoroSMatrixId_subregime_i_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun c : ℝ ↦
      virasoroSMatrixId (liouvilleB c) (Real.sqrt (α * c)) /
        virasoroSMatrixIdSubI c (α * c)) atTop (𝓝 1) := by
  have hsinh_bP : Tendsto (fun c : ℝ ↦ Real.sinh (2 * Real.pi * liouvilleB c * Real.sqrt (α * c)) /
      Real.sinh (2 * Real.pi * Real.sqrt (6 * α))) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sinh.continuousAt.tendsto.comp
      (tendsto_b_mul_sqrt_alpha_c hα 2)).div_const (Real.sinh (2 * Real.pi * Real.sqrt (6 * α)))
    rwa [div_self (sinh_pos_of_pos (by positivity)).ne'] at h1
  have hdiff := tendsto_liouvilleB_inv_mul_sqrt_c_sub α hα
  have hexp_diff : Tendsto (fun c : ℝ ↦ Real.exp (2 * Real.pi * (liouvilleB c)⁻¹ *
      Real.sqrt (α * c) - (cardyEntropyL c (α * c) - (13 / 24) * cardyBetaTilde c (α * c))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hdiff
  have hbinvP_top : Tendsto (fun c : ℝ ↦ 2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c))
      atTop atTop := by
    have hlin : Tendsto (fun c : ℝ ↦ cardyEntropyL c (α * c) -
        (13 / 24) * cardyBetaTilde c (α * c)) atTop atTop := by
      refine ((Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi * Real.sqrt (α / 6))
        tendsto_id).atTop_add (tendsto_const_nhds
          (x := -(13 / 24) * (4 * Real.pi * Real.sqrt (6 * α))))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      simp only [cardyEntropyL_apply, cardyBetaTilde_apply, id_eq]
      rw [show 6 * (α * c) / c = 6 * α by field_simp [hc.ne'],
        show c * (α * c) / 6 = (α / 6) * c ^ 2 by ring,
        Real.sqrt_mul (by positivity) (c ^ 2), Real.sqrt_sq hc.le]; ring
    exact (hlin.atTop_add hdiff).congr' (Eventually.of_forall fun c ↦ by ring)
  have hprod := (hsinh_bP.mul hexp_diff).mul
    (tendsto_one_sub_exp_neg (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hbinvP_top))
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  simp only [virasoroSMatrixId_apply, virasoroSMatrixIdSubI_apply, cardyBetaTilde_apply,
    cardyEntropyL_apply, show 6 * (α * c) / c = 6 * α by field_simp [hc.ne'],
    show 4 * Real.pi * Real.sqrt (6 * α) / 2 = 2 * Real.pi * Real.sqrt (6 * α) by ring]
  rw [sinh_eq_exp_mul_one_sub (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c)),
    show Real.exp (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c) -
      (2 * Real.pi * Real.sqrt (c * (α * c) / 6) - 13 / 24 * (4 * Real.pi * Real.sqrt (6 * α)))) =
      Real.exp (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c)) /
        (Real.exp (-(13 / 24) * (4 * Real.pi * Real.sqrt (6 * α))) *
          Real.exp (2 * Real.pi * Real.sqrt (c * (α * c) / 6))) by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    (sinh_pos_of_pos (by positivity : 0 < 2 * Real.pi * Real.sqrt (6 * α))).ne',
    Real.exp_ne_zero]; ring

/-- Light-operator suppression ratio in the large-`c` limit (`E_L = α c`, `α > 0`,
`p₀ = Q / 2 - h₀ / Q`): `S_{P, i p₀} / S_1(P) → exp(-β̃_L h₀) / (1 - exp(-β̃_L))`. -/
theorem virasoroSMatrixLight_div_id_tendsto {α : ℝ} (hα : 0 < α) (h₀ : ℝ) :
    Tendsto (fun c : ℝ ↦
      virasoroSMatrixLight (Real.sqrt (α * c)) (liouvilleQ c / 2 - h₀ / liouvilleQ c) /
        virasoroSMatrixId (liouvilleB c) (Real.sqrt (α * c)))
      atTop (𝓝 (Real.exp (-(4 * Real.pi * Real.sqrt (6 * α)) * h₀) /
        (1 - Real.exp (-(4 * Real.pi * Real.sqrt (6 * α)))))) := by
  have hQ_ratio : Tendsto (fun c : ℝ ↦ Real.sqrt (α * c) / liouvilleQ c)
      atTop (𝓝 (Real.sqrt (6 * α))) := by
    have h1 : Tendsto (fun c : ℝ ↦ 1 - 1 / c) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hsq : Tendsto (fun c : ℝ ↦ 6 * α / (1 - 1 / c)) atTop (𝓝 (6 * α)) := by
      have h := (tendsto_const_nhds (x := 6 * α)).div h1 one_ne_zero
      rw [div_one] at h; exact h.congr fun _ ↦ rfl
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
    simp only [Function.comp_apply, liouvilleQ_apply]
    rw [← Real.sqrt_div (by positivity)]; congr 1
    field_simp [(by linarith : c ≠ 0), (by linarith : c - 1 ≠ 0)]
  have hQP_top : Tendsto (fun c : ℝ ↦ liouvilleQ c * Real.sqrt (α * c)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by positivity : 0 < Real.sqrt (α / 12)) tendsto_id)
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with c hc
    simp only [id_eq]; rw [liouvilleQ_apply, ← Real.sqrt_mul (by linarith), show Real.sqrt (α / 12)
      * c = Real.sqrt ((α / 12) * c ^ 2) by rw [Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith [show c / 2 ≤ c - 1 by linarith,
      show (0 : ℝ) ≤ α * c / 6 by positivity])
  have hbinvP_top : Tendsto (fun c : ℝ ↦ (liouvilleB c)⁻¹ * Real.sqrt (α * c)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hQP_top)
    filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
    rw [liouvilleB_inv_eq hc]
    nlinarith [Real.sqrt_nonneg ((liouvilleQ c) ^ 2 - 4), Real.sqrt_nonneg (α * c)]
  have hp0P_top : Tendsto (fun c : ℝ ↦
      8 * Real.pi * (liouvilleQ c / 2 - h₀ / liouvilleQ c) * Real.sqrt (α * c)) atTop atTop := by
    refine ((Tendsto.const_mul_atTop (by positivity : 0 < 4 * Real.pi) hQP_top).atTop_add
      (hQ_ratio.const_mul (-(8 * Real.pi * h₀)))).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with c hc
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < (c - 1) / 6)).ne']; ring
  have hnum_exp : Tendsto (fun c : ℝ ↦
      Real.exp (-4 * Real.pi * h₀ * (Real.sqrt (α * c) / liouvilleQ c)))
      atTop (𝓝 (Real.exp (-(4 * Real.pi * Real.sqrt (6 * α)) * h₀))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hQ_ratio.const_mul (-4 * Real.pi * h₀))
  have hf1 : Tendsto (fun c : ℝ ↦ 1 + Real.exp (-(8 * Real.pi *
      (liouvilleQ c / 2 - h₀ / liouvilleQ c) * Real.sqrt (α * c)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp0P_top))
  have hf2 : Tendsto (fun c : ℝ ↦ 1 - Real.exp (-(4 * Real.pi * liouvilleB c *
      Real.sqrt (α * c)))) atTop (𝓝 (1 - Real.exp (-(4 * Real.pi * Real.sqrt (6 * α))))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_b_mul_sqrt_alpha_c hα 4).neg)
  have hf3 := tendsto_one_sub_exp_neg
    (Tendsto.const_mul_atTop (by positivity : 0 < 4 * Real.pi) hbinvP_top)
  have hden_ne : 1 - Real.exp (-(4 * Real.pi * Real.sqrt (6 * α))) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (by positivity : 0 < 4 * Real.pi * Real.sqrt (6 * α)))]
  have hcomb := (hnum_exp.mul hf1).div (hf2.mul hf3) (by simpa using hden_ne)
  rw [mul_one, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
  simp only [Pi.div_apply, virasoroSMatrixLight_apply, virasoroSMatrixId_apply]
  have hQne : liouvilleQ c ≠ 0 := (by linarith [liouvilleQ_ge_two hc] : 0 < liouvilleQ c).ne'
  rw [cosh_eq_exp_mul_one_add, sinh_eq_exp_mul_one_sub, sinh_eq_exp_mul_one_sub]
  have hexp_ratio :
      Real.exp (4 * Real.pi * (liouvilleQ c / 2 - h₀ / liouvilleQ c) * Real.sqrt (α * c)) =
      Real.exp (-4 * Real.pi * h₀ * (Real.sqrt (α * c) / liouvilleQ c)) *
        Real.exp (2 * Real.pi * liouvilleB c * Real.sqrt (α * c)) *
        Real.exp (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [← liouvilleB_add_inv hc]
    field_simp [show liouvilleB c + (liouvilleB c)⁻¹ ≠ 0 by rw [liouvilleB_add_inv hc]; exact hQne]
    ring
  rw [hexp_ratio,
    show 2 * (4 * Real.pi * (liouvilleQ c / 2 - h₀ / liouvilleQ c) * Real.sqrt (α * c)) =
      8 * Real.pi * (liouvilleQ c / 2 - h₀ / liouvilleQ c) * Real.sqrt (α * c) by ring,
    show 2 * (2 * Real.pi * liouvilleB c * Real.sqrt (α * c)) =
      4 * Real.pi * liouvilleB c * Real.sqrt (α * c) by ring,
    show 2 * (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (α * c)) =
      4 * Real.pi * ((liouvilleB c)⁻¹ * Real.sqrt (α * c)) by ring]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.exp_ne_zero]; ring

/-- In a theory with no light operators other than the vacuum (`h₀ > 0`), the light-operator
relative contribution `exp(-β̃_L h₀) / (1 - exp(-β̃_L))` vanishes as `β̃_L → ∞`. -/
theorem tendsto_light_suppression_zero {h₀ : ℝ} (hh₀ : 0 < h₀) :
    Tendsto (fun βt : ℝ ↦ Real.exp (-βt * h₀) / (1 - Real.exp (-βt))) atTop (𝓝 0) := by
  have hnum : Tendsto (fun βt : ℝ ↦ Real.exp (-βt * h₀)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (r := -h₀) (by linarith) tendsto_id)).congr
      fun βt ↦ congrArg Real.exp (by dsimp; ring)
  have h := hnum.div (tendsto_one_sub_exp_neg tendsto_id) one_ne_zero
  rw [zero_div] at h
  exact h.congr fun _ ↦ rfl

/-- High-`β̃_L` asymptotic of the Virasoro vacuum `S`-matrix:
`S_1^high(c, E_L) = √2 exp(S_L - β̃_L / 24)`. -/
noncomputable def virasoroSMatrixIdHighBetaTilde (c E_L : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (cardyEntropyL c E_L - cardyBetaTilde c E_L / 24)
theorem virasoroSMatrixIdHighBetaTilde_def : virasoroSMatrixIdHighBetaTilde = fun c E_L ↦
    Real.sqrt 2 * Real.exp (cardyEntropyL c E_L - cardyBetaTilde c E_L / 24) := by rfl
@[simp] theorem virasoroSMatrixIdHighBetaTilde_apply (c E_L : ℝ) :
    virasoroSMatrixIdHighBetaTilde c E_L =
      Real.sqrt 2 * Real.exp (cardyEntropyL c E_L - cardyBetaTilde c E_L / 24) := by rfl

/-- Exact ratio relating sub-regime `(i)` to the `β̃_L → ∞` regime:
`S_1^(i)(c, E_L) / S_1^high(c, E_L) = 1 - exp(-β̃_L)`. -/
theorem virasoroSMatrixIdSubI_div_highBetaTilde_eq (c E_L : ℝ) :
    virasoroSMatrixIdSubI c E_L / virasoroSMatrixIdHighBetaTilde c E_L =
      1 - Real.exp (-cardyBetaTilde c E_L) := by
  simp only [virasoroSMatrixIdSubI_apply, virasoroSMatrixIdHighBetaTilde_apply]
  rw [sinh_eq_exp_mul_one_sub, show 2 * (cardyBetaTilde c E_L / 2) = cardyBetaTilde c E_L by ring]
  have hexp : Real.exp (-(13 / 24) * cardyBetaTilde c E_L) * Real.exp (cardyBetaTilde c E_L / 2) *
      Real.exp (cardyEntropyL c E_L) =
      Real.exp (cardyEntropyL c E_L - cardyBetaTilde c E_L / 24) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← hexp]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.exp_ne_zero]

private lemma tendsto_sinh_mul_zero {f g : ℝ → ℝ} {L : ℝ}
    (hf0 : Tendsto f atTop (𝓝[≠] 0)) (hfg : Tendsto (fun c ↦ f c * g c) atTop (𝓝 L)) :
    Tendsto (fun c ↦ Real.sinh (f c) * g c) atTop (𝓝 L) := by
  have h := (tendsto_sinh_div_self_zero.comp hf0).mul hfg; rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hf0).2] with c hc
  simp only [Function.comp_apply]; rw [← mul_assoc, div_mul_cancel₀ _ hc]

/-- Sub-regime `(ii)` leading asymptotic (`E_R = O(1)`):
`S_1^(ii)(c, E_R) = √2 β̃_R exp(S_R)`. -/
noncomputable def virasoroSMatrixIdSubII (c E_R : ℝ) : ℝ :=
  Real.sqrt 2 * cardyBetaTilde c E_R * Real.exp (cardyEntropyL c E_R)
theorem virasoroSMatrixIdSubII_def : virasoroSMatrixIdSubII = fun c E_R ↦
    Real.sqrt 2 * cardyBetaTilde c E_R * Real.exp (cardyEntropyL c E_R) := by rfl
@[simp] theorem virasoroSMatrixIdSubII_apply (c E_R : ℝ) : virasoroSMatrixIdSubII c E_R =
    Real.sqrt 2 * cardyBetaTilde c E_R * Real.exp (cardyEntropyL c E_R) := by rfl

/-- Large-`c` asymptotic equivalence in sub-regime `(ii)` (`E_R > 0` fixed):
`S_1(√E_R) / S_1^(ii)(c, E_R) → 1` as `c → ∞`. -/
theorem virasoroSMatrixId_subregime_ii_tendsto {E_R : ℝ} (hE : 0 < E_R) :
    Tendsto (fun c : ℝ ↦
      virasoroSMatrixId (liouvilleB c) (Real.sqrt E_R) /
        virasoroSMatrixIdSubII c E_R) atTop (𝓝 1) := by
  have hb0 : Tendsto liouvilleB atTop (𝓝 0) := by
    refine (tendsto_liouvilleB_mul_sqrt_c.div_atTop tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    field_simp [Real.sqrt_ne_zero'.mpr hc]
  have hb_zero : Tendsto (fun c : ℝ ↦ 2 * Real.pi * liouvilleB c * Real.sqrt E_R)
      atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun c ↦ 2 * Real.pi * Real.sqrt E_R * liouvilleB c) atTop (𝓝 0) := by
        simpa using hb0.const_mul (2 * Real.pi * Real.sqrt E_R)
      exact h0.congr fun c ↦ by ring
    · filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
      have := liouvilleB_pos hc
      exact ne_of_gt (by positivity)
  have hb_scale : Tendsto (fun c : ℝ ↦
      (2 * Real.pi * liouvilleB c * Real.sqrt E_R) * (cardyBetaTilde c E_R / 2)⁻¹)
      atTop (𝓝 1) := by
    have hsq6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have ht := tendsto_liouvilleB_mul_sqrt_c.div_const (Real.sqrt 6); rw [div_self hsq6] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    simp only [cardyBetaTilde_apply]
    rw [Real.sqrt_div (by positivity : 0 ≤ 6 * E_R), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    field_simp [Real.sqrt_ne_zero'.mpr hc, hsq6, Real.sqrt_ne_zero'.mpr hE, Real.pi_ne_zero]
    ring
  have hinv_diff : Tendsto (fun c : ℝ ↦
      2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt E_R - cardyEntropyL c E_R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ (liouvilleB c)⁻¹ -
        (Real.sqrt (c / 6) - (13 / 12) * Real.sqrt (6 / c))) atTop (𝓝 0) :=
      liouvilleB_inv_sub_asymp_isBigO.trans_tendsto
        (by simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2))
    have h2 : Tendsto (fun c : ℝ ↦ (13 / 12 : ℝ) * Real.sqrt (6 / c)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_id)).const_mul (13 / 12 : ℝ)
    have hsub : Tendsto (fun c : ℝ ↦ 2 * Real.pi * Real.sqrt E_R *
        ((liouvilleB c)⁻¹ - Real.sqrt (c / 6))) atTop (𝓝 0) := by
      simpa only [sub_zero, mul_zero] using
        ((h1.sub h2).congr fun c ↦ by ring).const_mul (2 * Real.pi * Real.sqrt E_R)
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    simp only [cardyEntropyL_apply]; rw [← sqrt_c_div_six_mul_sqrt E_R hc.le]; ring
  have hexp_diff : Tendsto (fun c : ℝ ↦
      Real.exp (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt E_R - cardyEntropyL c E_R))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hinv_diff
  have hbinv_top : Tendsto (fun c : ℝ ↦ 2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt E_R)
      atTop atTop :=
    ((Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi)
      (tendsto_sqrt_atTop.comp ((Tendsto.atTop_mul_const hE tendsto_id).atTop_div_const
        (by norm_num : (0 : ℝ) < 6)))).atTop_add hinv_diff).congr' (Eventually.of_forall fun c ↦ by
      simp only [Function.comp_apply, id_eq, cardyEntropyL_apply]; ring)
  have hprod := (((tendsto_sinh_mul_zero hb_zero hb_scale).mul hexp_diff).mul
    (tendsto_one_sub_exp_neg (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hbinv_top)))
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
  simp only [virasoroSMatrixId_apply, virasoroSMatrixIdSubII_apply]
  rw [sinh_eq_exp_mul_one_sub (2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt E_R), Real.exp_sub]
  have hbpos := liouvilleB_pos hc
  field_simp [(by rw [cardyBetaTilde_apply]; positivity : cardyBetaTilde c E_R ≠ 0),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.exp_ne_zero]; ring

/-- Printed sub-regime `(iii)` expression from the paper (`8π √(3 ℰ_R) / c · sinh(...)`), which
is off by a strict factor of `2`. -/
noncomputable def virasoroSMatrixIdSubIIIPrinted (c ℰ_R : ℝ) : ℝ :=
  (8 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6))
theorem virasoroSMatrixIdSubIIIPrinted_def : virasoroSMatrixIdSubIIIPrinted = fun c ℰ_R ↦
    (8 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) :=
  by rfl
@[simp] theorem virasoroSMatrixIdSubIIIPrinted_apply (c ℰ_R : ℝ) :
    virasoroSMatrixIdSubIIIPrinted c ℰ_R =
      (8 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) :=
  by rfl

/-- Exact (repaired) sub-regime `(iii)` leading asymptotic of `S_1(\bar P)` at `E_R = ℰ_R / c`:
`S_1^(iii)(c, ℰ_R) = (16π √(3 ℰ_R) / c) sinh(2π √(ℰ_R / 6))`. -/
noncomputable def virasoroSMatrixIdSubIII (c ℰ_R : ℝ) : ℝ :=
  (16 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6))
theorem virasoroSMatrixIdSubIII_def : virasoroSMatrixIdSubIII = fun c ℰ_R ↦
    (16 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) :=
  by rfl
@[simp] theorem virasoroSMatrixIdSubIII_apply (c ℰ_R : ℝ) :
    virasoroSMatrixIdSubIII c ℰ_R =
      (16 * Real.pi * Real.sqrt (3 * ℰ_R) / c) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) :=
  by rfl

/-- Exact large-`c` limit in sub-regime `(iii)` (`E_R = ℰ_R / c`, `ℰ_R > 0`):
`c · S_1(√(ℰ_R / c)) → 16π √(3 ℰ_R) sinh(2π √(ℰ_R / 6))`. -/
theorem virasoroSMatrixId_subregime_iii_tendsto {ℰ_R : ℝ} (hE : 0 < ℰ_R) :
    Tendsto (fun c : ℝ ↦
      c * virasoroSMatrixId (liouvilleB c) (Real.sqrt (ℰ_R / c)))
      atTop (𝓝 (16 * Real.pi * Real.sqrt (3 * ℰ_R) *
        Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)))) := by
  have hbP_scale : Tendsto (fun c : ℝ ↦ (2 * Real.pi * liouvilleB c * Real.sqrt (ℰ_R / c)) * c)
      atTop (𝓝 (2 * Real.pi * Real.sqrt (6 * ℰ_R))) := by
    have ht := tendsto_liouvilleB_mul_sqrt_c.const_mul (2 * Real.pi * Real.sqrt ℰ_R)
    rw [show 2 * Real.pi * Real.sqrt ℰ_R * Real.sqrt 6 = 2 * Real.pi * Real.sqrt (6 * ℰ_R) by
      rw [mul_assoc, ← Real.sqrt_mul hE.le, mul_comm ℰ_R 6]] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [Real.sqrt_div hE.le]; field_simp [Real.sqrt_ne_zero'.mpr hc]; rw [Real.sq_sqrt hc.le]
  have hbP_zero : Tendsto (fun c : ℝ ↦ 2 * Real.pi * liouvilleB c * Real.sqrt (ℰ_R / c))
      atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine (hbP_scale.div_atTop tendsto_id).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      simp only [id_eq]; field_simp [hc.ne']
    · filter_upwards [eventually_ge_atTop (25 : ℝ)] with c hc
      have := liouvilleB_pos hc
      exact ne_of_gt (by positivity)
  have hsinh_bP := (tendsto_sinh_mul_zero hbP_zero hbP_scale).congr fun _ ↦ mul_comm _ _
  have hbinvP : Tendsto (fun c : ℝ ↦ 2 * Real.pi * (liouvilleB c)⁻¹ * Real.sqrt (ℰ_R / c))
      atTop (𝓝 (2 * Real.pi * Real.sqrt (ℰ_R / 6))) := by
    have ht := (tendsto_liouvilleB_mul_sqrt_c.inv₀ (Real.sqrt_ne_zero'.mpr (by norm_num))).const_mul
      (2 * Real.pi * Real.sqrt ℰ_R)
    rw [show 2 * Real.pi * Real.sqrt ℰ_R * (Real.sqrt 6)⁻¹ = 2 * Real.pi * Real.sqrt (ℰ_R / 6) by
      rw [Real.sqrt_div hE.le]; ring] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c _
    rw [Real.sqrt_div hE.le, mul_inv]; ring
  have hprod := (hsinh_bP.mul (Real.continuous_sinh.continuousAt.tendsto.comp hbinvP)).const_mul
    (4 * Real.sqrt 2)
  rw [show 4 * Real.sqrt 2 * (2 * Real.pi * Real.sqrt (6 * ℰ_R) *
        Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6))) =
      16 * Real.pi * Real.sqrt (3 * ℰ_R) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) by
      linear_combination 8 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) *
        sqrt_two_mul_six ℰ_R] at hprod
  exact hprod.congr' (Eventually.of_forall fun c ↦ by
    simp only [virasoroSMatrixId_apply, Function.comp_apply]; ring)

/-- Energy-spin primary density of states `ρ_prim(E, J) = ρ_prim(P, P̄) / (8 P P̄)` with
`P = √((E + J) / 2)` and `P̄ = √((E - J) / 2)`. -/
noncomputable def cft2PrimaryDOSEJ (ρ_P : ℝ → ℝ → ℝ) (E J : ℝ) : ℝ :=
  ρ_P (Real.sqrt ((E + J) / 2)) (Real.sqrt ((E - J) / 2)) /
    (8 * Real.sqrt ((E + J) / 2) * Real.sqrt ((E - J) / 2))
theorem cft2PrimaryDOSEJ_def (ρ_P : ℝ → ℝ → ℝ) : cft2PrimaryDOSEJ ρ_P = fun E J ↦
    ρ_P (Real.sqrt ((E + J) / 2)) (Real.sqrt ((E - J) / 2)) /
      (8 * Real.sqrt ((E + J) / 2) * Real.sqrt ((E - J) / 2)) := by rfl
@[simp] theorem cft2PrimaryDOSEJ_apply (ρ_P : ℝ → ℝ → ℝ) (E J : ℝ) :
    cft2PrimaryDOSEJ ρ_P E J = ρ_P (Real.sqrt ((E + J) / 2)) (Real.sqrt ((E - J) / 2)) /
      (8 * Real.sqrt ((E + J) / 2) * Real.sqrt ((E - J) / 2)) := by rfl

/-- Exact Jacobian determinant `|det ∂(P, P̄) / ∂(E, J)| = 1 / (8 P P̄)` of the change of
variables `(E, J) ↦ (P, P̄) = (√((E + J) / 2), √((E - J) / 2))` for `P, P̄ > 0`. -/
theorem jacobian_P_Pbar_wrt_E_J {P Pbar : ℝ} (hP : 0 < P) (hPbar : 0 < Pbar) :
    |Matrix.det ((!![(4 * P)⁻¹, (4 * P)⁻¹; (4 * Pbar)⁻¹, -(4 * Pbar)⁻¹]) :
        Matrix (Fin 2) (Fin 2) ℝ)| = (8 * P * Pbar)⁻¹ := by
  rw [Matrix.det_fin_two_of, show (4 * P)⁻¹ * -(4 * Pbar)⁻¹ - (4 * P)⁻¹ * (4 * Pbar)⁻¹ =
      -(8 * P * Pbar)⁻¹ by field_simp [hP.ne', hPbar.ne']; ring,
    abs_neg, abs_of_nonneg (by positivity)]

/-- Fixed-spin prefactor `M_1(J) = exp(2π √(c J / 6) - π √(J / (6 c))) / (2 √J)` in
sub-regime `(i)`. -/
noncomputable def ads3M1 (c J : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c))) /
    (2 * Real.sqrt J)
theorem ads3M1_def : ads3M1 = fun c J ↦ Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) -
    Real.pi * Real.sqrt (J / (6 * c))) / (2 * Real.sqrt J) := by rfl
@[simp] theorem ads3M1_apply (c J : ℝ) : ads3M1 c J =
    Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c))) /
      (2 * Real.sqrt J) := by rfl

/-- Fixed-spin prefactor `M_2(J) = π √(6 / (c J)) exp(2π √(c J / 6) - π √(J / (6 c)))` in
sub-regime `(ii)`. -/
noncomputable def ads3M2 (c J : ℝ) : ℝ := Real.pi * Real.sqrt (6 / (c * J)) *
  Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c)))
theorem ads3M2_def : ads3M2 = fun c J ↦ Real.pi * Real.sqrt (6 / (c * J)) *
    Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c))) := by rfl
@[simp] theorem ads3M2_apply (c J : ℝ) : ads3M2 c J = Real.pi * Real.sqrt (6 / (c * J)) *
    Real.exp (2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c))) := by rfl

/-- Exact (repaired) fixed-spin prefactor `M_3(J) = 2 M_2(J)` in sub-regime `(iii)`. -/
noncomputable def ads3M3 (c J : ℝ) : ℝ := 2 * ads3M2 c J
theorem ads3M3_def : ads3M3 = fun c J ↦ 2 * ads3M2 c J := by rfl
@[simp] theorem ads3M3_apply (c J : ℝ) : ads3M3 c J = 2 * ads3M2 c J := by rfl

/-- Exact prefactor algebra linking `S_1^high(c, J) · S_1^(k) / (8 √J √E_R)` to the three
sub-regime expressions of the fixed-spin primary density of states (`M_1`, `M_2`, and repaired
`M_3 = 2 M_2`). -/
theorem ads3_fixedSpin_prefactor_identities {c J E_R ℰ_R : ℝ}
    (hc : 0 < c) (hJ : 0 < J) (hER : 0 < E_R) (hℰ : 0 < ℰ_R) :
    (virasoroSMatrixIdHighBetaTilde c J * virasoroSMatrixIdSubI c E_R /
        (8 * Real.sqrt J * Real.sqrt E_R) =
      ads3M1 c J * (Real.exp (-(13 / 24) * cardyBetaTilde c E_R) *
        Real.sinh (cardyBetaTilde c E_R / 2) * Real.exp (cardyEntropyL c E_R) /
        Real.sqrt E_R)) ∧
    (virasoroSMatrixIdHighBetaTilde c J * virasoroSMatrixIdSubII c E_R /
        (8 * Real.sqrt J * Real.sqrt E_R) =
      ads3M2 c J * Real.exp (cardyEntropyL c E_R)) ∧
    (virasoroSMatrixIdHighBetaTilde c J * virasoroSMatrixIdSubIII c ℰ_R /
        (8 * Real.sqrt J * Real.sqrt (ℰ_R / c)) =
      ads3M3 c J * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6))) := by
  have hexp_J : cardyEntropyL c J - cardyBetaTilde c J / 24 =
      2 * Real.pi * Real.sqrt (c * J / 6) - Real.pi * Real.sqrt (J / (6 * c)) := by
    simp only [cardyEntropyL_apply, cardyBetaTilde_apply]
    rw [show Real.sqrt (J / (6 * c)) = Real.sqrt (6 * J / c) / 6 by
      rw [show J / (6 * c) = (6 * J / c) / 36 by ring, Real.sqrt_div (by positivity),
        show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
  have hsqJ := Real.sqrt_ne_zero'.mpr hJ; have hsqE := Real.sqrt_ne_zero'.mpr hER
  refine ⟨?_, ?_, ?_⟩
  · simp only [virasoroSMatrixIdHighBetaTilde_apply, hexp_J, virasoroSMatrixIdSubI_apply,
      ads3M1_apply]
    field_simp [hsqJ, hsqE]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · rw [virasoroSMatrixIdHighBetaTilde_apply, hexp_J]
    simp only [virasoroSMatrixIdSubII_apply, ads3M2_apply, cardyBetaTilde_apply]
    rw [← show Real.sqrt (6 * E_R / c) / (Real.sqrt J * Real.sqrt E_R) = Real.sqrt (6 / (c * J))
      by rw [← Real.sqrt_mul hJ.le, ← Real.sqrt_div (by positivity)]
         congr 1; field_simp [hc.ne', hJ.ne', hER.ne']]
    field_simp [hsqJ, hsqE]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · rw [virasoroSMatrixIdHighBetaTilde_apply, hexp_J]
    simp only [virasoroSMatrixIdSubIII_apply, ads3M3_apply, ads3M2_apply]
    have hsq_c : Real.sqrt 2 * Real.sqrt (3 * ℰ_R) / (c * Real.sqrt (ℰ_R / c)) / Real.sqrt J =
        Real.sqrt (6 / (c * J)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (3 * ℰ_R) = 6 * ℰ_R by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_div hℰ.le,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul hc.le]
      field_simp [Real.sqrt_ne_zero'.mpr hc, Real.sqrt_ne_zero'.mpr hℰ, hc.ne', hsqJ]
      rw [Real.sq_sqrt hc.le]
    rw [← hsq_c]; field_simp [hc.ne', hsqJ, Real.sqrt_ne_zero'.mpr (by positivity : 0 < ℰ_R / c)]
    ring

/-- **Case-1 Source Erratum Disproof**: In sub-regime `(iii)`, the exact large-`c` limit of
`S_1(√(ℰ_R / c))` is strictly twice the printed formula `virasoroSMatrixIdSubIIIPrinted`, so
the ratio tends to `2 ≠ 1` for every `ℰ_R > 0`, and the corresponding fixed-spin prefactor
satisfies `M_3(J) = 2 M_2(J) ≠ M_2(J)` for all `c, J > 0`. -/
theorem eq_5_20_erratum {ℰ_R c J : ℝ} (hE : 0 < ℰ_R) (hc : 0 < c) (hJ : 0 < J) :
    Tendsto (fun c' : ℝ ↦
        virasoroSMatrixId (liouvilleB c') (Real.sqrt (ℰ_R / c')) /
          virasoroSMatrixIdSubIIIPrinted c' ℰ_R) atTop (𝓝 2) ∧
      virasoroSMatrixIdSubIII c ℰ_R = 2 * virasoroSMatrixIdSubIIIPrinted c ℰ_R ∧
      virasoroSMatrixIdSubIIIPrinted c ℰ_R ≠ virasoroSMatrixIdSubIII c ℰ_R ∧
      ads3M3 c J = 2 * ads3M2 c J ∧
      ads3M3 c J ≠ ads3M2 c J := by
  have hsh_pos := sinh_pos_of_pos (by positivity : 0 < 2 * Real.pi * Real.sqrt (ℰ_R / 6))
  let D : ℝ := 8 * Real.pi * Real.sqrt (3 * ℰ_R) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6))
  have hD_pos : 0 < D := by positivity
  have ht := (virasoroSMatrixId_subregime_iii_tendsto hE).div_const D
  rw [show 16 * Real.pi * Real.sqrt (3 * ℰ_R) * Real.sinh (2 * Real.pi * Real.sqrt (ℰ_R / 6)) =
      2 * D by dsimp [D]; ring, mul_div_cancel_right₀ _ hD_pos.ne'] at ht
  have h2 : virasoroSMatrixIdSubIII c ℰ_R = 2 * virasoroSMatrixIdSubIIIPrinted c ℰ_R := by
    simp only [virasoroSMatrixIdSubIII_apply, virasoroSMatrixIdSubIIIPrinted_apply]; ring
  have hpr_pos : 0 < virasoroSMatrixIdSubIIIPrinted c ℰ_R := by
    rw [virasoroSMatrixIdSubIIIPrinted_apply]; positivity
  have hm2_pos : 0 < ads3M2 c J := by rw [ads3M2_apply]; positivity
  refine ⟨?_, h2, ne_of_lt (by linarith), rfl, ne_of_gt (by rw [ads3M3_apply]; linarith)⟩
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c' hc'
  simp only [virasoroSMatrixIdSubIIIPrinted_apply, D]; field_simp [hc'.ne', hD_pos.ne']

/-- **Case-1 Source Erratum Sharp Repair**: With the corrected prefactor `16π √(3 ℰ_R) / c` and
`M_3(J) = 2 M_2(J)`, the sub-regime `(iii)` ratio tends to `1` as `c → ∞`, and both `S_1^(iii)`
and the fixed-spin density of states match sub-regime `(ii)` exactly in the overlap limit
`ℰ_R → ∞`. -/
theorem eq_5_20_repair {ℰ_R c J : ℝ} (hE : 0 < ℰ_R) (hc : 0 < c) (hJ : 0 < J) :
    Tendsto (fun c' : ℝ ↦
        virasoroSMatrixId (liouvilleB c') (Real.sqrt (ℰ_R / c')) /
          virasoroSMatrixIdSubIII c' ℰ_R) atTop (𝓝 1) ∧
      Tendsto (fun ℰ : ℝ ↦
        virasoroSMatrixIdSubIII c ℰ / virasoroSMatrixIdSubII c (ℰ / c)) atTop (𝓝 1) ∧
      Tendsto (fun ℰ : ℝ ↦
        (ads3M3 c J * Real.sinh (2 * Real.pi * Real.sqrt (ℰ / 6))) /
          (ads3M2 c J * Real.exp (2 * Real.pi * Real.sqrt (c * (ℰ / c) / 6))))
        atTop (𝓝 1) := by
  have hsub_one : Tendsto (fun ℰ : ℝ ↦
      1 - Real.exp (-(2 * (2 * Real.pi * Real.sqrt (ℰ / 6))))) atTop (𝓝 1) :=
    (tendsto_one_sub_exp_neg (Tendsto.const_mul_atTop (by positivity : 0 < 2 * (2 * Real.pi))
      (tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 6))))).congr
      (fun ℰ ↦ by simp only [Function.comp_apply, id_eq, mul_assoc])
  refine ⟨?_, ?_, ?_⟩
  · have hdiv := (eq_5_20_erratum hE hc hJ).1.div_const 2
    rw [div_self two_ne_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c' _
    have h2' : virasoroSMatrixIdSubIII c' ℰ_R = 2 * virasoroSMatrixIdSubIIIPrinted c' ℰ_R := by
      simp only [virasoroSMatrixIdSubIII_apply, virasoroSMatrixIdSubIIIPrinted_apply]; ring
    rw [h2', mul_comm 2, ← div_div]
  · refine hsub_one.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℰ hℰ
    simp only [virasoroSMatrixIdSubIII_apply, virasoroSMatrixIdSubII_apply, cardyBetaTilde_apply,
      cardyEntropyL_apply, show c * (ℰ / c) / 6 = ℰ / 6 by field_simp [hc.ne']]
    have h2 : Real.sqrt 2 * (4 * Real.pi * Real.sqrt (6 * (ℰ / c) / c)) =
        8 * Real.pi * Real.sqrt (3 * ℰ) / c := by
      rw [show 6 * (ℰ / c) / c = (6 * ℰ) / c ^ 2 by ring, Real.sqrt_div (by positivity),
        Real.sqrt_sq hc.le]; linear_combination (4 * Real.pi / c) * sqrt_two_mul_six ℰ
    rw [h2, sinh_eq_exp_mul_one_sub]
    field_simp [ne_of_gt (by positivity : 0 < 8 * Real.pi * Real.sqrt (3 * ℰ) / c),
      Real.exp_ne_zero]; ring
  · refine hsub_one.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℰ _
    rw [show c * (ℰ / c) / 6 = ℰ / 6 by field_simp [hc.ne'], ads3M3_apply,
      sinh_eq_exp_mul_one_sub]
    field_simp [(by rw [ads3M2_apply]; positivity : ads3M2 c J ≠ 0), Real.exp_ne_zero]

end LargeCAsymptotics

/-! ### Section 5.2 (cont.): BTZ Black Hole Thermodynamics -/

section BTZThermodynamics

/-- BTZ black hole energy `E = (r_+² + r_-²) / (8 G_N)` (AdS radius set to `1`). -/
noncomputable def btzEnergy (G_N r_plus r_minus : ℝ) : ℝ := (r_plus ^ 2 + r_minus ^ 2) / (8 * G_N)
theorem btzEnergy_def :
    btzEnergy = fun G_N r_plus r_minus ↦ (r_plus ^ 2 + r_minus ^ 2) / (8 * G_N) := by rfl
@[simp] theorem btzEnergy_apply (G_N r_plus r_minus : ℝ) :
    btzEnergy G_N r_plus r_minus = (r_plus ^ 2 + r_minus ^ 2) / (8 * G_N) := by rfl

/-- BTZ black hole angular momentum `J = r_+ r_- / (4 G_N)`. -/
noncomputable def btzSpin (G_N r_plus r_minus : ℝ) : ℝ := r_plus * r_minus / (4 * G_N)
theorem btzSpin_def : btzSpin = fun G_N r_plus r_minus ↦ r_plus * r_minus / (4 * G_N) := by rfl
@[simp] theorem btzSpin_apply (G_N r_plus r_minus : ℝ) :
    btzSpin G_N r_plus r_minus = r_plus * r_minus / (4 * G_N) := by rfl

/-- BTZ black hole inverse Hawking temperature `β = 2π r_+ / (r_+² - r_-²)`. -/
noncomputable def btzBeta (r_plus r_minus : ℝ) : ℝ :=
  2 * Real.pi * r_plus / (r_plus ^ 2 - r_minus ^ 2)
theorem btzBeta_def :
    btzBeta = fun r_plus r_minus ↦ 2 * Real.pi * r_plus / (r_plus ^ 2 - r_minus ^ 2) := by rfl
@[simp] theorem btzBeta_apply (r_plus r_minus : ℝ) :
    btzBeta r_plus r_minus = 2 * Real.pi * r_plus / (r_plus ^ 2 - r_minus ^ 2) := by rfl

/-- BTZ Bekenstein-Hawking entropy `S_BH = 2π r_+ / (4 G_N)`. -/
noncomputable def btzHorizonEntropy (G_N r_plus : ℝ) : ℝ :=
  2 * Real.pi * r_plus / (4 * G_N)
theorem btzHorizonEntropy_def :
    btzHorizonEntropy = fun G_N r_plus ↦ 2 * Real.pi * r_plus / (4 * G_N) := by rfl
@[simp] theorem btzHorizonEntropy_apply (G_N r_plus : ℝ) :
    btzHorizonEntropy G_N r_plus = 2 * Real.pi * r_plus / (4 * G_N) := by rfl

/-- BTZ horizon angular velocity `Ω = r_- / r_+`. -/
noncomputable def btzOmega (r_plus r_minus : ℝ) : ℝ := r_minus / r_plus
theorem btzOmega_def : btzOmega = fun r_plus r_minus ↦ r_minus / r_plus := by rfl
@[simp] theorem btzOmega_apply (r_plus r_minus : ℝ) :
    btzOmega r_plus r_minus = r_minus / r_plus := by rfl

/-- BTZ left-moving energy `E_L = (E + J) / 2`. -/
noncomputable def btzEnergyL (G_N r_plus r_minus : ℝ) : ℝ :=
  (btzEnergy G_N r_plus r_minus + btzSpin G_N r_plus r_minus) / 2
theorem btzEnergyL_def : btzEnergyL = fun G_N r_plus r_minus ↦
    (btzEnergy G_N r_plus r_minus + btzSpin G_N r_plus r_minus) / 2 := by rfl
@[simp] theorem btzEnergyL_apply (G_N r_plus r_minus : ℝ) : btzEnergyL G_N r_plus r_minus =
    (btzEnergy G_N r_plus r_minus + btzSpin G_N r_plus r_minus) / 2 := by rfl

/-- BTZ right-moving energy `E_R = (E - J) / 2`. -/
noncomputable def btzEnergyR (G_N r_plus r_minus : ℝ) : ℝ :=
  (btzEnergy G_N r_plus r_minus - btzSpin G_N r_plus r_minus) / 2
theorem btzEnergyR_def : btzEnergyR = fun G_N r_plus r_minus ↦
    (btzEnergy G_N r_plus r_minus - btzSpin G_N r_plus r_minus) / 2 := by rfl
@[simp] theorem btzEnergyR_apply (G_N r_plus r_minus : ℝ) : btzEnergyR G_N r_plus r_minus =
    (btzEnergy G_N r_plus r_minus - btzSpin G_N r_plus r_minus) / 2 := by rfl

/-- BTZ left-moving inverse temperature `β_L = β (1 - Ω)`. -/
noncomputable def btzBetaL (r_plus r_minus : ℝ) : ℝ :=
  btzBeta r_plus r_minus * (1 - btzOmega r_plus r_minus)
theorem btzBetaL_def : btzBetaL = fun r_plus r_minus ↦
    btzBeta r_plus r_minus * (1 - btzOmega r_plus r_minus) := by rfl
@[simp] theorem btzBetaL_apply (r_plus r_minus : ℝ) :
    btzBetaL r_plus r_minus = btzBeta r_plus r_minus * (1 - btzOmega r_plus r_minus) := by rfl

/-- BTZ right-moving inverse temperature `β_R = β (1 + Ω)`. -/
noncomputable def btzBetaR (r_plus r_minus : ℝ) : ℝ :=
  btzBeta r_plus r_minus * (1 + btzOmega r_plus r_minus)
theorem btzBetaR_def : btzBetaR = fun r_plus r_minus ↦
    btzBeta r_plus r_minus * (1 + btzOmega r_plus r_minus) := by rfl
@[simp] theorem btzBetaR_apply (r_plus r_minus : ℝ) :
    btzBetaR r_plus r_minus = btzBeta r_plus r_minus * (1 + btzOmega r_plus r_minus) := by rfl

/-- Exact horizon formulas for chiral BTZ energies and temperatures, together with
`β = (β_R + β_L) / 2`. -/
theorem btz_chiral_identities {G_N r_plus r_minus : ℝ}
    (hrm : 0 ≤ r_minus) (hr : r_minus < r_plus) :
    btzEnergyL G_N r_plus r_minus = (r_plus + r_minus) ^ 2 / (16 * G_N) ∧
      btzEnergyR G_N r_plus r_minus = (r_plus - r_minus) ^ 2 / (16 * G_N) ∧
      btzBetaL r_plus r_minus = 2 * Real.pi / (r_plus + r_minus) ∧
      btzBetaR r_plus r_minus = 2 * Real.pi / (r_plus - r_minus) ∧
      btzBeta r_plus r_minus = (btzBetaR r_plus r_minus + btzBetaL r_plus r_minus) / 2 := by
  have hrp : 0 < r_plus := by linarith
  have hsq : r_plus ^ 2 - r_minus ^ 2 ≠ 0 := by nlinarith
  refine ⟨by simp; ring, by simp; ring, ?_, ?_, by simp; ring⟩
  · simp only [btzBetaL_apply, btzBeta_apply, btzOmega_apply]
    field_simp [hrp.ne', hsq, (by linarith : r_plus + r_minus ≠ 0)]; ring
  · simp only [btzBetaR_apply, btzBeta_apply, btzOmega_apply]
    field_simp [hrp.ne', hsq, (by linarith : r_plus - r_minus ≠ 0)]; ring

/-- Under the Brown-Henneaux relation `G_N = 3 / (2 c)` (`1 / (16 G_N) = c / 24`), the BTZ
Bekenstein-Hawking entropy and chiral inverse temperatures match the Cardy formulas exactly:
`S_BH = S_L + S_R`, `β_L = π √(c / (6 E_L))`, and `β_R = π √(c / (6 E_R))`. -/
theorem btz_entropy_and_temperatures_match_cardy {c r_plus r_minus : ℝ}
    (hc : 0 < c) (hrm : 0 ≤ r_minus) (hr : r_minus < r_plus) :
    btzHorizonEntropy (3 / (2 * c)) r_plus =
        cardyEntropyL c (btzEnergyL (3 / (2 * c)) r_plus r_minus) +
          cardyEntropyL c (btzEnergyR (3 / (2 * c)) r_plus r_minus) ∧
      btzBetaL r_plus r_minus = cardyBetaL c (btzEnergyL (3 / (2 * c)) r_plus r_minus) ∧
      btzBetaR r_plus r_minus = cardyBetaL c (btzEnergyR (3 / (2 * c)) r_plus r_minus) := by
  obtain ⟨hEL, hER, hBL, hBR, _⟩ := btz_chiral_identities (G_N := 3 / (2 * c)) hrm hr
  have hadd_pos : 0 < r_plus + r_minus := by linarith
  have hsub_pos : 0 < r_plus - r_minus := by linarith
  have hEL_c : btzEnergyL (3 / (2 * c)) r_plus r_minus = c / 24 * (r_plus + r_minus) ^ 2 := by
    rw [hEL]; field_simp [hc.ne']; ring
  have hER_c : btzEnergyR (3 / (2 * c)) r_plus r_minus = c / 24 * (r_plus - r_minus) ^ 2 := by
    rw [hER]; field_simp [hc.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [btzHorizonEntropy_apply, cardyEntropyL_apply, hEL_c, hER_c]
    rw [show c * (c / 24 * (r_plus + r_minus) ^ 2) / 6 = (c / 12 * (r_plus + r_minus)) ^ 2 by ring,
      show c * (c / 24 * (r_plus - r_minus) ^ 2) / 6 = (c / 12 * (r_plus - r_minus)) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]; field_simp [hc.ne']; ring
  · rw [hBL, cardyBetaL_apply, hEL_c, show c / (6 * (c / 24 * (r_plus + r_minus) ^ 2)) =
      (2 / (r_plus + r_minus)) ^ 2 by field_simp [hc.ne', hadd_pos.ne']; ring,
      Real.sqrt_sq (by positivity)]; ring
  · rw [hBR, cardyBetaL_apply, hER_c, show c / (6 * (c / 24 * (r_plus - r_minus) ^ 2)) =
      (2 / (r_plus - r_minus)) ^ 2 by field_simp [hc.ne', hsub_pos.ne']; ring,
      Real.sqrt_sq (by positivity)]; ring

/-- Near-extremal BTZ temperature ratio and scaling across sub-regimes `(i)–(iii)`:
`β / (β_R / 2) = 1 + β_L / β_R`, and setting `r_+ - r_- = δ c^(-α)` yields
`E_R = (δ² / 24) c^(1 - 2α)` and `β_R = (2π / δ) c^α`. -/
theorem btz_near_extremal_scaling {c r_plus r_minus δ α : ℝ}
    (hc : 0 < c) (hrm : 0 ≤ r_minus) (hr : r_minus < r_plus)
    (hgap : r_plus - r_minus = δ * c ^ (-α)) (hδ : 0 < δ) :
    btzBeta r_plus r_minus / (btzBetaR r_plus r_minus / 2) =
        1 + btzBetaL r_plus r_minus / btzBetaR r_plus r_minus ∧
      btzEnergyR (3 / (2 * c)) r_plus r_minus = (δ ^ 2 / 24) * c ^ (1 - 2 * α) ∧
      btzBetaR r_plus r_minus = (2 * Real.pi / δ) * c ^ α := by
  obtain ⟨_, hER, _, hBR, hBhalf⟩ := btz_chiral_identities (G_N := 3 / (2 * c)) hrm hr
  have hBR_pos : 0 < btzBetaR r_plus r_minus := by rw [hBR]; positivity
  refine ⟨by rw [hBhalf]; field_simp [hBR_pos.ne'], ?_, ?_⟩
  · rw [hER, hgap, show (δ * c ^ (-α)) ^ 2 / (16 * (3 / (2 * c))) =
        (δ ^ 2 / 24) * (c * (c ^ (-α)) ^ 2) by field_simp [hc.ne']; ring,
      show c * (c ^ (-α)) ^ 2 = c ^ (1 - 2 * α) by
        rw [← Real.rpow_natCast (c ^ (-α)) 2, ← Real.rpow_mul hc.le]
        nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; congr 1; push_cast; ring]
  · rw [hBR, hgap, Real.rpow_neg hc.le]; field_simp [hδ.ne', (Real.rpow_pos_of_pos hc α).ne']

end BTZThermodynamics

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on `(c = 30, ℰ_R = 6, J = 100, r_+ = 3, r_- = 1)`
jointly inhabiting the Liouville parameterization, Case-1 erratum discrepancy, and
BTZ-Cardy thermodynamic identification. -/
theorem ads3Spectrum_nonvacuous :
    0 < liouvilleB 30 ∧ liouvilleB 30 ≤ 1 ∧
      virasoroSMatrixIdSubIII 30 6 = 2 * virasoroSMatrixIdSubIIIPrinted 30 6 ∧
      ads3M3 30 100 ≠ ads3M2 30 100 ∧
      btzHorizonEntropy (3 / (2 * 30)) 3 =
        cardyEntropyL 30 (btzEnergyL (3 / (2 * 30)) 3 1) +
          cardyEntropyL 30 (btzEnergyR (3 / (2 * 30)) 3 1) := by
  have herr := eq_5_20_erratum (ℰ_R := 6) (c := 30) (J := 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨liouvilleB_pos (by norm_num), liouvilleB_le_one (by norm_num),
    herr.2.1, herr.2.2.2.2,
    (btz_entropy_and_temperatures_match_cardy (by norm_num) (by norm_num) (by norm_num)).1⟩

end NonVacuity

end Papers.arxiv_2608_02743
