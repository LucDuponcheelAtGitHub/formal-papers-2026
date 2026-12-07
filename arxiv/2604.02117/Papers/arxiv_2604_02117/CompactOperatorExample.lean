module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2604_02117.QuantumMetricBase
public import Papers.arxiv_2604_02117.UnitizationTrace
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Noncommutative Quantum Locally Compact Metric Space Counterexample on $\mathcal{K}(\ell^2)$

This module formalizes the noncommutative counterexample from Section 4 of `arXiv:2604.02117v2`
built on Latrémolière's truncation Lip-seminorms on the C⋆-algebra of compact operators
$\mathcal{K}(\ell^2(\mathbb{N}, \mathbb{C}))$:

For any sequence $(\alpha_n)_{n \in \mathbb{N}}$ in $\mathbb{R}$ bounded below by $\gamma > 0$ and
finite-rank coordinate projections $P_n$ onto $\{0, \dots, n\}$, setting
$L_\alpha(a) = \sup_n \alpha_n^{-1} \|P_n a P_n\|_{\mathrm{op}}$ yields
$L_\alpha(a) \le \gamma^{-1} \|a\|_{\mathrm{op}}$ everywhere on $\mathcal{K}(\ell^2)$. With the
diagonal subalgebra $\mathcal{D} \subseteq \mathcal{K}(\ell^2)$ containing the approximate unit
$(P_n)_{n \in \mathbb{N}}$, the triple $(\mathcal{K}(\ell^2), L_\alpha, \mathcal{D})$ is a genuine
quantum locally compact metric space
(`isQuantumLocallyCompactMetricSpace_compactTrunc`) whose local multipliers in
$\mathcal{D}$ are precisely the finitely supported diagonal operators
(`isLocalMultiplier_compactDiagSubalgebra_iff`), yet it is never a quantum Lipschitz
triple (`not_isQuantumLipschitzTriple_compactTrunc`) by infinite-dimensional domain
strictness on $(\mathcal{K}(\ell^2))^{+1}$. Moreover, $\mathcal{K}(\ell^2)$ admits no faithful
trace (`not_exists_faithful_trace_compact`).

## Main declarations

* `l2NatComplex`, `compactOperatorsSubalgebra`, `l2Basis`, `truncProj`, `truncProjCompact`
* `compactTruncLipSeminorm`, `compactTruncLipSeminorm_le`, `compactTruncLipSeminorm_lt_top`,
  `compactTruncLipSeminorm_eq_zero_iff`
* `compactDiagSubalgebra`, `containsApproximateUnit_compactDiagSubalgebra`,
  `isLipschitzTriple_compactTrunc`
* `isLocalMultiplier_compactDiagSubalgebra_iff`,
  `totallyBounded_mul_compactTrunc_of_truncProj_eq`,
  `isQuantumLocallyCompactMetricSpace_compactTrunc`
* `not_finiteDimensional_compactOperators`, `not_finiteDimensional_compactOperators_unitization`,
  `not_isUnitalCompactQuantumMetricSpace_compactTrunc`,
  `not_isQuantumLipschitzTriple_compactTrunc`, `not_exists_faithful_trace_compact`

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* `\label{e:non-qlt-noncomm}`: `l2NatComplex`, `compactOperatorsSubalgebra`, `truncProj`,
  `compactTruncLipSeminorm`, `compactTruncLipSeminorm_le`, `compactDiagSubalgebra`,
  `isLipschitzTriple_compactTrunc`, `isLocalMultiplier_compactDiagSubalgebra_iff`,
  `isQuantumLocallyCompactMetricSpace_compactTrunc`,
  `not_finiteDimensional_compactOperators_unitization`,
  `not_isQuantumLipschitzTriple_compactTrunc`, `not_exists_faithful_trace_compact`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology CStarAlgebra
open scoped CStarAlgebra ENNReal NNReal ComplexOrder ComplexStarModule InnerProductSpace lp

namespace Papers.arxiv_2604_02117

section CompactOperatorsAlgebra

/-- The separable infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev l2NatComplex : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The non-unital $*$-subalgebra of compact linear operators on a complex Hilbert space $H$. -/
def compactOperatorsSubalgebra (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T : H →L[ℂ] H | IsCompactOperator T}
  mul_mem' hS _ := IsCompactOperator.comp_clm hS _
  add_mem' hS hT := IsCompactOperator.add hS hT
  zero_mem' := isCompactOperator_zero
  smul_mem' c _ hT := IsCompactOperator.smul hT c
  star_mem' hT := IsCompactOperator.star hT

@[simp, grind =]
theorem mem_compactOperatorsSubalgebra_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} :
    T ∈ compactOperatorsSubalgebra H ↔ IsCompactOperator T := Iff.rfl

/-- `compactOperatorsSubalgebra H` is norm-closed in `H →L[ℂ] H`. -/
instance instIsClosedCompactOperatorsSubalgebra (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsClosed (compactOperatorsSubalgebra H : Set (H →L[ℂ] H)) := by
  change IsClosed {T : H →L[ℂ] H | IsCompactOperator ⇑T}
  exact isClosed_setOfPred_isCompactOperator

/-- `StarOrderedRing` structure on `compactOperatorsSubalgebra H` inherited from `H →L[ℂ] H`. -/
instance instStarOrderedRingCompactOperatorsSubalgebra (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    StarOrderedRing (compactOperatorsSubalgebra H) :=
  Subtype.starOrderedRing (𝕜 := ℂ) (compactOperatorsSubalgebra H)

/-- `compactOperatorsSubalgebra H` absorbs left multiplication by arbitrary bounded operators. -/
theorem compactOperatorsSubalgebra_mul_mem_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : T ∈ compactOperatorsSubalgebra H) : S * T ∈ compactOperatorsSubalgebra H :=
  IsCompactOperator.clm_comp hT S

/-- `compactOperatorsSubalgebra H` absorbs right multiplication by arbitrary bounded operators. -/
theorem compactOperatorsSubalgebra_mul_mem_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (T : H →L[ℂ] H)
    (hS : S ∈ compactOperatorsSubalgebra H) : S * T ∈ compactOperatorsSubalgebra H :=
  IsCompactOperator.comp_clm hS T

/-- The $n$-th standard orthonormal basis vector $e_n \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
def l2Basis (n : ℕ) : l2NatComplex := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1

/-- Coordinate evaluation of `l2Basis n`. -/
theorem l2Basis_apply (n k : ℕ) : l2Basis n k = if k = n then 1 else 0 := by
  rw [l2Basis, lp.single_apply, Pi.single_apply]

private lemma l2Basis_ne_zero (n : ℕ) : l2Basis n ≠ 0 := by
  intro h; have := congrArg (fun x : l2NatComplex ↦ x n) h; simp [l2Basis_apply] at this

private lemma l2Basis_inner (m n : ℕ) : ⟪l2Basis m, l2Basis n⟫_ℂ = if m = n then 1 else 0 := by
  rw [l2Basis, lp.inner_single_left, l2Basis_apply]; by_cases h : m = n <;> simp [h]

private lemma one_le_dist_l2Basis_of_ne {i j : ℕ} (hij : i ≠ j) :
    1 ≤ dist (l2Basis i) (l2Basis j) := by
  rw [dist_eq_norm]
  calc (1 : ℝ) = ‖(l2Basis i - l2Basis j) i‖ := by
        rw [lp.coeFn_sub, Pi.sub_apply, l2Basis_apply, l2Basis_apply]; simp [hij]
    _ ≤ ‖l2Basis i - l2Basis j‖ := lp.norm_apply_le_norm (by norm_num) _ i

private lemma clm_eq_of_l2Basis_eq {S T : l2NatComplex →L[ℂ] l2NatComplex}
    (h : ∀ i : ℕ, S (l2Basis i) = T (l2Basis i)) : S = T := by
  apply ContinuousLinearMap.ext; intro y
  have hsum : HasSum (fun i : ℕ ↦ (y i) • l2Basis i) y := by
    refine (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y).congr_fun fun i ↦ ?_
    rw [l2Basis, ← lp.single_smul, smul_eq_mul, mul_one]
  have h1 := hsum.mapL S
  have h2 := hsum.mapL T
  have hterm : ∀ i : ℕ, S ((y i) • l2Basis i) = T ((y i) • l2Basis i) := fun i ↦ by
    rw [map_smul, map_smul, h i]
  simp_rw [hterm] at h1
  exact h1.unique h2

private lemma rankOne_mem_compactOperatorsSubalgebra (u v : l2NatComplex) :
    InnerProductSpace.rankOne ℂ u v ∈ compactOperatorsSubalgebra l2NatComplex := by
  rw [mem_compactOperatorsSubalgebra_iff]
  have hfactor : ((InnerProductSpace.rankOne ℂ u v : l2NatComplex →L[ℂ] l2NatComplex) :
      l2NatComplex →ₗ[ℂ] l2NatComplex) =
      (ContinuousLinearMap.toSpanSingleton ℂ u).toLinearMap ∘ₗ (innerSL ℂ v).toLinearMap := rfl
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [hfactor]; exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

/-- Finite-rank orthogonal projection $P_n$ onto coordinates $\{0, \dots, n\}$. -/
def truncProj (n : ℕ) : l2NatComplex →L[ℂ] l2NatComplex :=
  lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) (Finset.range (n + 1))

@[simp, grind =]
theorem truncProj_apply (n : ℕ) (x : l2NatComplex) (k : ℕ) :
    truncProj n x k = if k ≤ n then x k else 0 := by
  simp [truncProj, lp.diagonalTruncation_apply]

/-- Composition of two coordinate truncation projections equals truncation at `min m n`. -/
theorem truncProj_mul_truncProj (m n : ℕ) : truncProj m * truncProj n = truncProj (min m n) := by
  ext x k; change truncProj m (truncProj n x) k = truncProj (min m n) x k
  by_cases hm : k ≤ m <;> by_cases hn : k ≤ n <;> simp [hm, hn]

/-- Each coordinate truncation projection `truncProj n` is idempotent. -/
theorem truncProj_mul_self (n : ℕ) : truncProj n * truncProj n = truncProj n := by
  rw [truncProj_mul_truncProj, min_self]

/-- Each coordinate truncation projection `truncProj n` is self-adjoint. -/
theorem isSelfAdjoint_truncProj (n : ℕ) : IsSelfAdjoint (truncProj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
  by_cases hk : k ≤ n <;> simp [hk]

/-- Each coordinate truncation projection `truncProj n` has operator norm at most `1`. -/
theorem norm_truncProj_le (n : ℕ) : ‖truncProj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine lp.norm_mono (by norm_num) fun k ↦ ?_; by_cases hk : k ≤ n <;> simp [hk]

/-- Each coordinate truncation projection `truncProj n` is a compact operator. -/
theorem isCompactOperator_truncProj (n : ℕ) : IsCompactOperator (truncProj n) := by
  have hrank : ((truncProj n : l2NatComplex →L[ℂ] l2NatComplex) :
      l2NatComplex →ₗ[ℂ] l2NatComplex).HasFiniteRange := by
    have hle := lp.rank_diagonalTruncation_range_le (p := 2) (1 : ℓ^∞(ℕ, ℂ)) (n + 1)
    change (truncProj n).rank ≤ ↑(n + 1) at hle
    exact Module.Finite.iff_fg.mp (Module.rank_lt_aleph0_iff.mp
      (hle.trans_lt (Cardinal.natCast_lt_aleph0)))
  exact hrank.isCompactOperator

/-- `truncProj n` viewed as an element of `compactOperatorsSubalgebra l2NatComplex`. -/
def truncProjCompact (n : ℕ) : compactOperatorsSubalgebra l2NatComplex :=
  ⟨truncProj n, isCompactOperator_truncProj n⟩

@[simp, grind =]
theorem coe_truncProjCompact (n : ℕ) :
    (truncProjCompact n : l2NatComplex →L[ℂ] l2NatComplex) = truncProj n := rfl

/-- Product formula for `truncProjCompact`. -/
theorem truncProjCompact_mul_truncProjCompact (m n : ℕ) :
    truncProjCompact m * truncProjCompact n = truncProjCompact (min m n) :=
  Subtype.ext (truncProj_mul_truncProj m n)

private lemma truncProj_l2Basis (N i : ℕ) :
    truncProj N (l2Basis i) = if i ≤ N then l2Basis i else 0 := by
  apply lp.ext; funext k
  by_cases hi : i ≤ N <;> rcases eq_or_ne k i with rfl | hki
  · simp [truncProj_apply, l2Basis_apply, hi]
  · simp [truncProj_apply, l2Basis_apply, hi, hki]
  · simp [truncProj_apply, hi]
  · simp [truncProj_apply, l2Basis_apply, hi, hki]

private lemma truncProjCompact_nonneg (n : ℕ) : 0 ≤ truncProjCompact n := by
  have heq : truncProjCompact n = star (truncProjCompact n) * truncProjCompact n := by
    apply Subtype.ext
    have hstar : star (truncProjCompact n) = truncProjCompact n :=
      Subtype.ext (isSelfAdjoint_truncProj n).star_eq
    rw [hstar]; exact (truncProj_mul_self n).symm
  rw [heq]; exact star_mul_self_nonneg _

end CompactOperatorsAlgebra

section CompactTruncLipSeminorm

/-- Truncation extended Lip-seminorm
$L_\alpha(a) = \sup_n \alpha_n^{-1} \|P_n a P_n\|_{\mathrm{op}}$ on
$\mathcal{K}(\ell^2(\mathbb{N}, \mathbb{C}))$ for $\alpha_n \ge \gamma > 0$. -/
def compactTruncLipSeminorm (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (hα : ∀ n : ℕ, γ ≤ α n) :
    ExtendedLipSeminorm (compactOperatorsSubalgebra l2NatComplex) where
  toFun a := ⨆ n : ℕ, ENNReal.ofReal
    ((α n)⁻¹ * ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖)
  map_zero' := by simp
  map_add_le' a b := by
    refine iSup_le fun n ↦ ?_; have hα_pos : 0 < α n := hγ.trans_le (hα n)
    have hadd : truncProj n ∘L ((a + b : compactOperatorsSubalgebra l2NatComplex) :
        l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n =
        truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n +
        truncProj n ∘L (b : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n := by ext x k; simp
    have hle : (α n)⁻¹ * ‖truncProj n ∘L ((a + b : compactOperatorsSubalgebra l2NatComplex) :
        l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ ≤
        (α n)⁻¹ * ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ +
        (α n)⁻¹ * ‖truncProj n ∘L (b : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ := by
      rw [hadd, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hα_pos.le)
    have ha_le := le_iSup (fun m : ℕ ↦ ENNReal.ofReal ((α m)⁻¹ *
      ‖truncProj m ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj m‖)) n
    have hb_le := le_iSup (fun m : ℕ ↦ ENNReal.ofReal ((α m)⁻¹ *
      ‖truncProj m ∘L (b : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj m‖)) n
    exact (ENNReal.ofReal_le_ofReal hle).trans ((ENNReal.ofReal_add (by positivity)
      (by positivity)).le.trans (add_le_add ha_le hb_le))
  map_smul_eq_mul' c a := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((α n)⁻¹ * ‖truncProj n ∘L
        ((c • a : compactOperatorsSubalgebra l2NatComplex) : l2NatComplex →L[ℂ] l2NatComplex) ∘L
        truncProj n‖) = (‖c‖₊ : ℝ≥0∞) * ENNReal.ofReal ((α n)⁻¹ *
        ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖) := fun n ↦ by
      have hsm : truncProj n ∘L ((c • a : compactOperatorsSubalgebra l2NatComplex) :
          l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n =
          c • (truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n) := by
        ext x k; simp
      rw [hsm, norm_smul, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg c),
        ENNReal.coe_nnreal_eq, coe_nnNorm]
    simp_rw [hterm, ← ENNReal.mul_iSup]
  map_star' a := iSup_congr fun n ↦ by
    have hst : truncProj n ∘L ((star a : compactOperatorsSubalgebra l2NatComplex) :
        l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n =
        star (truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n) := by
      change truncProj n * star (a : l2NatComplex →L[ℂ] l2NatComplex) * truncProj n =
        star (truncProj n * (a : l2NatComplex →L[ℂ] l2NatComplex) * truncProj n)
      simp only [star_mul, (isSelfAdjoint_truncProj n).star_eq, mul_assoc]
    rw [hst, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]

@[simp, grind =]
theorem compactTruncLipSeminorm_apply (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (a : compactOperatorsSubalgebra l2NatComplex) :
    compactTruncLipSeminorm α hγ hα a = ⨆ n : ℕ, ENNReal.ofReal
      ((α n)⁻¹ * ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖) := rfl

/-- Uniform operator-norm bound `L_α(a) ≤ γ⁻¹ * ‖a‖` on
`compactOperatorsSubalgebra l2NatComplex`. -/
theorem compactTruncLipSeminorm_le (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (a : compactOperatorsSubalgebra l2NatComplex) :
    compactTruncLipSeminorm α hγ hα a ≤ ENNReal.ofReal (γ⁻¹ * ‖a‖) := by
  refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
  have hinv : (α n)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ (hα n)
  have hnorm : ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ ≤ ‖a‖ :=
    calc ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖
        ≤ ‖truncProj n‖ * ‖(a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖(a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ :=
          mul_le_mul_of_nonneg_right (norm_truncProj_le n) (norm_nonneg _)
      _ ≤ 1 * (‖(a : l2NatComplex →L[ℂ] l2NatComplex)‖ * ‖truncProj n‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) zero_le_one
      _ ≤ 1 * (‖(a : l2NatComplex →L[ℂ] l2NatComplex)‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_truncProj_le n)
            (norm_nonneg _)) zero_le_one
      _ = ‖a‖ := by change 1 * (‖a‖ * 1) = ‖a‖; ring
  exact mul_le_mul hinv hnorm (norm_nonneg _) (inv_pos.mpr hγ).le

/-- Every compact operator lies in the Lipschitz domain of `compactTruncLipSeminorm α hγ hα`. -/
theorem compactTruncLipSeminorm_lt_top (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (a : compactOperatorsSubalgebra l2NatComplex) :
    compactTruncLipSeminorm α hγ hα a < ⊤ :=
  (compactTruncLipSeminorm_le α hγ hα a).trans_lt ENNReal.ofReal_lt_top

/-- Every element of $(K(\ell^2))^{+1}$ lies in the Lipschitz domain of
`extendUnitizationLip (compactTruncLipSeminorm α hγ hα)`. -/
theorem compactTruncLipSeminorm_extendUnitization_lt_top (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (x : (compactOperatorsSubalgebra l2NatComplex)⁺¹) :
    extendUnitizationLip (compactTruncLipSeminorm α hγ hα) x < ⊤ :=
  compactTruncLipSeminorm_lt_top α hγ hα x.snd

private lemma tendsto_truncProj_apply (x : l2NatComplex) :
    Tendsto (fun n : ℕ ↦ truncProj n x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (x k)) atTop (𝓝 x) :=
    (lp.hasSum_single (by norm_num) x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun n ↦ ?_; apply lp.ext; funext j
  rw [lp.coeFn_sum, Finset.sum_apply, truncProj_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single]
  by_cases hj : j ≤ n <;> simp [hj, Finset.mem_range]

private lemma tendsto_truncProj_comp (a : compactOperatorsSubalgebra l2NatComplex) :
    Tendsto (fun n : ℕ ↦ truncProjCompact n * a) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC_comp, hC_sub⟩ :=
    (mem_compactOperatorsSubalgebra_iff.mp a.2).image_closedBall_subset_compact 1
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hC_comp.finite_cover_balls (e := ε / 4) (by positivity)
  have hconv : ∀ y ∈ t, ∃ N : ℕ, ∀ n ≥ N, ‖(1 - truncProj n) y‖ < ε / 4 := fun y _ ↦ by
    have hy : Tendsto (fun n : ℕ ↦ ‖y - truncProj n y‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_truncProj_apply y)).congr fun n ↦
        norm_sub_rev _ _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 4) (by positivity)
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, sub_apply] using hN n hn⟩
  choose N_of hN_of using fun y (hy : y ∈ t) ↦ hconv y hy
  let t' : Finset l2NatComplex := ht_fin.toFinset
  let fN : {y // y ∈ t'} → ℕ := fun y ↦ N_of y.1 (ht_fin.mem_toFinset.mp y.2)
  refine ⟨t'.attach.sup fN, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  change ‖truncProj n * (a : l2NatComplex →L[ℂ] l2NatComplex) -
      (a : l2NatComplex →L[ℂ] l2NatComplex)‖ < ε
  rw [norm_sub_rev]
  have hnorm_le : ‖(a : l2NatComplex →L[ℂ] l2NatComplex) -
      truncProj n * (a : l2NatComplex →L[ℂ] l2NatComplex)‖ ≤ 3 * ε / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp only [hx0, map_zero, norm_zero, mul_zero]; positivity
    have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : l2NatComplex := ((‖x‖ : ℝ)⁻¹ : ℂ) • x
    have hu_norm : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxnorm_pos.ne']
    have hau_mem : (a : l2NatComplex →L[ℂ] l2NatComplex) u ∈ C :=
      hC_sub ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm, rfl⟩
    obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hau_mem)
    have hny : ‖(1 - truncProj n) y‖ < ε / 4 := hN_of y hy_t n (le_trans (Finset.le_sup (f := fN)
      (Finset.mem_attach t' ⟨y, ht_fin.mem_toFinset.mpr hy_t⟩)) hn)
    have h1Q : ‖(1 : l2NatComplex →L[ℂ] l2NatComplex) - truncProj n‖ ≤ 2 := by
      have h1 : ‖(1 : l2NatComplex →L[ℂ] l2NatComplex)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith [norm_sub_le (1 : l2NatComplex →L[ℂ] l2NatComplex) (truncProj n),
        norm_truncProj_le n]
    have hdist : ‖(a : l2NatComplex →L[ℂ] l2NatComplex) u - y‖ < ε / 4 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hy_ball
    have hQu : ‖(1 - truncProj n) ((a : l2NatComplex →L[ℂ] l2NatComplex) u)‖ < 3 * ε / 4 := by
      have hmul_le : ‖(1 : l2NatComplex →L[ℂ] l2NatComplex) - truncProj n‖ *
          ‖(a : l2NatComplex →L[ℂ] l2NatComplex) u - y‖ ≤ 2 * (ε / 4) :=
        mul_le_mul h1Q hdist.le (norm_nonneg _) zero_le_two
      calc ‖(1 - truncProj n) ((a : l2NatComplex →L[ℂ] l2NatComplex) u)‖
          = ‖(1 - truncProj n) ((a : l2NatComplex →L[ℂ] l2NatComplex) u - y) +
              (1 - truncProj n) y‖ := by rw [map_sub, sub_add_cancel]
        _ ≤ ‖(1 - truncProj n) ((a : l2NatComplex →L[ℂ] l2NatComplex) u - y)‖ +
              ‖(1 - truncProj n) y‖ := norm_add_le _ _
        _ ≤ ‖(1 : l2NatComplex →L[ℂ] l2NatComplex) - truncProj n‖ *
              ‖(a : l2NatComplex →L[ℂ] l2NatComplex) u - y‖ + ‖(1 - truncProj n) y‖ :=
            add_le_add ((1 - truncProj n).le_opNorm _) le_rfl
        _ < 2 * (ε / 4) + ε / 4 := by linarith
        _ = 3 * ε / 4 := by ring
    have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • u := by simp [u, hxnorm_pos.ne']
    have hrew : ((a : l2NatComplex →L[ℂ] l2NatComplex) -
        truncProj n * (a : l2NatComplex →L[ℂ] l2NatComplex)) x =
        ((‖x‖ : ℝ) : ℂ) • (1 - truncProj n) ((a : l2NatComplex →L[ℂ] l2NatComplex) u) := by
      conv_lhs => rw [hx_eq]
      rw [map_smul]; rfl
    rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right hQu.le (norm_nonneg x)
  linarith

private lemma tendsto_comp_truncProj (a : compactOperatorsSubalgebra l2NatComplex) :
    Tendsto (fun n : ℕ ↦ a * truncProjCompact n) atTop (𝓝 a) := by
  have hstar :
      Tendsto (fun n : ℕ ↦ star (truncProjCompact n * star a)) atTop (𝓝 (star (star a))) :=
    (continuous_star.tendsto (star a)).comp (tendsto_truncProj_comp (star a))
  rw [star_star] at hstar; refine hstar.congr fun n ↦ ?_
  have hP : star (truncProjCompact n) = truncProjCompact n :=
    Subtype.ext (isSelfAdjoint_truncProj n).star_eq
  rw [star_mul, star_star, hP]

/-- Kernel characterization of `compactTruncLipSeminorm`: `L_α(a) = 0 ↔ a = 0`. -/
theorem compactTruncLipSeminorm_eq_zero_iff (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (a : compactOperatorsSubalgebra l2NatComplex) :
    compactTruncLipSeminorm α hγ hα a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ (compactTruncLipSeminorm α hγ hα).map_zero⟩
  have hzero_n : ∀ n : ℕ, truncProjCompact n * a * truncProjCompact n = 0 := fun n ↦ by
    have hle : ENNReal.ofReal ((α n)⁻¹ * ‖truncProj n ∘L
        (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖) ≤ 0 := by
      calc ENNReal.ofReal ((α n)⁻¹ * ‖truncProj n ∘L
            (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖)
          ≤ compactTruncLipSeminorm α hγ hα a :=
            le_iSup (fun m : ℕ ↦ ENNReal.ofReal ((α m)⁻¹ * ‖truncProj m ∘L
              (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj m‖)) n
        _ = 0 := h0
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hα_pos : 0 < (α n)⁻¹ := inv_pos.mpr (hγ.trans_le (hα n))
    have hnorm0 : ‖truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖ = 0 := by
      nlinarith [norm_nonneg (truncProj n ∘L (a : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n)]
    rw [norm_eq_zero] at hnorm0; exact Subtype.ext hnorm0
  have hlim : Tendsto (fun n : ℕ ↦ truncProjCompact n * a * truncProjCompact n) atTop (𝓝 a) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_truncProj_comp a)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_comp_truncProj a)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) (by simpa using h1.add h2)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdecomp : truncProjCompact n * a * truncProjCompact n - a =
        truncProjCompact n * (a * truncProjCompact n - a) + (truncProjCompact n * a - a) := by
      rw [mul_sub, ← mul_assoc, sub_add_sub_cancel]
    calc ‖truncProjCompact n * a * truncProjCompact n - a‖
        = ‖truncProjCompact n * (a * truncProjCompact n - a) + (truncProjCompact n * a - a)‖ := by
          rw [hdecomp]
      _ ≤ ‖truncProjCompact n‖ * ‖a * truncProjCompact n - a‖ + ‖truncProjCompact n * a - a‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ 1 * ‖a * truncProjCompact n - a‖ + ‖truncProjCompact n * a - a‖ := by
          gcongr; exact norm_truncProj_le n
      _ = ‖truncProjCompact n * a - a‖ + ‖a * truncProjCompact n - a‖ := by ring
  exact tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := (0 : compactOperatorsSubalgebra l2NatComplex))).congr
      fun n ↦ (hzero_n n).symm)

/-- The diagonal subalgebra $\mathcal{D} \subseteq \mathcal{K}(\ell^2)$ consisting of compact
operators that are diagonal in the standard orthonormal basis $(e_n)_{n \in \mathbb{N}}$. -/
def compactDiagSubalgebra :
    NonUnitalStarSubalgebra ℂ (compactOperatorsSubalgebra l2NatComplex) where
  carrier := {a | ∀ i j : ℕ, i ≠ j →
    (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) j = 0}
  mul_mem' {a b} ha hb i j hij := by
    have hbi : (b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) =
        ((b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i) • l2Basis i := by
      apply lp.ext; funext k; by_cases hki : k = i
      · subst hki; simp [l2Basis_apply]
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hki), mul_zero, hb i k (Ne.symm hki)]
    change ((a : l2NatComplex →L[ℂ] l2NatComplex) ((b : l2NatComplex →L[ℂ] l2NatComplex)
      (l2Basis i))) j = 0
    rw [hbi, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ha i j hij, mul_zero]
  add_mem' {a b} ha hb i j hij := by
    change (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) j +
      (b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {a} ha i j hij := by
    change c * (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) j = 0; rw [ha i j hij, mul_zero]
  star_mem' {a} ha i j hij := by
    have h1 : (star (a : l2NatComplex →L[ℂ] l2NatComplex)) (l2Basis i) j =
        ⟪l2Basis j, (ContinuousLinearMap.adjoint
          (a : l2NatComplex →L[ℂ] l2NatComplex)) (l2Basis i)⟫_ℂ := by
      dsimp only [l2Basis]; rw [← ContinuousLinearMap.star_eq_adjoint, lp.inner_single_left]; simp
    have h2 : ⟪l2Basis j, (ContinuousLinearMap.adjoint
        (a : l2NatComplex →L[ℂ] l2NatComplex)) (l2Basis i)⟫_ℂ =
        star ((a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis j) i) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      dsimp only [l2Basis]; rw [lp.inner_single_right]; simp
    change (star (a : l2NatComplex →L[ℂ] l2NatComplex)) (l2Basis i) j = 0
    rw [h1, h2, ha j i hij.symm, star_zero]

private lemma diag_apply_l2Basis {c : compactOperatorsSubalgebra l2NatComplex}
    (hc : c ∈ compactDiagSubalgebra) (i : ℕ) :
    (c : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) =
      ((c : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i) • l2Basis i := by
  apply lp.ext; funext k; by_cases hki : k = i
  · subst hki; simp [l2Basis_apply]
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hki), mul_zero, hc i k (Ne.symm hki)]

/-- `compactDiagSubalgebra` is norm-closed in `compactOperatorsSubalgebra l2NatComplex`. -/
theorem isClosed_compactDiagSubalgebra :
    IsClosed (compactDiagSubalgebra : Set (compactOperatorsSubalgebra l2NatComplex)) := by
  have heq : (compactDiagSubalgebra : Set (compactOperatorsSubalgebra l2NatComplex)) =
      ⋂ (i : ℕ) (j : ℕ) (_ : i ≠ j),
        {a : compactOperatorsSubalgebra l2NatComplex |
          (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) j = 0} := by
    ext a; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 j).continuous.comp
      ((ContinuousLinearMap.apply ℂ l2NatComplex (l2Basis i)).continuous.comp
        continuous_subtype_val)) continuous_const

/-- `compactDiagSubalgebra` is a commutative $*$-subalgebra of
`compactOperatorsSubalgebra l2NatComplex`. -/
theorem isMulCommutative_compactDiagSubalgebra : IsMulCommutative compactDiagSubalgebra := by
  constructor; constructor; intro ⟨a, ha⟩ ⟨b, hb⟩
  refine Subtype.ext (Subtype.ext (clm_eq_of_l2Basis_eq fun i ↦ ?_))
  change (a : l2NatComplex →L[ℂ] l2NatComplex)
      ((b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)) =
    (b : l2NatComplex →L[ℂ] l2NatComplex)
      ((a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i))
  set αi : ℂ := (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i
  set βi : ℂ := (b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i
  have ha1 := diag_apply_l2Basis ha i; have hb1 := diag_apply_l2Basis hb i
  calc (a : l2NatComplex →L[ℂ] l2NatComplex) ((b : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i))
      = (βi * αi) • l2Basis i := by rw [hb1, map_smul, ha1, smul_smul]
    _ = (αi * βi) • l2Basis i := by rw [mul_comm]
    _ = (b : l2NatComplex →L[ℂ] l2NatComplex)
          ((a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)) := by
        rw [ha1, map_smul, hb1, smul_smul]

/-- Every coordinate truncation projection `truncProjCompact n` belongs to
`compactDiagSubalgebra`. -/
theorem truncProjCompact_mem_compactDiagSubalgebra (n : ℕ) :
    truncProjCompact n ∈ compactDiagSubalgebra := fun i j hij ↦ by
  rw [coe_truncProjCompact, truncProj_apply, l2Basis_apply]
  by_cases hjn : j ≤ n <;> simp [hjn, hij.symm]

/-- `compactDiagSubalgebra` contains an increasing approximate unit for
`compactOperatorsSubalgebra l2NatComplex`, namely `(P_n)`. -/
theorem containsApproximateUnit_compactDiagSubalgebra :
    ContainsApproximateUnit compactDiagSubalgebra := by
  refine ⟨Filter.map truncProjCompact atTop, ?_, ?_⟩
  · refine ⟨⟨fun a ↦ ?_, fun a ↦ ?_⟩, ?_, ?_⟩
    · exact tendsto_map'_iff.mpr (tendsto_comp_truncProj a)
    · exact tendsto_map'_iff.mpr (tendsto_truncProj_comp a)
    · exact eventually_map.mpr (Eventually.of_forall truncProjCompact_nonneg)
    · exact eventually_map.mpr (Eventually.of_forall norm_truncProj_le)
  · exact eventually_map.mpr (Eventually.of_forall truncProjCompact_mem_compactDiagSubalgebra)

/-- `(K(ℓ²), L_α, 𝒟)` is a Lipschitz triple for any sequence `α` bounded below by `γ > 0`. -/
theorem isLipschitzTriple_compactTrunc (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) :
    IsLipschitzTriple (extendUnitizationLip (compactTruncLipSeminorm α hγ hα))
      compactDiagSubalgebra where
  isLipschitzPair := by
    refine ⟨?_, fun x hx ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
    · rw [dense_iff_closure_eq]
      have huniv :
          ((extendUnitizationLip (compactTruncLipSeminorm α hγ hα)).lipschitzSubmodule :
            Set (compactOperatorsSubalgebra l2NatComplex)⁺¹) = Set.univ := by
        ext y; simp only [SetLike.mem_coe, ExtendedLipSeminorm.mem_lipschitzSubmodule_iff,
          Set.mem_univ, iff_true]
        exact compactTruncLipSeminorm_extendUnitization_lt_top α hγ hα y
      rw [huniv, closure_univ]
    · have hsnd0 : x.snd = 0 := (compactTruncLipSeminorm_eq_zero_iff α hγ hα x.snd).mp h0
      have hfst : star x.fst = x.fst := by
        simpa [Unitization.fst_star] using
          congrArg (fun z : (compactOperatorsSubalgebra l2NatComplex)⁺¹ ↦ z.fst) hx.star_eq
      have him : x.fst = (x.fst.re : ℂ) := (Complex.conj_eq_iff_re.mp hfst).symm
      refine ⟨x.fst.re, ?_⟩
      conv_lhs =>
        rw [← Unitization.inl_fst_add_inr_snd_eq x, hsnd0, Unitization.inr_zero, add_zero, him,
          ← Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
    · rintro ⟨r, rfl⟩
      rw [ExtendedLipSeminorm.map_smul,
        vanishesOnScalars_extendUnitizationLip (compactTruncLipSeminorm α hγ hα), mul_zero]
  isClosed := isClosed_compactDiagSubalgebra
  isMulCommutative := isMulCommutative_compactDiagSubalgebra
  containsApproximateUnit := containsApproximateUnit_compactDiagSubalgebra

private lemma truncProj_apply_eq_sum (N : ℕ) (z : l2NatComplex) :
    truncProj N z = ∑ j ∈ Finset.range (N + 1), (z j) • l2Basis j := by
  apply lp.ext; funext m; rw [truncProj_apply, lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ j : ℕ, ((z j) • l2Basis j) m = if m = j then z j else 0 := fun j ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm : m ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjm)
    · intro hm'; exact False.elim (hm' (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hmj : m ≠ j := fun h ↦ hm (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hmj)

private lemma truncProj_sandwich_eq_sum (N : ℕ) (S : l2NatComplex →L[ℂ] l2NatComplex) :
    truncProj N ∘L S ∘L truncProj N =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (S (l2Basis p.2) p.1) • InnerProductSpace.rankOne ℂ (l2Basis p.1) (l2Basis p.2) := by
  ext z k; change (truncProj N (S (truncProj N z))) k = _
  rw [truncProj_apply_eq_sum N z, map_sum, map_sum, sum_apply]
  simp_rw [map_smul, smul_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_product_right]
  by_cases hk : k ≤ N
  · have hinner_z : ∀ j : ℕ, ⟪l2Basis j, z⟫_ℂ = z j := fun j ↦ by
      dsimp only [l2Basis]; rw [lp.inner_single_left]; simp
    simp_rw [InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hinner_z]
    have hrhs : ∀ j : ℕ, (∑ i ∈ Finset.range (N + 1),
        (S (l2Basis j)) i * (z j * l2Basis i k)) = z j * (S (l2Basis j)) k := fun j ↦ by
      rw [Finset.sum_eq_single k]
      · rw [l2Basis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
      · intro i _ hik; rw [l2Basis_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hik.symm)]; ring
      · intro hk'; exact False.elim (hk' (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    simp_rw [hrhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change z j * (truncProj N (S (l2Basis j))) k = z j * (S (l2Basis j)) k
    rw [truncProj_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  · have hlhs : ∀ j : ℕ, (truncProj N (S (l2Basis j))) k = 0 := fun j ↦ by
      rw [truncProj_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hlhs j, mul_zero]]; symm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hki : k ≠ i := fun h ↦ hk (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      l2Basis_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki), mul_zero, mul_zero]

/-- Local total boundedness of `(K(ℓ²), L_α)` on finitely supported multipliers: for `a, b ∈ K(ℓ²)`
supported on the first `N + 1` coordinates (`a P_N = a` and `P_N b = b`), multiplying the
`unitizationCharacter`-centered self-adjoint Lip-unit ball by `a` and `b` is totally bounded. -/
theorem totallyBounded_mul_compactTrunc_of_truncProj_eq (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) (N : ℕ) {a b : compactOperatorsSubalgebra l2NatComplex}
    (ha : a * truncProjCompact N = a) (hb : truncProjCompact N * b = b) :
    TotallyBounded ((fun x : (compactOperatorsSubalgebra l2NatComplex)⁺¹ ↦
      (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) * x *
        (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)) ''
      {x : (compactOperatorsSubalgebra l2NatComplex)⁺¹ | IsSelfAdjoint x ∧
        extendUnitizationLip (compactTruncLipSeminorm α hγ hα) x ≤ 1 ∧
        unitizationCharacter (compactOperatorsSubalgebra l2NatComplex) x = 0}) := by
  let fRank : ℕ × ℕ → l2NatComplex →L[ℂ] l2NatComplex :=
    fun p ↦ InnerProductSpace.rankOne ℂ (l2Basis p.1) (l2Basis p.2)
  let s : Set (l2NatComplex →L[ℂ] l2NatComplex) :=
    fRank '' ↑(Finset.range (N + 1) ×ˢ Finset.range (N + 1))
  let W : Submodule ℂ (l2NatComplex →L[ℂ] l2NatComplex) := Submodule.span ℂ s
  have hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    ((Finset.finite_toSet (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).image fRank)
  have hW_proper : ProperSpace W := FiniteDimensional.proper ℂ W
  have hW_le : W ≤ (compactOperatorsSubalgebra l2NatComplex).toSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨⟨i, j⟩, _, rfl⟩
    exact rankOne_mem_compactOperatorsSubalgebra (l2Basis i) (l2Basis j)
  have hαN_pos : 0 < α N := hγ.trans_le (hα N)
  let Φ : W → (compactOperatorsSubalgebra l2NatComplex)⁺¹ := fun w ↦
    (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
      ((⟨(w : l2NatComplex →L[ℂ] l2NatComplex), hW_le w.2⟩ :
        compactOperatorsSubalgebra l2NatComplex) : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
      (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)
  have hΦ_lip : LipschitzWith (‖a‖₊ * ‖b‖₊) Φ := by
    intro w₁ w₂
    rw [edist_dist, edist_dist, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ENNReal.coe_mul]
    set d : compactOperatorsSubalgebra l2NatComplex :=
      ⟨(w₁ : l2NatComplex →L[ℂ] l2NatComplex) - (w₂ : l2NatComplex →L[ℂ] l2NatComplex),
        hW_le (w₁ - w₂).2⟩
    have hsub : Φ w₁ - Φ w₂ = (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
        (d : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
        (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹) := by
      dsimp [Φ, d]; rw [← sub_mul, ← mul_sub, ← Unitization.inr_sub]; rfl
    have hd_norm : ‖d‖ = ‖(w₁ : l2NatComplex →L[ℂ] l2NatComplex) -
        (w₂ : l2NatComplex →L[ℂ] l2NatComplex)‖ := rfl
    have hnorm : ‖Φ w₁ - Φ w₂‖ ≤ ‖a‖ * ‖b‖ *
        ‖(w₁ : l2NatComplex →L[ℂ] l2NatComplex) -
          (w₂ : l2NatComplex →L[ℂ] l2NatComplex)‖ := by
      rw [hsub]
      calc ‖(a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (d : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖
          ≤ ‖(a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
              (d : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖ *
            ‖(b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖ := norm_mul_le _ _
        _ ≤ (‖(a : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖ *
              ‖(d : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖) *
            ‖(b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖a‖ * ‖b‖ * ‖(w₁ : l2NatComplex →L[ℂ] l2NatComplex) -
              (w₂ : l2NatComplex →L[ℂ] l2NatComplex)‖ := by
            simp only [Unitization.norm_inr, hd_norm]; ring
    calc ENNReal.ofReal ‖Φ w₁ - Φ w₂‖
        ≤ ENNReal.ofReal (‖a‖ * ‖b‖ * ‖(w₁ : l2NatComplex →L[ℂ] l2NatComplex) -
            (w₂ : l2NatComplex →L[ℂ] l2NatComplex)‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = (‖a‖₊ : ℝ≥0∞) * (‖b‖₊ : ℝ≥0∞) * ENNReal.ofReal
            ‖(w₁ : l2NatComplex →L[ℂ] l2NatComplex) -
              (w₂ : l2NatComplex →L[ℂ] l2NatComplex)‖ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg a) (norm_nonneg b)),
            ENNReal.ofReal_mul (norm_nonneg a), ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
            coe_nnNorm, coe_nnNorm]
  have hB_sub : ((fun x : (compactOperatorsSubalgebra l2NatComplex)⁺¹ ↦
      (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) * x *
        (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹)) ''
      {x : (compactOperatorsSubalgebra l2NatComplex)⁺¹ | IsSelfAdjoint x ∧
        extendUnitizationLip (compactTruncLipSeminorm α hγ hα) x ≤ 1 ∧
        unitizationCharacter (compactOperatorsSubalgebra l2NatComplex) x = 0}) ⊆
      Φ '' Metric.closedBall (0 : W) (α N) := by
    rintro _ ⟨x, ⟨_, hx_lip, hx_char⟩, rfl⟩
    have hx_inr : x = (x.snd : (compactOperatorsSubalgebra l2NatComplex)⁺¹) :=
      Unitization.ext hx_char rfl
    let T : l2NatComplex →L[ℂ] l2NatComplex :=
      truncProj N ∘L (x.snd : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj N
    have hT_mem : T ∈ W := by
      rw [show T = _ from truncProj_sandwich_eq_sum N (x.snd : l2NatComplex →L[ℂ] l2NatComplex)]
      exact Submodule.sum_mem _ fun p hp ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, by simpa using hp, rfl⟩)
    have hT_norm : ‖T‖ ≤ α N := by
      have hlip_N : ENNReal.ofReal ((α N)⁻¹ * ‖T‖) ≤ 1 :=
        (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((α n)⁻¹ * ‖truncProj n ∘L
          (x.snd : l2NatComplex →L[ℂ] l2NatComplex) ∘L truncProj n‖)) N).trans hx_lip
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hlip_N
      simpa using (inv_mul_le_iff₀ hαN_pos).mp hlip_N
    have hT_ball : (⟨T, hT_mem⟩ : W) ∈ Metric.closedBall (0 : W) (α N) := by
      rw [Metric.mem_closedBall, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
      exact hT_norm
    refine ⟨⟨T, hT_mem⟩, hT_ball, ?_⟩
    rw [hx_inr]
    have hT_coe : (⟨T, hW_le hT_mem⟩ : compactOperatorsSubalgebra l2NatComplex) =
        truncProjCompact N * x.snd * truncProjCompact N := Subtype.ext rfl
    calc Φ ⟨T, hT_mem⟩
        = (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            ((truncProjCompact N * x.snd * truncProjCompact N :
              compactOperatorsSubalgebra l2NatComplex) :
              (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹) := by
          change (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            ((⟨T, hW_le hT_mem⟩ : compactOperatorsSubalgebra l2NatComplex) :
              (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹) = _; rw [hT_coe]
      _ = ((a * truncProjCompact N : compactOperatorsSubalgebra l2NatComplex) :
              (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (x.snd : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            ((truncProjCompact N * b : compactOperatorsSubalgebra l2NatComplex) :
              (compactOperatorsSubalgebra l2NatComplex)⁺¹) := by
          simp only [Unitization.inr_mul]; noncomm_ring
      _ = (a : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (x.snd : (compactOperatorsSubalgebra l2NatComplex)⁺¹) *
            (b : (compactOperatorsSubalgebra l2NatComplex)⁺¹) := by rw [ha, hb]
  exact ((isCompact_closedBall (0 : W) (α N)).totallyBounded.image hΦ_lip.uniformContinuous).subset
    hB_sub

/-- Every element of `compactDiagSubalgebra` admitting a right local unit in
`compactDiagSubalgebra` is supported on finitely many coordinates, hence fixed on both sides by
`truncProjCompact N` for some `N : ℕ`. -/
theorem exists_truncProjCompact_mul_eq_of_diag_mul_eq
    {a u : compactOperatorsSubalgebra l2NatComplex}
    (ha : a ∈ compactDiagSubalgebra) (hu : u ∈ compactDiagSubalgebra) (hau : a * u = a) :
    ∃ N : ℕ, a * truncProjCompact N = a ∧ truncProjCompact N * a = a := by
  let S : Set ℕ := {i : ℕ | (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i ≠ 0}
  have hS_fin : S.Finite := by
    obtain ⟨C, hC_comp, hC_sub⟩ :=
      (mem_compactOperatorsSubalgebra_iff.mp u.2).image_closedBall_subset_compact 1
    obtain ⟨t, _, ht_fin, ht_cov⟩ := hC_comp.finite_cover_balls (e := 1 / 2) (by positivity)
    have hu_fix : ∀ i ∈ S, (u : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) = l2Basis i := by
      intro i hi
      have hau_i : ((a * u : compactOperatorsSubalgebra l2NatComplex) :
          l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i =
          (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i := by rw [hau]
      have hlhs : ((a * u : compactOperatorsSubalgebra l2NatComplex) :
          l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i =
          ((u : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i) *
            ((a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i) := by
        change (a : l2NatComplex →L[ℂ] l2NatComplex)
          ((u : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)) i = _
        conv_lhs =>
          rw [diag_apply_l2Basis hu i, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have hu1 : (u : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i = 1 :=
        mul_right_cancel₀ hi (hlhs.symm.trans (hau_i.trans (one_mul _).symm))
      rw [diag_apply_l2Basis hu i, hu1, one_smul]
    have hmem_t : ∀ i : S, ∃ y : t, l2Basis i.1 ∈ Metric.ball y.1 (1 / 2) := fun i ↦ by
      have hball : l2Basis i.1 ∈ Metric.closedBall (0 : l2NatComplex) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, l2Basis, lp.norm_single (by norm_num), norm_one]
      have hinC : l2Basis i.1 ∈ C := hC_sub ⟨l2Basis i.1, hball, hu_fix i.1 i.2⟩
      obtain ⟨y, hy_t, hy_b⟩ := mem_iUnion₂.mp (ht_cov hinC)
      exact ⟨⟨y, hy_t⟩, hy_b⟩
    choose f hf using hmem_t
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hij_val : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
      have hd1 : dist (l2Basis i.1) (f i).1 < 1 / 2 := Metric.mem_ball.mp (hf i)
      have hd2 : dist (l2Basis j.1) (f i).1 < 1 / 2 := hij ▸ Metric.mem_ball.mp (hf j)
      have hlt1 : dist (l2Basis i.1) (l2Basis j.1) < 1 :=
        (dist_triangle_right _ _ _).trans_lt (by linarith)
      linarith [one_le_dist_l2Basis_of_ne hij_val]
    have : Finite t := ht_fin.to_subtype
    have : Finite S := Finite.of_injective f hf_inj
    exact Set.toFinite S
  let N : ℕ := hS_fin.toFinset.sup id
  have ha_zero_gt : ∀ i : ℕ, ¬ i ≤ N →
      (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) = 0 := fun i hi ↦ by
    have hiS : i ∉ S := fun his ↦ hi (Finset.le_sup (f := id) (hS_fin.mem_toFinset.mpr his))
    have hai0 : (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i) i = 0 := not_not.mp hiS
    rw [diag_apply_l2Basis ha i, hai0, zero_smul]
  refine ⟨N, Subtype.ext (clm_eq_of_l2Basis_eq fun i ↦ ?_),
    Subtype.ext (clm_eq_of_l2Basis_eq fun i ↦ ?_)⟩
  · change (a : l2NatComplex →L[ℂ] l2NatComplex) (truncProj N (l2Basis i)) =
      (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)
    rw [truncProj_l2Basis]
    by_cases hi : i ≤ N <;> simp [hi, ha_zero_gt]
  · change truncProj N ((a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)) =
      (a : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)
    by_cases hi : i ≤ N
    · rw [diag_apply_l2Basis ha i, map_smul, truncProj_l2Basis]; simp [hi]
    · rw [ha_zero_gt i hi, map_zero]

/-- Characterization of local multipliers in `compactDiagSubalgebra`: an element of
`compactOperatorsSubalgebra l2NatComplex` is a local multiplier of `compactDiagSubalgebra` if and
only if it belongs to `compactDiagSubalgebra` and is supported on finitely many coordinates. -/
theorem isLocalMultiplier_compactDiagSubalgebra_iff
    {a : compactOperatorsSubalgebra l2NatComplex} :
    IsLocalMultiplier compactDiagSubalgebra a ↔
      a ∈ compactDiagSubalgebra ∧
        ∃ N : ℕ, a * truncProjCompact N = a ∧ truncProjCompact N * a = a := by
  constructor
  · rintro ⟨ha, u, hu, _, hau, _⟩
    exact ⟨ha, exists_truncProjCompact_mul_eq_of_diag_mul_eq ha hu hau⟩
  · rintro ⟨ha, N, haN₁, haN₂⟩
    refine ⟨ha, truncProjCompact N, truncProjCompact_mem_compactDiagSubalgebra N, ?_, haN₁, haN₂⟩
    exact Subtype.ext (isSelfAdjoint_truncProj N).star_eq

/-- `(K(ℓ²), L_α, 𝒟)` is a quantum locally compact metric space for every sequence `α` bounded
below by `γ > 0`. -/
theorem isQuantumLocallyCompactMetricSpace_compactTrunc (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) :
    IsQuantumLocallyCompactMetricSpace (extendUnitizationLip (compactTruncLipSeminorm α hγ hα))
      compactDiagSubalgebra where
  isLipschitzTriple := isLipschitzTriple_compactTrunc α hγ hα
  exists_state_totallyBounded := by
    refine ⟨unitizationCharacter (compactOperatorsSubalgebra l2NatComplex),
      unitizationCharacter_mem_stateSpace _, fun a ha b hb ↦ ?_⟩
    obtain ⟨_, N₁, haN₁, _⟩ := isLocalMultiplier_compactDiagSubalgebra_iff.mp ha
    obtain ⟨_, N₂, _, hbN₂⟩ := isLocalMultiplier_compactDiagSubalgebra_iff.mp hb
    let N : ℕ := max N₁ N₂
    have haN : a * truncProjCompact N = a := by
      calc a * truncProjCompact N = (a * truncProjCompact N₁) * truncProjCompact N := by rw [haN₁]
        _ = a * (truncProjCompact N₁ * truncProjCompact N) := mul_assoc _ _ _
        _ = a * truncProjCompact (min N₁ N) := by rw [truncProjCompact_mul_truncProjCompact]
        _ = a * truncProjCompact N₁ := by rw [min_eq_left (le_max_left N₁ N₂)]
        _ = a := haN₁
    have hbN : truncProjCompact N * b = b := by
      calc truncProjCompact N * b = truncProjCompact N * (truncProjCompact N₂ * b) := by rw [hbN₂]
        _ = (truncProjCompact N * truncProjCompact N₂) * b := (mul_assoc _ _ _).symm
        _ = truncProjCompact (min N N₂) * b := by rw [truncProjCompact_mul_truncProjCompact]
        _ = truncProjCompact N₂ * b := by rw [min_eq_right (le_max_right N₁ N₂)]
        _ = b := hbN₂
    exact totallyBounded_mul_compactTrunc_of_truncProj_eq α hγ hα N haN hbN

/-- `compactOperatorsSubalgebra l2NatComplex` is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_compactOperators :
    ¬ FiniteDimensional ℂ (compactOperatorsSubalgebra l2NatComplex) := by
  intro hfin
  let p : ℕ → compactOperatorsSubalgebra l2NatComplex := fun n ↦
    ⟨InnerProductSpace.rankOne ℂ (l2Basis n) (l2Basis n),
      rankOne_mem_compactOperatorsSubalgebra (l2Basis n) (l2Basis n)⟩
  have hli : LinearIndependent ℂ p := by
    rw [linearIndependent_iff']; intro s c hc i _
    have hsum := congrArg (fun z : compactOperatorsSubalgebra l2NatComplex ↦
      (z : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis i)) hc
    have hcoe (s' : Finset ℕ) : ((∑ j ∈ s', c j • p j : compactOperatorsSubalgebra l2NatComplex) :
        l2NatComplex →L[ℂ] l2NatComplex) =
        ∑ j ∈ s', c j • (p j : l2NatComplex →L[ℂ] l2NatComplex) := by
      induction s' using Finset.cons_induction with
      | empty => simp
      | @cons j s' hjs ih =>
          rw [Finset.sum_cons, NonUnitalStarSubalgebra.coe_add, ih, Finset.sum_cons]; rfl
    rw [hcoe s, sum_apply] at hsum
    have hterm : ∀ j : ℕ, (c j • (p j : l2NatComplex →L[ℂ] l2NatComplex)) (l2Basis i) =
        c j • ((if j = i then (1 : ℂ) else 0) • l2Basis j) := fun j ↦ by
      rw [smul_apply]
      change c j • InnerProductSpace.rankOne ℂ (l2Basis j) (l2Basis j) (l2Basis i) = _
      rw [InnerProductSpace.rankOne_apply, l2Basis_inner]
    simp_rw [hterm] at hsum
    have hsingle : ∑ j ∈ s, c j • ((if j = i then (1 : ℂ) else 0) • l2Basis j) =
        c i • l2Basis i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij; simp [hij]
      · intro hi'; exact False.elim (hi' ‹_›)
    rw [hsingle] at hsum; change c i • l2Basis i = 0 at hsum
    exact (smul_eq_zero.mp hsum).resolve_right (l2Basis_ne_zero i)
  exact not_le_of_gt (Module.rank_lt_aleph0 ℂ _) (by simpa using hli.cardinal_le_rank)

/-- The minimal unitization $(K(\ell^2))^{+1}$ is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_compactOperators_unitization :
    ¬ FiniteDimensional ℂ (compactOperatorsSubalgebra l2NatComplex)⁺¹ := by
  intro hfin
  let ι : compactOperatorsSubalgebra l2NatComplex →ₗ[ℂ]
      (compactOperatorsSubalgebra l2NatComplex)⁺¹ :=
    { toFun := Unitization.inr
      map_add' := fun _ _ ↦ Unitization.inr_add _ _ _
      map_smul' := fun _ _ ↦ Unitization.inr_smul _ _ _ }
  exact not_finiteDimensional_compactOperators
    (FiniteDimensional.of_injective ι (Unitization.inr_injective (R := ℂ)))

/-- $((K(\ell^2))^{+1}, L_\alpha)$ is not a unital compact quantum metric space. -/
theorem not_isUnitalCompactQuantumMetricSpace_compactTrunc (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n) :
    ¬ IsUnitalCompactQuantumMetricSpace
        (extendUnitizationLip (compactTruncLipSeminorm α hγ hα)) := by
  intro hcqms
  obtain ⟨x, _, hx_top⟩ := exists_isSelfAdjoint_lip_eq_top_of_infiniteDimensional
    not_finiteDimensional_compactOperators_unitization hcqms
  exact (compactTruncLipSeminorm_extendUnitization_lt_top α hγ hα x).ne hx_top

/-- For any sequence `α` bounded below by `γ > 0` and any non-unital $*$-subalgebra `M`,
`(K(ℓ²), L_α, M)` is not a quantum Lipschitz triple. -/
theorem not_isQuantumLipschitzTriple_compactTrunc (α : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : ∀ n : ℕ, γ ≤ α n)
    (M : NonUnitalStarSubalgebra ℂ (compactOperatorsSubalgebra l2NatComplex)) :
    ¬ IsQuantumLipschitzTriple (extendUnitizationLip (compactTruncLipSeminorm α hγ hα)) M :=
  fun h ↦ not_isUnitalCompactQuantumMetricSpace_compactTrunc α hγ hα
    h.isUnitalCompactQuantumMetricSpace

/-- Every trace on `compactOperatorsSubalgebra l2NatComplex` vanishes on rank-one projections, and
therefore `compactOperatorsSubalgebra l2NatComplex` admits no faithful trace. -/
theorem not_exists_faithful_trace_compact :
    ¬ ∃ τ : compactOperatorsSubalgebra l2NatComplex →P[ℂ] ℂ, IsFaithfulTrace τ := by
  rintro ⟨τ, htrace, hfaith⟩
  let p : ℕ → compactOperatorsSubalgebra l2NatComplex := fun n ↦
    ⟨InnerProductSpace.rankOne ℂ (l2Basis n) (l2Basis n),
      rankOne_mem_compactOperatorsSubalgebra (l2Basis n) (l2Basis n)⟩
  let v : ℕ → compactOperatorsSubalgebra l2NatComplex := fun n ↦
    ⟨InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis n),
      rankOne_mem_compactOperatorsSubalgebra (l2Basis 0) (l2Basis n)⟩
  have hp_star_mul : ∀ n : ℕ, star (v n) * v n = p n := fun n ↦ by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change (ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis n)))
        (InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis n) x) =
      InnerProductSpace.rankOne ℂ (l2Basis n) (l2Basis n) x
    rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, l2Basis_inner,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, InnerProductSpace.rankOne_apply]
  have hp_mul_star : ∀ n : ℕ, v n * star (v n) = p 0 := fun n ↦ by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change (InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis n))
        ((ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis n))) x) =
      InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis 0) x
    rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, l2Basis_inner,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, InnerProductSpace.rankOne_apply]
  have hτ_eq : ∀ n : ℕ, τ (p n) = τ (p 0) := fun n ↦ by
    rw [← hp_star_mul n, htrace (star (v n)) (v n), hp_mul_star n]
  have hp0_nonneg : 0 ≤ p 0 := by rw [← hp_star_mul 0]; exact star_mul_self_nonneg (v 0)
  have hp0_ne : p 0 ≠ 0 := by
    intro h0
    have heval := congrArg (fun z : compactOperatorsSubalgebra l2NatComplex ↦
      (z : l2NatComplex →L[ℂ] l2NatComplex) (l2Basis 0)) h0
    change InnerProductSpace.rankOne ℂ (l2Basis 0) (l2Basis 0) (l2Basis 0) = 0 at heval
    rw [InnerProductSpace.rankOne_apply, l2Basis_inner,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul] at heval
    exact l2Basis_ne_zero 0 heval
  have hτ_pos : 0 < (τ (p 0)).re := hfaith.map_re_pos_of_nonneg_of_ne_zero hp0_nonneg hp0_ne
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (‖(τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ)‖ / (τ (p 0)).re)
  let S : compactOperatorsSubalgebra l2NatComplex := ∑ n ∈ Finset.range N, p n
  have hS_coe_m (m : ℕ) : ((∑ n ∈ Finset.range m, p n : compactOperatorsSubalgebra l2NatComplex) :
      l2NatComplex →L[ℂ] l2NatComplex) =
      ∑ n ∈ Finset.range m, InnerProductSpace.rankOne ℂ (l2Basis n) (l2Basis n) := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, NonUnitalStarSubalgebra.coe_add, ih,
        Finset.sum_range_succ]
  have hS_norm : ‖S‖ ≤ 1 := by
    change ‖(S : l2NatComplex →L[ℂ] l2NatComplex)‖ ≤ 1
    rw [show (S : l2NatComplex →L[ℂ] l2NatComplex) = _ from hS_coe_m N]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, sum_apply]; refine lp.norm_mono (by norm_num) fun k ↦ ?_
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      l2Basis_apply]
    have hinner : ∀ n : ℕ, ⟪l2Basis n, x⟫_ℂ = x n := fun n ↦ by
      dsimp only [l2Basis]; rw [lp.inner_single_left]; simp
    simp_rw [hinner]
    by_cases hk : k ∈ Finset.range N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro hk'; exact False.elim (hk' hk)
    · have hzero : ∑ n ∈ Finset.range N, x n * (if k = n then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by have hkn : k ≠ n := fun h ↦ hk (h ▸ hn); simp [hkn]
      rw [hzero, norm_zero]; exact norm_nonneg _
  have hτS_re : (τ S).re = (N : ℝ) * (τ (p 0)).re := by
    have hsum : τ S = ∑ n ∈ Finset.range N, τ (p n) := by
      change τ (∑ n ∈ Finset.range N, p n) = _; rw [map_sum]
    rw [hsum]; simp_rw [hτ_eq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
  have hle_norm : (N : ℝ) * (τ (p 0)).re ≤
      ‖(τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ)‖ := by
    calc (N : ℝ) * (τ (p 0)).re = (τ S).re := hτS_re.symm
      _ ≤ ‖τ S‖ := Complex.re_le_norm _
      _ ≤ ‖(τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ)‖ * ‖S‖ :=
          (τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ).le_opNorm S
      _ ≤ ‖(τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ)‖ * 1 := by gcongr
      _ = ‖(τ : compactOperatorsSubalgebra l2NatComplex →L[ℂ] ℂ)‖ := mul_one _
  have hlt_norm := (div_lt_iff₀ hτ_pos).mp hN
  linarith

end CompactTruncLipSeminorm

end Papers.arxiv_2604_02117

end
