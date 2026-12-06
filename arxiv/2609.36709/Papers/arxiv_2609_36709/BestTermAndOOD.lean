module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.WeightedCoeffSummability

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Best $n$-Term Approximation and Out-of-Distribution Polynomial Bounds (`arXiv:2609.36709`)

Formalizes the finite-dimensional holomorphy embedding, algebraic convergence of best $n$-term
$L^2_\varrho$-approximations in $L^q_\varrho$ ($2 \le q \le \infty$), the multiplicative
out-of-distribution (OOD) generalization guarantee, and stable OOD polynomial approximation on
hyperrectangles $D_{\bm{\omega}}$ for Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang,
*"Into the danger zone: stable extrapolation in high-dimensional function and operator learning"*
(`arXiv:2609.36709v2`, 2026).

All results are proved under standard Lean axioms.

## Main declarations

- `finDimAnisotropy`, `finDimExtend`, `finDimExtendC`, `finDimExtend_mem_UnitHoloBall`:
  canonical embedding of functions holomorphic on a $d$-dimensional Bernstein polyellipse into the
  infinite-dimensional class `UnitHoloBall`.
- `IsBestNTermSet`, `IsBestNTermL2Approx`, `exists_bestNTermSet_card_eq`,
  `exists_isBestNTermL2Approx`, `best_s_term_approx`, `best_s_term_approx_real`,
  `best_s_term_approx_top`, `best_s_term_approx_finDim`:
  existence and dimension-free algebraic $L^q_\varrho$-convergence ($2 \le q \le \infty$) of
  $L^2_\varrho$-best $n$-term Legendre approximations.
- `bochnerNorm_top_sub_le_of_mem_model`, `multiplicative_ood_generalization_bound`:
  multiplicative OOD generalization bound controlled by `distShiftConst`.
- `distShiftConstENN_polySubspace_le`, `distShiftConst_polySubspace_le`, `ood_s_term_hilbert`,
  `ood_s_term`: polynomial distribution-shift bound $\Delta(\mathcal{P}_{S;\mathcal{Y}}; \varrho,
  \mu) \le \sqrt{|S|_{\bm{w}}}$ and algebraic OOD $k$-term approximation under `ExtrapCondMain`.
- `degreeFinset1D`, `distShiftConst_degreeFinset1D_le`, `onedim_ood_rate_reduction`:
  quantitative stability-accuracy tradeoff for univariate degree-$n$ polynomial extrapolation.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§2.2–2.3`, `§3.1–3.2`,
`\label{rem:fin-dim}`, `\label{t:best-s-term}`, `\label{rem:fin-dim-funs}`,
`\label{lem:multiplicative-OOD}`, `\label{t:OOD-s-term}`, `\label{rem:blessing}`) and
`arXiv_supplement_renamed.tex` (`§A.3`,
`\label{t:OOD-s-term-hilbert}`, `arXiv:2609.36709v2`).

## Formalization notes

None.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

public section

/-! ### 1. Finite-Dimensional Holomorphic Functions Embed into `UnitHoloBall` -/

section FiniteDimensionalHolomorphy

/-- Anisotropy sequence $b_i = \varepsilon ((\bar{\rho}_i + \bar{\rho}_i^{-1})/2 - 1)^{-1}$ for
$i < d$ and $b_i = 0$ for $i \ge d$, embedding $d$-dimensional Bernstein-polyellipse holomorphy
into $(\bm{b}, \varepsilon)$-holomorphy. -/
noncomputable def finDimAnisotropy (d : ℕ) (ε : ℝ) (ρbar : Fin d → ℝ) (i : ℕ) : ℝ :=
  if h : i < d then ε * (((ρbar ⟨i, h⟩ + (ρbar ⟨i, h⟩)⁻¹) / 2 - 1))⁻¹ else 0

theorem finDimAnisotropy_def (d : ℕ) (ε : ℝ) (ρbar : Fin d → ℝ) :
    finDimAnisotropy d ε ρbar = fun i ↦
      if h : i < d then ε * (((ρbar ⟨i, h⟩ + (ρbar ⟨i, h⟩)⁻¹) / 2 - 1))⁻¹ else 0 := by rfl

theorem finDimAnisotropy_of_lt {d : ℕ} (ε : ℝ) (ρbar : Fin d → ℝ) {i : ℕ} (h : i < d) :
    finDimAnisotropy d ε ρbar i = ε * (((ρbar ⟨i, h⟩ + (ρbar ⟨i, h⟩)⁻¹) / 2 - 1))⁻¹ := by
  dsimp only [finDimAnisotropy]
  exact dite_eq_left h

@[simp] theorem finDimAnisotropy_of_ge {d : ℕ} (ε : ℝ) (ρbar : Fin d → ℝ) {i : ℕ} (h : d ≤ i) :
    finDimAnisotropy d ε ρbar i = 0 := by
  dsimp only [finDimAnisotropy]
  exact dite_eq_right (not_lt.mpr h)

@[simp] theorem finDimAnisotropy_coe {d : ℕ} (ε : ℝ) (ρbar : Fin d → ℝ) (i : Fin d) :
    finDimAnisotropy d ε ρbar i.1 = ε * (((ρbar i + (ρbar i)⁻¹) / 2 - 1))⁻¹ := by
  rw [finDimAnisotropy_of_lt ε ρbar i.2]

/-- Natural extension $\tilde{f}(\bm{x}) = f_0(x_0, \dots, x_{d-1})$ of a function of $d$ real
variables to $\mathbb{R}^{\mathbb{N}}$. -/
def finDimExtend {d : ℕ} {Y : Type*} (f₀ : (Fin d → ℝ) → Y) (x : ℕ → ℝ) : Y :=
  f₀ (fun i : Fin d ↦ x i.1)

theorem finDimExtend_def {d : ℕ} {Y : Type*} (f₀ : (Fin d → ℝ) → Y) :
    finDimExtend f₀ = fun x ↦ f₀ (fun i : Fin d ↦ x i.1) := by rfl

@[simp] theorem finDimExtend_apply {d : ℕ} {Y : Type*} (f₀ : (Fin d → ℝ) → Y) (x : ℕ → ℝ) :
    finDimExtend f₀ x = f₀ (fun i : Fin d ↦ x i.1) := by rfl

/-- Complex coordinate extension $\tilde{F}(\bm{z}) = F_0(z_0, \dots, z_{d-1})$ from
$\mathbb{C}^d$ to $\mathbb{C}^{\mathbb{N}}$. -/
def finDimExtendC {d : ℕ} {E : Type*} (F₀ : (Fin d → ℂ) → E) (z : ℕ → ℂ) : E :=
  F₀ (fun i : Fin d ↦ z i.1)

theorem finDimExtendC_def {d : ℕ} {E : Type*} (F₀ : (Fin d → ℂ) → E) :
    finDimExtendC F₀ = fun z ↦ F₀ (fun i : Fin d ↦ z i.1) := by rfl

@[simp] theorem finDimExtendC_apply {d : ℕ} {E : Type*} (F₀ : (Fin d → ℂ) → E) (z : ℕ → ℂ) :
    finDimExtendC F₀ z = F₀ (fun i : Fin d ↦ z i.1) := by rfl

private lemma joukowsky_sub_one_pos {r : ℝ} (hr : 1 < r) : 0 < (r + r⁻¹) / 2 - 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsq : (r + r⁻¹) / 2 - 1 = (r - 1) ^ 2 / (2 * r) := by field_simp [hr0.ne']; ring
  rw [hsq]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hr)) (by positivity)

private lemma joukowsky_sub_one_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ (r + r⁻¹) / 2 - 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsq : (r + r⁻¹) / 2 - 1 = (r - 1) ^ 2 / (2 * r) := by field_simp [hr0.ne']; ring
  rw [hsq]
  exact div_nonneg (sq_nonneg _) (by positivity)

private lemma bernsteinEllipse_mono {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hle : r₁ ≤ r₂) :
    Complex.bernsteinEllipse r₁ ⊆ Complex.bernsteinEllipse r₂ := by
  intro w hw
  rw [Complex.bernsteinEllipse_def] at hw
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hw
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  exact Complex.joukowsky_mem_bernsteinEllipse
    ((inv_anti₀ hr₁0 hle).trans_lt hz1) (hz2.trans_le hle)

/-- For $\varepsilon \ge 0$ and $\bar{\rho}_i > 1$, `finDimAnisotropy d ε ρbar` is nonnegative. -/
theorem finDimAnisotropy_nonneg {d : ℕ} {ε : ℝ} {ρbar : Fin d → ℝ} (hε : 0 ≤ ε)
    (hρbar : ∀ i : Fin d, 1 < ρbar i) (i : ℕ) :
    0 ≤ finDimAnisotropy d ε ρbar i := by
  by_cases h : i < d
  · rw [finDimAnisotropy_of_lt ε ρbar h]
    exact mul_nonneg hε (inv_nonneg.mpr (joukowsky_sub_one_pos (hρbar ⟨i, h⟩)).le)
  · rw [finDimAnisotropy_of_ge ε ρbar (not_lt.mp h)]

/-- Because `finDimAnisotropy d ε ρbar` vanishes outside `Finset.range d`, it belongs to
$\ell^p(\mathbb{N})$ for every $p > 0$. -/
theorem inLpSeq_finDimAnisotropy {d : ℕ} {p : ℝ} (hp : 0 < p) (ε : ℝ) (ρbar : Fin d → ℝ) :
    InLpSeq p (finDimAnisotropy d ε ρbar) := by
  rw [inLpSeq_iff]
  refine summable_of_ne_finset_zero (s := Finset.range d) fun i hi ↦ ?_
  have hge : d ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
  rw [finDimAnisotropy_of_ge ε ρbar hge, abs_zero, Real.zero_rpow hp.ne']

private lemma admissible_le_rhoBar {d : ℕ} {ε : ℝ} (hε : 0 < ε) {ρbar : Fin d → ℝ}
    (hρbar : ∀ i : Fin d, 1 < ρbar i) {ρ : ℕ → ℝ}
    (hadm : IsAdmissibleRho (finDimAnisotropy d ε ρbar) ε ρ) (i : Fin d) :
    ρ i.1 ≤ ρbar i := by
  rcases isAdmissibleRho_iff.mp hadm with ⟨hρ1, hsum, htsum⟩
  have hterm_nn : ∀ k : ℕ,
      0 ≤ ((ρ k + (ρ k)⁻¹) / 2 - 1) * finDimAnisotropy d ε ρbar k := fun k ↦
    mul_nonneg (joukowsky_sub_one_nonneg (hρ1 k)) (finDimAnisotropy_nonneg hε.le hρbar k)
  have hle_i : ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) * finDimAnisotropy d ε ρbar i.1 ≤ ε :=
    (hsum.le_tsum i.1 fun k _ ↦ hterm_nn k).trans htsum
  rw [finDimAnisotropy_coe] at hle_i
  set d_bar : ℝ := (ρbar i + (ρbar i)⁻¹) / 2 - 1
  have hden_pos : 0 < d_bar := joukowsky_sub_one_pos (hρbar i)
  have hjouk_le : (ρ i.1 + (ρ i.1)⁻¹) / 2 ≤ (ρbar i + (ρbar i)⁻¹) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hle_i hden_pos.le
    have hsimp : ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) * (ε * d_bar⁻¹) * d_bar =
        ε * ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) := by
      calc ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) * (ε * d_bar⁻¹) * d_bar
        _ = ε * ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) * (d_bar⁻¹ * d_bar) := by ring
        _ = ε * ((ρ i.1 + (ρ i.1)⁻¹) / 2 - 1) := by rw [inv_mul_cancel₀ hden_pos.ne', mul_one]
    rw [hsimp] at hmul
    have hsub_le : (ρ i.1 + (ρ i.1)⁻¹) / 2 - 1 ≤ d_bar := le_of_mul_le_mul_left hmul hε
    dsimp only [d_bar] at hsub_le
    linarith
  have h1_i : 1 ≤ (ρ i.1 + (ρ i.1)⁻¹) / 2 := by linarith [joukowsky_sub_one_nonneg (hρ1 i.1)]
  have h1_bar : 1 ≤ (ρbar i + (ρbar i)⁻¹) / 2 := by
    dsimp only [d_bar] at hden_pos; linarith
  calc ρ i.1 = zeta ((ρ i.1 + (ρ i.1)⁻¹) / 2) := (zeta_joukowskyReal (hρ1 i.1)).symm
    _ ≤ zeta ((ρbar i + (ρbar i)⁻¹) / 2) := monotoneOn_zeta h1_i h1_bar hjouk_le
    _ = ρbar i := zeta_joukowskyReal (hρbar i).le

private lemma bernsteinSlice_subset_rhoBar {d : ℕ} {ε : ℝ} (hε : 0 < ε) {ρbar : Fin d → ℝ}
    (hρbar : ∀ i : Fin d, 1 < ρbar i) {ρ : ℕ → ℝ}
    (hadm : IsAdmissibleRho (finDimAnisotropy d ε ρbar) ε ρ) (i : Fin d) :
    bernsteinSlice (ρ i.1) ⊆ Complex.bernsteinEllipse (ρbar i) := by
  have hle : ρ i.1 ≤ ρbar i := admissible_le_rhoBar hε hρbar hadm i
  rw [bernsteinSlice_def]
  split_ifs with hgt1
  · exact bernsteinEllipse_mono hgt1 hle
  · exact Complex.ofReal_Icc_subset_bernsteinEllipse (hρbar i)

/-- If $f_0 : \mathbb{R}^d \to \mathcal{Y}$ admits a coordinatewise holomorphic extension $F_0$ on
$\prod_{i < d} \mathcal{E}_{\bar{\rho}_i}$ bounded by $1$ in norm, then its infinite-variable
extension `finDimExtend f₀` belongs to `UnitHoloBall (finDimAnisotropy d ε ρbar) ε Y`. -/
theorem finDimExtend_mem_UnitHoloBall {d : ℕ} {ε : ℝ} (hε : 0 < ε) {ρbar : Fin d → ℝ}
    (hρbar : ∀ i : Fin d, 1 < ρbar i) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f₀ : (Fin d → ℝ) → Y} {F₀ : (Fin d → ℂ) → TauCeti.Complexification Y}
    (hreal : ∀ x : Fin d → ℝ,
      (∀ i : Fin d, (x i : ℂ) ∈ Complex.bernsteinEllipse (ρbar i)) →
        F₀ (fun i ↦ (x i : ℂ)) = TauCeti.Complexification.ofReal (f₀ x))
    (hcont : ContinuousOn F₀
      {w : Fin d → ℂ | ∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)})
    (hdiff : ∀ w : Fin d → ℂ,
      (∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)) →
        ∀ j : Fin d, DifferentiableOn ℂ (fun u ↦ F₀ (Function.update w j u))
          (Complex.bernsteinEllipse (ρbar j)))
    (hbd : ∀ w : Fin d → ℂ,
      (∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)) → ‖F₀ w‖ ≤ 1) :
    finDimExtend f₀ ∈ UnitHoloBall (finDimAnisotropy d ε ρbar) ε Y := by
  rw [mem_unitHoloBall_iff]
  refine ⟨finDimExtendC F₀, isBEpsHolomorphicExt_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨ρ, hadm, hxρ⟩ := mem_holoDomain_iff.mp hx
    simp only [finDimExtendC_apply, finDimExtend_apply]
    exact hreal (fun i ↦ x i.1) fun i ↦
      bernsteinSlice_subset_rhoBar hε hρbar hadm i (hxρ i.1)
  · intro ρ hadm
    have hmaps : Set.MapsTo (fun (z : ℕ → ℂ) (i : Fin d) ↦ z i.1)
        (bernsteinPolyEllipse ρ)
        {w : Fin d → ℂ | ∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)} :=
      fun z hz i ↦ bernsteinSlice_subset_rhoBar hε hρbar hadm i (hz i.1)
    refine ⟨?_, fun z hz j hj ↦ ?_⟩
    · rw [finDimExtendC_def]
      exact hcont.comp (continuous_pi fun i ↦ continuous_apply i.1).continuousOn hmaps
    · by_cases hjd : j < d
      · let j' : Fin d := ⟨j, hjd⟩
        have hupd : (fun u : ℂ ↦ finDimExtendC F₀ (Function.update z j u)) =
            fun u : ℂ ↦ F₀ (Function.update (fun i : Fin d ↦ z i.1) j' u) := by
          funext u
          rw [finDimExtendC_apply]
          congr 1
          funext i
          by_cases hij : i = j'
          · subst hij; simp [j']
          · have hne : i.1 ≠ j := fun h ↦ hij (Fin.ext h)
            simp [hij, hne]
        rw [hupd]
        exact (hdiff _ (hmaps hz) j').mono
          (bernsteinEllipse_mono hj (admissible_le_rhoBar hε hρbar hadm j'))
      · have hconst : (fun u : ℂ ↦ finDimExtendC F₀ (Function.update z j u)) =
            fun _ : ℂ ↦ F₀ (fun i : Fin d ↦ z i.1) := by
          funext u
          rw [finDimExtendC_apply]
          congr 1
          funext i
          have hne : i.1 ≠ j := Nat.ne_of_lt (lt_of_lt_of_le i.2 (not_lt.mp hjd))
          simp [hne]
        rw [hconst]
        exact differentiableOn_const _
  · intro z hz
    obtain ⟨ρ, hadm, hzρ⟩ := mem_holoDomain_iff.mp hz
    rw [finDimExtendC_apply]
    exact hbd _ fun i ↦ bernsteinSlice_subset_rhoBar hε hρbar hadm i (hzρ i.1)

end FiniteDimensionalHolomorphy

/-! ### 2. Best $n$-Term $L^2_\varrho$-Approximation and Algebraic $L^q_\varrho$-Convergence -/

section BestNTermApproximation

/-- Exact-cardinality $L^2_\varrho$-best $n$-term index set: $|S| = n$ minimizing
$\|f - f_S\|_{L^2_\varrho}$ among all multi-index subsets of cardinality $n$. -/
def IsBestNTermSet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (n : ℕ) (S : Finset (ℕ →₀ ℕ)) : Prop :=
  S.card = n ∧ ∀ T : Finset (ℕ →₀ ℕ), T.card = n →
    bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T)

theorem isBestNTermSet_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} {n : ℕ} {S : Finset (ℕ →₀ ℕ)} :
    IsBestNTermSet f n S ↔
      S.card = n ∧ ∀ T : Finset (ℕ →₀ ℕ), T.card = n →
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
          bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) := Iff.rfl

/-- Best $n$-term $L^2_\varrho$-approximation predicate over index sets of size at most $n$. -/
def IsBestNTermL2Approx {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (n : ℕ) (fn : (ℕ → ℝ) → Y) : Prop :=
  ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ n ∧ fn = partialLegExpansion f S ∧
    ∀ T : Finset (ℕ →₀ ℕ), T.card ≤ n →
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T)

theorem isBestNTermL2Approx_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} {n : ℕ} {fn : (ℕ → ℝ) → Y} :
    IsBestNTermL2Approx f n fn ↔
      ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ n ∧ fn = partialLegExpansion f S ∧
        ∀ T : Finset (ℕ →₀ ℕ), T.card ≤ n →
          bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
            bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) := Iff.rfl

private instance instInfiniteMultiIndex : Infinite (ℕ →₀ ℕ) :=
  Infinite.of_injective (fun j : ℕ ↦ Finsupp.single j 1)
    (Finsupp.single_left_injective one_ne_zero)

private lemma bochnerNorm_two_sub_partialLegExpansion_anti {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) {S T : Finset (ℕ →₀ ℕ)} (hST : S ⊆ T) :
    bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) ≤
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) := by
  have hmemT : MemLp (f - partialLegExpansion f T) 2 uniformProdMeasure :=
    hf.sub (memLp_partialLegExpansion f T)
  have hmemS : MemLp (f - partialLegExpansion f S) 2 uniformProdMeasure :=
    hf.sub (memLp_partialLegExpansion f S)
  have hsq : bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) ^ 2 ≤
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ^ 2 := by
    rw [bochnerNorm_two_sq_eq_integral hmemT, bochnerNorm_two_sq_eq_integral hmemS]
    change (∫ x, ‖f x - partialLegExpansion f T x‖ ^ 2 ∂uniformProdMeasure) ≤
      ∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure
    rw [integral_norm_sq_sub_partialLegExpansion hf T,
      integral_norm_sq_sub_partialLegExpansion hf S]
    have hsum : ∑ m ∈ S, ‖legCoeff f m‖ ^ 2 ≤ ∑ m ∈ T, ‖legCoeff f m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _
    linarith
  nlinarith [bochnerNorm_nonneg uniformProdMeasure 2 (f - partialLegExpansion f T),
    bochnerNorm_nonneg uniformProdMeasure 2 (f - partialLegExpansion f S)]

/-- Any exact-$n$-term minimizer `IsBestNTermSet f n S` also minimizes the $L^2_\varrho$-error
among all index sets of cardinality at most $n$. -/
theorem IsBestNTermSet.isBestNTermL2Approx {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) {n : ℕ} {S : Finset (ℕ →₀ ℕ)}
    (hS : IsBestNTermSet f n S) :
    IsBestNTermL2Approx f n (partialLegExpansion f S) := by
  refine ⟨S, hS.1.le, rfl, fun T hT ↦ ?_⟩
  obtain ⟨T', hTT', hT'card⟩ := Infinite.exists_superset_card_eq T n hT
  exact (hS.2 T' hT'card).trans (bochnerNorm_two_sub_partialLegExpansion_anti hf hTT')

private lemma exists_top_n_finset {α : Type*} [Infinite α] {a : α → ℝ}
    (ha_nn : ∀ m, 0 ≤ a m) (ha_lim : Filter.Tendsto a Filter.cofinite (𝓝 0)) (n : ℕ) :
    ∃ S : Finset α, S.card = n ∧ ∀ x ∈ S, ∀ y ∉ S, a y ≤ a x := by
  classical
  induction n with
  | zero => exact ⟨∅, Finset.card_empty, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | succ n ih =>
    obtain ⟨S, hScard, hS⟩ := ih
    have hex_max : ∃ z ∉ S, ∀ y ∉ S, a y ≤ a z := by
      by_cases hpos : ∃ y₀ ∉ S, 0 < a y₀
      · obtain ⟨y₀, hy₀S, hy₀_pos⟩ := hpos
        have hfin_lt : {y : α | a y₀ ≤ a y}.Finite := by
          have hev : ∀ᶠ y in Filter.cofinite, a y ∈ Set.Iio (a y₀) :=
            ha_lim (Iio_mem_nhds hy₀_pos)
          simpa [Filter.eventually_cofinite, not_lt] using hev
        let K : Finset α := hfin_lt.toFinset \ S
        have hy₀_mem : y₀ ∈ {y : α | a y₀ ≤ a y} := mem_ofPred.mpr le_rfl
        have hy₀K : y₀ ∈ K :=
          Finset.mem_sdiff.mpr ⟨hfin_lt.mem_toFinset.mpr hy₀_mem, hy₀S⟩
        obtain ⟨z, hzK, hzmax⟩ := Finset.exists_max_image K a ⟨y₀, hy₀K⟩
        obtain ⟨hz_fin, hzS⟩ := Finset.mem_sdiff.mp hzK
        have hy₀_le_z : a y₀ ≤ a z := mem_ofPred.mp (hfin_lt.mem_toFinset.mp hz_fin)
        refine ⟨z, hzS, fun y hyS ↦ ?_⟩
        by_cases hge : a y₀ ≤ a y
        · have hy_mem : y ∈ {w : α | a y₀ ≤ a w} := mem_ofPred.mpr hge
          exact hzmax y (Finset.mem_sdiff.mpr ⟨hfin_lt.mem_toFinset.mpr hy_mem, hyS⟩)
        · exact (lt_of_not_ge hge).le.trans hy₀_le_z
      · push Not at hpos
        obtain ⟨z₀, hz₀S⟩ := Infinite.exists_notMem_finset S
        refine ⟨z₀, hz₀S, fun y hyS ↦ ?_⟩
        have hy0 : a y = 0 := le_antisymm (hpos y hyS) (ha_nn y)
        rw [hy0]
        exact ha_nn z₀
    obtain ⟨z, hzS, hz⟩ := hex_max
    refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hzS, hScard], fun x hx y hy ↦ ?_⟩
    have hyS : y ∉ S := fun h ↦ hy (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hz y hyS
    · exact hS x hxS y hyS

/-- Every $f \in L^2_\varrho(\mathbb{R}^{\mathbb{N}}; \mathcal{Y})$ admits an exact-$n$-term
$L^2_\varrho$-minimizing multi-index set $S^*$ with $|S^*| = n$. -/
theorem exists_bestNTermSet_card_eq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (n : ℕ) :
    ∃ S : Finset (ℕ →₀ ℕ), IsBestNTermSet f n S := by
  classical
  let a : (ℕ →₀ ℕ) → ℝ := fun m ↦ ‖legCoeff f m‖ ^ 2
  obtain ⟨S, hScard, hS⟩ := exists_top_n_finset (a := a) (fun _ ↦ sq_nonneg _)
    (bessel_summable_legCoeff hf).tendsto_cofinite_zero n
  refine ⟨S, hScard, fun T hTcard ↦ ?_⟩
  have hsum_le : ∑ m ∈ T, a m ≤ ∑ m ∈ S, a m := by
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := Finset.exists_min_image (S \ T) a hne
      have hx₀S : x₀ ∈ S := (Finset.mem_sdiff.mp hx₀).1
      have hcard_eq : (T \ S).card = (S \ T).card := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm] at h2
        omega
      have hTS_le : ∑ y ∈ T \ S, a y ≤ ((S \ T).card : ℝ) * a x₀ := by
        calc ∑ y ∈ T \ S, a y
          _ ≤ ∑ _y ∈ T \ S, a x₀ :=
              Finset.sum_le_sum fun y hy ↦ hS x₀ hx₀S y (Finset.mem_sdiff.mp hy).2
          _ = ((T \ S).card : ℝ) * a x₀ := by simp
          _ = ((S \ T).card : ℝ) * a x₀ := by rw [hcard_eq]
      have hST_ge : ((S \ T).card : ℝ) * a x₀ ≤ ∑ x ∈ S \ T, a x := by
        calc ((S \ T).card : ℝ) * a x₀ = ∑ _x ∈ S \ T, a x₀ := by simp
          _ ≤ ∑ x ∈ S \ T, a x := Finset.sum_le_sum fun x hx ↦ hx₀_min x hx
      have hsplitS : (∑ x ∈ S \ T, a x) + ∑ x ∈ S ∩ T, a x = ∑ x ∈ S, a x := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
      have hsplitT : (∑ x ∈ T \ S, a x) + ∑ x ∈ S ∩ T, a x = ∑ x ∈ T, a x := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T S),
          Finset.sdiff_union_inter]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have heq : S = T := Finset.eq_of_subset_of_card_le hne (by omega)
      rw [heq]
  have hmemS : MemLp (f - partialLegExpansion f S) 2 uniformProdMeasure :=
    hf.sub (memLp_partialLegExpansion f S)
  have hmemT : MemLp (f - partialLegExpansion f T) 2 uniformProdMeasure :=
    hf.sub (memLp_partialLegExpansion f T)
  have hsq : bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ^ 2 ≤
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) ^ 2 := by
    rw [bochnerNorm_two_sq_eq_integral hmemS, bochnerNorm_two_sq_eq_integral hmemT]
    change (∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure) ≤
      ∫ x, ‖f x - partialLegExpansion f T x‖ ^ 2 ∂uniformProdMeasure
    rw [integral_norm_sq_sub_partialLegExpansion hf S,
      integral_norm_sq_sub_partialLegExpansion hf T]
    dsimp only [a] at hsum_le
    linarith
  nlinarith [bochnerNorm_nonneg uniformProdMeasure 2 (f - partialLegExpansion f S),
    bochnerNorm_nonneg uniformProdMeasure 2 (f - partialLegExpansion f T)]

/-- Every $f \in L^2_\varrho(\mathbb{R}^{\mathbb{N}}; \mathcal{Y})$ admits a best $n$-term
$L^2_\varrho$-approximation. -/
theorem exists_isBestNTermL2Approx {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (n : ℕ) :
    ∃ fn : (ℕ → ℝ) → Y, IsBestNTermL2Approx f n fn := by
  obtain ⟨S, hS⟩ := exists_bestNTermSet_card_eq hf n
  exact ⟨partialLegExpansion f S, hS.isBestNTermL2Approx hf⟩

private lemma extrapCondMain_const_one_of_inLpSeq {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ExtrapCondMain b (fun _ ↦ 1) ε p := by
  rw [extrapCondMain_iff]
  have hscale : ∀ i : ℕ, extrapScale (fun _ ↦ 1) p i = 1 := fun i ↦ by
    simp [extrapScale_def]
  refine ⟨hp0, hp1, hε, hb, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · simpa only [hscale, mul_one] using hb_lp
  · simpa only [hscale, sub_self, mul_zero] using summable_zero
  · simpa only [hscale, sub_self, mul_zero, tsum_zero] using hε

private lemma exists_idWeight_power_majorant {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ∃ B : (ℕ →₀ ℕ) → ℝ,
      (∀ m, 0 ≤ B m) ∧
      Summable (fun m : ℕ →₀ ℕ ↦ B m ^ p) ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ m : ℕ →₀ ℕ,
          (idWeight m) ^ (1 / p) * ‖legCoeff f m‖ ≤ B m ∧ ‖legCoeff f m‖ ≤ B m := by
  let ξ : ℝ → ℝ := fun t ↦ 2 * t / (t - 1)
  have hξ_nn : ∀ t : ℝ, 1 < t → 0 ≤ ξ t := fun t ht ↦ div_nonneg (by linarith) (by linarith)
  have hξ_cont : ContinuousOn ξ (Set.Ioi 1) :=
    (continuousOn_const.mul continuousOn_id).div (continuousOn_id.sub continuousOn_const)
      fun _ ht ↦ sub_ne_zero.mpr (ne_of_gt ht)
  have hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M := by
    refine ⟨2, 4, by norm_num, fun t ht ↦ ?_⟩
    dsimp only [ξ]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hγ : 0 < 1 / (2 * p) := by positivity
  obtain ⟨B, hB_nn, hB_sum, hB_bd⟩ := exists_lp_majorant_of_cauchy_bound
    hp0 hp1 hε (by norm_num : (0 : ℝ) < 2) hγ hξ_nn hξ_cont hξ_bdd
    (r := fun _ ↦ 1) (fun _ ↦ le_rfl) hb
    (by simpa only [mul_one] using hb_lp)
    (by simpa only [sub_self, mul_zero] using summable_zero)
    (by simpa only [sub_self, mul_zero, tsum_zero] using hε)
  refine ⟨B, hB_nn, hB_sum, fun {Y} _ _ _ {f} hf m ↦ ?_⟩
  let d : (ℕ →₀ ℕ) → ℝ := fun n ↦ (idWeight n) ^ (1 / p) * ‖legCoeff f n‖
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_idWeight n)) _) (norm_nonneg _)
  have hd_gen : ∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), IsAdmissibleRho b ε ρ →
      (∀ k ∈ n.support, 1 < ρ k) →
      |d n| ≤ ∏ k ∈ n.support,
        ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (1 : ℝ) ^ (n k) *
          ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / (2 * p)) := by
    intro n ρ hρ hn
    rw [abs_of_nonneg (hd_nn n)]
    have hcauchy := norm_legCoeff_le_of_mem_UnitHoloBall hf hρ n hn
    have hu_pow : (idWeight n) ^ (1 / p) =
        ∏ k ∈ n.support, ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / (2 * p)) := by
      rw [idWeight_def, ← Real.finsetProd_rpow _ _ (fun k _ ↦ Real.sqrt_nonneg _)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    calc (idWeight n) ^ (1 / p) * ‖legCoeff f n‖
      _ ≤ (∏ k ∈ n.support, ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / (2 * p))) *
            (∏ k ∈ n.support, (2 * ρ k / (ρ k - 1)) * (ρ k) ^ (-(n k : ℤ))) :=
          mul_le_mul hu_pow.le hcauchy (norm_nonneg _)
            (Finset.prod_nonneg fun k _ ↦ by positivity)
      _ = ∏ k ∈ n.support,
            ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (1 : ℝ) ^ (n k) *
              ((2 : ℝ) * (n k : ℝ) + 1) ^ (1 / (2 * p)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp only [ξ]
          simp only [one_pow, mul_one]
          ring
  have hd0 : |d 0| ≤ 2 := by
    have h0 := hd_gen 0 (fun _ ↦ 1) (isAdmissibleRho_one hε) fun _ hk ↦ by simp at hk
    simp only [Finsupp.support_zero, Finset.prod_empty] at h0
    linarith
  have hdm_le : d m ≤ B m := by
    simpa only [abs_of_nonneg (hd_nn m)] using hB_bd d hd0 (fun n ρ _ hρ hn ↦ hd_gen n ρ hρ hn) m
  have h1_le : 1 ≤ (idWeight m) ^ (1 / p) :=
    Real.one_le_rpow (one_le_idWeight m) (by positivity)
  exact ⟨hdm_le, (le_mul_of_one_le_left (norm_nonneg _) h1_le).trans hdm_le⟩

private lemma tail_legCoeff_le_of_best_le {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) {B : (ℕ →₀ ℕ) → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    {p : ℝ} (hp0 : 0 < p) (hB_sum : Summable (fun m : ℕ →₀ ℕ ↦ B m ^ p))
    (hc_bd : ∀ m, ‖legCoeff f m‖ ≤ B m)
    {n : ℕ} (hn : 1 ≤ n) {S : Finset (ℕ →₀ ℕ)} (hScard : S.card ≤ n)
    (hSmin : ∀ T : Finset (ℕ →₀ ℕ), T.card ≤ n →
      bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T))
    {m₀ : ℕ →₀ ℕ} (hm₀ : m₀ ∉ S) :
    ‖legCoeff f m₀‖ ≤ (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p) * (n : ℝ) ^ (-(1 / p)) := by
  classical
  set D : ℝ := ∑' m : ℕ →₀ ℕ, B m ^ p
  have hD_nn : 0 ≤ D := tsum_nonneg fun m ↦ Real.rpow_nonneg (hB_nn m) p
  have h_sum_opt : ∀ T : Finset (ℕ →₀ ℕ), T.card ≤ n →
      ∑ m ∈ T, ‖legCoeff f m‖ ^ 2 ≤ ∑ m ∈ S, ‖legCoeff f m‖ ^ 2 := fun T hT ↦ by
    have hle := hSmin T hT
    have hsq : bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ^ 2 ≤
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f T) ^ 2 :=
      pow_le_pow_left₀ (bochnerNorm_nonneg _ _ _) hle 2
    rw [bochnerNorm_two_sq_eq_integral (hf.sub (memLp_partialLegExpansion f S)),
      bochnerNorm_two_sq_eq_integral (hf.sub (memLp_partialLegExpansion f T))] at hsq
    change (∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure) ≤
      ∫ x, ‖f x - partialLegExpansion f T x‖ ^ 2 ∂uniformProdMeasure at hsq
    rw [integral_norm_sq_sub_partialLegExpansion hf S,
      integral_norm_sq_sub_partialLegExpansion hf T] at hsq
    linarith
  rcases lt_or_eq_of_le hScard with hlt | heq
  · have hins_card : (insert m₀ S).card ≤ n := by
      rw [Finset.card_insert_of_notMem hm₀]; omega
    have hopt := h_sum_opt (insert m₀ S) hins_card
    rw [Finset.sum_insert hm₀] at hopt
    have hsq0 : ‖legCoeff f m₀‖ ^ 2 ≤ 0 := by linarith
    have h0 : ‖legCoeff f m₀‖ = 0 := by nlinarith [norm_nonneg (legCoeff f m₀)]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · have hpair : ∀ m₁ ∈ S, ‖legCoeff f m₀‖ ≤ ‖legCoeff f m₁‖ := fun m₁ hm₁ ↦ by
      let T : Finset (ℕ →₀ ℕ) := insert m₀ (S.erase m₁)
      have hm₀_er : m₀ ∉ S.erase m₁ := fun h ↦ hm₀ (Finset.mem_of_mem_erase h)
      have hTcard : T.card ≤ n := by
        rw [Finset.card_insert_of_notMem hm₀_er, Finset.card_erase_of_mem hm₁,
          Nat.sub_add_cancel (by omega)]
        exact heq.le
      have hopt := h_sum_opt T hTcard
      have hTsum : ∑ m ∈ T, ‖legCoeff f m‖ ^ 2 =
          ‖legCoeff f m₀‖ ^ 2 + (∑ m ∈ S, ‖legCoeff f m‖ ^ 2 - ‖legCoeff f m₁‖ ^ 2) := by
        rw [Finset.sum_insert hm₀_er, Finset.sum_erase_eq_sub hm₁]
      rw [hTsum] at hopt
      have hsq_le : ‖legCoeff f m₀‖ ^ 2 ≤ ‖legCoeff f m₁‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (legCoeff f m₀), norm_nonneg (legCoeff f m₁)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum_p : (n : ℝ) * ‖legCoeff f m₀‖ ^ p ≤ D := by
      calc (n : ℝ) * ‖legCoeff f m₀‖ ^ p
        _ = (S.card : ℝ) * ‖legCoeff f m₀‖ ^ p := by rw [heq]
        _ = ∑ _m₁ ∈ S, ‖legCoeff f m₀‖ ^ p := by simp
        _ ≤ ∑ m₁ ∈ S, B m₁ ^ p := Finset.sum_le_sum fun m₁ hm₁ ↦
            Real.rpow_le_rpow (norm_nonneg _) ((hpair m₁ hm₁).trans (hc_bd m₁)) hp0.le
        _ ≤ D := hB_sum.sum_le_tsum S fun m _ ↦ Real.rpow_nonneg (hB_nn m) p
    have hp_le : ‖legCoeff f m₀‖ ^ p ≤ D * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hn_pos, mul_comm]
      exact hsum_p
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hp_le
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow hD_nn (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show (-1 : ℝ) * (1 / p) = -(1 / p) by ring] at hrpow
    exact hrpow

private lemma bochnerNorm_q_interp_of_two_and_ae_bound {Y : Type*} [NormedAddCommGroup Y]
    {g : (ℕ → ℝ) → Y} (hg_meas : AEStronglyMeasurable g uniformProdMeasure)
    {C : ℝ} (hC : 0 ≤ C) {p : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h2 : bochnerNorm uniformProdMeasure 2 g ≤ C * (n : ℝ) ^ (1 / 2 - 1 / p))
    (htop : ∀ᵐ x ∂uniformProdMeasure, ‖g x‖ ≤ C * (n : ℝ) ^ (1 - 1 / p))
    {q : ℝ≥0∞} (hq : 2 ≤ q) :
    bochnerNorm uniformProdMeasure q g ≤ C * (n : ℝ) ^ (1 - (q⁻¹).toReal - 1 / p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hq_top : q = ⊤
  · subst hq_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    exact bochnerNorm_top_le_of_ae_bound (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)) htop
  · have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hq)
    set qr : ℝ := q.toReal
    have hqr_ge2 : 2 ≤ qr := by
      have hle := (ENNReal.toReal_le_toReal ENNReal.ofNat_ne_top hq_top).mpr hq
      simpa using hle
    have hqr_pos : 0 < qr := by linarith
    rw [ENNReal.toReal_inv, ← one_div]
    rcases eq_or_lt_of_le hqr_ge2 with hqr_eq2 | hqr_gt2
    · have hq_eq2 : q = 2 := by
        have hqr2 : q.toReal = 2 := hqr_eq2.symm
        rw [← ENNReal.ofReal_toReal hq_top, hqr2]
        norm_num
      subst hq_eq2
      have hexp : (1 : ℝ) - 1 / qr - 1 / p = 1 / 2 - 1 / p := by
        dsimp only [qr]; simp; ring
      rwa [hexp]
    · set M₂ : ℝ := C * (n : ℝ) ^ (1 / 2 - 1 / p)
      set M_top : ℝ := C * (n : ℝ) ^ (1 - 1 / p)
      have hMtop_nn : 0 ≤ M_top := mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)
      have hg_memq : MemLp g q uniformProdMeasure := MemLp.of_bound hg_meas M_top htop
      have hg_mem2 : MemLp g 2 uniformProdMeasure := MemLp.of_bound hg_meas M_top htop
      have hsub_pos : 0 < qr - 2 := sub_pos.mpr hqr_gt2
      have hpt : ∀ᵐ x ∂uniformProdMeasure, ‖g x‖ ^ qr ≤ ‖g x‖ ^ 2 * M_top ^ (qr - 2) :=
        htop.mono fun x hx ↦ by
          by_cases hx0 : ‖g x‖ = 0
          · simp [hx0, Real.zero_rpow hqr_pos.ne']
          · have hx_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
            have hsplit : ‖g x‖ ^ qr = ‖g x‖ ^ (2 : ℝ) * ‖g x‖ ^ (qr - 2) := by
              rw [← Real.rpow_add hx_pos]
              congr 1; ring
            rw [hsplit, Real.rpow_two]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hx hsub_pos.le) (sq_nonneg _)
      have hint_qr : Integrable (fun x ↦ ‖g x‖ ^ qr) uniformProdMeasure :=
        hg_memq.integrable_norm_rpow hq0 hq_top
      have hint_2 : Integrable (fun x ↦ ‖g x‖ ^ 2) uniformProdMeasure :=
        hg_mem2.norm.integrable_sq
      have hint_le : (∫ x, ‖g x‖ ^ qr ∂uniformProdMeasure) ≤ M₂ ^ 2 * M_top ^ (qr - 2) := by
        calc ∫ x, ‖g x‖ ^ qr ∂uniformProdMeasure
          _ ≤ ∫ x, ‖g x‖ ^ 2 * M_top ^ (qr - 2) ∂uniformProdMeasure :=
              integral_mono_ae hint_qr (hint_2.mul_const _) hpt
          _ = (∫ x, ‖g x‖ ^ 2 ∂uniformProdMeasure) * M_top ^ (qr - 2) := integral_mul_const _ _
          _ = bochnerNorm uniformProdMeasure 2 g ^ 2 * M_top ^ (qr - 2) := by
              rw [bochnerNorm_two_sq_eq_integral hg_mem2]
          _ ≤ M₂ ^ 2 * M_top ^ (qr - 2) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (bochnerNorm_nonneg _ _ _) h2 2)
                (Real.rpow_nonneg hMtop_nn _)
      have hprod_eq : M₂ ^ 2 * M_top ^ (qr - 2) =
          (C * (n : ℝ) ^ (1 - 1 / qr - 1 / p)) ^ qr := by
        by_cases hC0 : C = 0
        · simp [M₂, M_top, hC0, Real.zero_rpow hsub_pos.ne', Real.zero_rpow hqr_pos.ne']
        · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          dsimp only [M₂, M_top]
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - 1 / p)) 2,
            ← Real.rpow_mul hn_pos.le, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le]
          calc (C ^ 2 * (n : ℝ) ^ ((1 / 2 - 1 / p) * (2 : ℕ))) *
                (C ^ (qr - 2) * (n : ℝ) ^ ((1 - 1 / p) * (qr - 2)))
            _ = (C ^ (2 : ℝ) * C ^ (qr - 2)) *
                  ((n : ℝ) ^ ((1 / 2 - 1 / p) * 2) *
                    (n : ℝ) ^ ((1 - 1 / p) * (qr - 2))) := by
                rw [Real.rpow_two]; push_cast; ring
            _ = C ^ (2 + (qr - 2)) *
                  (n : ℝ) ^ ((1 / 2 - 1 / p) * 2 + (1 - 1 / p) * (qr - 2)) := by
                rw [← Real.rpow_add hC_pos, ← Real.rpow_add hn_pos]
            _ = C ^ qr * (n : ℝ) ^ ((1 - 1 / qr - 1 / p) * qr) := by
                congr 2
                · ring
                · field_simp [hqr_pos.ne']; ring
      have heLp := hg_memq.eLpNorm_eq_integral_rpow_norm hq0 hq_top
      have hint_nn : 0 ≤ ∫ x, ‖g x‖ ^ qr ∂uniformProdMeasure :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [bochnerNorm_def, heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
      have hrpow := Real.rpow_le_rpow hint_nn (hint_le.trans_eq hprod_eq)
        (inv_nonneg.mpr hqr_pos.le)
      rwa [← Real.rpow_mul (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)),
        mul_inv_cancel₀ hqr_pos.ne', Real.rpow_one] at hrpow

private lemma bochnerNorm_two_sub_partialLegExpansion_le_of_tail {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) {B : (ℕ →₀ ℕ) → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hB_sum : Summable (fun m : ℕ →₀ ℕ ↦ B m ^ p))
    (hc_bd : ∀ m, ‖legCoeff f m‖ ≤ B m) {n : ℕ} (hn : 1 ≤ n) {S : Finset (ℕ →₀ ℕ)}
    (htail : ∀ m ∉ S,
      ‖legCoeff f m‖ ≤ (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p) * (n : ℝ) ^ (-(1 / p))) :
    bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
      (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p) * (n : ℝ) ^ (1 / 2 - 1 / p) := by
  classical
  set D : ℝ := ∑' m : ℕ →₀ ℕ, B m ^ p
  have hD_nn : 0 ≤ D := tsum_nonneg fun m ↦ Real.rpow_nonneg (hB_nn m) p
  set C : ℝ := D ^ (1 / p)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hD_nn _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2m_pos : 0 < 2 - p := by linarith
  have hterm2 : ∀ m : ℕ →₀ ℕ,
      (if m ∈ S then (0 : ℝ) else ‖legCoeff f m‖ ^ 2) ≤
        (C ^ (2 - p) * (n : ℝ) ^ (1 - 2 / p)) * B m ^ p := fun m ↦ by
    split_ifs with hmS
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_nn _)
        (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg (hB_nn m) p)
    · by_cases hc0 : ‖legCoeff f m‖ = 0
      · rw [hc0, zero_pow two_ne_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_nn _)
          (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg (hB_nn m) p)
      · have hc_pos : 0 < ‖legCoeff f m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
        have hsplit : ‖legCoeff f m‖ ^ 2 = ‖legCoeff f m‖ ^ (2 - p) * ‖legCoeff f m‖ ^ p := by
          rw [← Real.rpow_two, ← Real.rpow_add hc_pos]
          congr 1; ring
        have hfactor : ‖legCoeff f m‖ ^ (2 - p) ≤ C ^ (2 - p) * (n : ℝ) ^ (1 - 2 / p) := by
          have hr := Real.rpow_le_rpow (norm_nonneg _) (htail m hmS) h2m_pos.le
          rw [Real.mul_rpow hC_nn (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le,
            show -(1 / p) * (2 - p) = 1 - 2 / p by field_simp [hp0.ne']; ring] at hr
          exact hr
        rw [hsplit]
        exact mul_le_mul hfactor
          (Real.rpow_le_rpow (norm_nonneg _) (hc_bd m) hp0.le)
          (Real.rpow_nonneg (norm_nonneg _) p)
          (mul_nonneg (Real.rpow_nonneg hC_nn _) (Real.rpow_nonneg hn_pos.le _))
  have htail_sum2 : Summable (fun m : ℕ →₀ ℕ ↦
      if m ∈ S then (0 : ℝ) else ‖legCoeff f m‖ ^ 2) :=
    (hB_sum.mul_left _).of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) hterm2
  have hsq_le : bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ^ 2 ≤
      (C * (n : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 := by
    rw [bochnerNorm_two_sq_sub_partialLegExpansion hf S]
    calc (∑' m : ℕ →₀ ℕ, if m ∈ S then (0 : ℝ) else ‖legCoeff f m‖ ^ 2)
      _ ≤ ∑' m : ℕ →₀ ℕ, (C ^ (2 - p) * (n : ℝ) ^ (1 - 2 / p)) * B m ^ p :=
          htail_sum2.tsum_le_tsum hterm2 (hB_sum.mul_left _)
      _ = (C ^ (2 - p) * (n : ℝ) ^ (1 - 2 / p)) * D := tsum_mul_left
      _ = (C * (n : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 := by
          by_cases hD0 : D = 0
          · simp [C, hD0, hp0.ne']
          · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
            have hC_pos : 0 < C := Real.rpow_pos_of_pos hD_pos _
            have hDC : D = C ^ p := by
              dsimp only [C]
              rw [← Real.rpow_mul hD_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
            rw [hDC, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - 1 / p)) 2,
              ← Real.rpow_mul hn_pos.le]
            calc (C ^ (2 - p) * (n : ℝ) ^ (1 - 2 / p)) * C ^ p
              _ = (C ^ (2 - p) * C ^ p) * (n : ℝ) ^ (1 - 2 / p) := by ring
              _ = C ^ ((2 - p) + p) * (n : ℝ) ^ ((1 / 2 - 1 / p) * (2 : ℕ)) := by
                  rw [← Real.rpow_add hC_pos]
                  congr 2; push_cast; ring
              _ = C ^ 2 * (n : ℝ) ^ ((1 / 2 - 1 / p) * (2 : ℕ)) := by
                  rw [show (2 - p) + p = (2 : ℝ) by ring, Real.rpow_two]
  nlinarith [bochnerNorm_nonneg uniformProdMeasure 2 (f - partialLegExpansion f S),
    mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le (1 / 2 - 1 / p))]

private lemma ae_norm_sub_partialLegExpansion_le_of_tail {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : (ℕ → ℝ) → Y}
    {B : (ℕ →₀ ℕ) → ℝ} (hB_nn : ∀ m, 0 ≤ B m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hB_sum : Summable (fun m : ℕ →₀ ℕ ↦ B m ^ p))
    (hc_bd : ∀ m, ‖legCoeff f m‖ ≤ B m)
    (hu_bd : ∀ m, (idWeight m) ^ (1 / p) * ‖legCoeff f m‖ ≤ B m)
    (hhasSum_cube : ∀ x ∈ hyperrectBox (fun _ ↦ 1),
      HasSum (fun m : ℕ →₀ ℕ ↦ tensorLegPoly m x • legCoeff f m) (f x))
    {n : ℕ} (hn : 1 ≤ n) {S : Finset (ℕ →₀ ℕ)}
    (htail : ∀ m ∉ S,
      ‖legCoeff f m‖ ≤ (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p) * (n : ℝ) ^ (-(1 / p))) :
    ∀ᵐ x ∂uniformProdMeasure,
      ‖(f - partialLegExpansion f S) x‖ ≤
        (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p) * (n : ℝ) ^ (1 - 1 / p) := by
  classical
  set D : ℝ := ∑' m : ℕ →₀ ℕ, B m ^ p
  have hD_nn : 0 ≤ D := tsum_nonneg fun m ↦ Real.rpow_nonneg (hB_nn m) p
  set C : ℝ := D ^ (1 / p)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hD_nn _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1m_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hup_le : ∀ m : ℕ →₀ ℕ, idWeight m * ‖legCoeff f m‖ ^ p ≤ B m ^ p := fun m ↦ by
    have hu_pos : 0 < idWeight m := zero_lt_one.trans_le (one_le_idWeight m)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _)) (hu_bd m) hp0.le
    rwa [Real.mul_rpow (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _),
      ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  have hterm1 : ∀ m : ℕ →₀ ℕ,
      (if m ∈ S then (0 : ℝ) else idWeight m * ‖legCoeff f m‖) ≤
        (C ^ (1 - p) * (n : ℝ) ^ (1 - 1 / p)) * B m ^ p := fun m ↦ by
    split_ifs with hmS
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_nn _)
        (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg (hB_nn m) p)
    · by_cases hc0 : ‖legCoeff f m‖ = 0
      · rw [hc0, mul_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_nn _)
          (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg (hB_nn m) p)
      · have hc_pos : 0 < ‖legCoeff f m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
        have hsplit : idWeight m * ‖legCoeff f m‖ =
            ‖legCoeff f m‖ ^ (1 - p) * (idWeight m * ‖legCoeff f m‖ ^ p) := by
          rw [← mul_left_comm, ← Real.rpow_add hc_pos,
            show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]
        have hfactor : ‖legCoeff f m‖ ^ (1 - p) ≤ C ^ (1 - p) * (n : ℝ) ^ (1 - 1 / p) := by
          have hr := Real.rpow_le_rpow (norm_nonneg _) (htail m hmS) h1m_pos.le
          rw [Real.mul_rpow hC_nn (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le,
            show -(1 / p) * (1 - p) = 1 - 1 / p by field_simp [hp0.ne']; ring] at hr
          exact hr
        rw [hsplit]
        exact mul_le_mul hfactor (hup_le m)
          (mul_nonneg (zero_le_one.trans (one_le_idWeight m))
            (Real.rpow_nonneg (norm_nonneg _) p))
          (mul_nonneg (Real.rpow_nonneg hC_nn _) (Real.rpow_nonneg hn_pos.le _))
  have hsum_all_u : Summable (fun m : ℕ →₀ ℕ ↦ idWeight m * ‖legCoeff f m‖) := by
    have hterm_all : ∀ m : ℕ →₀ ℕ, idWeight m * ‖legCoeff f m‖ ≤
        (max 1 (C ^ (1 - p))) * B m ^ p := fun m ↦ by
      by_cases hc0 : ‖legCoeff f m‖ = 0
      · rw [hc0, mul_zero]
        exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.rpow_nonneg (hB_nn m) p)
      · have hc_pos : 0 < ‖legCoeff f m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
        have hcm_le_C : ‖legCoeff f m‖ ≤ C := by
          have hleD : B m ^ p ≤ D := hB_sum.le_tsum m fun k _ ↦ Real.rpow_nonneg (hB_nn k) p
          have hBm_C : B m ≤ C := by
            have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hB_nn m) p) hleD
              (one_div_nonneg.mpr hp0.le)
            rwa [← Real.rpow_mul (hB_nn m), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
          exact (hc_bd m).trans hBm_C
        calc idWeight m * ‖legCoeff f m‖
          _ = ‖legCoeff f m‖ ^ (1 - p) * (idWeight m * ‖legCoeff f m‖ ^ p) := by
              rw [← mul_left_comm, ← Real.rpow_add hc_pos,
                show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]
          _ ≤ (max 1 (C ^ (1 - p))) * B m ^ p :=
              mul_le_mul ((Real.rpow_le_rpow (norm_nonneg _) hcm_le_C h1m_pos.le).trans
                  (le_max_right _ _))
                (hup_le m)
                (mul_nonneg (zero_le_one.trans (one_le_idWeight m))
                  (Real.rpow_nonneg (norm_nonneg _) p))
                (zero_le_one.trans (le_max_left _ _))
    exact (hB_sum.mul_left _).of_nonneg_of_le
      (fun m ↦ mul_nonneg (zero_le_one.trans (one_le_idWeight m)) (norm_nonneg _)) hterm_all
  refine ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ ?_
  have hx_box : x ∈ hyperrectBox (fun _ ↦ 1) := hx
  have hfin : HasSum (fun m : ℕ →₀ ℕ ↦
      if m ∈ S then tensorLegPoly m x • legCoeff f m else 0)
      (partialLegExpansion f S x) := by
    rw [partialLegExpansion_def, HasSum]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨S, fun F hSF ↦ ?_⟩)
    dsimp only
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter]
    exact ⟨fun hmS ↦ ⟨hSF hmS, hmS⟩, fun h ↦ h.2⟩
  have htail_has : HasSum (fun m : ℕ →₀ ℕ ↦
      if m ∈ S then (0 : Y) else tensorLegPoly m x • legCoeff f m)
      (f x - partialLegExpansion f S x) := by
    refine ((hhasSum_cube x hx_box).sub hfin).congr_fun fun m ↦ ?_
    split_ifs <;> simp
  have htail_norm_sum : Summable (fun m : ℕ →₀ ℕ ↦
      ‖if m ∈ S then (0 : Y) else tensorLegPoly m x • legCoeff f m‖) :=
    hsum_all_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      split_ifs
      · rw [norm_zero]
        exact mul_nonneg (zero_le_one.trans (one_le_idWeight m)) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_idWeight hx) (norm_nonneg _)
  have htail_u_sum : Summable (fun m : ℕ →₀ ℕ ↦
      if m ∈ S then (0 : ℝ) else idWeight m * ‖legCoeff f m‖) :=
    (hB_sum.mul_left _).of_nonneg_of_le (fun m ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (zero_le_one.trans (one_le_idWeight m)) (norm_nonneg _)) hterm1
  calc ‖(f - partialLegExpansion f S) x‖
    _ = ‖f x - partialLegExpansion f S x‖ := rfl
    _ ≤ ∑' m : ℕ →₀ ℕ,
          ‖if m ∈ S then (0 : Y) else tensorLegPoly m x • legCoeff f m‖ := by
        rw [← htail_has.tsum_eq]; exact norm_tsum_le_tsum_norm htail_norm_sum
    _ ≤ ∑' m : ℕ →₀ ℕ,
          (if m ∈ S then (0 : ℝ) else idWeight m * ‖legCoeff f m‖) :=
        htail_norm_sum.tsum_le_tsum (fun m ↦ by
          split_ifs
          · simp
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_idWeight hx)
              (norm_nonneg _)) htail_u_sum
    _ ≤ ∑' m : ℕ →₀ ℕ, (C ^ (1 - p) * (n : ℝ) ^ (1 - 1 / p)) * B m ^ p :=
        htail_u_sum.tsum_le_tsum hterm1 (hB_sum.mul_left _)
    _ = (C ^ (1 - p) * (n : ℝ) ^ (1 - 1 / p)) * D := tsum_mul_left
    _ = C * (n : ℝ) ^ (1 - 1 / p) := by
        by_cases hD0 : D = 0
        · simp [C, hD0, hp0.ne']
        · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
          have hC_pos : 0 < C := Real.rpow_pos_of_pos hD_pos _
          have hDC : D = C ^ p := by
            dsimp only [C]
            rw [← Real.rpow_mul hD_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
          rw [hDC]
          calc (C ^ (1 - p) * (n : ℝ) ^ (1 - 1 / p)) * C ^ p
            _ = (C ^ (1 - p) * C ^ p) * (n : ℝ) ^ (1 - 1 / p) := by ring
            _ = C * (n : ℝ) ^ (1 - 1 / p) := by
                rw [← Real.rpow_add hC_pos,
                  show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]

/-- **Algebraic $L^q_\varrho$-convergence of best $n$-term $L^2_\varrho$-approximations**:
for $0 < p < 1$, $\varepsilon > 0$, and nonnegative $\bm{b} \in \ell^p(\mathbb{N})$, there is a
constant $C \ge 0$ depending only on $(\bm{b}, \varepsilon, p)$ such that for every complete real
Hilbert space $\mathcal{Y}$, every $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$, every
$n \ge 1$, every $L^2_\varrho$-best $n$-term approximation $f_n$ (`IsBestNTermL2Approx f n fn`),
and every $2 \le q \le \infty$,
$$\|f - f_n\|_{L^q_\varrho(\mathbb{R}^{\mathbb{N}}; \mathcal{Y})}
  \le C \cdot n^{1 - 1/q - 1/p}.$$ -/
theorem best_s_term_approx_of_isBestNTermL2Approx {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f fn : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ {n : ℕ}, 1 ≤ n → IsBestNTermL2Approx f n fn →
        ∀ {q : ℝ≥0∞}, 2 ≤ q →
          bochnerNorm uniformProdMeasure q (f - fn) ≤
            C * (n : ℝ) ^ (1 - (q⁻¹).toReal - 1 / p) := by
  obtain ⟨B, hB_nn, hB_sum, hB_bd⟩ := exists_idWeight_power_majorant hp0 hp1 hε hb hb_lp
  set C : ℝ := (∑' m : ℕ →₀ ℕ, B m ^ p) ^ (1 / p)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (tsum_nonneg fun m ↦ Real.rpow_nonneg (hB_nn m) p) _
  have hcond1 : ExtrapCondMain b (fun _ ↦ 1) ε p :=
    extrapCondMain_const_one_of_inLpSeq hp0 hp1 hε hb hb_lp
  refine ⟨C, hC_nn, fun {Y} _ _ _ {f fn} hf {n} hn ⟨S, hScard, hfn_eq, hSmin⟩ {q} hq ↦ ?_⟩
  subst hfn_eq
  have hf_mem2 : MemLp f 2 uniformProdMeasure := memLp_two_of_mem_UnitHoloBall hε hf
  have hc_bd : ∀ m, ‖legCoeff f m‖ ≤ B m := fun m ↦ (hB_bd hf m).2
  have htail : ∀ m ∉ S, ‖legCoeff f m‖ ≤ C * (n : ℝ) ^ (-(1 / p)) := fun m hm ↦
    tail_legCoeff_le_of_best_le hf_mem2 hB_nn hp0 hB_sum hc_bd hn hScard hSmin hm
  exact bochnerNorm_q_interp_of_two_and_ae_bound
    (hf_mem2.sub (memLp_partialLegExpansion f S)).aestronglyMeasurable hC_nn hn
    (bochnerNorm_two_sub_partialLegExpansion_le_of_tail hf_mem2 hB_nn hp0 hp1 hB_sum hc_bd
      hn htail)
    (ae_norm_sub_partialLegExpansion_le_of_tail hB_nn hp0 hp1 hB_sum hc_bd
      (fun m ↦ (hB_bd hf m).1)
      (hasSum_legCoeff_tensorLegPoly_of_mem_UnitHoloBall hcond1 hf) hn htail) hq

/-- **Algebraic convergence of the $L^2_\varrho$-best $n$-term approximation** over exact
cardinality-$n$ multi-index sets (`IsBestNTermSet f n S`), valid for all $2 \le q \le \infty$ and
arbitrary tie-breaking choices of $S$. -/
theorem best_s_term_approx {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Finset (ℕ →₀ ℕ)}, IsBestNTermSet f n S →
        ∀ {q : ℝ≥0∞}, 2 ≤ q →
          bochnerNorm uniformProdMeasure q (f - partialLegExpansion f S) ≤
            C * (n : ℝ) ^ (1 - (q⁻¹).toReal - 1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := best_s_term_approx_of_isBestNTermL2Approx hp0 hp1 hε hb hb_lp
  refine ⟨C, hC_nn, fun {Y} _ _ _ {f} hf {n} hn {S} hS {q} hq ↦ ?_⟩
  exact hC hf hn (hS.isBestNTermL2Approx (memLp_two_of_mem_UnitHoloBall hε hf)) hq

/-- Finite-exponent ($2 \le q < \infty$) specialization of `best_s_term_approx`. -/
theorem best_s_term_approx_real {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Finset (ℕ →₀ ℕ)}, IsBestNTermSet f n S →
        ∀ {q : ℝ}, 2 ≤ q →
          bochnerNorm uniformProdMeasure (ENNReal.ofReal q) (f - partialLegExpansion f S) ≤
            C * (n : ℝ) ^ (1 - 1 / q - 1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := best_s_term_approx hp0 hp1 hε hb hb_lp
  refine ⟨C, hC_nn, fun {Y} _ _ _ {f} hf {n} hn {S} hS {q} hq ↦ ?_⟩
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have hinv : ((ENNReal.ofReal q)⁻¹).toReal = 1 / q := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), one_div]
  simpa only [hinv] using hC hf hn hS hq2

/-- Uniform ($q = \infty$) specialization of `best_s_term_approx`. -/
theorem best_s_term_approx_top {b : ℕ → ℝ} {ε p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hb : ∀ i, 0 ≤ b i) (hb_lp : InLpSeq p b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
        ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Finset (ℕ →₀ ℕ)}, IsBestNTermSet f n S →
          bochnerNorm uniformProdMeasure ⊤ (f - partialLegExpansion f S) ≤
            C * (n : ℝ) ^ (1 - 1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := best_s_term_approx hp0 hp1 hε hb hb_lp
  refine ⟨C, hC_nn, fun {Y} _ _ _ {f} hf {n} hn {S} hS ↦ ?_⟩
  simpa only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] using hC hf hn hS le_top

/-- Dimension-independent algebraic best $n$-term approximation bound for finite-dimensional
holomorphic functions on $\prod_{i < d} \mathcal{E}_{\bar{\rho}_i}$ at any target rate exponent
$0 < p < 1$ and $2 \le q \le \infty$. -/
theorem best_s_term_approx_finDim {d : ℕ} {ρbar : Fin d → ℝ}
    (hρbar : ∀ i : Fin d, 1 < ρbar i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        {f₀ : (Fin d → ℝ) → Y} {F₀ : (Fin d → ℂ) → TauCeti.Complexification Y},
        (∀ x : Fin d → ℝ,
          (∀ i : Fin d, (x i : ℂ) ∈ Complex.bernsteinEllipse (ρbar i)) →
            F₀ (fun i ↦ (x i : ℂ)) = TauCeti.Complexification.ofReal (f₀ x)) →
        ContinuousOn F₀
          {w : Fin d → ℂ | ∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)} →
        (∀ w : Fin d → ℂ,
          (∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)) →
            ∀ j : Fin d, DifferentiableOn ℂ (fun u ↦ F₀ (Function.update w j u))
              (Complex.bernsteinEllipse (ρbar j))) →
        (∀ w : Fin d → ℂ,
          (∀ i : Fin d, w i ∈ Complex.bernsteinEllipse (ρbar i)) → ‖F₀ w‖ ≤ 1) →
        ∀ {n : ℕ}, 1 ≤ n →
        ∀ {S : Finset (ℕ →₀ ℕ)}, IsBestNTermSet (finDimExtend f₀) n S →
        ∀ {q : ℝ≥0∞}, 2 ≤ q →
          bochnerNorm uniformProdMeasure q
            (finDimExtend f₀ - partialLegExpansion (finDimExtend f₀) S) ≤
            C * (n : ℝ) ^ (1 - (q⁻¹).toReal - 1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := best_s_term_approx hp0 hp1 one_pos
    (finDimAnisotropy_nonneg zero_le_one hρbar)
    (inLpSeq_finDimAnisotropy hp0 1 ρbar)
  exact ⟨C, hC_nn, fun {Y} _ _ _ {f₀ F₀} hreal hcont hdiff hbd {n} hn {S} hS {q} hq ↦
    hC (finDimExtend_mem_UnitHoloBall one_pos hρbar hreal hcont hdiff hbd) hn hS hq⟩

end BestNTermApproximation

/-! ### 3. Multiplicative Out-of-Distribution Generalization Guarantee -/

section MultiplicativeOOD

/-- Extended `ℝ≥0∞`-valued multiplicative OOD bound for any pair $\hat{f}, g \in \mathcal{M}$. -/
theorem eLpNorm_top_sub_le_of_mem_model {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] {M : Set (Ω → Y)} {ϱ μ : Measure Ω} {f fhat g : Ω → Y}
    (hM : ∀ h ∈ M, MemLp h 2 ϱ)
    (hΔ : distShiftConstENN M ϱ μ ≠ ⊤) (hfhat : fhat ∈ M) (hg : g ∈ M) :
    MeasureTheory.eLpNorm (f - fhat) ⊤ μ ≤
      (distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - g) 2 ϱ +
        MeasureTheory.eLpNorm (f - g) ⊤ μ) +
        distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - fhat) 2 ϱ := by
  have hgfhat_mem2 : MemLp (g - fhat) 2 ϱ := (hM g hg).sub (hM fhat hfhat)
  have hsplit_μ : f - fhat = (f - g) + (g - fhat) := by ext x; simp
  have hsplit_ϱ : g - fhat = (g - f) + (f - fhat) := by ext x; simp
  have hneg_ϱ : MeasureTheory.eLpNorm (g - f) 2 ϱ = MeasureTheory.eLpNorm (f - g) 2 ϱ := by
    rw [show g - f = -(f - g) by ext x; simp, MeasureTheory.eLpNorm_neg]
  calc MeasureTheory.eLpNorm (f - fhat) ⊤ μ
    _ = MeasureTheory.eLpNorm ((f - g) + (g - fhat)) ⊤ μ := by rw [hsplit_μ]
    _ ≤ MeasureTheory.eLpNorm (f - g) ⊤ μ + MeasureTheory.eLpNorm (g - fhat) ⊤ μ :=
        MeasureTheory.eLpNorm_add_le le_top
    _ ≤ MeasureTheory.eLpNorm (f - g) ⊤ μ +
          distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (g - fhat) 2 ϱ :=
        add_le_add le_rfl
          (eLpNorm_top_le_distShiftConstENN_mul hg hfhat hΔ hgfhat_mem2.eLpNorm_ne_top)
    _ ≤ MeasureTheory.eLpNorm (f - g) ⊤ μ +
          distShiftConstENN M ϱ μ *
            (MeasureTheory.eLpNorm (g - f) 2 ϱ + MeasureTheory.eLpNorm (f - fhat) 2 ϱ) := by
        gcongr
        rw [hsplit_ϱ]
        exact MeasureTheory.eLpNorm_add_le one_le_two
    _ = (distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - g) 2 ϱ +
          MeasureTheory.eLpNorm (f - g) ⊤ μ) +
          distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - fhat) 2 ϱ := by
        rw [hneg_ϱ, left_distrib]; ac_rfl

/-- Pairwise real-valued multiplicative OOD bound for any $\hat{f}, g \in \mathcal{M}$. -/
theorem bochnerNorm_top_sub_le_of_mem_model {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] {M : Set (Ω → Y)} {ϱ μ : Measure Ω} {f fhat g : Ω → Y}
    (hf_μ : MemLp f ⊤ μ) (hf_ϱ : MemLp f 2 ϱ)
    (hM : ∀ h ∈ M, MemLp h ⊤ μ ∧ MemLp h 2 ϱ)
    (hΔ : distShiftConstENN M ϱ μ ≠ ⊤) (hfhat : fhat ∈ M) (hg : g ∈ M) :
    bochnerNorm μ ⊤ (f - fhat) ≤
      (distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - g) + bochnerNorm μ ⊤ (f - g)) +
        distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - fhat) := by
  have hENN := eLpNorm_top_sub_le_of_mem_model (f := f)
    (fun h hh ↦ (hM h hh).2) hΔ hfhat hg
  have h1 : MeasureTheory.eLpNorm (f - g) 2 ϱ ≠ ⊤ := (hf_ϱ.sub (hM g hg).2).eLpNorm_ne_top
  have h2 : MeasureTheory.eLpNorm (f - g) ⊤ μ ≠ ⊤ := (hf_μ.sub (hM g hg).1).eLpNorm_ne_top
  have h3 : MeasureTheory.eLpNorm (f - fhat) 2 ϱ ≠ ⊤ :=
    (hf_ϱ.sub (hM fhat hfhat).2).eLpNorm_ne_top
  have h4 : MeasureTheory.eLpNorm (f - fhat) ⊤ μ ≠ ⊤ :=
    (hf_μ.sub (hM fhat hfhat).1).eLpNorm_ne_top
  have hrhs_ne : (distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - g) 2 ϱ +
      MeasureTheory.eLpNorm (f - g) ⊤ μ) +
      distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (f - fhat) 2 ϱ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hΔ h1, h2⟩,
      ENNReal.mul_ne_top hΔ h3⟩
  have htoReal := (ENNReal.toReal_le_toReal h4 hrhs_ne).mpr hENN
  simpa only [bochnerNorm_def, distShiftConst_def,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hΔ h1, h2⟩)
      (ENNReal.mul_ne_top hΔ h3),
    ENNReal.toReal_add (ENNReal.mul_ne_top hΔ h1) h2,
    ENNReal.toReal_mul] using htoReal

/-- **Multiplicative OOD generalization bound**: for any model class $\mathcal{M}$ with finite
distribution shift constant $\Delta(\mathcal{M}; \varrho, \mu)$, any $f \in L^\infty_\mu \cap
L^2_\varrho$, and any estimator $\hat{f} \in \mathcal{M}$,
$$\|f - \hat{f}\|_{L^\infty_\mu} \le
  \inf_{g \in \mathcal{M}} \bigl\{ \Delta(\mathcal{M}; \varrho, \mu) \|f - g\|_{L^2_\varrho} +
    \|f - g\|_{L^\infty_\mu} \bigr\} +
  \Delta(\mathcal{M}; \varrho, \mu) \|f - \hat{f}\|_{L^2_\varrho}.$$ -/
theorem multiplicative_ood_generalization_bound {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] {M : Set (Ω → Y)} {ϱ μ : Measure Ω} {f fhat : Ω → Y}
    (hf_μ : MemLp f ⊤ μ) (hf_ϱ : MemLp f 2 ϱ)
    (hM : ∀ h ∈ M, MemLp h ⊤ μ ∧ MemLp h 2 ϱ)
    (hΔ : distShiftConstENN M ϱ μ ≠ ⊤) (hfhat : fhat ∈ M) :
    bochnerNorm μ ⊤ (f - fhat) ≤
      sInf ((fun g ↦ distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - g) +
        bochnerNorm μ ⊤ (f - g)) '' M) +
        distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - fhat) := by
  have hne : ((fun g ↦ distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - g) +
      bochnerNorm μ ⊤ (f - g)) '' M).Nonempty := ⟨_, fhat, hfhat, rfl⟩
  have hsub_le : bochnerNorm μ ⊤ (f - fhat) -
      distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - fhat) ≤
      sInf ((fun g ↦ distShiftConst M ϱ μ * bochnerNorm ϱ 2 (f - g) +
        bochnerNorm μ ⊤ (f - g)) '' M) := by
    refine le_csInf hne ?_
    rintro _ ⟨g, hg, rfl⟩
    linarith [bochnerNorm_top_sub_le_of_mem_model hf_μ hf_ϱ hM hΔ hfhat hg]
  linarith

end MultiplicativeOOD

/-! ### 4. Polynomial Distribution Shift, Stable OOD Approximation, and Univariate Tradeoff -/

section PolynomialOODApproximation

/-- Every element of `polySubspace S Y` belongs to $L^\infty_\mu \cap L^2_\varrho$ whenever
$\mu$ is supported a.e. in `hyperrectBox ω` ($\bm{\omega} \ge \bm{1}$). -/
theorem memLp_of_mem_polySubspace {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i) {μ : Measure (ℕ → ℝ)}
    (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω) {S : Finset (ℕ →₀ ℕ)}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : (ℕ → ℝ) → Y} (hg : g ∈ polySubspace S Y) :
    MemLp g ⊤ μ ∧ MemLp g 2 uniformProdMeasure := by
  obtain ⟨c, rfl⟩ := hg
  refine ⟨?_, memLp_sum_tensorLegPoly S c⟩
  have hcont : Continuous (fun x : ℕ → ℝ ↦ ∑ n ∈ S, tensorLegPoly n x • c n) :=
    continuous_finsetSum S fun n _ ↦ (continuous_tensorLegPoly n).smul continuous_const
  refine memLp_top_of_bound hcont.aestronglyMeasurable
    (∑ n ∈ S, oodWeight ω n * ‖c n‖) (hμ.mono fun x hx ↦ ?_)
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_oodWeight hω n hx) (norm_nonneg _)

/-- Under `ExtrapCondMain b ω ε p`, every $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$
belongs to $L^\infty_\mu$ for any measure $\mu$ supported a.e. in `hyperrectBox ω`. -/
theorem memLp_top_of_mem_UnitHoloBall {b ω : ℕ → ℝ} {ε p : ℝ}
    (hcond : ExtrapCondMain b ω ε p) {μ : Measure (ℕ → ℝ)}
    (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) :
    MemLp f ⊤ μ := by
  have hf_cont : ContinuousOn f (hyperrectBox ω) :=
    continuousOn_hyperrectBox_of_mem_UnitHoloBall hcond hf
  have hbox_eq : hyperrectBox ω = Set.univ.pi (fun i : ℕ ↦ Set.Icc (-ω i) (ω i)) := by
    ext x
    simp only [mem_hyperrectBox_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hbox_comp : IsCompact (hyperrectBox ω) := by
    rw [hbox_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_meas : MeasurableSet (hyperrectBox ω) := by
    rw [hbox_eq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hf_meas : AEStronglyMeasurable f μ :=
    (Measure.restrict_eq_self_of_ae_mem hμ) ▸
      hf_cont.aestronglyMeasurable_of_isCompact (μ := μ) hbox_comp hbox_meas
  obtain ⟨ω_big, _, _, hζ_gt1, _, hadm_big, hbox_sub⟩ := extrapCondMain_strict_enlargement hcond
  refine memLp_top_of_bound hf_meas 1 (hμ.mono fun x hx ↦ ?_)
  refine norm_le_one_of_mem_UnitHoloBall hf (mem_holoDomain_iff.mpr ⟨_, hadm_big, fun j ↦ ?_⟩)
  rw [bernsteinSlice_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hζ_gt1 j) h)]
  exact hbox_sub j (x j) (abs_le.mp (hx j))

/-- Extended distribution-shift bound on `polySubspace S Y`:
$\Delta(\mathcal{P}_{S;\mathcal{Y}}; \varrho, \mu) \le \sqrt{|S|_{\bm{w}}}$ for every measure
$\mu$ supported a.e. in $D_{\bm{\omega}}$. -/
theorem distShiftConstENN_polySubspace_le {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i)
    {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω)
    (S : Finset (ℕ →₀ ℕ)) (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    distShiftConstENN (polySubspace S Y) uniformProdMeasure μ ≤
      ENNReal.ofReal (Real.sqrt (weightedCard (oodWeight ω) S)) := by
  rw [distShiftConstENN_def]
  refine iSup₂_le fun g₁ hg₁ ↦ iSup₂_le fun g₂ hg₂ ↦ ?_
  obtain ⟨c₁, rfl⟩ := hg₁
  obtain ⟨c₂, rfl⟩ := hg₂
  let d : (ℕ →₀ ℕ) → Y := fun n ↦ c₁ n - c₂ n
  let P : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S, tensorLegPoly n x • d n
  have hdiff_eq : ((fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c₁ n) -
      fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c₂ n) = P := by
    ext x
    simp only [Pi.sub_apply, P, d, smul_sub, Finset.sum_sub_distrib]
  rw [hdiff_eq]
  have hP_cont : Continuous P :=
    continuous_finsetSum S fun n _ ↦ (continuous_tensorLegPoly n).smul continuous_const
  set A : ℝ := Real.sqrt (weightedCard (oodWeight ω) S)
  set B : ℝ := Real.sqrt (∑ n ∈ S, ‖d n‖ ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have htop_le : MeasureTheory.eLpNorm P ⊤ μ ≤ ENNReal.ofReal A * ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_mul hA_nn,
      MeasureTheory.eLpNorm_exponent_top hP_cont.aestronglyMeasurable]
    refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (hμ.mono fun x hx ↦ ?_)
    exact norm_sum_tensorLegPoly_le_sqrt_weightedCard S d fun n _ ↦
      abs_tensorLegPoly_le_oodWeight hω n hx
  have hP_mem2 : MemLp P 2 uniformProdMeasure := memLp_sum_tensorLegPoly S d
  have h2_eq : MeasureTheory.eLpNorm P 2 uniformProdMeasure = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hP_mem2.eLpNorm_ne_top, ← bochnerNorm_def,
      bochnerNorm_two_sum_tensorLegPoly S d]
  rw [h2_eq]
  by_cases h0 : ENNReal.ofReal B = 0
  · rw [h0, mul_zero, nonpos_iff_eq_zero] at htop_le
    simp [htop_le]
  · exact (ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top).mpr htop_le

/-- `distShiftConstENN` on `polySubspace S Y` is always finite when $\mu$ is supported a.e. in
$D_{\bm{\omega}}$. -/
theorem distShiftConstENN_polySubspace_ne_top {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i)
    {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω)
    (S : Finset (ℕ →₀ ℕ)) (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    distShiftConstENN (polySubspace S Y) uniformProdMeasure μ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (distShiftConstENN_polySubspace_le hω hμ S Y)

/-- Real-valued distribution-shift bound on `polySubspace S Y`:
$\Delta(\mathcal{P}_{S;\mathcal{Y}}; \varrho, \mu) \le \sqrt{|S|_{\bm{w}}}$. -/
theorem distShiftConst_polySubspace_le {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i)
    {μ : Measure (ℕ → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox ω)
    (S : Finset (ℕ →₀ ℕ)) (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    distShiftConst (polySubspace S Y) uniformProdMeasure μ ≤
      Real.sqrt (weightedCard (oodWeight ω) S) := by
  rw [distShiftConst_def]
  have hle := (ENNReal.toReal_le_toReal
    (distShiftConstENN_polySubspace_ne_top hω hμ S Y) ENNReal.ofReal_ne_top).mpr
    (distShiftConstENN_polySubspace_le hω hμ S Y)
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle

/-- **Hilbert-valued OOD $k$-term polynomial approximation**: under `ExtrapCondMain b ω ε p`,
there exists $C \ge 0$ depending only on $(\bm{b}, \bm{\omega}, \varepsilon, p)$ such that for
every $k > 0$, there is an index set $S$ depending only on $(\bm{b}, \bm{\omega}, \varepsilon, p,
k)$ with $|S| \le |S|_{\bm{w}} \le k$ satisfying $\Delta(\mathcal{P}_{S;\mathcal{Y}}; \varrho,
\mu) \le \sqrt{k}$ and
$$\Delta(\mathcal{P}_{S;\mathcal{Y}}; \varrho, \mu) \|f - f_S\|_{L^2_\varrho} +
  \|f - f_S\|_{L^\infty_\mu} \le C k^{1 - 1/p}$$
for every Hilbert space $\mathcal{Y}$, every measure $\mu$ supported a.e. in $D_{\bm{\omega}}$,
and every $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$. -/
theorem ood_s_term_hilbert {b ω : ℕ → ℝ} {ε p : ℝ} (hcond : ExtrapCondMain b ω ε p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℝ), 0 < k →
        ∃ S : Finset (ℕ →₀ ℕ),
          (S.card : ℝ) ≤ k ∧
          weightedCard (oodWeight ω) S ≤ k ∧
          ∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
            {μ : Measure (ℕ → ℝ)}, (∀ᵐ x ∂μ, x ∈ hyperrectBox ω) →
            distShiftConstENN (polySubspace S Y) uniformProdMeasure μ ≠ ⊤ ∧
            distShiftConst (polySubspace S Y) uniformProdMeasure μ ≤ Real.sqrt k ∧
            ∀ {f : (ℕ → ℝ) → Y}, f ∈ UnitHoloBall b ε Y →
              distShiftConst (polySubspace S Y) uniformProdMeasure μ *
                  bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) +
                bochnerNorm μ ⊤ (f - partialLegExpansion f S) ≤
                  C * k ^ (1 - 1 / p) ∧
              ∃ g ∈ polySubspace S Y,
                distShiftConst (polySubspace S Y) uniformProdMeasure μ *
                    bochnerNorm uniformProdMeasure 2 (f - g) +
                  bochnerNorm μ ⊤ (f - g) ≤
                    C * k ^ (1 - 1 / p) := by
  have hp1 : p < 1 := hcond.2.1
  have hε : 0 < ε := hcond.2.2.1
  have hω : ∀ i, 1 ≤ ω i := hcond.2.2.2.2.1
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := weighted_summability_coeffics_1 hcond
  refine ⟨2 * C₀, by linarith, fun k hk ↦ ?_⟩
  obtain ⟨S, hSw, hS⟩ := hC₀ k hk
  have hScard : (S.card : ℝ) ≤ k := (card_le_weightedCard (one_le_oodWeight hω) S).trans hSw
  refine ⟨S, hScard, hSw, fun {Y} _ _ _ {μ} hμ ↦ ?_⟩
  have hΔ_ne := distShiftConstENN_polySubspace_ne_top hω hμ S Y
  have hΔ_le : distShiftConst (polySubspace S Y) uniformProdMeasure μ ≤ Real.sqrt k :=
    (distShiftConst_polySubspace_le hω hμ S Y).trans (Real.sqrt_le_sqrt hSw)
  refine ⟨hΔ_ne, hΔ_le, fun {f} hf ↦ ?_⟩
  obtain ⟨_, _, hq⟩ := hS hf
  have hq1 := hq 1 hp1.le
  have hq2 := hq 2 (hp1.trans one_lt_two).le
  have hf_mem2 : MemLp f 2 uniformProdMeasure := memLp_two_of_mem_UnitHoloBall hε hf
  have hL2_le : bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
      C₀ * k ^ (1 / 2 - 1 / p) := by
    rw [bochnerNorm_two_sub_partialLegExpansion_eq_weightedLpwNorm hf_mem2 (oodWeight ω) S]
    exact hq2.2
  have hL1_all : InWeightedLpw 1 (oodWeight ω) (legCoeff f) :=
    inWeightedLpw_of_le hcond.1 hp1.le (one_le_oodWeight hω) (hS hf).1
  have htop_le : bochnerNorm μ ⊤ (f - partialLegExpansion f S) ≤ C₀ * k ^ (1 - 1 / p) := by
    have h1 := bochnerNorm_top_sub_partialLegExpansion_le hω hμ
      (fun x hx n ↦ abs_tensorLegPoly_le_oodWeight hω n hx)
      (hasSum_legCoeff_tensorLegPoly_of_mem_UnitHoloBall hcond hf) hL1_all S
    exact h1.trans (by simpa only [one_div_one] using hq1.2)
  have hprod_eq : Real.sqrt k * (C₀ * k ^ (1 / 2 - 1 / p)) = C₀ * k ^ (1 - 1 / p) := by
    rw [Real.sqrt_eq_rpow]
    calc k ^ (1 / 2 : ℝ) * (C₀ * k ^ (1 / 2 - 1 / p))
      _ = C₀ * (k ^ (1 / 2 : ℝ) * k ^ (1 / 2 - 1 / p)) := by ring
      _ = C₀ * k ^ ((1 / 2 : ℝ) + (1 / 2 - 1 / p)) := by rw [← Real.rpow_add hk]
      _ = C₀ * k ^ (1 - 1 / p) := by congr 2; ring
  have hmain : distShiftConst (polySubspace S Y) uniformProdMeasure μ *
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) +
      bochnerNorm μ ⊤ (f - partialLegExpansion f S) ≤
        (2 * C₀) * k ^ (1 - 1 / p) := by
    have hterm1 : distShiftConst (polySubspace S Y) uniformProdMeasure μ *
        bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ≤
        C₀ * k ^ (1 - 1 / p) := by
      calc distShiftConst (polySubspace S Y) uniformProdMeasure μ *
            bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S)
        _ ≤ Real.sqrt k * (C₀ * k ^ (1 / 2 - 1 / p)) :=
            mul_le_mul hΔ_le hL2_le (bochnerNorm_nonneg _ _ _) (Real.sqrt_nonneg _)
        _ = C₀ * k ^ (1 - 1 / p) := hprod_eq
    linarith
  exact ⟨hmain, partialLegExpansion f S, partialLegExpansion_mem_polySubspace f S, hmain⟩

/-- **Scalar OOD $k$-term polynomial approximation**: under `ExtrapCondMain b ω ε p`, there exists
$C \ge 0$ depending only on $(\bm{b}, \bm{\omega}, \varepsilon, p)$ such that for every $k > 0$,
some index set $S$ with $|S| \le k$ satisfies $\Delta(\mathcal{P}_S; \varrho, \mu) \le \sqrt{k}$
and admits $g \in \mathcal{P}_S$ achieving
$\Delta(\mathcal{P}_S; \varrho, \mu) \|f - g\|_{L^2_\varrho} + \|f - g\|_{L^\infty_\mu}
\le C k^{1 - 1/p}$ for every measure $\mu$ supported a.e. in $D_{\bm{\omega}}$ and every
$f \in \mathcal{H}(\bm{b}, \varepsilon; \mathbb{R})$. -/
theorem ood_s_term {b ω : ℕ → ℝ} {ε p : ℝ} (hcond : ExtrapCondMain b ω ε p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℝ), 0 < k →
        ∃ S : Finset (ℕ →₀ ℕ),
          (S.card : ℝ) ≤ k ∧
          ∀ {μ : Measure (ℕ → ℝ)}, (∀ᵐ x ∂μ, x ∈ hyperrectBox ω) →
            distShiftConst (polySubspace S ℝ) uniformProdMeasure μ ≤ Real.sqrt k ∧
            ∀ {f : (ℕ → ℝ) → ℝ}, f ∈ UnitHoloBall b ε ℝ →
              ∃ g ∈ polySubspace S ℝ,
                distShiftConst (polySubspace S ℝ) uniformProdMeasure μ *
                    bochnerNorm uniformProdMeasure 2 (f - g) +
                  bochnerNorm μ ⊤ (f - g) ≤
                    C * k ^ (1 - 1 / p) := by
  obtain ⟨C, hC_nn, hC⟩ := ood_s_term_hilbert hcond
  refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
  obtain ⟨S, hScard, _, hS⟩ := hC k hk
  refine ⟨S, hScard, fun {μ} hμ ↦ ?_⟩
  obtain ⟨_, hΔ_le, hf_bd⟩ := hS (Y := ℝ) hμ
  exact ⟨hΔ_le, fun hf ↦ (hf_bd hf).2⟩

/-- Univariate multi-index set $\{j \bm{e}_0 : 0 \le j \le n\}$ spanning polynomials of degree at
most $n$ in the first coordinate $x_0$. -/
noncomputable def degreeFinset1D (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.range (n + 1)).image (Finsupp.single 0)

theorem degreeFinset1D_def (n : ℕ) :
    degreeFinset1D n = (Finset.range (n + 1)).image (Finsupp.single 0) := by rfl

@[simp] theorem card_degreeFinset1D (n : ℕ) : (degreeFinset1D n).card = n + 1 := by
  rw [degreeFinset1D_def, Finset.card_image_of_injective _ (Finsupp.single_injective 0),
    Finset.card_range]

/-- Exponential growth upper bound $\Delta(\mathbb{P}_n; \varrho, \mu) \le (2n + 1)\,
\zeta(\omega)^n$ for univariate degree-$n$ polynomials on $[-\omega, \omega]$. -/
theorem distShiftConst_degreeFinset1D_le {ω : ℝ} (hω : 1 ≤ ω) {μ : Measure (ℕ → ℝ)}
    (hμ : ∀ᵐ x ∂μ, x ∈ hyperrectBox (fun _ ↦ ω)) (n : ℕ) :
    distShiftConst (polySubspace (degreeFinset1D n) ℝ) uniformProdMeasure μ ≤
      (2 * (n : ℝ) + 1) * (zeta ω) ^ n := by
  have hω_vec : ∀ i : ℕ, 1 ≤ (fun _ ↦ ω) i := fun _ ↦ hω
  refine (distShiftConst_polySubspace_le hω_vec hμ (degreeFinset1D n) ℝ).trans ?_
  have hw_le : weightedCard (oodWeight (fun _ ↦ ω)) (degreeFinset1D n) ≤
      ((2 * (n : ℝ) + 1) * (zeta ω) ^ n) ^ 2 := by
    rw [weightedCard_def, degreeFinset1D_def,
      Finset.sum_image fun a _ b _ hab ↦ Finsupp.single_injective 0 hab]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        oodWeight (fun _ ↦ ω) (Finsupp.single 0 j) ^ 2 ≤
          (2 * (n : ℝ) + 1) * (zeta ω) ^ (2 * n) := fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Finsupp.single_zero, oodWeight_zero, one_pow]
        have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (1 : ℝ) ≤ (zeta ω) ^ (2 * n) := one_le_pow₀ (one_le_zeta hω)
        nlinarith
      · have hsupp : (Finsupp.single 0 j).support = {0} := Finsupp.support_single 0 hj0
        rw [oodWeight_def, hsupp, Finset.prod_singleton, Finsupp.single_eq_same, mul_pow,
          Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2]
        exact mul_le_mul (by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * n + 1))
          (pow_le_pow_right₀ (one_le_zeta hω) (by omega))
          (pow_nonneg (zeta_pos hω).le _) (by positivity)
    calc ∑ j ∈ Finset.range (n + 1), oodWeight (fun _ ↦ ω) (Finsupp.single 0 j) ^ 2
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (2 * (n : ℝ) + 1) * (zeta ω) ^ (2 * n) :=
          Finset.sum_le_sum hterm
      _ = ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (zeta ω) ^ (2 * n)) := by
          simp [Nat.cast_add]
      _ ≤ (2 * (n : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (zeta ω) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (mul_nonneg (by positivity) (pow_nonneg (zeta_pos hω).le _))
      _ = ((2 * (n : ℝ) + 1) * (zeta ω) ^ n) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm n 2]; ring
  exact (Real.sqrt_le_sqrt hw_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (pow_nonneg (zeta_pos hω).le _)))

/-- Quantitative univariate stability-accuracy tradeoff: for $1 < \omega$, $\zeta(\omega) < \rho$,
and $k \ge 1$, choosing degree $n = \lfloor \log k / (2 \log \zeta(\omega)) \rfloor$ keeps
$\zeta(\omega)^n \le \sqrt{k}$ while converting the exponential decay $(\zeta(\omega) / \rho)^n$
into the algebraic rate
$(\rho / \zeta(\omega))\, k^{(1 - \log \rho / \log \zeta(\omega)) / 2}$. -/
theorem onedim_ood_rate_reduction {ω ρ k : ℝ} (hω : 1 < ω) (hζρ : zeta ω < ρ) (hk : 1 ≤ k) :
    let n : ℕ := ⌊Real.log k / (2 * Real.log (zeta ω))⌋₊
    (zeta ω) ^ n ≤ Real.sqrt k ∧
      (zeta ω / ρ) ^ n ≤
        (ρ / zeta ω) * k ^ ((1 - Real.log ρ / Real.log (zeta ω)) / 2) := by
  intro n
  have hζ1 : 1 < zeta ω := one_lt_zeta hω
  have hζ_pos : 0 < zeta ω := zero_lt_one.trans hζ1
  have hρ_pos : 0 < ρ := hζ_pos.trans hζρ
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hlogζ_pos : 0 < Real.log (zeta ω) := Real.log_pos hζ1
  have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg hk
  set t : ℝ := Real.log k / (2 * Real.log (zeta ω))
  have ht_nn : 0 ≤ t := div_nonneg hlogk_nn (by positivity)
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht_nn
  have ht_lt : t - 1 < (n : ℝ) := Nat.sub_one_lt_floor t
  refine ⟨?_, ?_⟩
  · have hmul : (n : ℝ) * Real.log (zeta ω) ≤ (1 / 2 : ℝ) * Real.log k := by
      have h1 := mul_le_mul_of_nonneg_right hn_le hlogζ_pos.le
      have h2 : t * Real.log (zeta ω) = (1 / 2 : ℝ) * Real.log k := by
        dsimp only [t]; field_simp [hlogζ_pos.ne']
      linarith
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hζ_pos, mul_comm (Real.log (zeta ω)) (n : ℝ),
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk_pos, mul_comm (Real.log k) (1 / 2 : ℝ)]
    exact Real.exp_le_exp.mpr hmul
  · have hratio_pos : 0 < zeta ω / ρ := div_pos hζ_pos hρ_pos
    have hratio_lt1 : zeta ω / ρ < 1 := (div_lt_one hρ_pos).mpr hζρ
    have hrpow_le : (zeta ω / ρ) ^ (n : ℝ) ≤ (zeta ω / ρ) ^ (t - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_lt1.le ht_lt.le
    rw [← Real.rpow_natCast]
    refine hrpow_le.trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hratio_pos, Real.rpow_neg_one, inv_div, mul_comm]
    congr 1
    rw [Real.rpow_def_of_pos hratio_pos, Real.rpow_def_of_pos hk_pos]
    congr 1
    rw [Real.log_div hζ_pos.ne' hρ_pos.ne']
    dsimp only [t]
    field_simp [hlogζ_pos.ne']

end PolynomialOODApproximation

end

end Papers.arxiv_2609_36709
