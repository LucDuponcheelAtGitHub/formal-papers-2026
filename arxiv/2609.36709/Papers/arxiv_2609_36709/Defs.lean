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

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Foundational Definitions for High-Dimensional Extrapolation (`arXiv:2609.36709`)

Core mathematical definitions and canonical-carrier bridges for Ben Adcock, Simone Brugiapaglia,
and Xuemeng Wang, *"Into the danger zone: stable extrapolation in high-dimensional function and
operator learning"* (`arXiv:2609.36709`, 2026):

- Joukowsky inverse `zeta`, hyperrectangles `hyperrectBox`, and uniform product measure
  `uniformProdMeasure` on `ℕ → ℝ`.
- Probability-orthonormal univariate and multivariate tensor Legendre polynomials `univLegPoly`
  and `tensorLegPoly`, orthogonality on `uniformProdMeasure`, polynomial span `polySpan`, and
  Hilbert-valued expansion coefficients `legCoeff`.
- Bernstein polyellipses `bernsteinPolyEllipse`, holomorphy domain `holoDomain`, $(\bm{b},
  \varepsilon; \mathcal{Y})$-holomorphic maps (`IsBEpsHolomorphic`, `UnitHoloBall`) via
  `TauCeti.Complexification`.
- Weighted/monotone/anchored sequence spaces (`InLpSeq`, `InMonotoneLp`, `InWeightedLpw`,
  `IsLowerIndexSet`, `IsAnchoredIndexSet`, `minAnchoredMajorant`, `InAnchoredLp`), weights
  `idWeight`/`oodWeight`, extrapolation conditions `ExtrapCondMain`/`ExtrapCondMonotone`, and
  distribution shift constant `distShiftConstENN` / `distShiftConst`.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§1.2`, `§2.1–2.2`,
`§3.1`, `§4.1`) and `arXiv_supplement_renamed.tex` (`§A.1–A.3`).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### 1. Joukowsky Inverse, Hyperrectangles, and Uniform Product Measure -/

section DomainAndMeasure

/-- Joukowsky inverse $\zeta(\omega) = \omega + \sqrt{\omega^2 - 1}$ for $\omega \ge 1$. -/
noncomputable def zeta (ω : ℝ) : ℝ := ω + Real.sqrt (ω ^ 2 - 1)

theorem zeta_def (ω : ℝ) : zeta ω = ω + Real.sqrt (ω ^ 2 - 1) := by rfl

@[simp] theorem zeta_one : zeta 1 = 1 := by simp [zeta]

/-- For $\omega \ge 1$, $\omega \le \zeta(\omega)$. -/
theorem self_le_zeta (ω : ℝ) : ω ≤ zeta ω := by
  rw [zeta_def]; linarith [Real.sqrt_nonneg (ω ^ 2 - 1)]

/-- For $\omega \ge 1$, $1 \le \zeta(\omega)$. -/
theorem one_le_zeta {ω : ℝ} (hω : 1 ≤ ω) : 1 ≤ zeta ω := hω.trans (self_le_zeta ω)

/-- For $\omega > 1$, $1 < \zeta(\omega)$ and $\omega < \zeta(\omega)$. -/
theorem one_lt_zeta {ω : ℝ} (hω : 1 < ω) : 1 < zeta ω := by
  have h1 : 0 < ω ^ 2 - 1 := by nlinarith
  have h2 : 0 < Real.sqrt (ω ^ 2 - 1) := Real.sqrt_pos.mpr h1
  rw [zeta_def]; linarith

theorem self_lt_zeta {ω : ℝ} (hω : 1 < ω) : ω < zeta ω := by
  have h1 : 0 < ω ^ 2 - 1 := by nlinarith
  rw [zeta_def]; linarith [Real.sqrt_pos.mpr h1]

/-- For $\omega \ge 1$, $\zeta(\omega) > 0$. -/
theorem zeta_pos {ω : ℝ} (hω : 1 ≤ ω) : 0 < zeta ω :=
  zero_lt_one.trans_le (one_le_zeta hω)

/-- For $\omega \ge 1$, $\zeta(\omega) \le 2 \omega$. -/
theorem zeta_le_two_mul {ω : ℝ} (hω : 1 ≤ ω) : zeta ω ≤ 2 * ω := by
  rw [zeta_def]
  have hsq : Real.sqrt (ω ^ 2 - 1) ≤ ω :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  linarith

/-- Joukowsky identity: $(\zeta(\omega) + \zeta(\omega)^{-1}) / 2 = \omega$ for $\omega \ge 1$. -/
theorem joukowskyReal_zeta {ω : ℝ} (hω : 1 ≤ ω) : (zeta ω + (zeta ω)⁻¹) / 2 = ω := by
  have hz_pos : 0 < zeta ω := zeta_pos hω
  have hsq : (Real.sqrt (ω ^ 2 - 1)) ^ 2 = ω ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hprod : (ω + Real.sqrt (ω ^ 2 - 1)) * (ω - Real.sqrt (ω ^ 2 - 1)) = 1 := by
    linarith [hsq]
  have hinv : (zeta ω)⁻¹ = ω - Real.sqrt (ω ^ 2 - 1) := by
    rw [zeta_def]
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hinv, zeta_def]; ring

/-- Right inverse identity: $\zeta((r + r^{-1}) / 2) = r$ for $r \ge 1$. -/
theorem zeta_joukowskyReal {r : ℝ} (hr : 1 ≤ r) : zeta ((r + r⁻¹) / 2) = r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdiff : ((r + r⁻¹) / 2) ^ 2 - 1 = ((r - r⁻¹) / 2) ^ 2 := by field_simp [hr0.ne']; ring
  have hnn : 0 ≤ (r - r⁻¹) / 2 := by
    have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    linarith
  rw [zeta_def, hdiff, Real.sqrt_sq hnn]; ring

/-- `zeta` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_zeta : StrictMonoOn zeta (Set.Ici 1) := by
  intro a ha b hb hab
  have ha' : (1 : ℝ) ≤ a := ha
  have hsq : a ^ 2 - 1 < b ^ 2 - 1 := by nlinarith
  have hrt : Real.sqrt (a ^ 2 - 1) < Real.sqrt (b ^ 2 - 1) := Real.sqrt_lt_sqrt (by nlinarith) hsq
  dsimp only [zeta]
  linarith

theorem monotoneOn_zeta : MonotoneOn zeta (Set.Ici 1) :=
  strictMonoOn_zeta.monotoneOn

/-- Hyperrectangle $D_{\bm{\omega}} = \prod_{i \in \mathbb{N}} [-\omega_i, \omega_i]$ in
$\mathbb{R}^{\mathbb{N}}$. -/
@[expose] def hyperrectBox (ω : ℕ → ℝ) : Set (ℕ → ℝ) := {x | ∀ i : ℕ, |x i| ≤ ω i}

theorem hyperrectBox_def (ω : ℕ → ℝ) : hyperrectBox ω = {x | ∀ i : ℕ, |x i| ≤ ω i} := by rfl

@[simp] theorem mem_hyperrectBox_iff {ω : ℕ → ℝ} {x : ℕ → ℝ} :
    x ∈ hyperrectBox ω ↔ ∀ i : ℕ, |x i| ≤ ω i := Iff.rfl

/-- Unit hypercube $[-1, 1]^{\mathbb{N}}$ in $\mathbb{R}^{\mathbb{N}}$. -/
@[expose] def unitCube : Set (ℕ → ℝ) := hyperrectBox (fun _ ↦ 1)

theorem unitCube_def : unitCube = hyperrectBox (fun _ ↦ 1) := by rfl

@[simp] theorem mem_unitCube_iff {x : ℕ → ℝ} :
    x ∈ unitCube ↔ ∀ i : ℕ, |x i| ≤ 1 := Iff.rfl

theorem unitCube_subset_hyperrectBox {ω : ℕ → ℝ} (hω : ∀ i, 1 ≤ ω i) :
    unitCube ⊆ hyperrectBox ω := fun _ hx i ↦ (hx i).trans (hω i)

/-- The canonical uniform probability measure $\varrho = \mathcal{U}([-1, 1]^{\mathbb{N}})$
constructed via `Measure.infinitePi` of `TauCeti.Probability.uniformMeasure (-1) 1`. -/
@[expose] noncomputable def uniformProdMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1)

theorem uniformProdMeasure_def :
    uniformProdMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1) := by rfl

scoped instance instIsProbabilityMeasureUniformFactor :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

instance instIsProbabilityMeasureUniformProd : IsProbabilityMeasure uniformProdMeasure := by
  dsimp only [uniformProdMeasure]; infer_instance

/-- Almost every sample under `uniformProdMeasure` lies in `unitCube`. -/
theorem ae_mem_unitCube_uniformProdMeasure :
    ∀ᵐ x ∂uniformProdMeasure, x ∈ unitCube := by
  let S : Set (ℕ → ℝ) := Set.univ.pi (fun _ : ℕ ↦ Set.Ioc (-1 : ℝ) 1)
  have hS_meas : MeasurableSet S := MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioc
  have hμ_fac : TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioc (-1 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
      show (1 : ℝ) - (-1) = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hS_prob : uniformProdMeasure S = 1 := by
    rw [uniformProdMeasure_def, Measure.infinitePi_pi_univ _ (fun _ ↦ measurableSet_Ioc)]
    simp [hμ_fac]
  have hS_ae : ∀ᵐ x ∂uniformProdMeasure, x ∈ S := by
    rw [ae_iff]
    change uniformProdMeasure Sᶜ = 0
    rw [measure_compl hS_meas (measure_ne_top _ _), hS_prob, measure_univ, tsub_self]
  exact hS_ae.mono fun x hx i ↦ by
    have hxi : x i ∈ Set.Ioc (-1 : ℝ) 1 := hx i trivial
    exact abs_le.mpr ⟨hxi.1.le, hxi.2⟩

/-- `[-1, 1]` is compact and `unitCube` is compact in the product topology. -/
theorem isCompact_unitCube : IsCompact unitCube := by
  have heq : unitCube = Set.univ.pi (fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

end DomainAndMeasure

/-! ### 2. Orthonormal Tensor Legendre Polynomials and Expansions -/

section TensorLegendreBasis

/-- Univariate $L^2_{\mathcal{U}([-1, 1])}$-orthonormal Legendre polynomial
$\psi_n(x) = \sqrt{2n + 1}\, P_n(x)$. -/
@[expose] noncomputable def univLegPoly (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) + 1) * Polynomial.aeval x (PaperLib.Polynomial.legendre n)

theorem univLegPoly_def (n : ℕ) (x : ℝ) :
    univLegPoly n x =
      Real.sqrt (2 * (n : ℝ) + 1) * Polynomial.aeval x (PaperLib.Polynomial.legendre n) := by rfl

@[simp] theorem univLegPoly_zero (x : ℝ) : univLegPoly 0 x = 1 := by simp [univLegPoly]

theorem univLegPoly_one (x : ℝ) : univLegPoly 1 x = Real.sqrt 3 * x := by
  simp [univLegPoly, PaperLib.Polynomial.legendre_one]; norm_num

/-- Bridge to `Polynomial.probLegendreFun` on `[-1, 1]`. -/
theorem univLegPoly_eq_probLegendreFun (n : ℕ) (x : ℝ) :
    univLegPoly n x = Polynomial.probLegendreFun (-1) 1 n x := by
  rw [univLegPoly_def, Polynomial.probLegendreFun_symm_eq 1 n x, div_one]

theorem continuous_univLegPoly (n : ℕ) : Continuous (univLegPoly n) := by
  rw [show univLegPoly n = Polynomial.probLegendreFun (-1) 1 n from
    funext (univLegPoly_eq_probLegendreFun n)]
  exact Polynomial.continuous_probLegendreFun (-1) 1 n

theorem measurable_univLegPoly (n : ℕ) : Measurable (univLegPoly n) :=
  (continuous_univLegPoly n).measurable

/-- Uniform bound $|\psi_n(x)| \le \sqrt{2n + 1}$ for $x \in [-1, 1]$. -/
theorem abs_univLegPoly_le_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |univLegPoly n x| ≤ Real.sqrt (2 * (n : ℝ) + 1) := by
  rw [univLegPoly_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle : |Polynomial.aeval x (PaperLib.Polynomial.legendre n)| ≤ 1 := by
    rw [Polynomial.aeval_legendre_eq_eval_sphericalGegenbauerPoly]
    exact Polynomial.abs_eval_sphericalGegenbauerPoly_le_one (by omega : 2 ≤ 3) n hx
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hle

/-- Multivariate tensor-product Legendre polynomial
$\Psi_{\bm{n}}(\bm{x}) = \prod_{j \in \mathrm{supp}(\bm{n})} \psi_{n_j}(x_j)$ for finitely
supported multi-indices $\bm{n} \in \mathcal{F} = (\mathbb{N} \to_0 \mathbb{N})$. -/
noncomputable def tensorLegPoly (n : ℕ →₀ ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ j ∈ n.support, univLegPoly (n j) (x j)

theorem tensorLegPoly_def (n : ℕ →₀ ℕ) (x : ℕ → ℝ) :
    tensorLegPoly n x = ∏ j ∈ n.support, univLegPoly (n j) (x j) := by rfl

@[simp] theorem tensorLegPoly_zero (x : ℕ → ℝ) : tensorLegPoly 0 x = 1 := by
  simp [tensorLegPoly]

/-- Expanding the product to any finite index set $S \supseteq \mathrm{supp}(\bm{n})$ leaves
`tensorLegPoly n x` unchanged because $\psi_0 \equiv 1$. -/
theorem tensorLegPoly_eq_prod_of_subset (n : ℕ →₀ ℕ) {S : Finset ℕ} (hS : n.support ⊆ S)
    (x : ℕ → ℝ) :
    tensorLegPoly n x = ∏ j ∈ S, univLegPoly (n j) (x j) := by
  rw [tensorLegPoly_def]
  refine Finset.prod_subset hS fun j _ hj ↦ ?_
  have hj0 : n j = 0 := Finsupp.notMem_support_iff.mp hj
  simp [hj0]

theorem continuous_tensorLegPoly (n : ℕ →₀ ℕ) : Continuous (tensorLegPoly n) := by
  rw [show tensorLegPoly n = fun x : ℕ → ℝ ↦ ∏ j ∈ n.support, univLegPoly (n j) (x j) from rfl]
  exact continuous_finsetProd _ fun j _ ↦ (continuous_univLegPoly (n j)).comp (continuous_apply j)

theorem measurable_tensorLegPoly (n : ℕ →₀ ℕ) : Measurable (tensorLegPoly n) :=
  (continuous_tensorLegPoly n).measurable

/-- In-distribution $L^\infty$-weight $u_{\bm{n}} = \prod_{j \in \mathrm{supp}(\bm{n})}
\sqrt{2 n_j + 1}$. -/
noncomputable def idWeight (n : ℕ →₀ ℕ) : ℝ :=
  ∏ j ∈ n.support, Real.sqrt (2 * (n j : ℝ) + 1)

theorem idWeight_def (n : ℕ →₀ ℕ) :
    idWeight n = ∏ j ∈ n.support, Real.sqrt (2 * (n j : ℝ) + 1) := by rfl

@[simp] theorem idWeight_zero : idWeight 0 = 1 := by simp [idWeight]

theorem one_le_idWeight (n : ℕ →₀ ℕ) : 1 ≤ idWeight n := by
  refine Finset.one_le_prod₀ fun j _ ↦ ?_
  exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n j)])

/-- Out-of-distribution weight $w_{\bm{n}} = \prod_{j \in \mathrm{supp}(\bm{n})}
\sqrt{2 n_j + 1}\, \zeta(\omega_j)^{n_j}$. -/
noncomputable def oodWeight (ω : ℕ → ℝ) (n : ℕ →₀ ℕ) : ℝ :=
  ∏ j ∈ n.support, Real.sqrt (2 * (n j : ℝ) + 1) * (zeta (ω j)) ^ (n j)

theorem oodWeight_def (ω : ℕ → ℝ) (n : ℕ →₀ ℕ) :
    oodWeight ω n = ∏ j ∈ n.support, Real.sqrt (2 * (n j : ℝ) + 1) * (zeta (ω j)) ^ (n j) := by rfl

@[simp] theorem oodWeight_zero (ω : ℕ → ℝ) : oodWeight ω 0 = 1 := by simp [oodWeight]

theorem one_le_oodWeight {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) (n : ℕ →₀ ℕ) :
    1 ≤ oodWeight ω n := by
  refine Finset.one_le_prod₀ fun j _ ↦ ?_
  have h1 : 1 ≤ Real.sqrt (2 * (n j : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n j)])
  have h2 : 1 ≤ (zeta (ω j)) ^ (n j) := one_le_pow₀ (one_le_zeta (hω j))
  nlinarith

theorem idWeight_le_oodWeight {ω : ℕ → ℝ} (hω : ∀ j, 1 ≤ ω j) (n : ℕ →₀ ℕ) :
    idWeight n ≤ oodWeight ω n := by
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.sqrt_nonneg _) fun j _ ↦ ?_
  have h1 : 1 ≤ (zeta (ω j)) ^ (n j) := one_le_pow₀ (one_le_zeta (hω j))
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) h1

/-- Uniform bound $|\Psi_{\bm{n}}(\bm{x})| \le u_{\bm{n}}$ on $[-1, 1]^{\mathbb{N}}$. -/
theorem abs_tensorLegPoly_le_idWeight {n : ℕ →₀ ℕ} {x : ℕ → ℝ} (hx : x ∈ unitCube) :
    |tensorLegPoly n x| ≤ idWeight n := by
  rw [tensorLegPoly_def, idWeight_def, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
    abs_univLegPoly_le_of_mem_Icc (n j) (abs_le.mp (hx j))

/-- On `[-1, 1]`, integrating `univLegPoly m * univLegPoly n` against `uniformMeasure (-1) 1`
gives $\delta_{mn}$. -/
theorem integral_univLegPoly_mul_uniformMeasure (m n : ℕ) :
    ∫ x : ℝ, univLegPoly m x * univLegPoly n x ∂(TauCeti.Probability.uniformMeasure (-1) 1) =
      if m = n then 1 else 0 := by
  simp_rw [univLegPoly_eq_probLegendreFun]
  exact Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1) m n

/-- On `uniformProdMeasure`, any product `tensorLegPoly m * tensorLegPoly n` is integrable. -/
theorem integrable_tensorLegPoly_mul (m n : ℕ →₀ ℕ) :
    Integrable (fun x ↦ tensorLegPoly m x * tensorLegPoly n x) uniformProdMeasure := by
  have hm := (measurable_tensorLegPoly m).mul (measurable_tensorLegPoly n)
  have hbd : ∀ᵐ x ∂uniformProdMeasure,
      ‖tensorLegPoly m x * tensorLegPoly n x‖ ≤ idWeight m * idWeight n :=
    ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_tensorLegPoly_le_idWeight hx) (abs_tensorLegPoly_le_idWeight hx)
        (abs_nonneg _) (one_le_idWeight m |>.trans' zero_le_one)
  exact Integrable.of_bound hm.aestronglyMeasurable (idWeight m * idWeight n) hbd

/-- Orthonormality of `{tensorLegPoly n}` in $L^2(\varrho)$. -/
theorem integral_tensorLegPoly_mul (m n : ℕ →₀ ℕ) :
    ∫ x, tensorLegPoly m x * tensorLegPoly n x ∂uniformProdMeasure = if m = n then 1 else 0 := by
  classical
  let S : Finset ℕ := m.support ∪ n.support
  have hmS : m.support ⊆ S := Finset.subset_union_left
  have hnS : n.support ⊆ S := Finset.subset_union_right
  let e : S ≃ Fin S.card := S.equivFin
  let Φ : (Fin S.card → ℝ) → ℝ := fun y ↦
    ∏ i : Fin S.card, univLegPoly (m (e.symm i)) (y i) * univLegPoly (n (e.symm i)) (y i)
  have hfun : (fun x : ℕ → ℝ ↦ tensorLegPoly m x * tensorLegPoly n x) =
      fun x ↦ Φ (fun i : Fin S.card ↦ x (e.symm i)) := by
    ext x
    simp only [Φ]
    rw [tensorLegPoly_eq_prod_of_subset m hmS, tensorLegPoly_eq_prod_of_subset n hnS,
      ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl).symm
  have hmap : uniformProdMeasure.map (fun x (i : Fin S.card) ↦ x (e.symm i)) =
      Measure.pi (fun _ : Fin S.card ↦ TauCeti.Probability.uniformMeasure (-1) 1) := by
    have hinj : Function.Injective (fun i : Fin S.card ↦ (e.symm i : ℕ)) :=
      Subtype.coe_injective.comp e.symm.injective
    have hinf := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1) hinj
    rw [uniformProdMeasure_def, hinf, Measure.infinitePi_eq_pi]
  have hΦ_meas : AEStronglyMeasurable Φ
      (Measure.pi (fun _ : Fin S.card ↦ TauCeti.Probability.uniformMeasure (-1) 1)) :=
    (continuous_finsetProd _ fun i _ ↦
      ((continuous_univLegPoly _).comp (continuous_apply i)).mul
        ((continuous_univLegPoly _).comp (continuous_apply i))).aestronglyMeasurable
  rw [hfun, ← integral_map
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i : ℕ)).aemeasurable
    (by simpa [hmap] using hΦ_meas), hmap]
  change ∫ y : Fin S.card → ℝ,
      (∏ i : Fin S.card, univLegPoly (m (e.symm i)) (y i) * univLegPoly (n (e.symm i)) (y i))
      ∂(Measure.pi (fun _ : Fin S.card ↦ TauCeti.Probability.uniformMeasure (-1) 1)) =
    if m = n then 1 else 0
  rw [integral_fintype_prod_eq_prod (fun (i : Fin S.card) t ↦
      univLegPoly (m (e.symm i)) t * univLegPoly (n (e.symm i)) t)]
  simp_rw [integral_univLegPoly_mul_uniformMeasure]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ j ∈ S, m j ≠ n j := by
      by_contra hcon; push Not at hcon
      apply hmn; ext j
      by_cases hj : j ∈ S
      · exact hcon j hj
      · have hm0 : m j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hj (hmS h)
        have hn0 : n j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hj (hnS h)
        rw [hm0, hn0]
    obtain ⟨j, hjS, hjne⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ (e ⟨j, hjS⟩)) ?_
    simp [hjne]

/-- Polynomial subspace $\mathcal{P}_{S ; \mathcal{Y}} = \mathrm{span}\{\Psi_{\bm{n}} c :
c \in \mathcal{Y}, \bm{n} \in S\}$. -/
@[expose] def polySubspace (S : Finset (ℕ →₀ ℕ)) (Y : Type*) [AddCommMonoid Y] [Module ℝ Y] :
    Set ((ℕ → ℝ) → Y) :=
  {P | ∃ c : (ℕ →₀ ℕ) → Y, P = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n}

theorem mem_polySubspace_iff {S : Finset (ℕ →₀ ℕ)} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {P : (ℕ → ℝ) → Y} :
    P ∈ polySubspace S Y ↔ ∃ c : (ℕ →₀ ℕ) → Y, P = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n :=
  Iff.rfl

/-- Hilbert-valued Legendre expansion coefficient
$c_{\bm{n}}(f) = \int \Psi_{\bm{n}}(\bm{x})\, f(\bm{x})\, d\varrho(\bm{x})$. -/
@[expose] noncomputable def legCoeff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (n : ℕ →₀ ℕ) : Y :=
  ∫ x, tensorLegPoly n x • f x ∂uniformProdMeasure

theorem legCoeff_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (n : ℕ →₀ ℕ) :
    legCoeff f n = ∫ x, tensorLegPoly n x • f x ∂uniformProdMeasure := by rfl

/-- Truncated Legendre expansion $f_S(\bm{x}) = \sum_{\bm{n} \in S} c_{\bm{n}}(f)
\Psi_{\bm{n}}(\bm{x})$. -/
@[expose] noncomputable def partialLegExpansion {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (S : Finset (ℕ →₀ ℕ)) (x : ℕ → ℝ) : Y :=
  ∑ n ∈ S, tensorLegPoly n x • legCoeff f n

theorem partialLegExpansion_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (S : Finset (ℕ →₀ ℕ)) (x : ℕ → ℝ) :
    partialLegExpansion f S x = ∑ n ∈ S, tensorLegPoly n x • legCoeff f n := by rfl

theorem partialLegExpansion_mem_polySubspace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (S : Finset (ℕ →₀ ℕ)) :
    partialLegExpansion f S ∈ polySubspace S Y :=
  ⟨legCoeff f, rfl⟩

/-- Orthonormal coefficient extraction on `polySubspace S Y`. -/
theorem legCoeff_sum_tensorLegPoly {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → Y) (m : ℕ →₀ ℕ) :
    legCoeff (fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n) m = if m ∈ S then c m else 0 := by
  classical
  rw [legCoeff_def]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum S fun n _ ↦ (integrable_tensorLegPoly_mul m n).smul_const (c n)]
  simp_rw [integral_smul_const, integral_tensorLegPoly_mul m]
  split_ifs with hmS
  · rw [Finset.sum_eq_single m (fun n _ hne ↦ by simp [hne.symm]) (fun h ↦ (h hmS).elim)]
    simp
  · exact Finset.sum_eq_zero fun n hn ↦ by
      have hne : m ≠ n := fun h ↦ hmS (h ▸ hn)
      simp [hne]

end TensorLegendreBasis

/-! ### 3. Weighted Sequence Spaces, Anchored Sets, and Holomorphy Classes -/

section SequenceSpacesAndHolomorphy

/-- Unweighted $\ell^p$ membership ($0 < p < \infty$): $\sum_{\iota} |z_i|^p < \infty$. -/
@[expose] def InLpSeq {ι : Type*} (p : ℝ) (z : ι → ℝ) : Prop :=
  Summable (fun i : ι ↦ |z i| ^ p)

theorem inLpSeq_iff {ι : Type*} {p : ℝ} {z : ι → ℝ} :
    InLpSeq p z ↔ Summable (fun i : ι ↦ |z i| ^ p) := Iff.rfl

/-- Unweighted $\ell^p$ quasi-norm $\bigl(\sum_i |z_i|^p\bigr)^{1/p}$. -/
noncomputable def lpQuasiNorm {ι : Type*} (p : ℝ) (z : ι → ℝ) : ℝ :=
  (∑' i : ι, |z i| ^ p) ^ (1 / p)

theorem lpQuasiNorm_def {ι : Type*} (p : ℝ) (z : ι → ℝ) :
    lpQuasiNorm p z = (∑' i : ι, |z i| ^ p) ^ (1 / p) := by rfl

/-- Minimal monotone majorant $\tilde{z}_i = \sup_{j \ge i} |z_j|$. -/
@[expose] noncomputable def monotoneMajorant (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ⨆ j : {j : ℕ // i ≤ j}, |z j.1|

theorem monotoneMajorant_def (z : ℕ → ℝ) (i : ℕ) :
    monotoneMajorant z i = ⨆ j : {j : ℕ // i ≤ j}, |z j.1| := by rfl

/-- Monotone $\ell^p_{\mathsf{M}}(\mathbb{N})$ membership, guarded by `BddAbove` to rule out
`ciSup` junk values on unbounded sequences. -/
@[expose] def InMonotoneLp (p : ℝ) (z : ℕ → ℝ) : Prop :=
  BddAbove (Set.range (fun i : ℕ ↦ |z i|)) ∧ Summable (fun i : ℕ ↦ (monotoneMajorant z i) ^ p)

theorem inMonotoneLp_iff {p : ℝ} {z : ℕ → ℝ} :
    InMonotoneLp p z ↔
      BddAbove (Set.range (fun i : ℕ ↦ |z i|)) ∧
        Summable (fun i : ℕ ↦ (monotoneMajorant z i) ^ p) :=
  Iff.rfl

/-- Monotone $\ell^p_{\mathsf{M}}(\mathbb{N})$ quasi-norm
$\bigl(\sum_i \tilde{z}_i^p\bigr)^{1/p}$. -/
noncomputable def monotoneLpQuasiNorm (p : ℝ) (z : ℕ → ℝ) : ℝ :=
  (∑' i : ℕ, (monotoneMajorant z i) ^ p) ^ (1 / p)

theorem monotoneLpQuasiNorm_def (p : ℝ) (z : ℕ → ℝ) :
    monotoneLpQuasiNorm p z = (∑' i : ℕ, (monotoneMajorant z i) ^ p) ^ (1 / p) := by rfl

theorem monotoneMajorant_antitone {z : ℕ → ℝ} (hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|))) :
    Antitone (monotoneMajorant z) := by
  intro i₁ i₂ hle
  refine ciSup_le fun j ↦ le_ciSup_of_le ?_ ⟨j.1, hle.trans j.2⟩ le_rfl
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨k.1, rfl⟩⟩

theorem abs_le_monotoneMajorant {z : ℕ → ℝ} (hbdd : BddAbove (Set.range (fun i : ℕ ↦ |z i|)))
    (i : ℕ) : |z i| ≤ monotoneMajorant z i := by
  refine le_ciSup_of_le ?_ ⟨i, le_rfl⟩ le_rfl
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨k.1, rfl⟩⟩

/-- If $z$ is nonincreasing and nonnegative, `monotoneMajorant z = z`. -/
theorem monotoneMajorant_eq_self_of_antitone {z : ℕ → ℝ} (hnn : ∀ i, 0 ≤ z i)
    (hant : Antitone z) (i : ℕ) : monotoneMajorant z i = z i := by
  refine le_antisymm (ciSup_le fun j ↦ ?_) (le_ciSup_of_le ⟨z i, by
    rintro _ ⟨k, rfl⟩; simpa [abs_of_nonneg (hnn k.1)] using hant k.2⟩ ⟨i, le_rfl⟩
      (abs_of_nonneg (hnn i)).ge)
  simpa [abs_of_nonneg (hnn j.1)] using hant j.2

/-- Weighted $\ell^p_{\bm{w}}$-membership for $1 \le p \le 2$ (and quasi-norm for $0 < p \le 2$). -/
@[expose] def InWeightedLpw {Y : Type*} [NormedAddCommGroup Y] (p : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) : Prop :=
  Summable (fun n : ℕ →₀ ℕ ↦ w n ^ (2 - p) * ‖c n‖ ^ p)

theorem inWeightedLpw_iff {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} {w : (ℕ →₀ ℕ) → ℝ}
    {c : (ℕ →₀ ℕ) → Y} :
    InWeightedLpw p w c ↔ Summable (fun n : ℕ →₀ ℕ ↦ w n ^ (2 - p) * ‖c n‖ ^ p) := Iff.rfl

/-- Weighted $\ell^p_{\bm{w}}$-norm $\bigl(\sum_{\bm{n}} w_{\bm{n}}^{2-p}
\|c_{\bm{n}}\|^p\bigr)^{1/p}$. -/
noncomputable def weightedLpwNorm {Y : Type*} [NormedAddCommGroup Y] (p : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) : ℝ :=
  (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p) ^ (1 / p)

theorem weightedLpwNorm_def {Y : Type*} [NormedAddCommGroup Y] (p : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) :
    weightedLpwNorm p w c = (∑' n : ℕ →₀ ℕ, w n ^ (2 - p) * ‖c n‖ ^ p) ^ (1 / p) := by rfl

/-- Weighted cardinality $|S|_{\bm{w}} = \sum_{\bm{n} \in S} w_{\bm{n}}^2$. -/
noncomputable def weightedCard (w : (ℕ →₀ ℕ) → ℝ) (S : Finset (ℕ →₀ ℕ)) : ℝ :=
  ∑ n ∈ S, w n ^ 2

theorem weightedCard_def (w : (ℕ →₀ ℕ) → ℝ) (S : Finset (ℕ →₀ ℕ)) :
    weightedCard w S = ∑ n ∈ S, w n ^ 2 := by rfl

@[simp] theorem weightedCard_empty (w : (ℕ →₀ ℕ) → ℝ) : weightedCard w ∅ = 0 := by
  simp [weightedCard]

theorem card_le_weightedCard {w : (ℕ →₀ ℕ) → ℝ} (hw : ∀ n, 1 ≤ w n) (S : Finset (ℕ →₀ ℕ)) :
    (S.card : ℝ) ≤ weightedCard w S := by
  rw [weightedCard]
  simpa using Finset.sum_le_sum fun n _ ↦ show (1 : ℝ) ≤ w n ^ 2 by nlinarith [hw n]

/-- Lower multi-index set predicate on $\mathcal{F} = (\mathbb{N} \to_0 \mathbb{N})$. -/
@[expose] def IsLowerIndexSet (S : Set (ℕ →₀ ℕ)) : Prop :=
  ∀ n ∈ S, ∀ m : ℕ →₀ ℕ, m ≤ n → m ∈ S

theorem isLowerIndexSet_iff {S : Set (ℕ →₀ ℕ)} :
    IsLowerIndexSet S ↔ ∀ n ∈ S, ∀ m : ℕ →₀ ℕ, m ≤ n → m ∈ S := Iff.rfl

/-- Anchored multi-index set predicate on $\mathcal{F}$. -/
@[expose] def IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ)) : Prop :=
  IsLowerIndexSet S ∧ ∀ j : ℕ, Finsupp.single j 1 ∈ S → ∀ i ≤ j, Finsupp.single i 1 ∈ S

theorem isAnchoredIndexSet_iff {S : Set (ℕ →₀ ℕ)} :
    IsAnchoredIndexSet S ↔
      IsLowerIndexSet S ∧ ∀ j : ℕ, Finsupp.single j 1 ∈ S → ∀ i ≤ j, Finsupp.single i 1 ∈ S :=
  Iff.rfl

/-- Monotonically nonincreasing scalar sequence on $\mathcal{F}$. -/
@[expose] def IsMonotoneSeq (d : (ℕ →₀ ℕ) → ℝ) : Prop :=
  ∀ ⦃m n : ℕ →₀ ℕ⦄, m ≤ n → d n ≤ d m

theorem isMonotoneSeq_iff {d : (ℕ →₀ ℕ) → ℝ} :
    IsMonotoneSeq d ↔ ∀ ⦃m n : ℕ →₀ ℕ⦄, m ≤ n → d n ≤ d m := Iff.rfl

/-- Anchored scalar sequence on $\mathcal{F}$. -/
@[expose] def IsAnchoredSeq (d : (ℕ →₀ ℕ) → ℝ) : Prop :=
  IsMonotoneSeq d ∧ ∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1)

theorem isAnchoredSeq_iff {d : (ℕ →₀ ℕ) → ℝ} :
    IsAnchoredSeq d ↔
      IsMonotoneSeq d ∧ ∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1) :=
  Iff.rfl

/-- Minimal anchored majorant $\tilde{c}_{\bm{n}}$ (Eq. `def:min_anch`). -/
noncomputable def minAnchoredMajorant {Y : Type*} [NormedAddCommGroup Y] (c : (ℕ →₀ ℕ) → Y)
    (n : ℕ →₀ ℕ) : ℝ := by
  classical
  exact if h : ∃ j : ℕ, n = Finsupp.single j 1 then
    ⨆ p : {p : Σ' _ : ℕ, ℕ →₀ ℕ // Classical.choose h ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2},
      ‖c p.1.2‖
  else
    ⨆ μ : {μ : ℕ →₀ ℕ // n ≤ μ}, ‖c μ.1‖

theorem minAnchoredMajorant_def {Y : Type*} [NormedAddCommGroup Y] (c : (ℕ →₀ ℕ) → Y)
    (n : ℕ →₀ ℕ) :
    minAnchoredMajorant c n = by
      classical
      exact if h : ∃ j : ℕ, n = Finsupp.single j 1 then
        ⨆ p : {p : Σ' _ : ℕ, ℕ →₀ ℕ //
            Classical.choose h ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2},
          ‖c p.1.2‖
      else
        ⨆ μ : {μ : ℕ →₀ ℕ // n ≤ μ}, ‖c μ.1‖ := by rfl

theorem minAnchoredMajorant_of_exists_single {Y : Type*} [NormedAddCommGroup Y]
    {c : (ℕ →₀ ℕ) → Y} {n : ℕ →₀ ℕ} (h : ∃ j : ℕ, n = Finsupp.single j 1) :
    minAnchoredMajorant c n =
      ⨆ p : {p : Σ' _ : ℕ, ℕ →₀ ℕ //
          Classical.choose h ≤ p.1 ∧ Finsupp.single p.1 1 ≤ p.2},
        ‖c p.1.2‖ := by
  classical
  dsimp only [minAnchoredMajorant]
  exact dite_eq_left_of_eq_true (eq_true h)

theorem minAnchoredMajorant_of_not_single {Y : Type*} [NormedAddCommGroup Y]
    {c : (ℕ →₀ ℕ) → Y} {n : ℕ →₀ ℕ} (h : ¬ ∃ j : ℕ, n = Finsupp.single j 1) :
    minAnchoredMajorant c n = ⨆ μ : {μ : ℕ →₀ ℕ // n ≤ μ}, ‖c μ.1‖ := by
  classical
  dsimp only [minAnchoredMajorant]
  exact dite_eq_right_of_eq_false (eq_false h)

/-- Anchored $\ell^p_{\mathsf{A}}$ membership, guarded by global boundedness of `‖c n‖`. -/
@[expose] def InAnchoredLp {Y : Type*} [NormedAddCommGroup Y] (p : ℝ) (c : (ℕ →₀ ℕ) → Y) : Prop :=
  BddAbove (Set.range (fun n : ℕ →₀ ℕ ↦ ‖c n‖)) ∧
    Summable (fun n : ℕ →₀ ℕ ↦ (minAnchoredMajorant c n) ^ p)

theorem inAnchoredLp_iff {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} {c : (ℕ →₀ ℕ) → Y} :
    InAnchoredLp p c ↔
      BddAbove (Set.range (fun n : ℕ →₀ ℕ ↦ ‖c n‖)) ∧
        Summable (fun n : ℕ →₀ ℕ ↦ (minAnchoredMajorant c n) ^ p) := Iff.rfl

/-- Anchored $\ell^p_{\mathsf{A}}$ quasi-norm
$\bigl(\sum_{\bm{n}} \tilde{c}_{\bm{n}}^p\bigr)^{1/p}$. -/
noncomputable def anchoredLpNorm {Y : Type*} [NormedAddCommGroup Y] (p : ℝ)
    (c : (ℕ →₀ ℕ) → Y) : ℝ :=
  (∑' n : ℕ →₀ ℕ, (minAnchoredMajorant c n) ^ p) ^ (1 / p)

theorem anchoredLpNorm_def {Y : Type*} [NormedAddCommGroup Y] (p : ℝ) (c : (ℕ →₀ ℕ) → Y) :
    anchoredLpNorm p c = (∑' n : ℕ →₀ ℕ, (minAnchoredMajorant c n) ^ p) ^ (1 / p) := by rfl

/-- Exponential OOD scaling sequence $r_{p, j} = \zeta(\omega_j)^{2/p - 1}$. -/
noncomputable def extrapScale (ω : ℕ → ℝ) (p : ℝ) (i : ℕ) : ℝ :=
  (zeta (ω i)) ^ (2 / p - 1)

theorem extrapScale_def (ω : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    extrapScale ω p i = (zeta (ω i)) ^ (2 / p - 1) := by rfl

/-- Non-monotone extrapolation condition (`eq:b-r-cond-main` / `eq:b-r-cond-1`). -/
@[expose] def ExtrapCondMain (b ω : ℕ → ℝ) (ε p : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 1 ≤ ω i) ∧
    InLpSeq p (fun i ↦ b i * extrapScale ω p i) ∧
    Summable (fun i ↦ b i * (extrapScale ω p i - 1)) ∧
    (∑' i : ℕ, b i * (extrapScale ω p i - 1)) < ε

theorem extrapCondMain_iff {b ω : ℕ → ℝ} {ε p : ℝ} :
    ExtrapCondMain b ω ε p ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 1 ≤ ω i) ∧
        InLpSeq p (fun i ↦ b i * extrapScale ω p i) ∧
        Summable (fun i ↦ b i * (extrapScale ω p i - 1)) ∧
        (∑' i : ℕ, b i * (extrapScale ω p i - 1)) < ε := Iff.rfl

/-- Monotone extrapolation condition (`eq:b-r-cond-intro` / `eq:b-r-cond-2-main`). -/
@[expose] def ExtrapCondMonotone (b ω : ℕ → ℝ) (ε p : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 1 ≤ ω i) ∧
    InMonotoneLp p (fun i ↦ b i * extrapScale ω p i) ∧
    Summable (fun i ↦ b i * (extrapScale ω p i - 1)) ∧
    (∑' i : ℕ, b i * (extrapScale ω p i - 1)) < ε

theorem extrapCondMonotone_iff {b ω : ℕ → ℝ} {ε p : ℝ} :
    ExtrapCondMonotone b ω ε p ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 1 ≤ ω i) ∧
        InMonotoneLp p (fun i ↦ b i * extrapScale ω p i) ∧
        Summable (fun i ↦ b i * (extrapScale ω p i - 1)) ∧
        (∑' i : ℕ, b i * (extrapScale ω p i - 1)) < ε := Iff.rfl

theorem ExtrapCondMonotone.toMain {b ω : ℕ → ℝ} {ε p : ℝ} (h : ExtrapCondMonotone b ω ε p) :
    ExtrapCondMain b ω ε p := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  obtain ⟨hbdd, hsum⟩ := h.2.2.2.2.2.1
  refine hsum.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (abs_nonneg _) p) fun i ↦ ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_monotoneMajorant hbdd i) h.1.le

/-- Bernstein polyellipse slice: open `Complex.bernsteinEllipse ρ` when $\rho > 1$, or $[-1, 1]$
embedded in $\mathbb{C}$ when $\rho \le 1$. -/
@[expose] noncomputable def bernsteinSlice (ρ : ℝ) : Set ℂ :=
  if 1 < ρ then Complex.bernsteinEllipse ρ else ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1

theorem bernsteinSlice_def (ρ : ℝ) :
    bernsteinSlice ρ =
      if 1 < ρ then Complex.bernsteinEllipse ρ else ((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1 := by rfl

theorem mem_bernsteinSlice_of_mem_Icc (ρ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ bernsteinSlice ρ := by
  rw [bernsteinSlice_def]
  split_ifs with h1
  · exact Complex.ofReal_Icc_subset_bernsteinEllipse h1 ⟨x, hx, rfl⟩
  · exact ⟨x, hx, rfl⟩

/-- Infinite-dimensional Bernstein polyellipse
$\mathcal{E}_{\bm{\rho}} = \prod_{i} \mathcal{E}_{\rho_i}$. -/
@[expose] def bernsteinPolyEllipse (ρ : ℕ → ℝ) : Set (ℕ → ℂ) :=
  {z | ∀ i : ℕ, z i ∈ bernsteinSlice (ρ i)}

@[simp] theorem mem_bernsteinPolyEllipse_iff {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    z ∈ bernsteinPolyEllipse ρ ↔ ∀ i : ℕ, z i ∈ bernsteinSlice (ρ i) := Iff.rfl

theorem unitCube_subset_bernsteinPolyEllipse (ρ : ℕ → ℝ) {x : ℕ → ℝ}
    (hx : x ∈ unitCube) : (fun i ↦ (x i : ℂ)) ∈ bernsteinPolyEllipse ρ := fun i ↦
  mem_bernsteinSlice_of_mem_Icc (ρ i) (abs_le.mp (hx i))

/-- Admissibility of $\bm{\rho} \in [1, \infty)^{\mathbb{N}}$ (`eq:b-eps-holo`). -/
@[expose] def IsAdmissibleRho (b : ℕ → ℝ) (ε : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ ρ i) ∧ Summable (fun i : ℕ ↦ ((ρ i + (ρ i)⁻¹) / 2 - 1) * b i) ∧
    (∑' i : ℕ, ((ρ i + (ρ i)⁻¹) / 2 - 1) * b i) ≤ ε

theorem isAdmissibleRho_iff {b : ℕ → ℝ} {ε : ℝ} {ρ : ℕ → ℝ} :
    IsAdmissibleRho b ε ρ ↔
      (∀ i, 1 ≤ ρ i) ∧ Summable (fun i : ℕ ↦ ((ρ i + (ρ i)⁻¹) / 2 - 1) * b i) ∧
        (∑' i : ℕ, ((ρ i + (ρ i)⁻¹) / 2 - 1) * b i) ≤ ε := Iff.rfl

/-- Region $\mathcal{R}_{\bm{b}, \varepsilon} = \bigcup \{\mathcal{E}_{\bm{\rho}} : \bm{\rho}
\text{ admissible}\}$. -/
@[expose] def holoDomain (b : ℕ → ℝ) (ε : ℝ) : Set (ℕ → ℂ) :=
  ⋃ (ρ : ℕ → ℝ) (_ : IsAdmissibleRho b ε ρ), bernsteinPolyEllipse ρ

theorem mem_holoDomain_iff {b : ℕ → ℝ} {ε : ℝ} {z : ℕ → ℂ} :
    z ∈ holoDomain b ε ↔ ∃ ρ : ℕ → ℝ, IsAdmissibleRho b ε ρ ∧ z ∈ bernsteinPolyEllipse ρ := by
  simp [holoDomain]

/-- $(\bm{b}, \varepsilon; \mathcal{Y})$-holomorphic extension of $f : \mathbb{R}^{\mathbb{N}}
\to \mathcal{Y}$ into the complexification `TauCeti.Complexification Y`: continuous on every
admissible polyellipse $\mathcal{E}_{\bm{\rho}}$ and holomorphic in each variable $z_j$ for which
$\rho_j > 1$, agreeing with `ofReal (f x)` on real points in $\mathcal{R}_{\bm{b}, \varepsilon}$. -/
@[expose] def IsBEpsHolomorphicExt (b : ℕ → ℝ) (ε : ℝ) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : (ℕ → ℝ) → Y) (F : (ℕ → ℂ) → TauCeti.Complexification Y) : Prop :=
  (∀ x : ℕ → ℝ, (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε →
      F (fun i ↦ (x i : ℂ)) = TauCeti.Complexification.ofReal (f x)) ∧
    ∀ ρ : ℕ → ℝ, IsAdmissibleRho b ε ρ →
      ContinuousOn F (bernsteinPolyEllipse ρ) ∧
        ∀ z ∈ bernsteinPolyEllipse ρ, ∀ j : ℕ, 1 < ρ j →
          DifferentiableOn ℂ (fun w ↦ F (Function.update z j w))
            (Complex.bernsteinEllipse (ρ j))

theorem isBEpsHolomorphicExt_iff {b : ℕ → ℝ} {ε : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : (ℕ → ℝ) → Y} {F : (ℕ → ℂ) → TauCeti.Complexification Y} :
    IsBEpsHolomorphicExt b ε f F ↔
      (∀ x : ℕ → ℝ, (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε →
          F (fun i ↦ (x i : ℂ)) = TauCeti.Complexification.ofReal (f x)) ∧
        ∀ ρ : ℕ → ℝ, IsAdmissibleRho b ε ρ →
          ContinuousOn F (bernsteinPolyEllipse ρ) ∧
            ∀ z ∈ bernsteinPolyEllipse ρ, ∀ j : ℕ, 1 < ρ j →
              DifferentiableOn ℂ (fun w ↦ F (Function.update z j w))
                (Complex.bernsteinEllipse (ρ j)) := Iff.rfl

/-- The class $\mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$ of
$(\bm{b}, \varepsilon; \mathcal{Y})$-holomorphic functions with uniform norm $\le 1$ on
$\mathcal{R}_{\bm{b}, \varepsilon}$. -/
@[expose] def UnitHoloBall (b : ℕ → ℝ) (ε : ℝ) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] : Set ((ℕ → ℝ) → Y) :=
  {f | ∃ F : (ℕ → ℂ) → TauCeti.Complexification Y,
    IsBEpsHolomorphicExt b ε f F ∧ ∀ z ∈ holoDomain b ε, ‖F z‖ ≤ 1}

theorem mem_unitHoloBall_iff {b : ℕ → ℝ} {ε : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : (ℕ → ℝ) → Y} :
    f ∈ UnitHoloBall b ε Y ↔ ∃ F : (ℕ → ℂ) → TauCeti.Complexification Y,
      IsBEpsHolomorphicExt b ε f F ∧ ∀ z ∈ holoDomain b ε, ‖F z‖ ≤ 1 := Iff.rfl

theorem norm_le_one_of_mem_UnitHoloBall {b : ℕ → ℝ} {ε : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b ε Y) {x : ℕ → ℝ}
    (hx : (fun i ↦ (x i : ℂ)) ∈ holoDomain b ε) : ‖f x‖ ≤ 1 := by
  obtain ⟨F, ⟨hreal, _⟩, hbd⟩ := hf
  rw [← TauCeti.Complexification.norm_ofReal (f x), ← hreal x hx]
  exact hbd _ hx

end SequenceSpacesAndHolomorphy

/-! ### 4. Lebesgue-Bochner Norms and Distribution Shift Constant -/

section BochnerAndShift

/-- `ℝ≥0∞`-valued Lebesgue-Bochner norm `MeasureTheory.eLpNorm` bridge. -/
@[expose] noncomputable def bochnerNorm {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (μ : Measure Ω) (q : ℝ≥0∞) (g : Ω → Y) : ℝ :=
  (MeasureTheory.eLpNorm g q μ).toReal

theorem bochnerNorm_def {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (μ : Measure Ω) (q : ℝ≥0∞) (g : Ω → Y) :
    bochnerNorm μ q g = (MeasureTheory.eLpNorm g q μ).toReal := by rfl

theorem bochnerNorm_nonneg {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (μ : Measure Ω) (q : ℝ≥0∞) (g : Ω → Y) : 0 ≤ bochnerNorm μ q g :=
  ENNReal.toReal_nonneg

theorem bochnerNorm_top_le_of_ae_bound {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    {μ : Measure Ω} {g : Ω → Y} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    bochnerNorm μ ⊤ g ≤ C := by
  rw [bochnerNorm_def]
  by_cases hg : AEStronglyMeasurable g μ
  · have h : MeasureTheory.eLpNorm g ⊤ μ ≤ ENNReal.ofReal C := by
      rw [MeasureTheory.eLpNorm_exponent_top hg]
      exact MeasureTheory.eLpNormEssSup_le_of_ae_bound hbd
    have hle := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
      ENNReal.ofReal_ne_top).mpr h
    rwa [ENNReal.toReal_ofReal hC] at hle
  · rw [MeasureTheory.eLpNorm_of_not_aestronglyMeasurable hg]
    simpa using hC

/-- Extended distribution shift constant $\Delta(\mathcal{M}; \varrho, \mu) \in [0, \infty]$
of a model class $\mathcal{M}$: $\sup_{g_1, g_2 \in \mathcal{M}}
\|g_1 - g_2\|_{L^\infty_\mu} / \|g_1 - g_2\|_{L^2_\varrho}$. -/
noncomputable def distShiftConstENN {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (M : Set (Ω → Y)) (ϱ μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (g₁ ∈ M) (g₂ ∈ M), MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ / MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ

theorem distShiftConstENN_def {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (M : Set (Ω → Y)) (ϱ μ : Measure Ω) :
    distShiftConstENN M ϱ μ =
      ⨆ (g₁ ∈ M) (g₂ ∈ M),
        MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ / MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ := by rfl

/-- Real-valued distribution shift constant $\Delta(\mathcal{M}; \varrho, \mu)$. -/
noncomputable def distShiftConst {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (M : Set (Ω → Y)) (ϱ μ : Measure Ω) : ℝ :=
  (distShiftConstENN M ϱ μ).toReal

theorem distShiftConst_def {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (M : Set (Ω → Y)) (ϱ μ : Measure Ω) :
    distShiftConst M ϱ μ = (distShiftConstENN M ϱ μ).toReal := by rfl

theorem distShiftConst_nonneg {Ω Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Y]
    (M : Set (Ω → Y)) (ϱ μ : Measure Ω) : 0 ≤ distShiftConst M ϱ μ :=
  ENNReal.toReal_nonneg

theorem eLpNorm_top_le_distShiftConstENN_mul {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] {M : Set (Ω → Y)} {ϱ μ : Measure Ω} {g₁ g₂ : Ω → Y}
    (hg₁ : g₁ ∈ M) (hg₂ : g₂ ∈ M) (hΔ : distShiftConstENN M ϱ μ ≠ ⊤)
    (hfin : MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ ≠ ⊤) :
    MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ ≤
      distShiftConstENN M ϱ μ * MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ := by
  have hle : MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ / MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ ≤
      distShiftConstENN M ϱ μ := by
    refine le_iSup_of_le g₁ (le_iSup_of_le hg₁ (le_iSup_of_le g₂ (le_iSup_of_le hg₂ le_rfl)))
  by_cases h0 : MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ = 0
  · rw [h0, mul_zero]
    by_contra hne0
    have hgt : MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ ≠ 0 := fun hz ↦ hne0 (by simp [hz])
    rw [h0, ENNReal.div_zero hgt] at hle
    exact hΔ (top_unique hle)
  · exact (ENNReal.div_le_iff h0 hfin).mp hle

theorem bochnerNorm_top_le_distShiftConst_mul {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] {M : Set (Ω → Y)} {ϱ μ : Measure Ω} {g₁ g₂ : Ω → Y}
    (hg₁ : g₁ ∈ M) (hg₂ : g₂ ∈ M) (hΔ : distShiftConstENN M ϱ μ ≠ ⊤)
    (hfin : MeasureTheory.eLpNorm (g₁ - g₂) 2 ϱ ≠ ⊤) :
    bochnerNorm μ ⊤ (g₁ - g₂) ≤ distShiftConst M ϱ μ * bochnerNorm ϱ 2 (g₁ - g₂) := by
  have h := eLpNorm_top_le_distShiftConstENN_mul hg₁ hg₂ hΔ hfin
  have htop_ne : MeasureTheory.eLpNorm (g₁ - g₂) ⊤ μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hΔ hfin) h
  simpa [bochnerNorm, distShiftConst, ENNReal.toReal_mul] using
    (ENNReal.toReal_le_toReal htop_ne (ENNReal.mul_ne_top hΔ hfin)).mpr h

end BochnerAndShift

end Papers.arxiv_2609_36709
