module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeSpace.Interval
public import Papers.arxiv_2604_10613.SemidiscreteStability
public import Papers.arxiv_2604_10613.FullyDiscreteStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-!
# Explicit 1D Conforming Lagrange Examples Motivating Hypotheses in Sections 3 and 4

Constructs four concrete one-dimensional ($\mathcal{D} = (0, 1)$) conforming $P_1$ and $P_2$
Lagrange finite element examples on `TruncL2 xMax1` that illustrate statement discrepancies in
`arXiv:2604.10613v1` and motivate the explicit hypotheses formalized in
`SemidiscreteStability.lean` and `FullyDiscreteStability.lean`:

1. **Off-diagonal cross terms in the semidiscrete bilinear expansion** (Section 3.1,
   Eq. (10)): on $V_h = P_1((0, 1))$ with $\boldsymbol{\alpha} = (1, 1)^\top$
   ($u_h \equiv 1$), $\Gamma \equiv 1$, and $\beta(x, y, z) = 6 \max(0, y - x)$, the full
   bilinear loss $\mathcal{A}(u_h, u_h; \varphi_0) = 1/2$ differs from the diagonal sum
   $\sum_i \alpha_i^2 \mathcal{A}(\varphi_i, \varphi_i; \varphi_0) = 1/4$, and
   `semidiscreteQuadRHS` differs from $(\mathbf{B} - \mathbf{A})^\top
   \boldsymbol{\alpha}^{\odot 2}$.
2. **Sign changes of quadratic Lagrange basis functions and zeroth-moment growth**
   (Section 3.2, *Number Preservation*): the quadratic nodal basis function
   $\psi_0(\xi) = (1 - \xi)(1 - 2\xi)$ satisfies $\psi_0(3/4) = -1/8 < 0$, and for binary
   uniform breakage $\beta(x, y, z) = 2/y$ with $\Gamma(y, z) = y z (y - z)^2$ on $(0, 1)$, the
   sign-changing function $u_h(x) = 1 - 2x \in P_1((0, 1))$ gives
   $\mathcal{B}(u_h, u_h; 1) - \mathcal{A}(u_h, u_h; 1) = -1/180 < 0$, motivating $u_h \ge 0$ a.e.
3. **Amplitude dependence of step-1 backward Euler / $\mathrm{BDF}2$ stability**
   (Section 4, Lemma 4.1): on $P_2((0, 1))$ with $\Gamma \equiv 1$ and
   $\beta(x, y, z) = 12 \max(0, y - x)$ ($K = 13$) at $\tau = 10^{-3} < 1/(4K)$, an exact
   step-1 solution with amplitude $M = 5000/21$ satisfies $\|U_h^1\|^2 = \frac{21}{16}\|U_h^0\|^2$
   and $(1 - K \tau)^{-1/2} \|U_h^0\| < \|U_h^1\|$, motivating the bounded-ball factor
   $1 - 2 K R \tau$ in `bdf2_stability_step_one`.
4. **Parasitic $O(1/\Delta t)$ root without bounded-ball branch selection**
   (Section 4 & Section 4.1, Theorem 4.2): for $\Gamma \equiv 1, \beta \equiv 0$ and
   $u_{\mathrm{in}} = 0$ on $P_1((0, 1))$, the scheme admits both $U_h \equiv 0$ and
   $U_{\mathrm{par}}^N = -\frac{3}{2\tau}$ ($U_{\mathrm{par}}^n = 0$ for $n < N$), where
   `bdf2Jacobian` is negative on $(1, 1)^\top$ and
   $\|U_{\mathrm{par}}^N\|^2 = \frac{9}{4 \tau^2}$ rules out global $O(\tau^2)$
   convergence without bounded-ball selection.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Unit 1D Domain $\mathcal{D} = (0, 1)$ and Conforming $P_1 / P_2$ Lagrange Spaces -/

/-- Unit one-dimensional truncation bound $x_{\max} = (1) \in \mathbb{R}^1$ ($\mathcal{D} =
(0, 1)$). -/
def xMax1 : Fin 1 → ℝ := fun _ ↦ 1

theorem xMax1_def : xMax1 = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem xMax1_apply (i : Fin 1) : xMax1 i = 1 := by rfl
theorem xMax1_nonneg : ∀ i, 0 ≤ xMax1 i := fun _ ↦ by norm_num
theorem xMax1_pos : ∀ i, 0 < xMax1 i := fun _ ↦ by norm_num
theorem truncVol_xMax1 : truncVol xMax1 = 1 := by simp

theorem stabilityConst_xMax1 (C₀ b₀ : ℝ) :
    stabilityConst xMax1 C₀ b₀ = C₀ * (b₀ + 1) := by
  rw [stabilityConst_apply, truncVol_xMax1, Real.one_rpow, Real.one_rpow]; ring

private lemma mem_truncDomain1_iff {x : Euc[1]} :
    x ∈ truncDomain xMax1 ↔ 0 < x 0 ∧ x 0 < 1 := by
  simp [mem_truncDomain_iff]

private lemma ae_truncDomain1 : ∀ᵐ x ∂truncMeasure xMax1, x ∈ truncDomain xMax1 := by
  rw [truncMeasure_def]; exact ae_restrict_mem (measurableSet_truncDomain xMax1)

private def euc1Equiv : Euc[1] ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euc1Equiv_apply (x : Euc[1]) : euc1Equiv x = x 0 := rfl

private lemma euc1Equiv_symm_apply (t : ℝ) (i : Fin 1) : euc1Equiv.symm t i = t := by
  rw [Fin.eq_zero i, ← euc1Equiv_apply, euc1Equiv.apply_symm_apply]

private lemma measurePreserving_euc1Equiv_symm :
    MeasurePreserving euc1Equiv.symm volume volume :=
  ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))).symm

private lemma preimage_truncDomain_xMax1 :
    euc1Equiv.symm ⁻¹' (truncDomain xMax1 : Set Euc[1]) = Ioo (0 : ℝ) 1 := by
  ext t; simp [mem_truncDomain_iff, euc1Equiv_symm_apply]

private lemma preimage_upperTruncBox_xMax1 (x : Euc[1]) :
    euc1Equiv.symm ⁻¹' upperTruncBox xMax1 x = Ico (x 0) 1 := by
  ext t; simp [mem_upperTruncBox_iff, euc1Equiv_symm_apply]

private lemma preimage_lowerBox_euc1 (y : Euc[1]) :
    euc1Equiv.symm ⁻¹' lowerBox y = Ioc 0 (y 0) := by
  ext t; simp [mem_lowerBox_iff, euc1Equiv_symm_apply]

private lemma integral_truncMeasure_xMax1 (f : ℝ → ℝ) :
    (∫ x, f (x 0) ∂truncMeasure xMax1) = ∫ t in (0 : ℝ)..1, f t := by
  rw [truncMeasure_def, ← measurePreserving_euc1Equiv_symm.setIntegral_preimage_emb
    euc1Equiv.symm.measurableEmbedding (fun x : Euc[1] ↦ f (x 0))
    (truncDomain xMax1 : Set Euc[1])]
  simp only [euc1Equiv_symm_apply, preimage_truncDomain_xMax1,
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le (zero_le_one' ℝ)]

private lemma integral_upperTruncBox_xMax1 {x : Euc[1]} (hx : x ∈ truncDomain xMax1)
    (f : ℝ → ℝ) : (∫ y in upperTruncBox xMax1 x, f (y 0)) = ∫ t in (x 0)..1, f t := by
  have hx1 : x 0 ≤ 1 := (mem_truncDomain1_iff.mp hx).2.le
  rw [← measurePreserving_euc1Equiv_symm.setIntegral_preimage_emb
      euc1Equiv.symm.measurableEmbedding (fun y : Euc[1] ↦ f (y 0)) (upperTruncBox xMax1 x)]
  simp only [euc1Equiv_symm_apply, preimage_upperTruncBox_xMax1,
    MeasureTheory.restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hx1]

private lemma integral_lowerBox_euc1 {y : Euc[1]} (hy : 0 ≤ y 0) (f : ℝ → ℝ) :
    (∫ x in lowerBox y, f (x 0)) = ∫ t in (0 : ℝ)..(y 0), f t := by
  rw [← measurePreserving_euc1Equiv_symm.setIntegral_preimage_emb
      euc1Equiv.symm.measurableEmbedding (fun x : Euc[1] ↦ f (x 0)) (lowerBox y)]
  simp only [euc1Equiv_symm_apply, preimage_lowerBox_euc1, intervalIntegral.integral_of_le hy]

private lemma integrableOn_lowerBox_euc1_of_continuous (y : Euc[1]) {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn (fun x : Euc[1] ↦ f (x 0)) (lowerBox y) := by
  refine (measurePreserving_euc1Equiv_symm.integrableOn_comp_preimage
    euc1Equiv.symm.measurableEmbedding (f := fun x : Euc[1] ↦ f (x 0)) (s := lowerBox y)).mp ?_
  rw [preimage_lowerBox_euc1,
    show ((fun x : Euc[1] ↦ f (x 0)) ∘ euc1Equiv.symm) = f by ext t; simp [euc1Equiv_symm_apply]]
  exact hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma poly_deriv_quartic (a₀ a₁ a₂ a₃ a₄ : ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ a₀ * s + a₁ * s ^ 2 / 2 + a₂ * s ^ 3 / 3 + a₃ * s ^ 4 / 4 + a₄ * s ^ 5 / 5)
      (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) t := by
  have hd := (((((hasDerivAt_id t).const_mul a₀).add
    (((hasDerivAt_pow 2 t).const_mul a₁).div_const 2)).add
    (((hasDerivAt_pow 3 t).const_mul a₂).div_const 3)).add
    (((hasDerivAt_pow 4 t).const_mul a₃).div_const 4)).add
    (((hasDerivAt_pow 5 t).const_mul a₄).div_const 5)
  convert hd using 1
  · ext s; dsimp only [Pi.add_apply, id_eq]
  · push_cast; ring

private lemma integral_Ioc_quartic_of_eq {a b : ℝ} (hab : a ≤ b) (a₀ a₁ a₂ a₃ a₄ : ℝ)
    {f : ℝ → ℝ} (hEq : ∀ t ∈ Ioc a b, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) :
    (∫ t in a..b, f t) =
      (a₀ * b + a₁ * b ^ 2 / 2 + a₂ * b ^ 3 / 3 + a₃ * b ^ 4 / 4 + a₄ * b ^ 5 / 5) -
        (a₀ * a + a₁ * a ^ 2 / 2 + a₂ * a ^ 3 / 3 + a₃ * a ^ 4 / 4 + a₄ * a ^ 5 / 5) := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hEq,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ poly_deriv_quartic a₀ a₁ a₂ a₃ a₄ t)
    ((by fun_prop : Continuous fun t ↦
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4).intervalIntegrable a b)

private lemma integral_unit_quartic_of_eq (a₀ a₁ a₂ a₃ a₄ : ℝ) {f : ℝ → ℝ}
    (hEq : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) :
    (∫ t in (0 : ℝ)..1, f t) = a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  rw [integral_Ioc_quartic_of_eq zero_le_one a₀ a₁ a₂ a₃ a₄ (fun t _ ↦ hEq t)]; ring

private lemma memLp_comp_coord0 {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun x : Euc[1] ↦ f (x 0)) 2 (truncMeasure xMax1) := by
  have hCont : Continuous (fun x : Euc[1] ↦ f (x 0)) :=
    hf.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hCont.aestronglyMeasurable C ?_
  filter_upwards [ae_truncDomain1] with x hx
  have hx0 := mem_truncDomain1_iff.mp hx
  exact hC (x 0) ⟨hx0.1.le, hx0.2.le⟩

private def trunc1DLift (f : ℝ → ℝ) (hf : Continuous f) : TruncL2 xMax1 :=
  (memLp_comp_coord0 hf).toLp (fun x : Euc[1] ↦ f (x 0))

private lemma coeFn_trunc1DLift (f : ℝ → ℝ) (hf : Continuous f) :
    (trunc1DLift f hf : Euc[1] → ℝ) =ᵐ[truncMeasure xMax1] fun x ↦ f (x 0) :=
  MemLp.coeFn_toLp (memLp_comp_coord0 hf)

private lemma trunc1DLift_eq_of_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ t, f t = g t) : trunc1DLift f hf = trunc1DLift g hg := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_trunc1DLift f hf, coeFn_trunc1DLift g hg] with x hfx hgx
  rw [hfx, hgx, hfg]

private lemma trunc1DLift_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trunc1DLift (fun t ↦ f t + g t) (hf.add hg) = trunc1DLift f hf + trunc1DLift g hg := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_trunc1DLift (fun t ↦ f t + g t) (hf.add hg),
    Lp.coeFn_add (trunc1DLift f hf) (trunc1DLift g hg),
    coeFn_trunc1DLift f hf, coeFn_trunc1DLift g hg] with x hfg hadd hfx hgx
  rw [hfg, hadd, Pi.add_apply, hfx, hgx]

private lemma trunc1DLift_smul (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    trunc1DLift (fun t ↦ c * f t) (continuous_const.mul hf) = c • trunc1DLift f hf := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_trunc1DLift (fun t ↦ c * f t) (continuous_const.mul hf),
    Lp.coeFn_smul c (trunc1DLift f hf), coeFn_trunc1DLift f hf] with x hcf hsmul hfx
  rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hfx]

private lemma trunc1DLift_const_one :
    trunc1DLift (fun _ ↦ 1) continuous_const = truncConstOneL2 xMax1 := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_trunc1DLift (fun _ ↦ 1) continuous_const,
    coeFn_truncConstOneL2 xMax1] with x h1 h2
  rw [h1, h2]

private lemma inner_trunc1DLift {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (trunc1DLift f hf) (trunc1DLift g hg) = ∫ t in (0 : ℝ)..1, f t * g t := by
  rw [L2.inner_def, ← integral_truncMeasure_xMax1 (fun t ↦ f t * g t)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_trunc1DLift f hf, coeFn_trunc1DLift g hg] with x hfx hgx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hgx]; ring

private lemma norm_sq_trunc1DLift {f : ℝ → ℝ} (hf : Continuous f) :
    ‖trunc1DLift f hf‖ ^ 2 = ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_trunc1DLift hf hf]; congr 1; ext t; ring

private lemma aggForm_trunc1DLift (g : ℝ → ℝ → ℝ) {u v φ : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hφ : Continuous φ) :
    aggForm xMax1 (fun x y ↦ g (x 0) (y 0))
      (trunc1DLift u hu) (trunc1DLift v hv) (trunc1DLift φ hφ) =
      ∫ x in (0 : ℝ)..1, φ x * u x * (∫ y in (0 : ℝ)..1, g x y * v y) := by
  rw [aggForm_apply,
    ← integral_truncMeasure_xMax1 (fun x ↦ φ x * u x * (∫ y in (0 : ℝ)..1, g x y * v y))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_trunc1DLift u hu, coeFn_trunc1DLift φ hφ] with x hux hφx
  have hInner : (∫ y, g (x 0) (y 0) * (trunc1DLift v hv : Euc[1] → ℝ) y ∂truncMeasure xMax1) =
      ∫ y in (0 : ℝ)..1, g (x 0) y * v y := by
    rw [← integral_truncMeasure_xMax1 (fun y ↦ g (x 0) y * v y)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_trunc1DLift v hv] with y hvy using by rw [hvy]
  rw [hux, hφx, hInner]

private lemma breakForm_trunc1DLift (b : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) {u v φ : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hφ : Continuous φ) :
    breakForm xMax1 (fun x y z ↦ b (x 0) (y 0) (z 0)) (fun y z ↦ g (y 0) (z 0))
      (trunc1DLift u hu) (trunc1DLift v hv) (trunc1DLift φ hφ) =
      ∫ x in (0 : ℝ)..1, φ x *
        (∫ y in x..1, (∫ z in (0 : ℝ)..1, b x y z * g y z * u y * v z)) := by
  rw [breakForm_apply, ← integral_truncMeasure_xMax1
    (fun x ↦ φ x * (∫ y in x..1, (∫ z in (0 : ℝ)..1, b x y z * g y z * u y * v z)))]
  refine integral_congr_ae ?_
  filter_upwards [ae_truncDomain1, coeFn_trunc1DLift φ hφ] with x hx hφx
  have hMid : (∫ y in upperTruncBox xMax1 x,
      (∫ z, b (x 0) (y 0) (z 0) * g (y 0) (z 0) *
        (trunc1DLift u hu : Euc[1] → ℝ) y * (trunc1DLift v hv : Euc[1] → ℝ) z
        ∂truncMeasure xMax1) ∂volume) =
      ∫ y in (x 0)..1, (∫ z in (0 : ℝ)..1, b (x 0) y z * g y z * u y * v z) := by
    rw [← integral_upperTruncBox_xMax1 hx
      (fun y ↦ ∫ z in (0 : ℝ)..1, b (x 0) y z * g y z * u y * v z)]
    refine setIntegral_congr_ae (measurableSet_upperTruncBox xMax1 x) ?_
    have hu_ae : ∀ᵐ y ∂volume, y ∈ upperTruncBox xMax1 x →
        (trunc1DLift u hu : Euc[1] → ℝ) y = u (y 0) := by
      refine ae_imp_of_ae_restrict ?_
      have hRestr : volume.restrict (upperTruncBox xMax1 x) =
          (truncMeasure xMax1).restrict (upperTruncBox xMax1 x) := by
        rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_upperTruncBox xMax1 x),
          inter_eq_self_of_subset_left (upperTruncBox_subset_truncDomain hx)]
      rw [hRestr]
      exact ae_restrict_of_ae (coeFn_trunc1DLift u hu)
    filter_upwards [hu_ae] with y huy hyBox
    rw [← integral_truncMeasure_xMax1 (fun z ↦ b (x 0) (y 0) z * g (y 0) z * u (y 0) * v z)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_trunc1DLift v hv] with z hvz
    rw [huy hyBox, hvz]
  rw [hφx, hMid]

/-- Nodal points $(0, 1)$ of the single-element $P_1$ Lagrange basis on $[0, 1]$. -/
def p1Node : Fin 2 → ℝ := ![0, 1]
theorem p1Node_def : p1Node = ![0, 1] := by rfl
@[simp, grind =] theorem p1Node_zero : p1Node 0 = 0 := by rfl
@[simp, grind =] theorem p1Node_one : p1Node 1 = 1 := by rfl

/-- Nodal $P_1$ Lagrange basis polynomials $\varphi_0(t) = 1 - t$ and $\varphi_1(t) = t$. -/
def p1NodalPoly : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩ => fun t ↦ 1 - t
  | ⟨1, _⟩ => fun t ↦ t
@[simp, grind =] theorem p1NodalPoly_zero (t : ℝ) : p1NodalPoly 0 t = 1 - t := by rfl
@[simp, grind =] theorem p1NodalPoly_one (t : ℝ) : p1NodalPoly 1 t = t := by rfl

/-- Nodal Kronecker delta property $\varphi_i(x_j) = \delta_{ij}$ for the $P_1$ basis. -/
theorem p1NodalPoly_node (i j : Fin 2) :
    p1NodalPoly i (p1Node j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num

private lemma continuous_p1NodalPoly (i : Fin 2) : Continuous (p1NodalPoly i) := by
  fin_cases i <;> dsimp [p1NodalPoly] <;> fun_prop

/-- $L^2((0, 1))$ embeddings of the nodal $P_1$ Lagrange basis functions. -/
def p1BasisVec (i : Fin 2) : TruncL2 xMax1 :=
  trunc1DLift (p1NodalPoly i) (continuous_p1NodalPoly i)

/-- Linear independence of the $P_1$ Lagrange basis vectors in $L^2((0, 1))$. -/
theorem linearIndependent_p1BasisVec : LinearIndependent ℝ p1BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0 : inner ℝ (c 0 • p1BasisVec 0 + c 1 • p1BasisVec 1) (p1BasisVec 0) = 0 := by
    rw [hc, inner_zero_left]
  have h1 : inner ℝ (c 0 • p1BasisVec 0 + c 1 • p1BasisVec 1) (p1BasisVec 1) = 0 := by
    rw [hc, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, p1BasisVec, inner_trunc1DLift] at h0 h1
  rw [integral_unit_quartic_of_eq 1 (-2) 1 0 0 (fun t ↦ by simp only [p1NodalPoly_zero]; ring),
    integral_unit_quartic_of_eq 0 1 (-1) 0 0
      (fun t ↦ by simp only [p1NodalPoly_zero, p1NodalPoly_one]; ring)] at h0
  rw [integral_unit_quartic_of_eq 0 1 (-1) 0 0
      (fun t ↦ by simp only [p1NodalPoly_zero, p1NodalPoly_one]; ring),
    integral_unit_quartic_of_eq 0 0 1 0 0 (fun t ↦ by simp only [p1NodalPoly_one]; ring)] at h1
  intro i; fin_cases i <;> (dsimp; linarith)

/-- Conforming $P_1((0, 1))$ submodule $\mathrm{span}\{\varphi_0, \varphi_1\} \subseteq
L^2((0, 1))$. -/
def P1Submodule : Submodule ℝ (TruncL2 xMax1) := Submodule.span ℝ (Set.range p1BasisVec)
theorem P1Submodule_def : P1Submodule = Submodule.span ℝ (Set.range p1BasisVec) := by rfl

instance instFiniteDimensionalP1Submodule : FiniteDimensional ℝ P1Submodule :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range p1BasisVec)

/-- Nodal `Module.Basis` for `P1Submodule`. -/
def P1Basis : Module.Basis (Fin 2) ℝ P1Submodule :=
  Module.Basis.span linearIndependent_p1BasisVec

@[simp, grind =] theorem coe_P1Basis (i : Fin 2) :
    (P1Basis i : TruncL2 xMax1) = p1BasisVec i := by
  exact Module.Basis.coe_span_apply linearIndependent_p1BasisVec i

private lemma p1BasisVec_add_eq_const_one :
    p1BasisVec 0 + p1BasisVec 1 = truncConstOneL2 xMax1 := by
  rw [p1BasisVec, p1BasisVec, ← trunc1DLift_add, ← trunc1DLift_const_one]
  exact trunc1DLift_eq_of_eq _ _ fun t ↦ by simp only [p1NodalPoly_zero, p1NodalPoly_one]; ring

/-- Partition-of-unity membership `1 ∈ P1Submodule`. -/
theorem truncConstOneL2_mem_P1Submodule : truncConstOneL2 xMax1 ∈ P1Submodule := by
  rw [← p1BasisVec_add_eq_const_one]
  exact P1Submodule.add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)

/-- Exact linear-weight identity `p1BasisVec 1 = truncHypervolL2 xMax1 xMax1_nonneg`. -/
theorem p1BasisVec_one_eq_truncHypervolL2 :
    p1BasisVec 1 = truncHypervolL2 xMax1 xMax1_nonneg := by
  apply Lp.ext
  filter_upwards [coeFn_trunc1DLift (p1NodalPoly 1) (continuous_p1NodalPoly 1),
    coeFn_truncHypervolL2 xMax1 xMax1_nonneg] with x hx1 hx2
  dsimp only [p1BasisVec]
  rw [hx1, p1NodalPoly_one, hx2, hypervolWeight_apply, Fin.prod_univ_one]

/-- Membership of the hypervolume coordinate weight `x ↦ x₀` in `P1Submodule`. -/
theorem truncHypervolL2_xMax1_mem_P1Submodule :
    truncHypervolL2 xMax1 xMax1_nonneg ∈ P1Submodule := by
  rw [← p1BasisVec_one_eq_truncHypervolL2]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- Nodal points $(0, 1/2, 1)$ of the single-element $P_2$ Lagrange basis on $[0, 1]$. -/
def p2Node : Fin 3 → ℝ := ![0, 1 / 2, 1]
theorem p2Node_def : p2Node = ![0, 1 / 2, 1] := by rfl
@[simp, grind =] theorem p2Node_zero : p2Node 0 = 0 := by rfl
@[simp, grind =] theorem p2Node_one : p2Node 1 = 1 / 2 := by rfl
@[simp, grind =] theorem p2Node_two : p2Node 2 = 1 := by rfl

/-- Nodal $P_2$ Lagrange basis polynomials on $[0, 1]$:
$\psi_0(t) = (1 - t)(1 - 2t)$, $\psi_1(t) = 4t(1 - t)$, $\psi_2(t) = t(2t - 1)$. -/
def p2NodalPoly : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩ => fun t ↦ (1 - t) * (1 - 2 * t)
  | ⟨1, _⟩ => fun t ↦ 4 * t * (1 - t)
  | ⟨2, _⟩ => fun t ↦ t * (2 * t - 1)
@[simp, grind =] theorem p2NodalPoly_zero (t : ℝ) :
    p2NodalPoly 0 t = (1 - t) * (1 - 2 * t) := by rfl
@[simp, grind =] theorem p2NodalPoly_one (t : ℝ) : p2NodalPoly 1 t = 4 * t * (1 - t) := by rfl
@[simp, grind =] theorem p2NodalPoly_two (t : ℝ) : p2NodalPoly 2 t = t * (2 * t - 1) := by rfl

/-- Nodal Kronecker delta property $\psi_i(x_j) = \delta_{ij}$ for the $P_2$ basis. -/
theorem p2NodalPoly_node (i j : Fin 3) :
    p2NodalPoly i (p2Node j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num

private lemma continuous_p2NodalPoly (i : Fin 3) : Continuous (p2NodalPoly i) := by
  fin_cases i <;> dsimp [p2NodalPoly] <;> fun_prop

/-- $L^2((0, 1))$ embeddings of the nodal $P_2$ Lagrange basis functions. -/
def p2BasisVec (i : Fin 3) : TruncL2 xMax1 :=
  trunc1DLift (p2NodalPoly i) (continuous_p2NodalPoly i)

/-- Linear independence of the $P_2$ Lagrange basis vectors in $L^2((0, 1))$. -/
theorem linearIndependent_p2BasisVec : LinearIndependent ℝ p2BasisVec := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  let m0 := trunc1DLift (fun _ ↦ 1) continuous_const
  let m1 := trunc1DLift (fun t ↦ t) continuous_id
  let m2 := trunc1DLift (fun t ↦ t ^ 2) (continuous_pow 2)
  have h0 : inner ℝ (c 0 • p2BasisVec 0 + c 1 • p2BasisVec 1 + c 2 • p2BasisVec 2) m0 = 0 := by
    rw [hc, inner_zero_left]
  have h1 : inner ℝ (c 0 • p2BasisVec 0 + c 1 • p2BasisVec 1 + c 2 • p2BasisVec 2) m1 = 0 := by
    rw [hc, inner_zero_left]
  have h2 : inner ℝ (c 0 • p2BasisVec 0 + c 1 • p2BasisVec 1 + c 2 • p2BasisVec 2) m2 = 0 := by
    rw [hc, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, p2BasisVec, m0, m1, m2,
    inner_trunc1DLift] at h0 h1 h2
  rw [integral_unit_quartic_of_eq 1 (-3) 2 0 0 (fun t ↦ by simp only [p2NodalPoly_zero]; ring),
    integral_unit_quartic_of_eq 0 4 (-4) 0 0 (fun t ↦ by simp only [p2NodalPoly_one]; ring),
    integral_unit_quartic_of_eq 0 (-1) 2 0 0 (fun t ↦ by simp only [p2NodalPoly_two]; ring)] at h0
  rw [integral_unit_quartic_of_eq 0 1 (-3) 2 0 (fun t ↦ by simp only [p2NodalPoly_zero]; ring),
    integral_unit_quartic_of_eq 0 0 4 (-4) 0 (fun t ↦ by simp only [p2NodalPoly_one]; ring),
    integral_unit_quartic_of_eq 0 0 (-1) 2 0 (fun t ↦ by simp only [p2NodalPoly_two]; ring)] at h1
  rw [integral_unit_quartic_of_eq 0 0 1 (-3) 2 (fun t ↦ by simp only [p2NodalPoly_zero]; ring),
    integral_unit_quartic_of_eq 0 0 0 4 (-4) (fun t ↦ by simp only [p2NodalPoly_one]; ring),
    integral_unit_quartic_of_eq 0 0 0 (-1) 2 (fun t ↦ by simp only [p2NodalPoly_two]; ring)] at h2
  intro i; fin_cases i <;> (dsimp; linarith)

/-- Conforming $P_2((0, 1))$ submodule $\mathrm{span}\{\psi_0, \psi_1, \psi_2\} \subseteq
L^2((0, 1))$. -/
def P2Submodule : Submodule ℝ (TruncL2 xMax1) := Submodule.span ℝ (Set.range p2BasisVec)
theorem P2Submodule_def : P2Submodule = Submodule.span ℝ (Set.range p2BasisVec) := by rfl
instance instFiniteDimensionalP2Submodule : FiniteDimensional ℝ P2Submodule :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range p2BasisVec)

/-- Nodal `Module.Basis` for `P2Submodule`. -/
def P2Basis : Module.Basis (Fin 3) ℝ P2Submodule := Module.Basis.span linearIndependent_p2BasisVec
@[simp, grind =] theorem coe_P2Basis (i : Fin 3) : (P2Basis i : TruncL2 xMax1) = p2BasisVec i :=
  Module.Basis.coe_span_apply linearIndependent_p2BasisVec i

private lemma quadratic_mem_P2Submodule (a b c : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hEq : ∀ t, f t = a + b * t + c * t ^ 2) : trunc1DLift f hf ∈ P2Submodule := by
  let p0 := a; let p1 := a + b / 2 + c / 4; let p2 := a + b + c
  have hComb : trunc1DLift f hf = p0 • p2BasisVec 0 + p1 • p2BasisVec 1 + p2 • p2BasisVec 2 := by
    simp only [p2BasisVec, ← trunc1DLift_smul, ← trunc1DLift_add]
    exact trunc1DLift_eq_of_eq _ _ fun t ↦ by
      rw [hEq t]; simp only [p2NodalPoly_zero, p2NodalPoly_one, p2NodalPoly_two, p0, p1, p2]; ring
  rw [hComb]
  exact P2Submodule.add_mem
    (P2Submodule.add_mem (P2Submodule.smul_mem p0 (Submodule.subset_span ⟨0, rfl⟩))
      (P2Submodule.smul_mem p1 (Submodule.subset_span ⟨1, rfl⟩)))
    (P2Submodule.smul_mem p2 (Submodule.subset_span ⟨2, rfl⟩))

/-- Single-element partition `![0, 1]` of $[0, 1]$ matching
`FiniteElement.intervalLagrangeSubmodule`. -/
def unitMeshNode : Fin 2 → ℝ := ![0, 1]

theorem unitMeshNode_def : unitMeshNode = ![0, 1] := by rfl
theorem unitMeshNode_zero : unitMeshNode 0 = 0 := by rfl
theorem unitMeshNode_last : unitMeshNode (Fin.last 1) = 1 := by rfl

theorem unitMeshNode_strictMono : StrictMono unitMeshNode := by
  rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; norm_num [unitMeshNode]

private lemma memLp_continuousMap_Icc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MemLp (fun x : Euc[1] ↦ f (Set.projIcc 0 1 zero_le_one (x 0)))
      2 (truncMeasure xMax1) := by
  have hCont : Continuous (fun x : Euc[1] ↦ f (Set.projIcc 0 1 zero_le_one (x 0))) :=
    f.continuous.comp (continuous_projIcc.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f.continuous.continuousOn (s := Set.univ))
  exact MemLp.of_bound hCont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC _ (Set.mem_univ _))

/-- Canonical $L^2((0, 1))$ embedding of continuous functions on $[0, 1]$. -/
def unitIccContinuousToTruncL2 : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] TruncL2 xMax1 where
  toFun f := (memLp_continuousMap_Icc f).toLp
    (fun x : Euc[1] ↦ f (Set.projIcc 0 1 zero_le_one (x 0)))
  map_add' f g := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_continuousMap_Icc (f + g)),
      Lp.coeFn_add ((memLp_continuousMap_Icc f).toLp _) ((memLp_continuousMap_Icc g).toLp _),
      MemLp.coeFn_toLp (memLp_continuousMap_Icc f),
      MemLp.coeFn_toLp (memLp_continuousMap_Icc g)] with x hfg hadd hf hg
    simp only [ContinuousMap.add_apply, Pi.add_apply] at hfg hadd ⊢; rw [hfg, hadd, hf, hg]
  map_smul' c f := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_continuousMap_Icc (c • f)),
      Lp.coeFn_smul c ((memLp_continuousMap_Icc f).toLp _),
      MemLp.coeFn_toLp (memLp_continuousMap_Icc f)] with x hcf hsmul hf
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      hf] using hcf.trans (by rw [hsmul]; simp [hf])

private lemma coeFn_unitIccContinuousToTruncL2 (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (unitIccContinuousToTruncL2 f : Euc[1] → ℝ) =ᵐ[truncMeasure xMax1]
      fun x ↦ f (Set.projIcc 0 1 zero_le_one (x 0)) :=
  MemLp.coeFn_toLp (memLp_continuousMap_Icc f)

/-- Injectivity of `unitIccContinuousToTruncL2` on $C([0, 1], \mathbb{R})$. -/
theorem injective_unitIccContinuousToTruncL2 : Function.Injective unitIccContinuousToTruncL2 := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hNormSq : ‖unitIccContinuousToTruncL2 f‖ ^ 2 = 0 := by rw [hf, norm_zero]; ring
  rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hNormSq
  let g : ℝ → ℝ := fun t ↦ (f (Set.projIcc 0 1 zero_le_one t)) ^ 2
  have hIntEq : (∫ t in Ioo (0 : ℝ) 1, g t) = 0 := by
    have h0 : (∫ x, g (x 0) ∂truncMeasure xMax1) = 0 := by
      rw [← hNormSq]; refine integral_congr_ae ?_
      filter_upwards [coeFn_unitIccContinuousToTruncL2 f] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, g]; ring
    rwa [integral_truncMeasure_xMax1 g, intervalIntegral.integral_of_le (zero_le_one' ℝ),
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at h0
  have hgCont : Continuous g := (f.continuous.comp continuous_projIcc).pow 2
  have hgAe : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hgCont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hIntEq
  have hMeasZero : volume {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ g t ≠ 0} = 0 := by
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) {t | g t ≠ 0} = 0 := ae_iff.mp hgAe
    rwa [Measure.restrict_apply' isOpen_Ioo.measurableSet, inter_comm] at h1
  have hZeroIoo : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), f ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ = 0 := by
    intro t ht; by_contra hne
    have hPos : g t ≠ 0 := by
      dsimp only [g]
      rw [Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]; exact pow_ne_zero 2 hne
    have hOpen : IsOpen {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ g s ≠ 0} :=
      isOpen_Ioo.inter (isOpen_ne_fun hgCont continuous_const)
    exact (hOpen.measure_pos volume ⟨t, ht, hPos⟩).ne' hMeasZero
  ext t
  have hDense : Dense (Subtype.val ⁻¹' Ioo (0 : ℝ) 1 : Set (Set.Icc (0 : ℝ) 1)) := by
    intro ⟨s, hs⟩; rw [Metric.mem_closure_iff]; intro ε hε
    have hsCl : s ∈ closure (Ioo (0 : ℝ) 1) := (closure_Ioo (zero_ne_one' ℝ)).symm ▸ hs
    obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.mp hsCl ε hε
    exact ⟨⟨r, ⟨hr.1.le, hr.2.le⟩⟩, hr, by simpa [Subtype.dist_eq] using hd⟩
  have hSub : (Subtype.val ⁻¹' Ioo (0 : ℝ) 1 : Set (Set.Icc (0 : ℝ) 1)) ⊆ {x | f x = 0} :=
    fun ⟨s, _⟩ hs ↦ hZeroIoo s hs
  have hEqUniv := (isClosed_eq f.continuous continuous_const).closure_subset_iff.mpr hSub
  rw [hDense.closure_eq] at hEqUniv; exact hEqUniv (Set.mem_univ t)

private def p1Poly : Fin 2 → Polynomial ℝ := ![1 - Polynomial.X, Polynomial.X]
private def p2Poly : Fin 3 → Polynomial ℝ :=
  ![(1 - Polynomial.X) * (1 - 2 * Polynomial.X),
    4 * Polynomial.X * (1 - Polynomial.X), Polynomial.X * (2 * Polynomial.X - 1)]

private lemma eval_p1Poly (i : Fin 2) (t : ℝ) : (p1Poly i).eval t = p1NodalPoly i t := by
  fin_cases i <;> simp [p1Poly, p1NodalPoly]
private lemma natDegree_p1Poly_le (i : Fin 2) : (p1Poly i).natDegree ≤ 1 := by
  fin_cases i
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  · exact Polynomial.natDegree_X_le
private lemma eval_p2Poly (i : Fin 3) (t : ℝ) : (p2Poly i).eval t = p2NodalPoly i t := by
  fin_cases i <;> simp [p2Poly, p2NodalPoly]
private lemma natDegree_p2Poly_le (i : Fin 3) : (p2Poly i).natDegree ≤ 2 := by
  have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h4X : (4 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h1mX : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  have h1m2X : (1 - 2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h2X)
  have h2Xm1 : (2 * Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le h2X (by simp))
  fin_cases i
  · exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1mX h1m2X)
  · exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h4X h1mX)
  · exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add Polynomial.natDegree_X_le h2Xm1)

private lemma intervalLagrangeBasisFun_unit_eq {r : ℕ} (hr : 1 ≤ r)
    (pPoly : Fin (r * 1 + 1) → Polynomial ℝ) (hDeg : ∀ i, (pPoly i).natDegree ≤ r)
    (hNode : ∀ i j : Fin (r * 1 + 1),
      (pPoly i).eval (FiniteElement.refEquispacedNode r (Fin.cast (by omega) j)) =
        if i = j then 1 else 0)
    (i : Fin (r * 1 + 1)) (x : Set.Icc (0 : ℝ) 1) :
    FiniteElement.intervalLagrangeBasisFun (le_rfl : 1 ≤ 1) hr
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last i x =
        (pPoly i).eval x.1 := by
  have hMem := FiniteElement.intervalLagrangeBasisFun_mem (le_rfl : 1 ≤ 1) hr
    unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last i
  obtain ⟨p, hpDeg, hpEq⟩ := (FiniteElement.mem_intervalLagrangeSubmodule_iff.mp hMem) 0
  have hNodeEq : ∀ k : Fin 1, unitMeshNode k.castSucc = 0 ∧ unitMeshNode k.succ = 1 :=
    fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩
  have hGlob : ∀ j : Fin (r * 1 + 1),
      FiniteElement.globalIntervalNode (N := 1) hr unitMeshNode j =
        FiniteElement.refEquispacedNode r (Fin.cast (by omega) j) := by
    intro j; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
    · simp only [FiniteElement.globalIntervalNode_apply, hj, ↓reduceDIte,
        FiniteElement.refEquispacedNode_apply, Fin.val_cast]
      rw [(hNodeEq _).1, (hNodeEq _).2, zero_add, sub_zero, mul_one, Nat.mod_eq_of_lt (by omega)]
    · have hnlt : ¬ j.1 < r * 1 := by omega
      simp only [FiniteElement.globalIntervalNode_apply, hnlt, ↓reduceDIte,
        FiniteElement.refEquispacedNode_apply, Fin.val_cast]
      rw [unitMeshNode_last, show j.1 = r by omega]
      exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  have hNodes : ∀ j : Fin (r * 1 + 1),
      (p - pPoly i).eval (FiniteElement.refEquispacedNode r (Fin.cast (by omega) j)) = 0 := by
    intro j
    have hNodeVal := FiniteElement.intervalLagrangeBasisFun_node (le_rfl : 1 ≤ 1) hr
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last i j
    have hMemIcc := FiniteElement.globalIntervalNode_mem_Icc hr unitMeshNode_strictMono
      unitMeshNode_zero unitMeshNode_last j
    have hxSub : FiniteElement.globalIntervalNode hr unitMeshNode j ∈
        Icc (unitMeshNode (0 : Fin 1).castSucc) (unitMeshNode (0 : Fin 1).succ) := by
      simpa [unitMeshNode] using hMemIcc
    have hPEval : p.eval (FiniteElement.refEquispacedNode r (Fin.cast (by omega) j)) =
        if i = j then 1 else 0 := by
      rw [← hGlob j, ← hpEq ⟨_, hMemIcc⟩ hxSub, hNodeVal]
    rw [Polynomial.eval_sub, hPEval, hNode i j, sub_self]
  let pts : Finset ℝ :=
    Finset.univ.image fun j : Fin (r * 1 + 1) ↦
      FiniteElement.refEquispacedNode r (Fin.cast (by omega) j)
  have hInj : Function.Injective fun j : Fin (r * 1 + 1) ↦
      FiniteElement.refEquispacedNode r (Fin.cast (by omega) j) := fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val (FiniteElement.refEquispacedNode_injective r hab))
  have hCard : pts.card = r * 1 + 1 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hpSubZero : p - pPoly i = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - pPoly i) pts
      (fun t ht ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact hNodes j)
      (lt_of_le_of_lt ((p.natDegree_sub_le (pPoly i)).trans (max_le hpDeg (hDeg i))) (by omega))
  have hxSub : x.1 ∈ Icc (unitMeshNode (0 : Fin 1).castSucc) (unitMeshNode (0 : Fin 1).succ) := by
    simp [unitMeshNode]
  rw [hpEq x hxSub, sub_eq_zero.mp hpSubZero]

/-- Cardinal basis correspondence for $P_1((0, 1))$ via `FiniteElement.intervalLagrangeBasisFun`.
-/
theorem unitIccContinuousToTruncL2_intervalLagrangeBasisFun_one (i : Fin 2) :
    unitIccContinuousToTruncL2 (FiniteElement.intervalLagrangeBasisFun (le_rfl : 1 ≤ 1)
      (le_rfl : 1 ≤ 1) unitMeshNode unitMeshNode_strictMono
      unitMeshNode_zero unitMeshNode_last i) = p1BasisVec i := by
  have hNode : ∀ a b : Fin (1 * 1 + 1),
      (p1Poly a).eval (FiniteElement.refEquispacedNode 1 (Fin.cast (by omega) b)) =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [eval_p1Poly]; fin_cases a <;> fin_cases b <;> norm_num
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_truncDomain1, coeFn_unitIccContinuousToTruncL2 _,
    coeFn_trunc1DLift (p1NodalPoly i) (continuous_p1NodalPoly i)] with x hx hL hR
  have hxIcc : x 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨(mem_truncDomain1_iff.mp hx).1.le, (mem_truncDomain1_iff.mp hx).2.le⟩
  rw [p1BasisVec, hL, hR, intervalLagrangeBasisFun_unit_eq (le_rfl : 1 ≤ 1) p1Poly
    natDegree_p1Poly_le hNode, eval_p1Poly]
  congr 1; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hxIcc)

/-- Cardinal basis correspondence for $P_2((0, 1))$ via `FiniteElement.intervalLagrangeBasisFun`.
-/
theorem unitIccContinuousToTruncL2_intervalLagrangeBasisFun_two (i : Fin 3) :
    unitIccContinuousToTruncL2 (FiniteElement.intervalLagrangeBasisFun (le_rfl : 1 ≤ 1)
      (by decide : 1 ≤ 2) unitMeshNode unitMeshNode_strictMono
      unitMeshNode_zero unitMeshNode_last i) = p2BasisVec i := by
  have hNode : ∀ a b : Fin (2 * 1 + 1),
      (p2Poly a).eval (FiniteElement.refEquispacedNode 2 (Fin.cast (by omega) b)) =
        if a = b then 1 else 0 := fun a b ↦ by
    rw [eval_p2Poly]; fin_cases a <;> fin_cases b <;> norm_num
  refine Lp.ext_iff.mpr ?_
  filter_upwards [ae_truncDomain1, coeFn_unitIccContinuousToTruncL2 _,
    coeFn_trunc1DLift (p2NodalPoly i) (continuous_p2NodalPoly i)] with x hx hL hR
  have hxIcc : x 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨(mem_truncDomain1_iff.mp hx).1.le, (mem_truncDomain1_iff.mp hx).2.le⟩
  rw [p2BasisVec, hL, hR, intervalLagrangeBasisFun_unit_eq (by decide : 1 ≤ 2) p2Poly
    natDegree_p2Poly_le hNode, eval_p2Poly]
  congr 1; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hxIcc)

/-- `P1Submodule` is the $L^2((0, 1))$ image of `FiniteElement.intervalLagrangeSubmodule`. -/
theorem map_intervalLagrangeSubmodule_one :
    Submodule.map unitIccContinuousToTruncL2
      (FiniteElement.intervalLagrangeSubmodule 0 1 unitMeshNode 1) = P1Submodule := by
  rw [← FiniteElement.span_intervalLagrangeBasisFun (le_rfl : 1 ≤ 1) (le_rfl : 1 ≤ 1)
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last,
    Submodule.map_span, ← Set.range_comp, P1Submodule_def]
  congr 1; ext v; simp [unitIccContinuousToTruncL2_intervalLagrangeBasisFun_one]

/-- `P2Submodule` is the $L^2((0, 1))$ image of `FiniteElement.intervalLagrangeSubmodule`. -/
theorem map_intervalLagrangeSubmodule_two :
    Submodule.map unitIccContinuousToTruncL2
      (FiniteElement.intervalLagrangeSubmodule 0 1 unitMeshNode 2) = P2Submodule := by
  rw [← FiniteElement.span_intervalLagrangeBasisFun (le_rfl : 1 ≤ 1) (by decide : 1 ≤ 2)
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last,
    Submodule.map_span, ← Set.range_comp, P2Submodule_def]
  congr 1; ext v; simp [unitIccContinuousToTruncL2_intervalLagrangeBasisFun_two]

/-- Exact dimension $\dim_{\mathbb{R}} P_1((0, 1)) = 2$ via
`FiniteElement.finrank_intervalLagrangeSubmodule`. -/
theorem finrank_P1Submodule : Module.finrank ℝ P1Submodule = 2 := by
  rw [← map_intervalLagrangeSubmodule_one,
    ← (Submodule.equivMapOfInjective unitIccContinuousToTruncL2
      injective_unitIccContinuousToTruncL2 _).finrank_eq,
    FiniteElement.finrank_intervalLagrangeSubmodule (le_rfl : 1 ≤ 1) (le_rfl : 1 ≤ 1)
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last]

/-- Exact dimension $\dim_{\mathbb{R}} P_2((0, 1)) = 3$ via
`FiniteElement.finrank_intervalLagrangeSubmodule`. -/
theorem finrank_P2Submodule : Module.finrank ℝ P2Submodule = 3 := by
  rw [← map_intervalLagrangeSubmodule_two,
    ← (Submodule.equivMapOfInjective unitIccContinuousToTruncL2
      injective_unitIccContinuousToTruncL2 _).finrank_eq,
    FiniteElement.finrank_intervalLagrangeSubmodule (le_rfl : 1 ≤ 1) (by decide : 1 ≤ 2)
      unitMeshNode unitMeshNode_strictMono unitMeshNode_zero unitMeshNode_last]

/-! ### 2. Counterexample 1: Off-Diagonal Cross Terms in the Semidiscrete Bilinear Expansion -/

/-- Constant collision kernel $\Gamma(x, y) = 1$ on $\mathbb{R}^1$. -/
def ce1Gamma : Euc[1] → Euc[1] → ℝ := fun _ _ ↦ 1
theorem ce1Gamma_def : ce1Gamma = fun _ _ : Euc[1] ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem ce1Gamma_apply (x y : Euc[1]) : ce1Gamma x y = 1 := by rfl

/-- Linear breakage kernel $\beta(x, y, z) = 6 \max(0, y_0 - x_0)$ on $\mathbb{R}^1$. -/
def ce1Beta : Euc[1] → Euc[1] → Euc[1] → ℝ := fun x y _ ↦ 6 * max 0 (y 0 - x 0)
theorem ce1Beta_def : ce1Beta = fun x y _ : Euc[1] ↦ 6 * max 0 (y 0 - x 0) := by rfl
@[simp, grind =] theorem ce1Beta_apply (x y z : Euc[1]) :
    ce1Beta x y z = 6 * max 0 (y 0 - x 0) := by rfl

/-- Uniform $P_1$ nodal coefficient vector $\boldsymbol{\alpha} = (1, 1)^\top$. -/
def ce1Alpha : Fin 2 → ℝ := ![1, 1]
theorem ce1Alpha_def : ce1Alpha = ![1, 1] := by rfl
@[simp, grind =] theorem ce1Alpha_zero : ce1Alpha 0 = 1 := by rfl
@[simp, grind =] theorem ce1Alpha_one : ce1Alpha 1 = 1 := by rfl

theorem isSymmetricCollisionKernel_ce1Gamma (S : Set Euc[1]) :
    IsSymmetricCollisionKernel S ce1Gamma := by
  rw [isSymmetricCollisionKernel_iff]; intro _ _ _ _; simp

theorem isBoundedCollisionKernel_ce1Gamma : IsBoundedCollisionKernel xMax1 ce1Gamma 1 := by
  rw [isBoundedCollisionKernel_iff]
  exact ⟨zero_le_one, continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩

private lemma hasNoOversizeFragments_scaled_ramp (c : ℝ) :
    HasNoOversizeFragments (truncDomain xMax1) (fun x y _ : Euc[1] ↦ c * max 0 (y 0 - x 0)) := by
  rw [hasNoOversizeFragments_iff]
  intro x _ y _ _ _ ⟨i, hlt⟩
  rw [Fin.eq_zero i] at hlt
  rw [max_eq_left (by linarith), mul_zero]

private lemma isBoundedBreakageKernel_scaled_ramp {c : ℝ} (hc : 0 ≤ c) :
    IsBoundedBreakageKernel xMax1 (fun x y _ : Euc[1] ↦ c * max 0 (y 0 - x 0)) c := by
  rw [isBoundedBreakageKernel_iff]
  have hCont : Continuous (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      c * max 0 ((EuclideanSpace.proj (0 : Fin 1)) p.2.1 -
        (EuclideanSpace.proj (0 : Fin 1)) p.1)) := by fun_prop
  refine ⟨hc, hCont.continuousOn, fun x hx y hy _ _ ↦ ?_⟩
  have hx0 := mem_truncDomain1_iff.mp hx
  have hy0 := mem_truncDomain1_iff.mp hy
  refine ⟨mul_nonneg hc (le_max_left 0 _), ?_⟩
  have hle1 : max 0 (y 0 - x 0) ≤ 1 := max_le zero_le_one (by linarith)
  nlinarith

theorem hasNoOversizeFragments_ce1Beta : HasNoOversizeFragments (truncDomain xMax1) ce1Beta :=
  hasNoOversizeFragments_scaled_ramp 6

theorem isBoundedBreakageKernel_ce1Beta : IsBoundedBreakageKernel xMax1 ce1Beta 6 :=
  isBoundedBreakageKernel_scaled_ramp (by norm_num)

/-- Expanding $\boldsymbol{\alpha} = (1, 1)^\top$ in `P1Basis` yields the constant $1$. -/
theorem expandCoeffs_ce1Alpha :
    expandCoeffs P1Submodule P1Basis ce1Alpha = truncConstOneL2 xMax1 := by
  rw [expandCoeffs_apply, Fin.sum_univ_two, ce1Alpha_zero, ce1Alpha_one, one_smul, one_smul,
    coe_P1Basis, coe_P1Basis, p1BasisVec_add_eq_const_one]

/-- Full bilinear aggregation loss $\mathcal{A}(u_h, u_h; \varphi_0) = 1/2$ for $u_h \equiv 1$. -/
theorem ce1_aggForm_full_eq_half :
    aggForm xMax1 ce1Gamma (expandCoeffs P1Submodule P1Basis ce1Alpha)
      (expandCoeffs P1Submodule P1Basis ce1Alpha) (P1Basis 0) = 1 / 2 := by
  rw [expandCoeffs_ce1Alpha, coe_P1Basis, ← trunc1DLift_const_one, p1BasisVec, ce1Gamma_def,
    aggForm_trunc1DLift (fun _ _ ↦ 1)]
  rw [integral_unit_quartic_of_eq 1 (-1) 0 0 0 fun x ↦ by
    rw [integral_unit_quartic_of_eq 1 0 0 0 0 (fun _ ↦ by ring), p1NodalPoly_zero]; ring]
  norm_num

/-- Diagonal Hadamard-square aggregation sum $\sum_{i=0}^1 \alpha_i^2 A_{i,0} = 1/4 \ne 1/2$. -/
theorem ce1_aggDiagMatrix_sum_eq_quarter :
    (∑ i : Fin 2, hadamardSq ce1Alpha i *
      aggDiagMatrix xMax1 ce1Gamma P1Submodule P1Basis i 0) = 1 / 4 := by
  rw [Fin.sum_univ_two]
  simp only [hadamardSq_apply, ce1Alpha_zero, ce1Alpha_one, aggDiagMatrix_apply, coe_P1Basis,
    p1BasisVec, ce1Gamma_def, aggForm_trunc1DLift (fun _ _ ↦ 1)]
  rw [integral_unit_quartic_of_eq (1 / 2) (-1) (1 / 2) 0 0 fun x ↦ by
      rw [integral_unit_quartic_of_eq 1 (-1) 0 0 0
        (fun y ↦ by simp only [p1NodalPoly_zero]; ring), p1NodalPoly_zero]; ring,
    integral_unit_quartic_of_eq 0 (1 / 2) (-1 / 2) 0 0 fun x ↦ by
      rw [integral_unit_quartic_of_eq 0 1 0 0 0
        (fun y ↦ by simp only [p1NodalPoly_one]; ring), p1NodalPoly_zero, p1NodalPoly_one]; ring]
  norm_num

private lemma ce1_breakForm_full_eq_three_quarters :
    breakForm xMax1 ce1Beta ce1Gamma (expandCoeffs P1Submodule P1Basis ce1Alpha)
      (expandCoeffs P1Submodule P1Basis ce1Alpha) (P1Basis 0) = 3 / 4 := by
  rw [expandCoeffs_ce1Alpha, coe_P1Basis, ← trunc1DLift_const_one, p1BasisVec,
    show ce1Beta = fun x y z : Euc[1] ↦ 6 * max 0 (y 0 - x 0) from rfl, ce1Gamma_def,
    breakForm_trunc1DLift (fun x y _ ↦ 6 * max 0 (y - x)) (fun _ _ ↦ 1)]
  rw [integral_Ioc_quartic_of_eq zero_le_one 3 (-9) 9 (-3) 0]
  · norm_num
  · intro x hx
    rw [p1NodalPoly_zero, integral_Ioc_quartic_of_eq hx.2 (-6 * x) 6 0 0 0]
    · ring
    · intro y hy
      rw [integral_unit_quartic_of_eq (6 * max 0 (y - x)) 0 0 0 0 (fun _ ↦ by ring),
        max_eq_right (by linarith [hy.1])]
      ring

private lemma ce1_breakDiagMatrix_sum_eq_three_eighths :
    (∑ i : Fin 2, hadamardSq ce1Alpha i *
      breakDiagMatrix xMax1 ce1Beta ce1Gamma P1Submodule P1Basis i 0) = 3 / 8 := by
  rw [Fin.sum_univ_two]
  simp only [hadamardSq_apply, ce1Alpha_zero, ce1Alpha_one, breakDiagMatrix_apply, coe_P1Basis,
    p1BasisVec, show ce1Beta = fun x y z : Euc[1] ↦ 6 * max 0 (y 0 - x 0) from rfl, ce1Gamma_def,
    breakForm_trunc1DLift (fun x y _ ↦ 6 * max 0 (y - x)) (fun _ _ ↦ 1)]
  have hB0 : (∫ x in (0 : ℝ)..1, p1NodalPoly 0 x *
      (∫ y in x..1, ∫ z in (0 : ℝ)..1,
        6 * max 0 (y - x) * 1 * p1NodalPoly 0 y * p1NodalPoly 0 z)) = 1 / 10 := by
    rw [integral_Ioc_quartic_of_eq zero_le_one (1 / 2) (-2) 3 (-2) (1 / 2)]
    · norm_num
    · intro x hx
      rw [p1NodalPoly_zero, integral_Ioc_quartic_of_eq hx.2 (-3 * x) (3 + 3 * x) (-3) 0 0]
      · ring
      · intro y hy
        rw [integral_unit_quartic_of_eq (6 * max 0 (y - x) * (1 - y))
            (-6 * max 0 (y - x) * (1 - y)) 0 0 0
            (fun z ↦ by simp only [p1NodalPoly_zero]; ring),
          max_eq_right (by linarith [hy.1])]
        ring
  have hB1 : (∫ x in (0 : ℝ)..1, p1NodalPoly 0 x *
      (∫ y in x..1, ∫ z in (0 : ℝ)..1,
        6 * max 0 (y - x) * 1 * p1NodalPoly 1 y * p1NodalPoly 1 z)) = 11 / 40 := by
    rw [integral_Ioc_quartic_of_eq zero_le_one 1 (-5 / 2) (3 / 2) (1 / 2) (-1 / 2)]
    · norm_num
    · intro x hx
      rw [p1NodalPoly_zero, integral_Ioc_quartic_of_eq hx.2 0 (-3 * x) 3 0 0]
      · ring
      · intro y hy
        rw [integral_unit_quartic_of_eq 0 (6 * max 0 (y - x) * y) 0 0 0
            (fun z ↦ by simp only [p1NodalPoly_one]; ring),
          max_eq_right (by linarith [hy.1])]
        ring
  rw [hB0, hB1]; norm_num

/-- For $\boldsymbol{\alpha} = (1, 1)^\top \in \mathbb{R}^2$, the full quadratic Galerkin vector
`semidiscreteQuadRHS` ($= 1/4$ at index $0$) differs from the diagonal Hadamard-square vector
$(\mathbf{B} - \mathbf{A})^\top \boldsymbol{\alpha}^{\odot 2}$ ($= 1/8$ at index $0$). -/
theorem ce1_semidiscreteQuadRHS_ne_hadamardSq :
    semidiscreteQuadRHS xMax1 ce1Beta ce1Gamma P1Submodule P1Basis ce1Alpha ≠
      (breakDiagMatrix xMax1 ce1Beta ce1Gamma P1Submodule P1Basis -
        aggDiagMatrix xMax1 ce1Gamma P1Submodule P1Basis)ᵀ *ᵥ hadamardSq ce1Alpha := by
  intro hEq
  have hAt0 := congr_fun hEq 0
  have hLHS : semidiscreteQuadRHS xMax1 ce1Beta ce1Gamma P1Submodule P1Basis ce1Alpha 0 =
      1 / 4 := by
    have hB := breakForm_expandCoeffs isBoundedBreakageKernel_ce1Beta
      isBoundedCollisionKernel_ce1Gamma P1Submodule P1Basis ce1Alpha ce1Alpha (P1Basis 0)
    have hA := aggForm_expandCoeffs isBoundedCollisionKernel_ce1Gamma
      P1Submodule P1Basis ce1Alpha ce1Alpha (P1Basis 0)
    rw [ce1_breakForm_full_eq_three_quarters] at hB
    rw [ce1_aggForm_full_eq_half] at hA
    rw [semidiscreteQuadRHS_apply]
    have hSub : (∑ i : Fin 2, ∑ k : Fin 2,
          (breakTensor xMax1 ce1Beta ce1Gamma P1Submodule P1Basis i k 0 -
            aggTensor xMax1 ce1Gamma P1Submodule P1Basis i k 0) * ce1Alpha i * ce1Alpha k) =
        (∑ i : Fin 2, ∑ k : Fin 2,
          breakForm xMax1 ce1Beta ce1Gamma (P1Basis i) (P1Basis k) (P1Basis 0) *
            ce1Alpha i * ce1Alpha k) -
        (∑ i : Fin 2, ∑ k : Fin 2,
          aggForm xMax1 ce1Gamma (P1Basis i) (P1Basis k) (P1Basis 0) *
            ce1Alpha i * ce1Alpha k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [breakTensor_apply, aggTensor_apply]; ring
    rw [hSub, ← hB, ← hA]; norm_num
  have hRHS : (((breakDiagMatrix xMax1 ce1Beta ce1Gamma P1Submodule P1Basis -
      aggDiagMatrix xMax1 ce1Gamma P1Submodule P1Basis)ᵀ *ᵥ hadamardSq ce1Alpha) 0) =
      1 / 8 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply]
    have hSplit : (∑ i : Fin 2, (breakDiagMatrix xMax1 ce1Beta ce1Gamma P1Submodule P1Basis i 0 -
          aggDiagMatrix xMax1 ce1Gamma P1Submodule P1Basis i 0) * hadamardSq ce1Alpha i) =
        (∑ i : Fin 2, hadamardSq ce1Alpha i *
          breakDiagMatrix xMax1 ce1Beta ce1Gamma P1Submodule P1Basis i 0) -
        (∑ i : Fin 2, hadamardSq ce1Alpha i *
          aggDiagMatrix xMax1 ce1Gamma P1Submodule P1Basis i 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hSplit, ce1_breakDiagMatrix_sum_eq_three_eighths, ce1_aggDiagMatrix_sum_eq_quarter]
    norm_num
  linarith

/-! ### 3. Counterexample 2: Quadratic Basis Sign Change and Sign-Changing Zeroth-Moment Rate -/

/-- Part (a): the degree-$2$ nodal Lagrange basis polynomial $\psi_0(\xi) = (1 - \xi)(1 - 2\xi)$
satisfies $\psi_0(0) = 1$, $\psi_0(1/2) = 0$, $\psi_0(1) = 0$, and $\psi_0(3/4) = -1/8 < 0$. -/
theorem p2NodalPoly_zero_sign_change :
    p2NodalPoly 0 0 = 1 ∧ p2NodalPoly 0 (1 / 2) = 0 ∧ p2NodalPoly 0 1 = 0 ∧
      p2NodalPoly 0 (3 / 4) = -1 / 8 ∧ p2NodalPoly 0 (3 / 4) < 0 := by
  simp only [p2NodalPoly_zero]; norm_num

/-- Binary uniform breakage kernel $\beta(x, y, z) = 2 / y_0$ for $0 < x_0 \le y_0$, and $0$
otherwise. -/
def ce2Beta : Euc[1] → Euc[1] → Euc[1] → ℝ :=
  fun x y _ ↦ if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0

theorem ce2Beta_def :
    ce2Beta = fun x y _ : Euc[1] ↦ if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0 := by rfl

@[simp, grind =] theorem ce2Beta_apply (x y z : Euc[1]) :
    ce2Beta x y z = if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0 := by rfl

/-- Collision kernel $\Gamma(y, z) = y_0 z_0 (y_0 - z_0)^2$. -/
def ce2Gamma : Euc[1] → Euc[1] → ℝ :=
  fun y z ↦ y 0 * z 0 * (y 0 - z 0) ^ 2

theorem ce2Gamma_def :
    ce2Gamma = fun y z : Euc[1] ↦ y 0 * z 0 * (y 0 - z 0) ^ 2 := by rfl

@[simp, grind =] theorem ce2Gamma_apply (y z : Euc[1]) :
    ce2Gamma y z = y 0 * z 0 * (y 0 - z 0) ^ 2 := by rfl

theorem isSymmetricCollisionKernel_ce2Gamma :
    IsSymmetricCollisionKernel (posOrthant 1) ce2Gamma := by
  rw [isSymmetricCollisionKernel_iff]
  intro y hy z hz
  refine ⟨by simp only [ce2Gamma_apply]; ring, ?_⟩
  simp only [ce2Gamma_apply]
  exact mul_nonneg
    (mul_nonneg (mem_posOrthant_iff.mp hy 0).le (mem_posOrthant_iff.mp hz 0).le) (sq_nonneg _)

theorem isSymmetricCollisionKernel_ce2Gamma_truncDomain (xMax : Fin 1 → ℝ) :
    IsSymmetricCollisionKernel (truncDomain xMax) ce2Gamma := by
  rw [isSymmetricCollisionKernel_iff]
  exact fun y hy z hz ↦ (isSymmetricCollisionKernel_iff.mp isSymmetricCollisionKernel_ce2Gamma)
    y (truncDomain_subset_posOrthant xMax hy) z (truncDomain_subset_posOrthant xMax hz)

theorem isBoundedCollisionKernel_ce2Gamma : IsBoundedCollisionKernel xMax1 ce2Gamma 1 := by
  rw [isBoundedCollisionKernel_iff]
  have hCont : Continuous (Function.uncurry ce2Gamma) := by
    have hEq : Function.uncurry ce2Gamma = fun p : Euc[1] × Euc[1] ↦
        (EuclideanSpace.proj (0 : Fin 1)) p.1 * (EuclideanSpace.proj (0 : Fin 1)) p.2 *
          ((EuclideanSpace.proj (0 : Fin 1)) p.1 -
            (EuclideanSpace.proj (0 : Fin 1)) p.2) ^ 2 := by
      ext ⟨y, z⟩; rfl
    rw [hEq]; fun_prop
  refine ⟨zero_le_one, hCont.continuousOn, fun y hy z hz ↦ ?_⟩
  rw [ce2Gamma_apply]
  have hy0 := mem_truncDomain1_iff.mp hy
  have hz0 := mem_truncDomain1_iff.mp hz
  refine ⟨mul_nonneg (mul_nonneg hy0.1.le hz0.1.le) (sq_nonneg _), ?_⟩
  have hDiff : (y 0 - z 0) ^ 2 ≤ 1 := by nlinarith
  have hProd : y 0 * z 0 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (y 0 - z 0)]

theorem hasNoOversizeFragments_ce2Beta : HasNoOversizeFragments (truncDomain xMax1) ce2Beta := by
  rw [hasNoOversizeFragments_iff]
  intro x _ y _ z _ ⟨i, hlt⟩
  rw [Fin.eq_zero i] at hlt
  rw [ce2Beta_apply]
  split_ifs with h
  · linarith [h.2]
  · rfl

theorem hasFragmentMultiplicity_ce2Beta :
    HasFragmentMultiplicity (truncDomain xMax1) ce2Beta (fun _ _ ↦ 2) := by
  rw [hasFragmentMultiplicity_iff]
  intro y hy z _
  have hy0 := (mem_truncDomain1_iff.mp hy).1
  have hEqOn : EqOn (fun x : Euc[1] ↦ ce2Beta x y z) (fun _ ↦ 2 / y 0) (lowerBox y) := by
    intro x hx; dsimp only
    have hx0 := mem_lowerBox_iff.mp hx 0
    simp [ce2Beta_apply, hx0]
  have hIntConst : IntegrableOn (fun _ : Euc[1] ↦ 2 / y 0) (lowerBox y) :=
    integrableOn_lowerBox_euc1_of_continuous y (f := fun _ ↦ 2 / y 0) continuous_const
  refine ⟨hIntConst.congr_fun hEqOn.symm (measurableSet_lowerBox y), ?_, le_rfl⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEqOn,
    integral_lowerBox_euc1 hy0.le (fun _ ↦ 2 / y 0),
    integral_Ioc_quartic_of_eq hy0.le (2 / y 0) 0 0 0 0 (fun _ _ ↦ by ring)]
  field_simp [hy0.ne']; ring

theorem conservesFragmentHypervolume_ce2Beta :
    ConservesFragmentHypervolume (truncDomain xMax1) ce2Beta := by
  rw [conservesFragmentHypervolume_iff]
  intro y hy z _
  have hy0 := (mem_truncDomain1_iff.mp hy).1
  have hEqOn : EqOn (fun x : Euc[1] ↦ hypervolWeight x * ce2Beta x y z)
      (fun x : Euc[1] ↦ x 0 * (2 / y 0)) (lowerBox y) := by
    intro x hx; dsimp only
    have hx0 := mem_lowerBox_iff.mp hx 0
    simp [hypervolWeight_apply, ce2Beta_apply, hx0]
  have hIntLin : IntegrableOn (fun x : Euc[1] ↦ x 0 * (2 / y 0)) (lowerBox y) :=
    integrableOn_lowerBox_euc1_of_continuous y (f := fun t ↦ t * (2 / y 0)) (by fun_prop)
  refine ⟨hIntLin.congr_fun hEqOn.symm (measurableSet_lowerBox y), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEqOn,
    integral_lowerBox_euc1 hy0.le (fun t ↦ t * (2 / y 0)),
    integral_Ioc_quartic_of_eq hy0.le 0 (2 / y 0) 0 0 0 (fun _ _ ↦ by ring)]
  simp only [hypervolWeight_apply, Fin.prod_univ_one]
  field_simp [hy0.ne']; ring

theorem isBoundedCombinedKernel_ce2 : IsBoundedCombinedKernel xMax1 ce2Beta ce2Gamma 2 := by
  rw [isBoundedCombinedKernel_iff]
  have hp0 : Measurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦ p.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_fst
  have hp1 : Measurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦ p.2.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦ p.2.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
      (measurable_snd.comp measurable_snd)
  have hMeasSet : MeasurableSet {p : Euc[1] × Euc[1] × Euc[1] | 0 < p.1 0 ∧ p.1 0 ≤ p.2.1 0} :=
    (measurableSet_lt measurable_const hp0).inter (measurableSet_le hp0 hp1)
  have hMeas : Measurable (fun p : Euc[1] × Euc[1] × Euc[1] ↦
      ce2Beta p.1 p.2.1 p.2.2 * ce2Gamma p.2.1 p.2.2) :=
    (Measurable.ite hMeasSet (measurable_const.div hp1) measurable_const).mul
      ((hp1.mul hp2).mul ((hp1.sub hp2).pow_const 2))
  refine ⟨by norm_num, hMeas.aestronglyMeasurable, fun x _ y hy z hz ↦ ?_⟩
  have hy0 := mem_truncDomain1_iff.mp hy
  have hz0 := mem_truncDomain1_iff.mp hz
  rw [ce2Beta_apply, ce2Gamma_apply]
  split_ifs with hxy
  · have hEq : 2 / y 0 * (y 0 * z 0 * (y 0 - z 0) ^ 2) = 2 * z 0 * (y 0 - z 0) ^ 2 := by
      field_simp [hy0.1.ne']
    rw [hEq, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz0.1.le) (sq_nonneg _))]
    have hDiff : (y 0 - z 0) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (y 0 - z 0)]
  · simp

/-- Sign-changing $P_1((0, 1))$ function $u_h(x) = \varphi_0(x) - \varphi_1(x) = 1 - 2x_0$. -/
def ce2SignChangingUh : TruncL2 xMax1 := p1BasisVec 0 - p1BasisVec 1
theorem ce2SignChangingUh_def : ce2SignChangingUh = p1BasisVec 0 - p1BasisVec 1 := by rfl

theorem ce2SignChangingUh_mem_P1Submodule : ce2SignChangingUh ∈ P1Submodule :=
  P1Submodule.sub_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)

theorem coeFn_ce2SignChangingUh :
    (ce2SignChangingUh : Euc[1] → ℝ) =ᵐ[truncMeasure xMax1] fun x ↦ 1 - 2 * x 0 := by
  filter_upwards [Lp.coeFn_sub (p1BasisVec 0) (p1BasisVec 1),
    coeFn_trunc1DLift (p1NodalPoly 0) (continuous_p1NodalPoly 0),
    coeFn_trunc1DLift (p1NodalPoly 1) (continuous_p1NodalPoly 1)] with x hsub h0 h1
  rw [ce2SignChangingUh_def, hsub, Pi.sub_apply, p1BasisVec, p1BasisVec, h0, h1,
    p1NodalPoly_zero, p1NodalPoly_one]; ring

/-- Part (b): on $V_h = P_1((0, 1))$ (with $1 \in V_h$), the sign-changing function
$u_h(x) = 1 - 2x_0 \in V_h$ produces the exact negative net zeroth-moment rate
$\mathcal{B}(u_h, u_h; 1) - \mathcal{A}(u_h, u_h; 1) = -1/180$. -/
theorem ce2_numberMoment_rate_eq :
    breakForm xMax1 ce2Beta ce2Gamma ce2SignChangingUh ce2SignChangingUh (truncConstOneL2 xMax1) -
      aggForm xMax1 ce2Gamma ce2SignChangingUh ce2SignChangingUh (truncConstOneL2 xMax1) =
      -1 / 180 := by
  rw [breakForm_sub_aggForm_truncConstOneL2 isBoundedCollisionKernel_ce2Gamma
    isBoundedCombinedKernel_ce2 hasFragmentMultiplicity_ce2Beta]
  have hInner : ∀ z ∈ truncDomain xMax1,
      (∫ y, ((2 : ℝ) - 1) * ce2Gamma y z * (ce2SignChangingUh : Euc[1] → ℝ) y *
        (ce2SignChangingUh : Euc[1] → ℝ) z ∂truncMeasure xMax1) =
        ((-3 / 20) * z 0 + (1 / 3) * (z 0) ^ 2 + (-1 / 6) * (z 0) ^ 3) *
          (ce2SignChangingUh : Euc[1] → ℝ) z := by
    intro z _
    have hCongrY : (fun y : Euc[1] ↦ ((2 : ℝ) - 1) * ce2Gamma y z *
          (ce2SignChangingUh : Euc[1] → ℝ) y * (ce2SignChangingUh : Euc[1] → ℝ) z) =ᵐ[
          truncMeasure xMax1]
        fun y : Euc[1] ↦ (y 0 * z 0 * (y 0 - z 0) ^ 2 * (1 - 2 * y 0)) *
          (ce2SignChangingUh : Euc[1] → ℝ) z := by
      filter_upwards [ae_truncDomain1, coeFn_ce2SignChangingUh] with y _ huy
      rw [ce2Gamma_apply, huy]; ring
    rw [integral_congr_ae hCongrY, integral_mul_const,
      integral_truncMeasure_xMax1 (fun y ↦ y * z 0 * (y - z 0) ^ 2 * (1 - 2 * y)),
      integral_unit_quartic_of_eq 0 ((z 0) ^ 3) (-2 * (z 0) ^ 2 - 2 * (z 0) ^ 3)
        (z 0 + 4 * (z 0) ^ 2) (-2 * z 0) (fun _ ↦ by ring)]
    ring
  have hCongrZ : (fun z : Euc[1] ↦ ∫ y, ((2 : ℝ) - 1) * ce2Gamma y z *
        (ce2SignChangingUh : Euc[1] → ℝ) y * (ce2SignChangingUh : Euc[1] → ℝ) z
        ∂truncMeasure xMax1) =ᵐ[truncMeasure xMax1]
      fun z : Euc[1] ↦
        ((-3 / 20) * z 0 + (1 / 3) * (z 0) ^ 2 + (-1 / 6) * (z 0) ^ 3) * (1 - 2 * z 0) := by
    filter_upwards [ae_truncDomain1, coeFn_ce2SignChangingUh] with z hz huz
    rw [hInner z hz, huz]
  rw [integral_congr_ae hCongrZ, integral_truncMeasure_xMax1
      (fun z ↦ ((-3 / 20) * z + (1 / 3) * z ^ 2 + (-1 / 6) * z ^ 3) * (1 - 2 * z)),
    integral_unit_quartic_of_eq 0 (-3 / 20) (19 / 30) (-5 / 6) (1 / 3) (fun _ ↦ by ring)]
  norm_num

/-- Strict negativity $\mathcal{B}(u_h, u_h; 1) - \mathcal{A}(u_h, u_h; 1) < 0$ for the
sign-changing state `ce2SignChangingUh`. -/
theorem ce2_numberMoment_rate_neg :
    breakForm xMax1 ce2Beta ce2Gamma ce2SignChangingUh ce2SignChangingUh (truncConstOneL2 xMax1) -
      aggForm xMax1 ce2Gamma ce2SignChangingUh ce2SignChangingUh (truncConstOneL2 xMax1) < 0 := by
  rw [ce2_numberMoment_rate_eq]; norm_num

/-! ### 4. Counterexample 3: Amplitude Dependence of Step-1 BDF2 Stability (Lemma 4.1) -/

/-- Linear breakage kernel $\beta(x, y, z) = 12 \max(0, y_0 - x_0)$ with bound $b_0 = 12$. -/
def ce3Beta : Euc[1] → Euc[1] → Euc[1] → ℝ := fun x y _ ↦ 12 * max 0 (y 0 - x 0)
theorem ce3Beta_def : ce3Beta = fun x y _ : Euc[1] ↦ 12 * max 0 (y 0 - x 0) := by rfl
@[simp, grind =] theorem ce3Beta_apply (x y z : Euc[1]) :
    ce3Beta x y z = 12 * max 0 (y 0 - x 0) := by rfl

theorem hasNoOversizeFragments_ce3Beta : HasNoOversizeFragments (truncDomain xMax1) ce3Beta :=
  hasNoOversizeFragments_scaled_ramp 12

theorem isBoundedBreakageKernel_ce3Beta : IsBoundedBreakageKernel xMax1 ce3Beta 12 :=
  isBoundedBreakageKernel_scaled_ramp (by norm_num)

theorem ce3_stabilityConst_eq : stabilityConst xMax1 1 12 = 13 := by
  rw [stabilityConst_xMax1]; norm_num

/-- Step size $\tau = 1/1000$ satisfying $0 < \tau < \frac{1}{4 K}$ for $K = 13$. -/
def ce3Tau : ℝ := 1 / 1000
theorem ce3Tau_def : ce3Tau = 1 / 1000 := by rfl
theorem ce3Tau_pos : 0 < ce3Tau := by norm_num [ce3Tau]

theorem ce3Tau_lt_quarter_inv : ce3Tau < 1 / (4 * stabilityConst xMax1 1 12) := by
  rw [ce3_stabilityConst_eq, ce3Tau_def]; norm_num

/-- Amplitude $M = 5000 / 21$ chosen so that $\tau M = 5 / 21$. -/
def ce3Amp : ℝ := 5000 / 21
theorem ce3Amp_def : ce3Amp = 5000 / 21 := by rfl

/-- Constant step-$1$ iterate $U_1(x) \equiv M$ in `P2Submodule`. -/
def ce3U1 : TruncL2 xMax1 := trunc1DLift (fun _ ↦ ce3Amp) continuous_const

/-- Quadratic initial iterate $U_0(x) = M (1 - \frac{5}{21}(6(1 - x_0)^2 - 1))$ in
`P2Submodule`. -/
def ce3U0 : TruncL2 xMax1 :=
  trunc1DLift (fun t ↦ ce3Amp * (1 - (5 / 21 : ℝ) * (6 * (1 - t) ^ 2 - 1))) (by fun_prop)

private lemma coeFn_ce3U1 :
    (ce3U1 : Euc[1] → ℝ) =ᵐ[truncMeasure xMax1] fun _ ↦ ce3Amp :=
  coeFn_trunc1DLift (fun _ ↦ ce3Amp) continuous_const

theorem ce3U1_mem_P2Submodule : ce3U1 ∈ P2Submodule :=
  quadratic_mem_P2Submodule ce3Amp 0 0 continuous_const fun _ ↦ by ring

theorem ce3U0_mem_P2Submodule : ce3U0 ∈ P2Submodule :=
  quadratic_mem_P2Submodule (-4 * ce3Amp / 21) (60 * ce3Amp / 21) (-30 * ce3Amp / 21)
    (by fun_prop) fun t ↦ by ring

/-- Exact two-level discrete trajectory $U_h^0 = U_0$, $U_h^n = U_1$ ($n \ge 1$). -/
def ce3Uh : ℕ → TruncL2 xMax1 := fun n ↦ if n = 0 then ce3U0 else ce3U1
theorem ce3Uh_def : ce3Uh = fun n : ℕ ↦ if n = 0 then ce3U0 else ce3U1 := by rfl
@[simp, grind =] theorem ce3Uh_zero : ce3Uh 0 = ce3U0 := by rfl
@[simp, grind =] theorem ce3Uh_succ (n : ℕ) : ce3Uh (n + 1) = ce3U1 := by rfl

/-- `ce3Uh` is an exact `IsBDF2Solution` on `P2Submodule` for $N = 1$ with initial data
`ce3U0`. -/
theorem isBDF2Solution_ce3Uh :
    IsBDF2Solution xMax1 ce3Beta ce1Gamma P2Submodule ce3Tau 1 ce3U0 ce3Uh := by
  rw [isBDF2Solution_iff]
  refine ⟨fun n _ ↦ ?_, ?_, fun _ φ_h _ ↦ ?_, fun n hn2 hn1 ↦ by omega⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ce3U0_mem_P2Submodule
    · simp [ce3Uh_def, hn, ce3U1_mem_P2Submodule]
  · exact (Submodule.starProjection_eq_self_iff.mpr ce3U0_mem_P2Submodule).symm
  · simp only [backwardEulerDiff_apply, Nat.sub_self, ce3Uh_succ 0, ce3Uh_zero]
    let q := trunc1DLift (fun t ↦ ce3Amp ^ 2 * (6 * (1 - t) ^ 2 - 1)) (by fun_prop)
    have hDiffEq : ce3Tau⁻¹ • (ce3U1 - ce3U0) = q := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ ce3U0, ce3U1, ce3U0, ← trunc1DLift_smul,
        ← trunc1DLift_add, ← trunc1DLift_smul]
      exact trunc1DLift_eq_of_eq _ _ fun t ↦ by simp only [ce3Tau_def, ce3Amp_def]; ring
    have hAgg : aggForm xMax1 ce1Gamma ce3U1 ce3U1 φ_h =
        ∫ x, (φ_h : Euc[1] → ℝ) x * ce3Amp ^ 2 ∂truncMeasure xMax1 := by
      rw [aggForm_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_ce3U1] with x hx
      have hY : (∫ y, ce1Gamma x y * (ce3U1 : Euc[1] → ℝ) y ∂truncMeasure xMax1) = ce3Amp := by
        have hCY : (fun y ↦ ce1Gamma x y * (ce3U1 : Euc[1] → ℝ) y) =ᵐ[truncMeasure xMax1]
            fun _ ↦ ce3Amp := by
          filter_upwards [coeFn_ce3U1] with y hy using by simp [hy]
        rw [integral_congr_ae hCY, integral_truncMeasure_xMax1 (fun _ ↦ ce3Amp),
          integral_unit_quartic_of_eq ce3Amp 0 0 0 0 (fun _ ↦ by ring)]
        ring
      rw [hx, hY]; ring
    have hBreak : breakForm xMax1 ce3Beta ce1Gamma ce3U1 ce3U1 φ_h =
        ∫ x, (φ_h : Euc[1] → ℝ) x * (6 * ce3Amp ^ 2 * (1 - x 0) ^ 2) ∂truncMeasure xMax1 := by
      rw [breakForm_apply]
      refine integral_congr_ae ?_
      filter_upwards [ae_truncDomain1] with x hx
      have hx0 := mem_truncDomain1_iff.mp hx
      have hu_ae : ∀ᵐ y ∂volume.restrict (upperTruncBox xMax1 x),
          (ce3U1 : Euc[1] → ℝ) y = ce3Amp := by
        have hRestr : volume.restrict (upperTruncBox xMax1 x) =
            (truncMeasure xMax1).restrict (upperTruncBox xMax1 x) := by
          rw [truncMeasure_def, Measure.restrict_restrict (measurableSet_upperTruncBox xMax1 x),
            inter_eq_self_of_subset_left (upperTruncBox_subset_truncDomain hx)]
        rw [hRestr]; exact ae_restrict_of_ae coeFn_ce3U1
      have hMid : (∫ y in upperTruncBox xMax1 x,
          (∫ z, ce3Beta x y z * ce1Gamma y z * (ce3U1 : Euc[1] → ℝ) y *
            (ce3U1 : Euc[1] → ℝ) z ∂truncMeasure xMax1) ∂volume) =
          6 * ce3Amp ^ 2 * (1 - x 0) ^ 2 := by
        have hCongrY : (fun y : Euc[1] ↦ ∫ z, ce3Beta x y z * ce1Gamma y z *
              (ce3U1 : Euc[1] → ℝ) y * (ce3U1 : Euc[1] → ℝ) z ∂truncMeasure xMax1) =ᵐ[
              volume.restrict (upperTruncBox xMax1 x)]
            fun y : Euc[1] ↦ 12 * ce3Amp ^ 2 * max 0 (y 0 - x 0) := by
          filter_upwards [hu_ae] with y huy
          have hCZ : (fun z : Euc[1] ↦ ce3Beta x y z * ce1Gamma y z *
                (ce3U1 : Euc[1] → ℝ) y * (ce3U1 : Euc[1] → ℝ) z) =ᵐ[truncMeasure xMax1]
              fun _ ↦ 12 * ce3Amp ^ 2 * max 0 (y 0 - x 0) := by
            filter_upwards [coeFn_ce3U1] with z huz
            simp only [ce3Beta_apply, ce1Gamma_apply, huy, huz]; ring
          rw [integral_congr_ae hCZ,
            integral_truncMeasure_xMax1 (fun _ ↦ 12 * ce3Amp ^ 2 * max 0 (y 0 - x 0)),
            integral_unit_quartic_of_eq (12 * ce3Amp ^ 2 * max 0 (y 0 - x 0)) 0 0 0 0
              (fun _ ↦ by ring)]
          ring
        rw [integral_congr_ae hCongrY,
          integral_upperTruncBox_xMax1 hx (fun y ↦ 12 * ce3Amp ^ 2 * max 0 (y - x 0)),
          integral_Ioc_quartic_of_eq hx0.2.le (-12 * ce3Amp ^ 2 * x 0) (12 * ce3Amp ^ 2) 0 0 0
            (fun y hy ↦ by rw [max_eq_right (by linarith [hy.1])]; ring)]
        ring
      rw [hMid]
    have hInnerQ : inner ℝ q φ_h =
        ∫ x, (φ_h : Euc[1] → ℝ) x * (ce3Amp ^ 2 * (6 * (1 - x 0) ^ 2 - 1))
          ∂truncMeasure xMax1 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_trunc1DLift
        (fun t ↦ ce3Amp ^ 2 * (6 * (1 - t) ^ 2 - 1)) (by fun_prop)] with x hqx
      simp only [RCLike.inner_apply, conj_trivial]
      change (φ_h : Euc[1] → ℝ) x * (q : Euc[1] → ℝ) x = _
      rw [hqx]
    have hInt1 : Integrable (fun x : Euc[1] ↦
        (φ_h : Euc[1] → ℝ) x * (ce3Amp ^ 2 * (6 * (1 - x 0) ^ 2 - 1))) (truncMeasure xMax1) :=
      (Lp.memLp φ_h).integrable_mul
        (memLp_comp_coord0 (f := fun t ↦ ce3Amp ^ 2 * (6 * (1 - t) ^ 2 - 1)) (by fun_prop))
    have hInt2 : Integrable (fun x : Euc[1] ↦ (φ_h : Euc[1] → ℝ) x * ce3Amp ^ 2)
        (truncMeasure xMax1) :=
      (Lp.memLp φ_h).integrable_mul (memLp_comp_coord0 (f := fun _ ↦ ce3Amp ^ 2) continuous_const)
    rw [hDiffEq, hInnerQ, hAgg, hBreak, ← integral_add hInt1 hInt2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Exact $L^2((0, 1))$ norm ratio $\|U_h^1\|^2 = \frac{21}{16} \|U_h^0\|^2$ with
$\|U_h^0\| \ne 0$. -/
theorem ce3_norm_sq_rel :
    ‖ce3Uh 1‖ ^ 2 = (21 / 16 : ℝ) * ‖ce3Uh 0‖ ^ 2 ∧ ‖ce3Uh 0‖ ≠ 0 := by
  have hU1Sq : ‖ce3Uh 1‖ ^ 2 = ce3Amp ^ 2 := by
    rw [ce3Uh_succ 0, ce3U1, norm_sq_trunc1DLift,
      integral_unit_quartic_of_eq (ce3Amp ^ 2) 0 0 0 0 (fun _ ↦ by ring)]
    ring
  have hU0Sq : ‖ce3Uh 0‖ ^ 2 = (16 / 21 : ℝ) * ce3Amp ^ 2 := by
    rw [ce3Uh_zero, ce3U0, norm_sq_trunc1DLift,
      integral_unit_quartic_of_eq (16 / 441 * ce3Amp ^ 2) (-160 / 147 * ce3Amp ^ 2)
        (1280 / 147 * ce3Amp ^ 2) (-400 / 49 * ce3Amp ^ 2) (100 / 49 * ce3Amp ^ 2)
        (fun _ ↦ by ring)]
    ring
  refine ⟨by rw [hU1Sq, hU0Sq]; ring, ?_⟩
  intro h0
  rw [h0, zero_pow two_ne_zero, ce3Amp_def] at hU0Sq
  norm_num at hU0Sq

/-- Without an explicit amplitude bound $\|U_h^1\| \le R$, the step-$1$ inequality with factor
$(1 - K \tau)^{-1/2}$ is reversed on `ce3Uh`:
$(1 - K \tau)^{-1/2} \|U_h^0\| < \|U_h^1\|$. -/
theorem ce3_unguarded_step_one_bound_false :
    (1 - stabilityConst xMax1 1 12 * ce3Tau) ^ (-(1 : ℝ) / 2) * ‖ce3Uh 0‖ < ‖ce3Uh 1‖ := by
  obtain ⟨hRel, hNe0⟩ := ce3_norm_sq_rel
  have hNorm0Pos : 0 < ‖ce3Uh 0‖ := lt_of_le_of_ne (norm_nonneg _) hNe0.symm
  rw [ce3_stabilityConst_eq, ce3Tau_def]
  have hBasePos : (0 : ℝ) < 1 - 13 * (1 / 1000) := by norm_num
  have hRpowSq : (((1 - 13 * (1 / 1000) : ℝ) ^ (-(1 : ℝ) / 2)) * ‖ce3Uh 0‖) ^ 2 =
      (1000 / 987 : ℝ) * ‖ce3Uh 0‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 - 13 * (1 / 1000) : ℝ) ^ (-(1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hBasePos.le]
    have hExp : -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hExp, Real.rpow_neg_one]; norm_num
  have hSqLt : (((1 - 13 * (1 / 1000) : ℝ) ^ (-(1 : ℝ) / 2)) * ‖ce3Uh 0‖) ^ 2 <
      ‖ce3Uh 1‖ ^ 2 := by
    rw [hRpowSq, hRel]; nlinarith [sq_pos_of_pos hNorm0Pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hSqLt

/-! ### 5. Counterexample 4: Parasitic $O(1/\Delta t)$ Root Without Bounded-Ball Selection -/

/-- Zero breakage kernel $\beta \equiv 0$ (pure collisional loss). -/
def ce4Beta : Euc[1] → Euc[1] → Euc[1] → ℝ := fun _ _ _ ↦ 0
theorem ce4Beta_def : ce4Beta = fun _ _ _ : Euc[1] ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem ce4Beta_apply (x y z : Euc[1]) : ce4Beta x y z = 0 := by rfl

theorem hasNoOversizeFragments_ce4Beta : HasNoOversizeFragments (truncDomain xMax1) ce4Beta := by
  rw [hasNoOversizeFragments_iff]; intro _ _ _ _ _ _ _; rfl
theorem isBoundedBreakageKernel_ce4Beta : IsBoundedBreakageKernel xMax1 ce4Beta 0 := by
  rw [isBoundedBreakageKernel_iff]
  exact ⟨le_rfl, continuousOn_const, fun _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Parasitic discrete $\mathrm{BDF}2$ trajectory jumping from $0$ to $-\frac{3}{2\tau}$ at step
$n = N$. -/
def ce4ParasiticSol (T : ℝ) (N : ℕ) : ℕ → TruncL2 xMax1 :=
  fun n ↦ if n = N then (-(3 / (2 * timeStep T N))) • truncConstOneL2 xMax1 else 0
theorem ce4ParasiticSol_def (T : ℝ) (N : ℕ) :
    ce4ParasiticSol T N =
      fun n ↦ if n = N then (-(3 / (2 * timeStep T N))) • truncConstOneL2 xMax1 else 0 := by rfl
@[simp, grind =] theorem ce4ParasiticSol_apply (T : ℝ) (N n : ℕ) :
    ce4ParasiticSol T N n =
      if n = N then (-(3 / (2 * timeStep T N))) • truncConstOneL2 xMax1 else 0 := by rfl

theorem aggForm_ce1Gamma_constOne (φ_h : TruncL2 xMax1) :
    aggForm xMax1 ce1Gamma (truncConstOneL2 xMax1) (truncConstOneL2 xMax1) φ_h =
      inner ℝ (truncConstOneL2 xMax1) φ_h := by
  rw [aggForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_truncConstOneL2 xMax1] with x hx1
  have hY : (∫ y, ce1Gamma x y * (truncConstOneL2 xMax1 : Euc[1] → ℝ) y ∂truncMeasure xMax1) =
      1 := by
    have hCY : (fun y ↦ ce1Gamma x y * (truncConstOneL2 xMax1 : Euc[1] → ℝ) y) =ᵐ[
        truncMeasure xMax1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [coeFn_truncConstOneL2 xMax1] with y hy1 using by simp [hy1]
    rw [integral_congr_ae hCY, integral_truncMeasure_xMax1 (fun _ ↦ (1 : ℝ))]; simp
  simp only [RCLike.inner_apply, conj_trivial, hx1, hY]; ring

theorem norm_sq_truncConstOneL2_xMax1 : ‖truncConstOneL2 xMax1‖ ^ 2 = 1 := by
  rw [← trunc1DLift_const_one, norm_sq_trunc1DLift]; simp
theorem breakForm_ce4Beta_zero (u v φ : TruncL2 xMax1) :
    breakForm xMax1 ce4Beta ce1Gamma u v φ = 0 := by
  rw [breakForm_apply]; simp [ce4Beta_apply]
private lemma aggForm_ce1Gamma_zero_zero (φ_h : TruncL2 xMax1) :
    aggForm xMax1 ce1Gamma 0 0 φ_h = 0 := by simp

/-- The identically zero trajectory is an exact `IsBDF2Solution` for $u_{\mathrm{in}} = 0$. -/
theorem isBDF2Solution_zero_ce4 (T : ℝ) (N : ℕ) :
    IsBDF2Solution xMax1 ce4Beta ce1Gamma P1Submodule (timeStep T N) N 0 (fun _ ↦ 0) := by
  rw [isBDF2Solution_iff]
  refine ⟨fun _ _ ↦ P1Submodule.zero_mem, by simp, fun _ φ_h _ ↦ ?_, fun n _ _ φ_h _ ↦ ?_⟩
  · rw [backwardEulerDiff_apply, sub_self, smul_zero, inner_zero_left,
      aggForm_ce1Gamma_zero_zero, breakForm_ce4Beta_zero, add_zero]
  · rw [bdf2Diff_apply, smul_zero, smul_zero, sub_self, add_zero, smul_zero, inner_zero_left,
      aggForm_ce1Gamma_zero_zero, breakForm_ce4Beta_zero, add_zero]

/-- For every $T > 0$ and $N \ge 2$, the parasitic trajectory `ce4ParasiticSol T N` is ALSO an
exact `IsBDF2Solution` on `P1Submodule` for the same zero initial data $u_{\mathrm{in}} = 0$. -/
theorem isBDF2Solution_ce4ParasiticSol {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 2 ≤ N) :
    IsBDF2Solution xMax1 ce4Beta ce1Gamma P1Submodule (timeStep T N) N 0
      (ce4ParasiticSol T N) := by
  have hτ : 0 < timeStep T N := timeStep_pos hT (by omega)
  rw [isBDF2Solution_iff]
  refine ⟨fun n _ ↦ ?_, ?_, fun _ φ_h _ ↦ ?_, fun n hn2 hnN φ_h _ ↦ ?_⟩
  · rw [ce4ParasiticSol_apply]
    split_ifs
    · exact P1Submodule.smul_mem _ truncConstOneL2_mem_P1Submodule
    · exact P1Submodule.zero_mem
  · simp [ce4ParasiticSol_apply, show (0 : ℕ) ≠ N by omega]
  · have h1N : (1 : ℕ) ≠ N := by omega
    have h0N : (0 : ℕ) ≠ N := by omega
    simp only [backwardEulerDiff_apply, Nat.sub_self, ce4ParasiticSol_apply, h1N, h0N,
      ↓reduceIte, sub_self, smul_zero, inner_zero_left, aggForm_ce1Gamma_zero_zero,
      breakForm_ce4Beta_zero, add_zero]
  · rw [breakForm_ce4Beta_zero]
    rcases lt_or_eq_of_le hnN with hlt | rfl
    · have hnNe : n ≠ N := hlt.ne
      have hn1Ne : n - 1 ≠ N := by omega
      have hn2Ne : n - 2 ≠ N := by omega
      simp only [bdf2Diff_apply, ce4ParasiticSol_apply, hnNe, hn1Ne, hn2Ne, ↓reduceIte,
        smul_zero, sub_self, add_zero, inner_zero_left, aggForm_ce1Gamma_zero_zero]
    · have hn1Ne : n - 1 ≠ n := by omega
      have hn2Ne : n - 2 ≠ n := by omega
      let c : ℝ := -(3 / (2 * timeStep T n))
      have hU : ce4ParasiticSol T n n = c • truncConstOneL2 xMax1 := by
        simp [ce4ParasiticSol_apply, c]
      have hDiff : bdf2Diff (timeStep T n) (ce4ParasiticSol T n) n =
          ((2 * timeStep T n)⁻¹ * (3 * c)) • truncConstOneL2 xMax1 := by
        simp only [bdf2Diff_apply, hU, ce4ParasiticSol_apply, hn1Ne, hn2Ne, ↓reduceIte,
          smul_zero, sub_zero, add_zero, smul_smul]
      rw [hDiff, hU, real_inner_smul_left, aggForm_smul_left, aggForm_smul_middle,
        aggForm_ce1Gamma_constOne]
      have hCoeff : (2 * timeStep T n)⁻¹ * (3 * c) + c * (c * 1) = 0 := by
        dsimp [c]; field_simp [hτ.ne']; ring
      calc (2 * timeStep T n)⁻¹ * (3 * c) * inner ℝ (truncConstOneL2 xMax1) φ_h +
            c * (c * inner ℝ (truncConstOneL2 xMax1) φ_h)
          = ((2 * timeStep T n)⁻¹ * (3 * c) + c * (c * 1)) *
              inner ℝ (truncConstOneL2 xMax1) φ_h := by ring
        _ = 0 := by rw [hCoeff, zero_mul]

/-- Nonzero parasitic terminal state `ce4ParasiticSol T N N ≠ 0`. -/
theorem ce4ParasiticSol_ne_zero {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 2 ≤ N) :
    ce4ParasiticSol T N N ≠ 0 := by
  have hτ : 0 < timeStep T N := timeStep_pos hT (by omega)
  intro hZero
  have hNormSq : ‖ce4ParasiticSol T N N‖ ^ 2 = 0 := by rw [hZero, norm_zero, sq, mul_zero]
  simp only [ce4ParasiticSol_apply, ↓reduceIte, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_truncConstOneL2_xMax1, mul_one] at hNormSq
  have hNe : -(3 / (2 * timeStep T N)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (by norm_num) (by positivity))
  exact (sq_pos_of_ne_zero hNe).ne' hNormSq

/-- At the parasitic root $\boldsymbol{\alpha}_{\mathrm{par}} = -\frac{3}{2\tau} (1, 1)^\top$,
`bdf2Jacobian` has strictly negative quadratic form $-\frac{3}{2\tau} < 0$ along $\mathbf{v} =
(1, 1)^\top$, showing that Jacobian coercivity requires a bounded-ball restriction. -/
theorem ce4_bdf2Jacobian_neg_on_ones {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 2 ≤ N) :
    dotProduct ![1, 1]
        (bdf2Jacobian xMax1 ce4Beta ce1Gamma P1Basis (timeStep T N)
          ((-(3 / (2 * timeStep T N))) • ![1, 1]) *ᵥ ![1, 1]) =
        -(3 / (2 * timeStep T N)) ∧
      dotProduct ![1, 1]
        (bdf2Jacobian xMax1 ce4Beta ce1Gamma P1Basis (timeStep T N)
          ((-(3 / (2 * timeStep T N))) • ![1, 1]) *ᵥ ![1, 1]) < 0 := by
  let τ := timeStep T N
  have hτ : 0 < τ := timeStep_pos hT (by omega)
  let c : ℝ := -(3 / (2 * τ))
  let u1 := truncConstOneL2 xMax1
  have hP1 : (P1Basis 0 : TruncL2 xMax1) + (P1Basis 1 : TruncL2 xMax1) = u1 := by
    rw [coe_P1Basis, coe_P1Basis, p1BasisVec_add_eq_const_one]
  have hOnes : (∑ k : Fin 2, (1 : ℝ) • (P1Basis k : TruncL2 xMax1)) = u1 := by
    rw [Fin.sum_univ_two, one_smul, one_smul, hP1]
  have hAlpha : (∑ k : Fin 2, (c • (![1, 1] : Fin 2 → ℝ)) k • (P1Basis k : TruncL2 xMax1)) =
      c • u1 := by
    rw [← hOnes, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    fin_cases k <;> simp
  have hQuad : dotProduct ![1, 1]
      (bdf2Jacobian xMax1 ce4Beta ce1Gamma P1Basis τ (c • ![1, 1]) *ᵥ ![1, 1]) =
      -(3 / (2 * τ)) := by
    have hGram := Matrix.dotProduct_mulVec_gramMass_self P1Submodule.subtype P1Basis ![1, 1]
    simp only [Submodule.coe_subtype] at hGram
    have hSubSum : ((∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i • P1Basis i : P1Submodule) :
        TruncL2 xMax1) = u1 := by
      rw [Fin.sum_univ_two, Submodule.coe_add]
      simp [p1BasisVec_add_eq_const_one, u1]
    have hGram1 : dotProduct ![1, 1] (Matrix.gramMass P1Submodule.subtype P1Basis *ᵥ ![1, 1]) =
        1 := by
      rw [hGram, hSubSum, norm_sq_truncConstOneL2_xMax1]
    have hAddR := aggForm_add_right isBoundedCollisionKernel_ce1Gamma
    have hAddL := aggForm_add_left isBoundedCollisionKernel_ce1Gamma
    have hAddM := aggForm_add_middle isBoundedCollisionKernel_ce1Gamma
    have hSumM : aggForm xMax1 ce1Gamma u1 (P1Basis 0) (P1Basis 0) +
        aggForm xMax1 ce1Gamma u1 (P1Basis 1) (P1Basis 0) +
        (aggForm xMax1 ce1Gamma u1 (P1Basis 0) (P1Basis 1) +
          aggForm xMax1 ce1Gamma u1 (P1Basis 1) (P1Basis 1)) =
        aggForm xMax1 ce1Gamma u1 u1 u1 := by
      rw [← hAddM, ← hAddM, hP1, ← hAddR, hP1]
    have hSumL : aggForm xMax1 ce1Gamma (P1Basis 0) u1 (P1Basis 0) +
        aggForm xMax1 ce1Gamma (P1Basis 1) u1 (P1Basis 0) +
        (aggForm xMax1 ce1Gamma (P1Basis 0) u1 (P1Basis 1) +
          aggForm xMax1 ce1Gamma (P1Basis 1) u1 (P1Basis 1)) =
        aggForm xMax1 ce1Gamma u1 u1 u1 := by
      rw [← hAddL, ← hAddL, hP1, ← hAddR, hP1]
    have hExpand : dotProduct ![1, 1]
        (bdf2Jacobian xMax1 ce4Beta ce1Gamma P1Basis τ (c • ![1, 1]) *ᵥ ![1, 1]) =
        (3 / (2 * τ)) *
          dotProduct ![1, 1] (Matrix.gramMass P1Submodule.subtype P1Basis *ᵥ ![1, 1]) +
          2 * c * aggForm xMax1 ce1Gamma u1 u1 u1 := by
      simp only [dotProduct, Matrix.mulVec, bdf2Jacobian_apply, hAlpha, breakForm_ce4Beta_zero,
        zero_add, zero_sub, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        aggForm_smul_left, aggForm_smul_middle]
      have hMc := congr_arg (c * ·) hSumM
      have hLc := congr_arg (c * ·) hSumL
      linarith [hMc, hLc]
    rw [hExpand, hGram1, aggForm_ce1Gamma_constOne, real_inner_self_eq_norm_sq,
      norm_sq_truncConstOneL2_xMax1]
    dsimp [c]; field_simp [hτ.ne']; ring
  have hNeg : -(3 / (2 * τ)) < 0 := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 2 * τ)]
  exact ⟨hQuad, hQuad.trans_lt hNeg⟩

/-- Exact $O(\tau^{-2})$ error norm $\|U_{\mathrm{par}}^N - 0\|^2 = \frac{9}{4 \tau^2}$ against
the exact solution $u \equiv 0$. -/
theorem ce4ParasiticSol_norm_sq {T : ℝ} {N : ℕ} (_hT : 0 < T) (_hN : 1 ≤ N) :
    ‖ce4ParasiticSol T N N - 0‖ ^ 2 = 9 / (4 * (timeStep T N) ^ 2) := by
  simp only [sub_zero, ce4ParasiticSol_apply, ↓reduceIte, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, norm_sq_truncConstOneL2_xMax1, mul_one]
  ring

/-- The parasitic `IsBDF2Solution` branch violates any $O(\tau^2)$ squared-norm convergence
estimate $\|U_{\mathrm{par}}^N\|^2 \le C \tau^4$ as $N \to \infty$. -/
theorem ce4_not_order_timeStep_sq {T : ℝ} (hT : 0 < T) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ‖ce4ParasiticSol T N N‖ ^ 2 ≤ C * (timeStep T N) ^ 4 := by
  rintro ⟨C, hC⟩
  let N : ℕ := max 2 (Nat.ceil (|C| * T ^ 6) + 1)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN1 : 1 ≤ N := by omega
  have hNgt : |C| * T ^ 6 < (N : ℝ) := by
    have hle : Nat.ceil (|C| * T ^ 6) + 1 ≤ N := le_max_right 2 _
    have hceil : |C| * T ^ 6 ≤ (Nat.ceil (|C| * T ^ 6) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (|C| * T ^ 6) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
    push_cast at hcast
    linarith
  have hBound := hC N hN2
  have hNorm := ce4ParasiticSol_norm_sq hT hN1
  rw [sub_zero] at hNorm
  rw [hNorm, timeStep_apply] at hBound
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hMul := mul_le_mul_of_nonneg_right hBound
    (by positivity : 0 ≤ 4 * T ^ 2 * (N : ℝ) ^ 4)
  have hLHS : 9 / (4 * (T / (N : ℝ)) ^ 2) * (4 * T ^ 2 * (N : ℝ) ^ 4) =
      9 * (N : ℝ) ^ 6 := by
    field_simp [hT.ne', hNpos.ne']
  have hRHS : C * (T / (N : ℝ)) ^ 4 * (4 * T ^ 2 * (N : ℝ) ^ 4) =
      4 * C * T ^ 6 := by
    field_simp [hNpos.ne']
  rw [hLHS, hRHS] at hMul
  have hCabs : C * T ^ 6 ≤ |C| * T ^ 6 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPow : 4 * (N : ℝ) ≤ 9 * (N : ℝ) ^ 6 := by
    have hN5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  linarith

end

end Papers.arxiv_2604_10613
