module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2604_14924.ControlValueHJB

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Viscosity HJB Solution Theory, Classical Equivalence, and Affine Contradiction

Formalizes the viscosity HJB solution framework for Eq. (5.7), the viscosity solution
theorems for `dualValueFun` and `discountedControlValue`, classical
equivalence at locally `C^{1,2}` points (Eq. (5.8)), and the affine
interval contradiction used in the HJB proof of Lemma 5.2 from
`main.tex` (`arXiv:2604.14924v1`):

1. Parabolic domain `nonnegJointDiscountedDom` (`[0, T) ×_t discountedDom L M t`) and `IsC12On`
   regularity.
2. Viscosity subsolution, supersolution, and solution predicates (`IsHJBViscositySubsolutionOn`,
   `IsHJBViscositySupersolutionOn`, `IsHJBViscositySolutionOn`) and value-congruence invariance.
3. `isC12On_dualValueFun`, `isHJBViscositySolutionOn_dualValueFun`, and
   `isHJBViscositySolutionOn_discountedControlValue`.
4. Classical HJB equivalence `classical_hjb_of_isHJBViscositySolutionOn`, unbounded Hamiltonian
   `iSup_hjbOperator_eq_top_of_deriv2_zero`, and `not_hjb_supersolution_of_deriv_pos_deriv2_zero`.

## Main declarations

* `nonnegJointDiscountedDom`, `IsC12On`, `IsHJBViscositySupersolutionOn`,
  `IsHJBViscositySubsolutionOn`, `IsHJBViscositySolutionOn`, `IsHJBViscositySolutionOn.congr`.
* `isC12On_dualValueFun`, `isHJBViscositySolutionOn_dualValueFun`,
  `isHJBViscositySolutionOn_discountedControlValue`.
* `classical_hjb_of_isHJBViscositySolutionOn`, `iSup_hjbOperator_eq_top_of_deriv2_zero`,
  `not_hjb_supersolution_of_deriv_pos_deriv2_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Viscosity HJB Solution, Classical Equivalence, and Affine Contradiction -/

section ViscosityHJB

variable {d : ℕ}

/-- Parabolic domain `[0, T) ×_t discountedDom L M t` for the HJB equation Eq. (5.7). -/
def nonnegJointDiscountedDom (L : ℝ) (M : BlackScholesMarket d) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ jointDiscountedDom L M ∧ 0 ≤ p.1}

theorem nonnegJointDiscountedDom_def (L : ℝ) (M : BlackScholesMarket d) :
    nonnegJointDiscountedDom L M = {p : ℝ × ℝ | p ∈ jointDiscountedDom L M ∧ 0 ≤ p.1} := by rfl

@[simp]
theorem mem_nonnegJointDiscountedDom_iff (L : ℝ) (M : BlackScholesMarket d) (p : ℝ × ℝ) :
    p ∈ nonnegJointDiscountedDom L M ↔
      0 ≤ p.1 ∧ p.1 < M.horizon ∧ p.2 ∈ discountedDom L M p.1 := by
  simp only [nonnegJointDiscountedDom_def _ M, Set.mem_ofPred_eq, mem_jointDiscountedDom_iff _ M,
    mem_discountedDom_iff _ M]
  tauto

/-- `C^{1,2}` regularity of a time-space test function `φ : ℝ → ℝ → ℝ` on a domain `D ⊆ ℝ × ℝ`:
`φ`, `∂_t φ`, `∂_x φ`, and `∂_{xx} φ` exist and are continuous on `D`. -/
def IsC12On (D : Set (ℝ × ℝ)) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) D ∧
    (∀ p ∈ D, DifferentiableAt ℝ (fun t ↦ φ t p.2) p.1) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ t p.2) p.1) D ∧
    (∀ p ∈ D, DifferentiableAt ℝ (φ p.1) p.2 ∧ DifferentiableAt ℝ (deriv (φ p.1)) p.2) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) D ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) D

theorem isC12On_def (D : Set (ℝ × ℝ)) (φ : ℝ → ℝ → ℝ) :
    IsC12On D φ ↔
      ContinuousOn (Function.uncurry φ) D ∧
        (∀ p ∈ D, DifferentiableAt ℝ (fun t ↦ φ t p.2) p.1) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ t p.2) p.1) D ∧
        (∀ p ∈ D, DifferentiableAt ℝ (φ p.1) p.2 ∧ DifferentiableAt ℝ (deriv (φ p.1)) p.2) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) D ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) D :=
  Iff.rfl

/-- Viscosity supersolution of the HJB equation `-∂_t u - sup_π ℒ(t, x, u; π) = 0` on `D`.
Testing against locally `C^{1,2}` functions `φ` on `D ∩ V` subsumes
global `C^{1,2}(D)` test functions (`V = Set.univ`). -/
def IsHJBViscositySupersolutionOn (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) D ∧
    ∀ p ∈ D, ∀ V : Set (ℝ × ℝ), IsOpen V → p ∈ V → ∀ φ : ℝ → ℝ → ℝ,
      IsC12On (D ∩ V) φ → u p.1 p.2 = φ p.1 p.2 →
      IsLocalMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) D p →
      0 ≤ -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
        ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal)

theorem isHJBViscositySupersolutionOn_def (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) :
    IsHJBViscositySupersolutionOn D M u ↔
      ContinuousOn (Function.uncurry u) D ∧
        ∀ p ∈ D, ∀ V : Set (ℝ × ℝ), IsOpen V → p ∈ V → ∀ φ : ℝ → ℝ → ℝ,
          IsC12On (D ∩ V) φ → u p.1 p.2 = φ p.1 p.2 →
          IsLocalMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) D p →
          0 ≤ -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal) := by rfl

/-- Viscosity subsolution of the HJB equation `-∂_t u - sup_π ℒ(t, x, u; π) = 0` on `D`. -/
def IsHJBViscositySubsolutionOn (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) D ∧
    ∀ p ∈ D, ∀ V : Set (ℝ × ℝ), IsOpen V → p ∈ V → ∀ φ : ℝ → ℝ → ℝ,
      IsC12On (D ∩ V) φ → u p.1 p.2 = φ p.1 p.2 →
      IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) D p →
      -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
        ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal) ≤ 0

theorem isHJBViscositySubsolutionOn_def (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) :
    IsHJBViscositySubsolutionOn D M u ↔
      ContinuousOn (Function.uncurry u) D ∧
        ∀ p ∈ D, ∀ V : Set (ℝ × ℝ), IsOpen V → p ∈ V → ∀ φ : ℝ → ℝ → ℝ,
          IsC12On (D ∩ V) φ → u p.1 p.2 = φ p.1 p.2 →
          IsLocalMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) D p →
          -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal) ≤ 0 := by rfl

/-- Viscosity solution of the HJB equation Eq. (5.7) on `D`. -/
def IsHJBViscositySolutionOn (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) : Prop :=
  IsHJBViscositySubsolutionOn D M u ∧ IsHJBViscositySupersolutionOn D M u

theorem isHJBViscositySolutionOn_def (D : Set (ℝ × ℝ)) (M : BlackScholesMarket d)
    (u : ℝ → ℝ → ℝ) :
    IsHJBViscositySolutionOn D M u ↔
      IsHJBViscositySubsolutionOn D M u ∧ IsHJBViscositySupersolutionOn D M u := by rfl

/-- Viscosity solutions depend only on the values of `u` on `D`. -/
theorem IsHJBViscositySolutionOn.congr {D : Set (ℝ × ℝ)} {M : BlackScholesMarket d}
    {u v : ℝ → ℝ → ℝ} (hu : IsHJBViscositySolutionOn D M u)
    (huv : ∀ p ∈ D, u p.1 p.2 = v p.1 p.2) :
    IsHJBViscositySolutionOn D M v := by
  have hcont : ContinuousOn (Function.uncurry v) D :=
    hu.1.1.congr fun p hp ↦ (huv p hp).symm
  refine ⟨⟨hcont, fun p hp V hV hpV φ hφ heq hmax ↦ ?_⟩,
    ⟨hcont, fun p hp V hV hpV φ hφ heq hmin ↦ ?_⟩⟩
  · refine hu.1.2 p hp V hV hpV φ hφ ((huv p hp).trans heq) ?_
    change ∀ᶠ q in 𝓝[D] p, u q.1 q.2 - φ q.1 q.2 ≤ u p.1 p.2 - φ p.1 p.2
    filter_upwards [hmax, self_mem_nhdsWithin] with q hq hqD
    rwa [huv q hqD, huv p hp]
  · refine hu.2.2 p hp V hV hpV φ hφ ((huv p hp).trans heq) ?_
    change ∀ᶠ q in 𝓝[D] p, u p.1 p.2 - φ p.1 p.2 ≤ u q.1 q.2 - φ q.1 q.2
    filter_upwards [hmin, self_mem_nhdsWithin] with q hq hqD
    rwa [huv q hqD, huv p hp]

private lemma deriv_nonneg_of_isLocalMinOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (hmin : IsLocalMinOn f (Set.Ici a) a) :
    0 ≤ deriv f a := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hf.hasDerivAt.hasDerivWithinAt
  refine ge_of_tendsto htend ?_
  have hmem : {x : ℝ | f a ≤ f x} ∈ 𝓝[≥] a := hmin
  filter_upwards [nhdsWithin_mono a Set.Ioi_subset_Ici_self hmem, self_mem_nhdsWithin] with x hx hgt
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hgt).le

private lemma deriv_nonpos_of_isLocalMaxOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (hmax : IsLocalMaxOn f (Set.Ici a) a) :
    deriv f a ≤ 0 := by
  have hneg : 0 ≤ deriv (-f) a :=
    deriv_nonneg_of_isLocalMinOn_Ici hf.neg (by
      simpa only [IsLocalMinOn, IsLocalMaxOn, IsMinFilter, IsMaxFilter, Pi.neg_apply,
        neg_le_neg_iff] using hmax)
  rw [deriv.neg] at hneg; linarith

private lemma deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x) (hg' : DifferentiableAt ℝ (deriv g) x₀)
    (hmin : IsLocalMin g x₀) : 0 ≤ deriv (deriv g) x₀ := by
  by_contra hlt
  push Not at hlt
  have h0 : deriv g x₀ = 0 := hmin.deriv_eq_zero
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hg'.hasDerivAt.hasDerivWithinAt
  have hslope_neg : ∀ᶠ x in 𝓝[>] x₀, deriv g x < 0 := by
    filter_upwards [htend (Iio_mem_nhds hlt), self_mem_nhdsWithin] with x hx hxgt
    have hx' : slope (deriv g) x₀ x < 0 := hx
    rw [slope_def_field, h0, sub_zero, div_lt_iff₀ (sub_pos.mpr hxgt), zero_mul] at hx'
    exact hx'
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hslope_neg
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hg
  obtain ⟨δ₃, hδ₃, hsub₃⟩ := Metric.eventually_nhds_iff.mp hmin
  let δ : ℝ := min (min δ₁ δ₂) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  let x₁ : ℝ := x₀ + δ / 2
  have hx₀x₁ : x₀ < x₁ := by dsimp only [x₁]; linarith
  have hdiff_on : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ g x := fun x hx ↦
    hsub₂ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [x₁] at hx; linarith [hx.2])
  obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope g hx₀x₁
    (fun x hx ↦ (hdiff_on x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff_on x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt)
  have hgc_neg : deriv g c < 0 := hsub₁ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [x₁] at hc; linarith [hc.2], hc.1⟩
  have hgx₁_ge : g x₀ ≤ g x₁ := hsub₃ (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀x₁)]
    have : δ ≤ δ₃ := min_le_right _ _
    dsimp only [x₁]; linarith)
  have hdiv_nn : 0 ≤ (g x₁ - g x₀) / (x₁ - x₀) :=
    div_nonneg (sub_nonneg.mpr hgx₁_ge) (sub_pos.mpr hx₀x₁).le
  linarith

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x) (hg' : DifferentiableAt ℝ (deriv g) x₀)
    (hmax : IsLocalMax g x₀) : deriv (deriv g) x₀ ≤ 0 := by
  have hmin : IsLocalMin (-g) x₀ := by
    simpa only [IsLocalMin, IsLocalMax, IsMinFilter, IsMaxFilter, Pi.neg_apply,
      neg_le_neg_iff] using hmax
  have hg_neg : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (-g) x := hg.mono fun _ h ↦ h.neg
  have hderiv_neg : deriv (-g) = -(deriv g) := by
    ext x; exact deriv.neg
  have hg'_neg : DifferentiableAt ℝ (deriv (-g)) x₀ := by
    rw [hderiv_neg]; exact hg'.neg
  have hnn := deriv_deriv_nonneg_of_isLocalMin hg_neg hg'_neg hmin
  rw [hderiv_neg, deriv.neg] at hnn; linarith

/-- `dualValueFun M U` is `C^{1,2}` on `jointDiscountedDom L M`. -/
theorem isC12On_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    IsC12On (jointDiscountedDom L M) (dualValueFun M U) := by
  have hcd := contDiffOn_joint_dualValueFun M hU hInada hPoly hθ
  have hopen := isOpen_jointDiscountedDom L M
  refine ⟨hcd.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [jointDiscountedDom_def] at hp
    exact (hasDerivAt_dualValueFun_t M hU hInada hPoly hθ hp.1 hp.2).differentiableAt
  · refine (((hcd.fderivWithin hopen.uniqueDiffOn (m := (1 : ℕ)) (by norm_cast)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn).congr fun p hp ↦ ?_
    dsimp only
    have hd := (hcd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hp)
    rw [fderivWithin_of_isOpen hopen hp]
    exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  · intro p hp; rw [jointDiscountedDom_def] at hp
    exact ⟨(hasDerivAt_dualValueFun_x M hU hInada hPoly hθ hp.1 hp.2).differentiableAt,
      (hasDerivAt_deriv_dualValueFun_x M hU hInada hPoly hθ hp.1 hp.2).differentiableAt⟩
  · refine (contDiffOn_joint_dualMultiplier M hU hInada hPoly hθ).continuousOn.congr fun p hp ↦ ?_
    rw [jointDiscountedDom_def] at hp
    exact (hasDerivAt_dualValueFun_x M hU hInada hPoly hθ hp.1 hp.2).deriv
  · have hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (dualExpectation M U p.1) p.2)
        (Set.Iio M.horizon ×ˢ Set.Ioi 0) := by
      have hcd_g := contDiffOn_joint_dualExpectation M hU hInada hPoly hθ
      have hopen_g : IsOpen (Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Iio.prod isOpen_Ioi
      refine (((hcd_g.fderivWithin hopen_g.uniqueDiffOn (m := (1 : ℕ)) (by norm_cast)).clm_apply
          (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousOn).congr fun p hp ↦ ?_
      dsimp only
      have hd := (hcd_g.differentiableOn (by simp)).differentiableAt (hopen_g.mem_nhds hp)
      rw [fderivWithin_of_isOpen hopen_g hp]
      exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
    have hcomp := hg'_cont.comp
      (continuousOn_fst.prodMk (contDiffOn_joint_dualMultiplier M hU hInada hPoly hθ).continuousOn)
      fun p hp ↦ by
        rw [jointDiscountedDom_def] at hp
        exact ⟨hp.1, dualMultiplier_pos M hU hInada hPoly hθ hp.1 hp.2⟩
    refine (hcomp.inv₀ fun p hp ↦ by
      rw [jointDiscountedDom_def] at hp
      exact (deriv_dualExpectation_neg M hU hInada hPoly hθ hp.1
        (dualMultiplier_pos M hU hInada hPoly hθ hp.1 hp.2)).ne).congr fun p hp ↦ ?_
    rw [jointDiscountedDom_def] at hp
    exact (hasDerivAt_deriv_dualValueFun_x M hU hInada hPoly hθ hp.1 hp.2).deriv

/-- **Viscosity HJB Solution Theorem**: `dualValueFun M U` is a
viscosity solution of Eq. (5.7) on `nonnegJointDiscountedDom L M` (i.e., for all
`t ∈ [0, T)` and `x ∈ discountedDom L M t`, including the initial boundary `t = 0`). -/
theorem isHJBViscositySolutionOn_dualValueFun (M : BlackScholesMarket d) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) (hθ : M.marketPriceOfRisk ≠ 0) :
    IsHJBViscositySolutionOn (nonnegJointDiscountedDom L M) M (dualValueFun M U) := by
  let D := nonnegJointDiscountedDom L M
  have hu_c12 := isC12On_dualValueFun M hU hInada hPoly hθ
  have hu_cont : ContinuousOn (Function.uncurry (dualValueFun M U)) D :=
    hu_c12.1.mono fun _ hp ↦ hp.1
  have hsub_t : ∀ p ∈ D, ∀ᶠ t in 𝓝[≥] p.1, (t, p.2) ∈ D := fun p hp ↦ by
    have hmem : (p.1, p.2) ∈ jointDiscountedDom L M := hp.1
    have h1 : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ jointDiscountedDom L M :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        ((isOpen_jointDiscountedDom L M).mem_nhds hmem)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht hge
    exact ⟨ht, hp.2.trans hge⟩
  have hsub_x : ∀ p ∈ D, ∀ V : Set (ℝ × ℝ), IsOpen V → p ∈ V →
      ∀ᶠ x in 𝓝 p.2, (p.1, x) ∈ D ∩ V := fun p hp V hVopen hpV ↦ by
    have h1 : ∀ᶠ x in 𝓝 p.2, (p.1, x) ∈ jointDiscountedDom L M :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((isOpen_jointDiscountedDom L M).mem_nhds hp.1)
    have h2 : ∀ᶠ x in 𝓝 p.2, (p.1, x) ∈ V :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hVopen.mem_nhds hpV)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨⟨hx1, hp.2⟩, hx2⟩
  refine ⟨⟨hu_cont, fun p hp V hVopen hpV φ hφ _ hmax ↦ ?_⟩,
    ⟨hu_cont, fun p hp V hVopen hpV φ hφ _ hmin ↦ ?_⟩⟩
  · have ht_max : IsLocalMaxOn (fun t ↦ dualValueFun M U t p.2 - φ t p.2) (Set.Ici p.1) p.1 := by
      have hmaps : Tendsto (fun t : ℝ ↦ (t, p.2)) (𝓝[≥] p.1) (𝓝[D] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) (hsub_t p hp)
      exact hmaps hmax
    have hdt : deriv (fun t ↦ dualValueFun M U t p.2) p.1 ≤ deriv (fun t ↦ φ t p.2) p.1 := by
      have h1 := deriv_nonpos_of_isLocalMaxOn_Ici
        ((hu_c12.2.1 p hp.1).sub (hφ.2.1 p ⟨hp, hpV⟩)) ht_max
      rw [deriv_sub (hu_c12.2.1 p hp.1) (hφ.2.1 p ⟨hp, hpV⟩)] at h1; linarith
    have hx_max : IsLocalMax (fun x ↦ dualValueFun M U p.1 x - φ p.1 x) p.2 := by
      have hmaps : Tendsto (fun x : ℝ ↦ (p.1, x)) (𝓝 p.2) (𝓝[D] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_const.prodMk continuous_id).continuousAt
          ((hsub_x p hp V hVopen hpV).mono fun _ h ↦ h.1)
      exact hmaps hmax
    have hdx : deriv (dualValueFun M U p.1) p.2 = deriv (φ p.1) p.2 := by
      have h1 := hx_max.deriv_eq_zero
      rw [deriv_fun_sub (hu_c12.2.2.2.1 p hp.1).1 (hφ.2.2.2.1 p ⟨hp, hpV⟩).1] at h1; linarith
    have hdxx : deriv (deriv (dualValueFun M U p.1)) p.2 ≤ deriv (deriv (φ p.1)) p.2 := by
      have hdiff_ev : ∀ᶠ x in 𝓝 p.2,
          DifferentiableAt ℝ (fun w ↦ dualValueFun M U p.1 w - φ p.1 w) x :=
        (hsub_x p hp V hVopen hpV).mono fun x hx ↦
          (hu_c12.2.2.2.1 (p.1, x) hx.1.1).1.sub (hφ.2.2.2.1 (p.1, x) hx).1
      have hderiv_ev : (fun x ↦ deriv (fun w ↦ dualValueFun M U p.1 w - φ p.1 w) x) =ᶠ[𝓝 p.2]
          fun x ↦ deriv (dualValueFun M U p.1) x - deriv (φ p.1) x :=
        (hsub_x p hp V hVopen hpV).mono fun x hx ↦
          deriv_fun_sub (hu_c12.2.2.2.1 (p.1, x) hx.1.1).1 (hφ.2.2.2.1 (p.1, x) hx).1
      have hdiff' : DifferentiableAt ℝ
          (deriv (fun w ↦ dualValueFun M U p.1 w - φ p.1 w)) p.2 :=
        ((hu_c12.2.2.2.1 p hp.1).2.sub (hφ.2.2.2.1 p ⟨hp, hpV⟩).2).congr_of_eventuallyEq hderiv_ev
      have h1 := deriv_deriv_nonpos_of_isLocalMax hdiff_ev hdiff' hx_max
      rw [hderiv_ev.deriv_eq,
        deriv_fun_sub (hu_c12.2.2.2.1 p hp.1).2 (hφ.2.2.2.1 p ⟨hp, hpV⟩).2] at h1
      linarith
    have hL_le : ∀ π : EuclideanSpace ℝ (Fin d),
        hjbOperator M p.1 p.2 (dualValueFun M U) π ≤ hjbOperator M p.1 p.2 φ π := fun π ↦ by
      rw [hjbOperator_def, hjbOperator_def, hdx]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hdxx hnn]
    have hsup_le : (⨆ π : EuclideanSpace ℝ (Fin d),
          (hjbOperator M p.1 p.2 (dualValueFun M U) π : EReal)) ≤
        ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal) :=
      iSup_mono fun π ↦ EReal.coe_le_coe_iff.mpr (hL_le π)
    have hpj : p.1 < M.horizon ∧ p.2 ∈ discountedDom L M p.1 := by
      simpa only [jointDiscountedDom_def, Set.mem_ofPred_eq] using hp.1
    have hcl := classical_hjb_dualValueFun M hU hInada hPoly hθ hpj.1 hpj.2
    calc -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal)
        ≤ -((deriv (fun t ↦ dualValueFun M U t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 (dualValueFun M U) π : EReal) :=
          EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hdt)) hsup_le
      _ = 0 := hcl
  · have ht_min : IsLocalMinOn (fun t ↦ dualValueFun M U t p.2 - φ t p.2) (Set.Ici p.1) p.1 := by
      have hmaps : Tendsto (fun t : ℝ ↦ (t, p.2)) (𝓝[≥] p.1) (𝓝[D] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) (hsub_t p hp)
      exact hmaps hmin
    have hdt : deriv (fun t ↦ φ t p.2) p.1 ≤ deriv (fun t ↦ dualValueFun M U t p.2) p.1 := by
      have h1 := deriv_nonneg_of_isLocalMinOn_Ici
        ((hu_c12.2.1 p hp.1).sub (hφ.2.1 p ⟨hp, hpV⟩)) ht_min
      rw [deriv_sub (hu_c12.2.1 p hp.1) (hφ.2.1 p ⟨hp, hpV⟩)] at h1; linarith
    have hx_min : IsLocalMin (fun x ↦ dualValueFun M U p.1 x - φ p.1 x) p.2 := by
      have hmaps : Tendsto (fun x : ℝ ↦ (p.1, x)) (𝓝 p.2) (𝓝[D] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_const.prodMk continuous_id).continuousAt
          ((hsub_x p hp V hVopen hpV).mono fun _ h ↦ h.1)
      exact hmaps hmin
    have hdx : deriv (dualValueFun M U p.1) p.2 = deriv (φ p.1) p.2 := by
      have h1 := hx_min.deriv_eq_zero
      rw [deriv_fun_sub (hu_c12.2.2.2.1 p hp.1).1 (hφ.2.2.2.1 p ⟨hp, hpV⟩).1] at h1; linarith
    have hdxx : deriv (deriv (φ p.1)) p.2 ≤ deriv (deriv (dualValueFun M U p.1)) p.2 := by
      have hdiff_ev : ∀ᶠ x in 𝓝 p.2,
          DifferentiableAt ℝ (fun w ↦ dualValueFun M U p.1 w - φ p.1 w) x :=
        (hsub_x p hp V hVopen hpV).mono fun x hx ↦
          (hu_c12.2.2.2.1 (p.1, x) hx.1.1).1.sub (hφ.2.2.2.1 (p.1, x) hx).1
      have hderiv_ev : (fun x ↦ deriv (fun w ↦ dualValueFun M U p.1 w - φ p.1 w) x) =ᶠ[𝓝 p.2]
          fun x ↦ deriv (dualValueFun M U p.1) x - deriv (φ p.1) x :=
        (hsub_x p hp V hVopen hpV).mono fun x hx ↦
          deriv_fun_sub (hu_c12.2.2.2.1 (p.1, x) hx.1.1).1 (hφ.2.2.2.1 (p.1, x) hx).1
      have hdiff' : DifferentiableAt ℝ
          (deriv (fun w ↦ dualValueFun M U p.1 w - φ p.1 w)) p.2 :=
        ((hu_c12.2.2.2.1 p hp.1).2.sub (hφ.2.2.2.1 p ⟨hp, hpV⟩).2).congr_of_eventuallyEq hderiv_ev
      have h1 := deriv_deriv_nonneg_of_isLocalMin hdiff_ev hdiff' hx_min
      rw [hderiv_ev.deriv_eq,
        deriv_fun_sub (hu_c12.2.2.2.1 p hp.1).2 (hφ.2.2.2.1 p ⟨hp, hpV⟩).2] at h1
      linarith
    have hL_le : ∀ π : EuclideanSpace ℝ (Fin d),
        hjbOperator M p.1 p.2 φ π ≤ hjbOperator M p.1 p.2 (dualValueFun M U) π := fun π ↦ by
      rw [hjbOperator_def, hjbOperator_def, hdx]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin d, (M.vol.transpose.mulVec π.ofLp j) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hdxx hnn]
    have hsup_le : (⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal)) ≤
        ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 (dualValueFun M U) π : EReal) :=
      iSup_mono fun π ↦ EReal.coe_le_coe_iff.mpr (hL_le π)
    have hpj : p.1 < M.horizon ∧ p.2 ∈ discountedDom L M p.1 := by
      simpa only [jointDiscountedDom_def, Set.mem_ofPred_eq] using hp.1
    have hcl := classical_hjb_dualValueFun M hU hInada hPoly hθ hpj.1 hpj.2
    calc (0 : EReal)
        = -((deriv (fun t ↦ dualValueFun M U t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 (dualValueFun M U) π : EReal) :=
          hcl.symm
      _ ≤ -((deriv (fun t ↦ φ t p.2) p.1 : ℝ) : EReal) -
            ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 φ π : EReal) :=
          EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hdt)) hsup_le

/-- The primal dynamic control value function
`(t, x) ↦ discountedControlValue M U hW t.toNNReal T x` is a viscosity solution of the HJB equation
Eq. (5.7) on `nonnegJointDiscountedDom L M`. -/
theorem isHJBViscositySolutionOn_discountedControlValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {T : ℝ≥0} (hT : (T : ℝ) = M.horizon) :
    IsHJBViscositySolutionOn (nonnegJointDiscountedDom L M) M
      (fun t x ↦ discountedControlValue M U hW t.toNNReal T x) := by
  refine (isHJBViscositySolutionOn_dualValueFun M hU hInada hPoly hθ).congr fun p hp ↦ ?_
  rw [mem_nonnegJointDiscountedDom_iff] at hp
  have hcoe : (p.1.toNNReal : ℝ) = p.1 := Real.coe_toNNReal p.1 hp.1
  have hlt : p.1.toNNReal < T := by
    rw [← NNReal.coe_lt_coe, hcoe, hT]; exact hp.2.1
  have hmem : p.2 ∈ discountedDom L M (p.1.toNNReal : ℝ) := hcoe.symm ▸ hp.2.2
  rw [discountedControlValue_eq_dualValueFun M hW hc hθ hU hInada hPoly hT hlt hmem, hcoe]

/-- Classical HJB equation at any locally `C^{1,2}` point of a viscosity solution (Proposition 4.5.6
of Yong–Zhou, Eq. (5.8)). -/
theorem classical_hjb_of_isHJBViscositySolutionOn {D : Set (ℝ × ℝ)} {M : BlackScholesMarket d}
    {u : ℝ → ℝ → ℝ} (hu : IsHJBViscositySolutionOn D M u) {p : ℝ × ℝ} (hp : p ∈ D)
    {V : Set (ℝ × ℝ)} (hVopen : IsOpen V) (hpV : p ∈ V) (hc12 : IsC12On (D ∩ V) u) :
    -((deriv (fun t ↦ u t p.2) p.1 : ℝ) : EReal) -
      ⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M p.1 p.2 u π : EReal) = 0 := by
  have hzero : (fun q : ℝ × ℝ ↦ u q.1 q.2 - u q.1 q.2) = fun _ ↦ (0 : ℝ) := by
    ext q; exact sub_self _
  have hsub := hu.1.2 p hp V hVopen hpV u hc12 rfl (by rw [hzero]; exact isLocalMaxOn_const)
  have hsup := hu.2.2 p hp V hVopen hpV u hc12 rfl (by rw [hzero]; exact isLocalMinOn_const)
  exact le_antisymm hsub hsup

/-- Unbounded HJB Hamiltonian at any point where `∂_x φ(t, x) > 0`, `∂_{xx} φ(t, x) = 0`, and
`θ ≠ 0` (lines 1382–1386 of `main.tex`). -/
theorem iSup_hjbOperator_eq_top_of_deriv2_zero (M : BlackScholesMarket d)
    (hθ : M.marketPriceOfRisk ≠ 0) {t x : ℝ} {φ : ℝ → ℝ → ℝ}
    (hdx : 0 < deriv (φ t) x) (hdxx : deriv (deriv (φ t)) x = 0) :
    (⨆ π : EuclideanSpace ℝ (Fin d), (hjbOperator M t x φ π : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro R
  have hne : M.drift - M.rate • onesVec d ≠ 0 :=
    sub_ne_zero.mpr (M.marketPriceOfRisk_ne_zero_iff.mp hθ)
  have hnorm_pos : 0 < ‖M.drift - M.rate • onesVec d‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  let v : EuclideanSpace ℝ (Fin d) := M.drift - M.rate • onesVec d
  have hsum_sq : ∑ i : Fin d, (M.drift i - M.rate) * v i = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : v i = M.drift i - M.rate := by simp [v, onesVec_apply]
    rw [Real.norm_eq_abs, sq_abs, sq, hvi]
  let c : ℝ := max 0 ((R + 1 - M.rate * x * deriv (φ t) x) / (‖v‖ ^ 2 * deriv (φ t) x))
  let π : EuclideanSpace ℝ (Fin d) := c • v
  have hval : hjbOperator M t x φ π =
      M.rate * x * deriv (φ t) x + c * (‖v‖ ^ 2 * deriv (φ t) x) := by
    rw [hjbOperator_def, hdxx, mul_zero, add_zero]
    have hdrift : M.rate * (x - ∑ i, π i) + ∑ i, M.drift i * π i =
        M.rate * x + c * ‖v‖ ^ 2 := by
      rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      have hterm : ∑ i : Fin d, (M.drift i * π i - M.rate * π i) =
          c * ∑ i : Fin d, (M.drift i - M.rate) * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hπi : π i = c * v i := rfl
        rw [hπi]; ring
      rw [hterm, hsum_sq]
    rw [hdrift]; ring
  have hlt : R < hjbOperator M t x φ π := by
    rw [hval]
    have hpos : 0 < ‖v‖ ^ 2 * deriv (φ t) x := mul_pos hnorm_pos hdx
    have hc_ge : (R + 1 - M.rate * x * deriv (φ t) x) / (‖v‖ ^ 2 * deriv (φ t) x) ≤ c :=
      le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hc_ge hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
    (le_iSup (fun π : EuclideanSpace ℝ (Fin d) ↦ (hjbOperator M t x φ π : EReal)) π)

/-- Affine-interval HJB contradiction (lines 1382–1386 of `main.tex`): no viscosity supersolution
with `θ ≠ 0` can be locally `C^{1,2}` at a point where `∂_x u > 0` and `∂_{xx} u = 0`. -/
theorem not_hjb_supersolution_of_deriv_pos_deriv2_zero {D : Set (ℝ × ℝ)} {M : BlackScholesMarket d}
    (hθ : M.marketPriceOfRisk ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : IsHJBViscositySupersolutionOn D M u) {p : ℝ × ℝ} (hp : p ∈ D)
    {V : Set (ℝ × ℝ)} (hVopen : IsOpen V) (hpV : p ∈ V) (hc12 : IsC12On (D ∩ V) u)
    (hdx : 0 < deriv (u p.1) p.2) (hdxx : deriv (deriv (u p.1)) p.2 = 0) :
    False := by
  have hzero : (fun q : ℝ × ℝ ↦ u q.1 q.2 - u q.1 q.2) = fun _ ↦ (0 : ℝ) := by
    ext q; exact sub_self _
  have hsup := hu.2 p hp V hVopen hpV u hc12 rfl (by rw [hzero]; exact isLocalMinOn_const)
  rw [iSup_hjbOperator_eq_top_of_deriv2_zero M hθ hdx hdxx, EReal.sub_top] at hsup
  exact absurd hsup (not_le_of_gt (EReal.bot_lt_coe 0))

end ViscosityHJB

attribute [nolint defsWithUnderscore]
  nonnegJointDiscountedDom IsC12On IsHJBViscositySupersolutionOn IsHJBViscositySubsolutionOn
  IsHJBViscositySolutionOn

end Papers.arxiv_2604_14924
