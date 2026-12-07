module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Core Definitions for the Counterexample to the Kato Conjecture

This module sets up the canonical Hilbert-space operators on $L^2(\mathbb{R})$, the trace-class
predicate, the scaled arctangent commutators, the Kato strip and Kato class $K_a$, and the
statement of the Kato conjecture (`Papers.«arxiv-2608.07805».KatoConjecture`) from Rupert L. Frank
and
Paata Ivanisvili, *A counterexample to the Kato conjecture for positive commutators*
(`arXiv:2608.07805v1`).

## Main declarations

* `Papers.«arxiv-2608.07805».positionOp`, `Papers.«arxiv-2608.07805».isSelfAdjoint_positionOp`,
  `Papers.«arxiv-2608.07805».momentumOp`, `Papers.«arxiv-2608.07805».isSelfAdjoint_momentumOp`:
  the unbounded self-adjoint position operator $Q = x$ and momentum operator
  $P = \mathcal{F}_B^{-1} Q \mathcal{F}_B = -i \frac{d}{dx}$ on $L^2(\mathbb{R})$.
* `Papers.«arxiv-2608.07805».boundedBorelOfReal`, `Papers.«arxiv-2608.07805».positionBorelOp`,
  `Papers.«arxiv-2608.07805».momentumBorelOp`, `Papers.«arxiv-2608.07805».positionBorelOp_apply_ae`,
  `Papers.«arxiv-2608.07805».momentumBorelOp_eq_unitaryConj`: bounded Borel functional calculus
  operators $g(Q)$ and $f(P)$ for bounded measurable real functions.
* `Papers.«arxiv-2608.07805».katoCommutator`,
  `Papers.«arxiv-2608.07805».isSelfAdjoint_katoCommutator`,
  `Papers.«arxiv-2608.07805».katoCommutator_neg_neg`: the bounded self-adjoint commutator
  $i[f(P), g(Q)] = i(f(P)g(Q) - g(Q)f(P))$.
* `Papers.«arxiv-2608.07805».IsTraceClass`,
  `Papers.«arxiv-2608.07805».isTraceClass_iff_nuclearENorm_lt_top`,
  `Papers.«arxiv-2608.07805».isTraceClass_iff_summable_singularValue`: the trace-class operator
  predicate via `TauCeti.OperatorIdealFamily.traceClass`.
* `Papers.«arxiv-2608.07805».thetaFun`, `Papers.«arxiv-2608.07805».arctanScaled`,
  `Papers.«arxiv-2608.07805».commutatorArctanScaled`, `Papers.«arxiv-2608.07805».commutatorCs`,
  `Papers.«arxiv-2608.07805».mainCommutator`: the scaled arctangent functions $\vartheta_s(x) =
  \arctan(x/s)$ and $\arctan(a x)$, together with the commutators
  $i[\arctan(\alpha P), \arctan(\beta Q)]$, $C_s = i[\arctan(P/s), \arctan(Q/s)]$, and
  $C = i[\arctan(P), \arctan(Q)]$.
* `Papers.«arxiv-2608.07805».katoStrip`, `Papers.«arxiv-2608.07805».katoClass`,
  `Papers.«arxiv-2608.07805».KatoConjecture`: the strip
  $S_a = \{z \in \mathbb{C} : |\mathrm{Im}\, z| <
  a\}$, the Kato class $K_a$, and the conjectural converse to Kato's positivity criterion.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* Section 1 (`\label{thm:main}`, `\label{eq:main-positive}`): `positionOp`, `momentumOp`,
  `katoCommutator`, `IsTraceClass`, `mainCommutator`.
* Section 1 (`\label{eq:Kato-sign}`, `\label{conj:Kato}`, line 136): `katoStrip`, `katoClass`,
  `KatoConjecture`.
* Section 1 (`\label{prop:poscommgen}`) & Section 2 (`\label{eq:theta-s}`, `C_s`): `thetaFun`,
  `arctanScaled`, `commutatorArctanScaled`, `commutatorCs`.

-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2608_07805

/-! ### Position and momentum operators and their Borel functional calculi -/

/-- The unbounded position operator $Q$ on $L^2(\mathbb{R})$, acting as multiplication by the
coordinate function `id`. -/
def positionOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.mulRealLp (volume : Measure ℝ) id

/-- Definitional characterization of `positionOp`. -/
theorem positionOp_def :
    positionOp = MeasureTheory.mulRealLp (volume : Measure ℝ) id :=
  rfl

/-- The position operator `positionOp` is self-adjoint on `Lp ℂ 2 volume`. -/
theorem isSelfAdjoint_positionOp : IsSelfAdjoint positionOp :=
  MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure ℝ) id measurable_id.aemeasurable

/-- The unbounded momentum operator $P = -i \frac{d}{dx}$ on $L^2(\mathbb{R})$, defined as the
unitary conjugate $\mathcal{F}_B^{-1} Q \mathcal{F}_B$ of `positionOp` under the unitary
Bochner--Plancherel equivalence. -/
def momentumOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm positionOp

/-- Definitional characterization of `momentumOp`. -/
theorem momentumOp_def :
    momentumOp =
      LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm positionOp :=
  rfl

/-- The momentum operator `momentumOp` is self-adjoint on `Lp ℂ 2 volume`. -/
theorem isSelfAdjoint_momentumOp : IsSelfAdjoint momentumOp :=
  LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_positionOp

/-- Package a bounded measurable real-valued function `h : ℝ → ℝ` as a complex-valued
`TauCeti.BoundedBorelFunction ℝ`. -/
def boundedBorelOfReal (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bdd : ∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun x : ℝ ↦ (h x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hh_meas)
    (hh_bdd.elim fun C hC ↦ ⟨max C 0, le_max_right _ _, fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hC x).trans (le_max_left C 0)⟩)

/-- Pointwise evaluation of `boundedBorelOfReal`. -/
@[simp]
theorem boundedBorelOfReal_apply (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bdd : ∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) (x : ℝ) :
    boundedBorelOfReal h hh_meas hh_bdd x = (h x : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- Every `boundedBorelOfReal` symbol is self-adjoint in `BoundedBorelFunction ℝ`. -/
@[simp]
theorem star_boundedBorelOfReal (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bdd : ∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) :
    star (boundedBorelOfReal h hh_meas hh_bdd) = boundedBorelOfReal h hh_meas hh_bdd := by
  ext x
  simp

/-- Negation compatibility for `boundedBorelOfReal`. -/
theorem boundedBorelOfReal_neg (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_bdd : ∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C)
    (hh_neg_meas : Measurable (fun x ↦ -h x) := hh_meas.neg)
    (hh_neg_bdd : ∃ C : ℝ, ∀ x : ℝ, |-h x| ≤ C :=
      hh_bdd.elim fun C hC ↦ ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩) :
    boundedBorelOfReal (fun x ↦ -h x) hh_neg_meas hh_neg_bdd =
      -boundedBorelOfReal h hh_meas hh_bdd := by
  ext x
  simp

/-- Bounded Borel functional calculus $g(Q)$ for the position operator `positionOp`. -/
def positionBorelOp (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (positionOp.realSpectralPVM isSelfAdjoint_positionOp).integral
    (boundedBorelOfReal g hg_meas hg_bdd)

/-- Definitional characterization of `positionBorelOp`. -/
theorem positionBorelOp_def (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    positionBorelOp g hg_meas hg_bdd =
      (positionOp.realSpectralPVM isSelfAdjoint_positionOp).integral
        (boundedBorelOfReal g hg_meas hg_bdd) :=
  rfl

/-- Bounded Borel functional calculus $f(P)$ for the momentum operator `momentumOp`. -/
def momentumBorelOp (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (momentumOp.realSpectralPVM isSelfAdjoint_momentumOp).integral
    (boundedBorelOfReal f hf_meas hf_bdd)

/-- Definitional characterization of `momentumBorelOp`. -/
theorem momentumBorelOp_def (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    momentumBorelOp f hf_meas hf_bdd =
      (momentumOp.realSpectralPVM isSelfAdjoint_momentumOp).integral
        (boundedBorelOfReal f hf_meas hf_bdd) :=
  rfl

/-- For any bounded measurable real function `g`, `positionBorelOp g` is self-adjoint. -/
theorem isSelfAdjoint_positionBorelOp (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    IsSelfAdjoint (positionBorelOp g hg_meas hg_bdd) := by
  rw [IsSelfAdjoint, positionBorelOp_def, ← map_star, star_boundedBorelOfReal]

/-- For any bounded measurable real function `f`, `momentumBorelOp f` is self-adjoint. -/
theorem isSelfAdjoint_momentumBorelOp (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    IsSelfAdjoint (momentumBorelOp f hf_meas hf_bdd) := by
  rw [IsSelfAdjoint, momentumBorelOp_def, ← map_star, star_boundedBorelOfReal]

/-- The spectral projection-valued measure of `positionOp` equals the canonical multiplication
projection-valued measure `mulRealLpPVM volume id`. -/
theorem realSpectralPVM_positionOp_eq :
    positionOp.realSpectralPVM isSelfAdjoint_positionOp =
      MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id measurable_id := by
  refine (LinearPMap.eq_realSpectralPVM_of_integral_resolvent isSelfAdjoint_positionOp
    (hz := by simp) ?_).symm
  rw [positionOp_def]
  exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM
    (volume : Measure ℝ) id measurable_id (by simp)).symm

/-- Almost-everywhere pointwise action of `positionBorelOp g` on `L²(ℝ)` as multiplication by
`g`. -/
theorem positionBorelOp_apply_ae (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (positionBorelOp g hg_meas hg_bdd u : ℝ → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) * u x := by
  rw [positionBorelOp_def, realSpectralPVM_positionOp_eq]
  simpa only [boundedBorelOfReal_apply, id_eq] using
    MeasureTheory.coeFn_mulRealLpPVM_integral (volume : Measure ℝ) id measurable_id
      (boundedBorelOfReal g hg_meas hg_bdd) u

/-- Conjugation identity expressing `momentumBorelOp f` as the inverse-Fourier unitary conjugate
$\mathcal{F}_B^{-1} f(Q) \mathcal{F}_B$ of `positionBorelOp f`. -/
theorem momentumBorelOp_eq_unitaryConj (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    momentumBorelOp f hf_meas hf_bdd =
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm.conjStarAlgEquiv
        (positionBorelOp f hf_meas hf_bdd) := by
  rw [momentumBorelOp_def, positionBorelOp_def]
  have hpvm : momentumOp.realSpectralPVM isSelfAdjoint_momentumOp =
      (positionOp.realSpectralPVM isSelfAdjoint_positionOp).unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm :=
    LinearPMap.realSpectralPVM_unitaryConj
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ).symm isSelfAdjoint_positionOp
  rw [hpvm, TauCeti.ProjValMeasure.integral_unitaryConj]

/-- Negating `g` negates `positionBorelOp g`. -/
theorem positionBorelOp_neg (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C)
    (hg_neg_meas : Measurable (fun x ↦ -g x) := hg_meas.neg)
    (hg_neg_bdd : ∃ C : ℝ, ∀ x : ℝ, |-g x| ≤ C :=
      hg_bdd.elim fun C hC ↦ ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩) :
    positionBorelOp (fun x ↦ -g x) hg_neg_meas hg_neg_bdd =
      -positionBorelOp g hg_meas hg_bdd := by
  rw [positionBorelOp_def, positionBorelOp_def, boundedBorelOfReal_neg g hg_meas hg_bdd,
    map_neg]

/-- Negating `f` negates `momentumBorelOp f`. -/
theorem momentumBorelOp_neg (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
    (hf_neg_meas : Measurable (fun x ↦ -f x) := hf_meas.neg)
    (hf_neg_bdd : ∃ C : ℝ, ∀ x : ℝ, |-f x| ≤ C :=
      hf_bdd.elim fun C hC ↦ ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩) :
    momentumBorelOp (fun x ↦ -f x) hf_neg_meas hf_neg_bdd =
      -momentumBorelOp f hf_meas hf_bdd := by
  rw [momentumBorelOp_def, momentumBorelOp_def, boundedBorelOfReal_neg f hf_meas hf_bdd,
    map_neg]

/-- Almost-everywhere equal functions induce the same `positionBorelOp`. -/
theorem positionBorelOp_congr_ae {g₁ g₂ : ℝ → ℝ} {hg₁_meas : Measurable g₁}
    {hg₁_bdd : ∃ C : ℝ, ∀ x : ℝ, |g₁ x| ≤ C} {hg₂_meas : Measurable g₂}
    {hg₂_bdd : ∃ C : ℝ, ∀ x : ℝ, |g₂ x| ≤ C} (h_ae : g₁ =ᵐ[volume] g₂) :
    positionBorelOp g₁ hg₁_meas hg₁_bdd = positionBorelOp g₂ hg₂_meas hg₂_bdd := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [positionBorelOp_apply_ae g₁ hg₁_meas hg₁_bdd u,
    positionBorelOp_apply_ae g₂ hg₂_meas hg₂_bdd u, h_ae] with x h1 h2 hx
  rw [h1, h2, hx]

/-- Almost-everywhere equal functions induce the same `momentumBorelOp`. -/
theorem momentumBorelOp_congr_ae {f₁ f₂ : ℝ → ℝ} {hf₁_meas : Measurable f₁}
    {hf₁_bdd : ∃ C : ℝ, ∀ x : ℝ, |f₁ x| ≤ C} {hf₂_meas : Measurable f₂}
    {hf₂_bdd : ∃ C : ℝ, ∀ x : ℝ, |f₂ x| ≤ C} (h_ae : f₁ =ᵐ[volume] f₂) :
    momentumBorelOp f₁ hf₁_meas hf₁_bdd = momentumBorelOp f₂ hf₂_meas hf₂_bdd := by
  rw [momentumBorelOp_eq_unitaryConj, momentumBorelOp_eq_unitaryConj,
    positionBorelOp_congr_ae h_ae]

/-- The bounded Kato commutator $i[f(P), g(Q)] = i(f(P)g(Q) - g(Q)f(P))$ on $L^2(\mathbb{R})$ for
bounded measurable real functions $f, g : \mathbb{R} \to \mathbb{R}$. -/
def katoCommutator (f g : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.I •
    (momentumBorelOp f hf_meas hf_bdd * positionBorelOp g hg_meas hg_bdd -
      positionBorelOp g hg_meas hg_bdd * momentumBorelOp f hf_meas hf_bdd)

/-- Definitional characterization of `katoCommutator`. -/
theorem katoCommutator_def (f g : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd =
      Complex.I •
        (momentumBorelOp f hf_meas hf_bdd * positionBorelOp g hg_meas hg_bdd -
          positionBorelOp g hg_meas hg_bdd * momentumBorelOp f hf_meas hf_bdd) :=
  rfl

/-- Every `katoCommutator f g` is a bounded self-adjoint operator on `L²(ℝ)`. -/
theorem isSelfAdjoint_katoCommutator (f g : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    IsSelfAdjoint (katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', katoCommutator_def, map_smulₛₗ,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, map_sub,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_momentumBorelOp f hf_meas hf_bdd),
    ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_positionBorelOp g hg_meas hg_bdd),
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- Simultaneously negating both `f` and `g` leaves `katoCommutator f g` invariant:
$i[-f(P), -g(Q)] = i[f(P), g(Q)]$. -/
theorem katoCommutator_neg_neg (f g : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C)
    (hf_neg_meas : Measurable (fun x ↦ -f x) := hf_meas.neg)
    (hf_neg_bdd : ∃ C : ℝ, ∀ x : ℝ, |-f x| ≤ C :=
      hf_bdd.elim fun C hC ↦ ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩)
    (hg_neg_meas : Measurable (fun x ↦ -g x) := hg_meas.neg)
    (hg_neg_bdd : ∃ C : ℝ, ∀ x : ℝ, |-g x| ≤ C :=
      hg_bdd.elim fun C hC ↦ ⟨C, fun x ↦ by simpa [abs_neg] using hC x⟩) :
    katoCommutator (fun x ↦ -f x) (fun x ↦ -g x) hf_neg_meas hf_neg_bdd hg_neg_meas hg_neg_bdd =
      katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd := by
  rw [katoCommutator_def, katoCommutator_def,
    momentumBorelOp_neg f hf_meas hf_bdd hf_neg_meas hf_neg_bdd,
    positionBorelOp_neg g hg_meas hg_bdd hg_neg_meas hg_neg_bdd]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

/-- Almost-everywhere equal pairs `(f₁, g₁)` and `(f₂, g₂)` induce the same `katoCommutator`. -/
theorem katoCommutator_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ} {hf₁_meas : Measurable f₁}
    {hf₁_bdd : ∃ C : ℝ, ∀ x : ℝ, |f₁ x| ≤ C} {hg₁_meas : Measurable g₁}
    {hg₁_bdd : ∃ C : ℝ, ∀ x : ℝ, |g₁ x| ≤ C} {hf₂_meas : Measurable f₂}
    {hf₂_bdd : ∃ C : ℝ, ∀ x : ℝ, |f₂ x| ≤ C} {hg₂_meas : Measurable g₂}
    {hg₂_bdd : ∃ C : ℝ, ∀ x : ℝ, |g₂ x| ≤ C} (hf_ae : f₁ =ᵐ[volume] f₂)
    (hg_ae : g₁ =ᵐ[volume] g₂) :
    katoCommutator f₁ g₁ hf₁_meas hf₁_bdd hg₁_meas hg₁_bdd =
      katoCommutator f₂ g₂ hf₂_meas hf₂_bdd hg₂_meas hg₂_bdd := by
  rw [katoCommutator_def, katoCommutator_def,
    momentumBorelOp_congr_ae hf_ae, positionBorelOp_congr_ae hg_ae]

/-! ### Trace-class operators -/

/-- A bounded operator `T : H →L[ℂ] H` on a complex Hilbert space is **trace class** if it lies
in the finite-gauge submodule of `TauCeti.OperatorIdealFamily.traceClass ℂ`. -/
def IsTraceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

/-- Definitional characterization of `IsTraceClass`. -/
theorem isTraceClass_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsTraceClass T =
      (T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :=
  rfl

/-- An operator is trace class if and only if its nuclear gauge `T.nuclearENorm` is finite. -/
@[simp]
theorem isTraceClass_iff_nuclearENorm_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    IsTraceClass T ↔ T.nuclearENorm < ∞ := by
  rw [isTraceClass_def, TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- An operator is trace class if and only if its singular / approximation numbers are summable. -/
theorem isTraceClass_iff_summable_singularValue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    IsTraceClass T ↔ Summable T.singularValue := by
  rw [isTraceClass_def, TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]

section TraceClassAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The zero operator is trace class. -/
theorem isTraceClass_zero : IsTraceClass (0 : H →L[ℂ] H) := by
  rw [isTraceClass_def]
  exact Submodule.zero_mem _

/-- The sum of two trace-class operators is trace class. -/
theorem IsTraceClass.add {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S + T) := by
  rw [isTraceClass_def] at hS hT ⊢
  exact Submodule.add_mem _ hS hT

/-- The negation of a trace-class operator is trace class. -/
theorem IsTraceClass.neg {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass (-T) := by
  rw [isTraceClass_def] at hT ⊢
  exact Submodule.neg_mem _ hT

/-- The difference of two trace-class operators is trace class. -/
theorem IsTraceClass.sub {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S - T) := by
  rw [isTraceClass_def] at hS hT ⊢
  exact Submodule.sub_mem _ hS hT

/-- A scalar multiple of a trace-class operator is trace class. -/
theorem IsTraceClass.smul {T : H →L[ℂ] H} (c : ℂ) (hT : IsTraceClass T) :
    IsTraceClass (c • T) := by
  rw [isTraceClass_def] at hT ⊢
  exact Submodule.smul_mem _ c hT

/-- Left composition with any bounded operator preserves the trace-class property. -/
theorem IsTraceClass.comp_left (L : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (L ∘L T) := by
  rw [isTraceClass_def] at hT ⊢
  exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule L hT

/-- Right composition with any bounded operator preserves the trace-class property. -/
theorem IsTraceClass.comp_right {T : H →L[ℂ] H} (hT : IsTraceClass T) (R : H →L[ℂ] H) :
    IsTraceClass (T ∘L R) := by
  rw [isTraceClass_def] at hT ⊢
  exact TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hT R

/-- Taking the Hilbert-space adjoint preserves the trace-class property in both directions. -/
theorem isTraceClass_adjoint_iff (T : H →L[ℂ] H) :
    IsTraceClass (ContinuousLinearMap.adjoint T) ↔ IsTraceClass T := by
  simp only [isTraceClass_iff_nuclearENorm_lt_top, ContinuousLinearMap.nuclearENorm_adjoint]

/-- The adjoint of a trace-class operator is trace class. -/
theorem IsTraceClass.adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (ContinuousLinearMap.adjoint T) :=
  (isTraceClass_adjoint_iff T).2 hT

/-- The product `S† ∘L T` of two Hilbert--Schmidt operators is trace class. -/
theorem IsTraceClass.of_adjoint_comp {S T : H →L[ℂ] H} (hS : S.IsHilbertSchmidt)
    (hT : T.IsHilbertSchmidt) : IsTraceClass (ContinuousLinearMap.adjoint S ∘L T) :=
  (isTraceClass_iff_nuclearENorm_lt_top _).2 (hS.nuclearENorm_adjoint_comp_lt_top hT)

/-- The product `S ∘L T` of two Hilbert--Schmidt operators is trace class. -/
theorem IsTraceClass.of_comp {S T : H →L[ℂ] H} (hS : S.IsHilbertSchmidt)
    (hT : T.IsHilbertSchmidt) : IsTraceClass (S ∘L T) := by
  have h : S ∘L T = ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint S) ∘L T := by
    simp
  rw [h]
  exact IsTraceClass.of_adjoint_comp hS.adjoint hT

end TraceClassAPI

/-! ### Scaled arctangent family and commutators -/

/-- The rescaled arctangent symbol $\vartheta_s(x) = \arctan(x / s)$. -/
def thetaFun (s x : ℝ) : ℝ := Real.arctan (x / s)

/-- Definitional characterization of `thetaFun`. -/
theorem thetaFun_def (s x : ℝ) : thetaFun s x = Real.arctan (x / s) := rfl

/-- `thetaFun s` is continuous on `ℝ` for every `s : ℝ`. -/
@[fun_prop]
theorem continuous_thetaFun (s : ℝ) : Continuous (thetaFun s) :=
  Real.continuous_arctan.comp (continuous_id.div_const s)

/-- `thetaFun s` is measurable on `ℝ` for every `s : ℝ`. -/
@[fun_prop]
theorem measurable_thetaFun (s : ℝ) : Measurable (thetaFun s) :=
  (continuous_thetaFun s).measurable

/-- Uniform bound $|\vartheta_s(x)| \le \pi / 2$. -/
theorem abs_thetaFun_le (s x : ℝ) : |thetaFun s x| ≤ Real.pi / 2 :=
  (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le

/-- The multiplicatively scaled arctangent symbol $x \mapsto \arctan(a x)$. -/
def arctanScaled (a x : ℝ) : ℝ := Real.arctan (a * x)

/-- Definitional characterization of `arctanScaled`. -/
theorem arctanScaled_def (a x : ℝ) : arctanScaled a x = Real.arctan (a * x) := rfl

/-- `arctanScaled a` is continuous on `ℝ` for every `a : ℝ`. -/
@[fun_prop]
theorem continuous_arctanScaled (a : ℝ) : Continuous (arctanScaled a) :=
  Real.continuous_arctan.comp (continuous_const.mul continuous_id)

/-- `arctanScaled a` is measurable on `ℝ` for every `a : ℝ`. -/
@[fun_prop]
theorem measurable_arctanScaled (a : ℝ) : Measurable (arctanScaled a) :=
  (continuous_arctanScaled a).measurable

/-- Uniform bound $|\arctan(a x)| \le \pi / 2$. -/
theorem abs_arctanScaled_le (a x : ℝ) : |arctanScaled a x| ≤ Real.pi / 2 :=
  (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le

/-- Negating the scaling parameter negates `arctanScaled`. -/
@[simp]
theorem arctanScaled_neg (a x : ℝ) : arctanScaled (-a) x = -arctanScaled a x := by
  rw [arctanScaled_def, arctanScaled_def, neg_mul, Real.arctan_neg]

/-- Unit scaling recovers `Real.arctan`. -/
@[simp]
theorem arctanScaled_one (x : ℝ) : arctanScaled 1 x = Real.arctan x := by
  rw [arctanScaled_def, one_mul]

/-- Function-level unit scaling identity `arctanScaled 1 = Real.arctan`. -/
theorem arctanScaled_one_eq : arctanScaled 1 = Real.arctan :=
  funext arctanScaled_one

/-- Inverse scaling relates `arctanScaled` to `thetaFun`: `arctanScaled s⁻¹ = thetaFun s`. -/
theorem arctanScaled_inv_eq_thetaFun (s : ℝ) : arctanScaled s⁻¹ = thetaFun s := by
  funext x
  rw [arctanScaled_def, thetaFun_def, div_eq_inv_mul]

/-- Pointwise evaluation of `arctanScaled_inv_eq_thetaFun`. -/
@[simp]
theorem arctanScaled_inv_apply (s x : ℝ) : arctanScaled s⁻¹ x = thetaFun s x :=
  congrFun (arctanScaled_inv_eq_thetaFun s) x

/-- The scaled arctangent commutator $i[\arctan(\alpha P), \arctan(\beta Q)]$ on
$L^2(\mathbb{R})$. -/
def commutatorArctanScaled (α β : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  katoCommutator (arctanScaled α) (arctanScaled β) (measurable_arctanScaled α)
    ⟨Real.pi / 2, abs_arctanScaled_le α⟩ (measurable_arctanScaled β)
    ⟨Real.pi / 2, abs_arctanScaled_le β⟩

/-- Definitional characterization of `commutatorArctanScaled`. -/
theorem commutatorArctanScaled_def (α β : ℝ) :
    commutatorArctanScaled α β =
      katoCommutator (arctanScaled α) (arctanScaled β) (measurable_arctanScaled α)
        ⟨Real.pi / 2, abs_arctanScaled_le α⟩ (measurable_arctanScaled β)
        ⟨Real.pi / 2, abs_arctanScaled_le β⟩ :=
  rfl

/-- `commutatorArctanScaled α β` is self-adjoint for all `α, β : ℝ`. -/
theorem isSelfAdjoint_commutatorArctanScaled (α β : ℝ) :
    IsSelfAdjoint (commutatorArctanScaled α β) :=
  isSelfAdjoint_katoCommutator ..

/-- Simultaneously negating `α` and `β` leaves `commutatorArctanScaled α β` invariant. -/
theorem commutatorArctanScaled_neg_neg (α β : ℝ) :
    commutatorArctanScaled (-α) (-β) = commutatorArctanScaled α β := by
  have hf : arctanScaled (-α) =ᵐ[volume] fun x ↦ -arctanScaled α x :=
    Filter.Eventually.of_forall (arctanScaled_neg α)
  have hg : arctanScaled (-β) =ᵐ[volume] fun x ↦ -arctanScaled β x :=
    Filter.Eventually.of_forall (arctanScaled_neg β)
  rw [commutatorArctanScaled_def, commutatorArctanScaled_def]
  exact (katoCommutator_congr_ae hf hg).trans
    (katoCommutator_neg_neg (arctanScaled α) (arctanScaled β)
      (measurable_arctanScaled α) ⟨Real.pi / 2, abs_arctanScaled_le α⟩
      (measurable_arctanScaled β) ⟨Real.pi / 2, abs_arctanScaled_le β⟩)

/-- The symmetric scaled commutator family $C_s = i[\arctan(P/s), \arctan(Q/s)]$ on
$L^2(\mathbb{R})$. -/
def commutatorCs (s : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  commutatorArctanScaled s⁻¹ s⁻¹

/-- Definitional characterization of `commutatorCs`. -/
theorem commutatorCs_def (s : ℝ) : commutatorCs s = commutatorArctanScaled s⁻¹ s⁻¹ := rfl

/-- Expression of `commutatorCs s` directly in terms of `thetaFun s`:
$C_s = i[\vartheta_s(P), \vartheta_s(Q)]$. -/
theorem commutatorCs_eq_thetaFun (s : ℝ) :
    commutatorCs s =
      katoCommutator (thetaFun s) (thetaFun s) (measurable_thetaFun s)
        ⟨Real.pi / 2, abs_thetaFun_le s⟩ (measurable_thetaFun s)
        ⟨Real.pi / 2, abs_thetaFun_le s⟩ := by
  rw [commutatorCs_def, commutatorArctanScaled_def]
  exact katoCommutator_congr_ae
    (Filter.Eventually.of_forall (arctanScaled_inv_apply s))
    (Filter.Eventually.of_forall (arctanScaled_inv_apply s))

/-- `commutatorCs s` is self-adjoint for every `s : ℝ`. -/
theorem isSelfAdjoint_commutatorCs (s : ℝ) : IsSelfAdjoint (commutatorCs s) :=
  isSelfAdjoint_commutatorArctanScaled s⁻¹ s⁻¹

/-- The main counterexample commutator $C = i[\arctan(P), \arctan(Q)]$ on $L^2(\mathbb{R})$. -/
def mainCommutator : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  commutatorArctanScaled 1 1

/-- Definitional characterization of `mainCommutator`. -/
theorem mainCommutator_def : mainCommutator = commutatorArctanScaled 1 1 := rfl

/-- `mainCommutator` equals `commutatorCs 1`. -/
theorem mainCommutator_eq_commutatorCs_one : mainCommutator = commutatorCs 1 := by
  rw [mainCommutator_def, commutatorCs_def, inv_one]

/-- `mainCommutator` is self-adjoint. -/
theorem isSelfAdjoint_mainCommutator : IsSelfAdjoint mainCommutator :=
  isSelfAdjoint_commutatorArctanScaled 1 1

/-! ### Kato strip, Kato class, and the Kato conjecture -/

/-- The open horizontal strip $S_a = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < a\}$. (When
$a \le 0$, $S_a = \emptyset$.) -/
def katoStrip (a : ℝ) : Set ℂ := {z : ℂ | |z.im| < a}

/-- Definitional characterization of `katoStrip`. -/
theorem katoStrip_def (a : ℝ) : katoStrip a = {z : ℂ | |z.im| < a} := rfl

/-- Membership characterization for `katoStrip`. -/
@[simp, grind =]
theorem mem_katoStrip_iff (a : ℝ) (z : ℂ) : z ∈ katoStrip a ↔ |z.im| < a := Iff.rfl

/-- `katoStrip a` is an open subset of `ℂ`. -/
theorem isOpen_katoStrip (a : ℝ) : IsOpen (katoStrip a) := by
  rw [katoStrip_def]
  exact isOpen_lt (by fun_prop) continuous_const

/-- `katoStrip a` is a real-convex subset of `ℂ`. -/
theorem convex_katoStrip (a : ℝ) : Convex ℝ (katoStrip a) := by
  intro x hx y hy t u ht hu htu
  rw [mem_katoStrip_iff] at hx hy ⊢
  have him : (t • x + u • y).im = t * x.im + u * y.im := by simp
  rw [him]
  have hle : |t * x.im + u * y.im| ≤ t * |x.im| + u * |y.im| := by
    calc |t * x.im + u * y.im| ≤ |t * x.im| + |u * y.im| := abs_add_le _ _
      _ = t * |x.im| + u * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hu]
  refine hle.trans_lt ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, zero_add] at htu ⊢
    simpa [htu] using hy
  · have h1 : t * |x.im| < t * a := mul_lt_mul_of_pos_left hx ht_pos
    have h2 : u * |y.im| ≤ u * a := mul_le_mul_of_nonneg_left hy.le hu
    calc t * |x.im| + u * |y.im| < t * a + u * a := add_lt_add_of_lt_of_le h1 h2
      _ = a := by rw [← add_mul, htu, one_mul]

/-- `katoStrip a` is preconnected in `ℂ`. -/
theorem isPreconnected_katoStrip (a : ℝ) : IsPreconnected (katoStrip a) :=
  (convex_katoStrip a).isPreconnected

/-- Every real number lies in `katoStrip a` whenever `0 < a`. -/
theorem ofReal_mem_katoStrip {a : ℝ} (ha : 0 < a) (x : ℝ) : (x : ℂ) ∈ katoStrip a := by
  simpa [mem_katoStrip_iff] using ha

/-- `katoStrip a` is connected whenever `0 < a`. -/
theorem isConnected_katoStrip {a : ℝ} (ha : 0 < a) : IsConnected (katoStrip a) :=
  ⟨⟨(0 : ℝ), ofReal_mem_katoStrip ha 0⟩, isPreconnected_katoStrip a⟩

/-- Monotonicity of `katoStrip`: `a ≤ b` implies `katoStrip a ⊆ katoStrip b`. -/
theorem katoStrip_mono {a b : ℝ} (hab : a ≤ b) : katoStrip a ⊆ katoStrip b :=
  fun _ hz ↦ lt_of_lt_of_le hz hab

/-- The Kato class $K_a$ of bounded real-valued functions $h : \mathbb{R} \to \mathbb{R}$
admitting a complex-differentiable continuation $H$ to `katoStrip a` satisfying
$\mathrm{Im}\, H(z)\, \mathrm{Im}\, z \ge 0$ on `katoStrip a`. -/
def katoClass (a : ℝ) : Set (ℝ → ℝ) :=
  {h : ℝ → ℝ | (∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) ∧
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (katoStrip a) ∧
      (∀ x : ℝ, H (x : ℂ) = (h x : ℂ)) ∧
      ∀ z ∈ katoStrip a, 0 ≤ (H z).im * z.im}

/-- Definitional characterization of `katoClass`. -/
theorem katoClass_def (a : ℝ) :
    katoClass a =
      {h : ℝ → ℝ | (∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) ∧
        ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (katoStrip a) ∧
          (∀ x : ℝ, H (x : ℂ) = (h x : ℂ)) ∧
          ∀ z ∈ katoStrip a, 0 ≤ (H z).im * z.im} :=
  rfl

/-- Membership characterization for `katoClass`. -/
@[simp, grind =]
theorem mem_katoClass_iff (a : ℝ) (h : ℝ → ℝ) :
    h ∈ katoClass a ↔
      (∃ C : ℝ, ∀ x : ℝ, |h x| ≤ C) ∧
        ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (katoStrip a) ∧
          (∀ x : ℝ, H (x : ℂ) = (h x : ℂ)) ∧
          ∀ z ∈ katoStrip a, 0 ≤ (H z).im * z.im :=
  Iff.rfl

/-- Every function in `katoClass a` is continuous on `ℝ` whenever `0 < a`. -/
theorem continuous_of_mem_katoClass {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hh : h ∈ katoClass a) :
    Continuous h := by
  rcases hh with ⟨_, H, hH_diff, hH_real, _⟩
  have hH_cont : Continuous fun x : ℝ ↦ (H (x : ℂ)).re := by
    rw [continuous_iff_continuousAt]
    intro x
    have hAt : ContinuousAt H (x : ℂ) :=
      hH_diff.continuousOn.continuousAt
        ((isOpen_katoStrip a).mem_nhds (ofReal_mem_katoStrip ha x))
    exact (Complex.continuous_re.continuousAt.comp hAt).comp
      Complex.continuous_ofReal.continuousAt
  refine hH_cont.congr fun x ↦ ?_
  simp [hH_real x]

/-- Every function in `katoClass a` is measurable on `ℝ` whenever `0 < a`. -/
theorem measurable_of_mem_katoClass {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hh : h ∈ katoClass a) :
    Measurable h :=
  (continuous_of_mem_katoClass ha hh).measurable

/-- Restriction to a smaller strip preserves membership in the Kato class: if `a ≤ b`, then
`katoClass b ⊆ katoClass a`. -/
theorem katoClass_mono {a b : ℝ} (hab : a ≤ b) : katoClass b ⊆ katoClass a := by
  rintro h ⟨hbdd, H, hH_diff, hH_real, hH_sign⟩
  exact ⟨hbdd, H, hH_diff.mono (katoStrip_mono hab), hH_real,
    fun z hz ↦ hH_sign z (katoStrip_mono hab hz)⟩

/-- **The Kato conjecture** (Herbst--Kriete formulation): if $f, g : \mathbb{R} \to \mathbb{R}$ are
bounded measurable functions such that $i[f(P), g(Q)] \ge 0$ and $i[f(P), g(Q)] \ne 0$, then
there exist $a, b > 0$ with $a b = \pi / 2$ and versions $f' = f$ a.e., $g' = g$ a.e. such that
either $f' \in K_a$ and $g' \in K_b$, or $-f' \in K_a$ and $-g' \in K_b$. -/
def KatoConjecture : Prop :=
  ∀ (f g : ℝ → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C),
    0 ≤ katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd →
    katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd ≠ 0 →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = Real.pi / 2 ∧
      ∃ f' g' : ℝ → ℝ, f' =ᵐ[volume] f ∧ g' =ᵐ[volume] g ∧
        ((f' ∈ katoClass a ∧ g' ∈ katoClass b) ∨
          ((fun x ↦ -f' x) ∈ katoClass a ∧ (fun x ↦ -g' x) ∈ katoClass b))

/-- Definitional characterization of `KatoConjecture`. -/
theorem katoConjecture_def :
    KatoConjecture =
      (∀ (f g : ℝ → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
        (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C),
        0 ≤ katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd →
        katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd ≠ 0 →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = Real.pi / 2 ∧
          ∃ f' g' : ℝ → ℝ, f' =ᵐ[volume] f ∧ g' =ᵐ[volume] g ∧
            ((f' ∈ katoClass a ∧ g' ∈ katoClass b) ∨
              ((fun x ↦ -f' x) ∈ katoClass a ∧ (fun x ↦ -g' x) ∈ katoClass b))) :=
  rfl

/-- Unfolding equivalence for `KatoConjecture`. -/
theorem katoConjecture_iff :
    KatoConjecture ↔
      ∀ (f g : ℝ → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C)
        (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C),
        0 ≤ katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd →
        katoCommutator f g hf_meas hf_bdd hg_meas hg_bdd ≠ 0 →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = Real.pi / 2 ∧
          ∃ f' g' : ℝ → ℝ, f' =ᵐ[volume] f ∧ g' =ᵐ[volume] g ∧
            ((f' ∈ katoClass a ∧ g' ∈ katoClass b) ∨
              ((fun x ↦ -f' x) ∈ katoClass a ∧ (fun x ↦ -g' x) ∈ katoClass b)) :=
  Iff.rfl

end Papers.arxiv_2608_07805
