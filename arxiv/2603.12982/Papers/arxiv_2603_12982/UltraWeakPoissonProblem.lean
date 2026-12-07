module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2603_12982.WeakPoissonProblem

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Ultra-Weak Problem with Distributional $H^{-2}$ Source $\delta'$

Formalization of the ultra-weak 1D boundary value problem $-u'' = \delta'$ with $u(\pm 1) = 0$
on $\Omega = (-1, 1) \subset \mathbb{R}$, its discontinuous $L^2(-1, 1) \setminus H^1(-1, 1)$
exact solution, Adjoint Ritz initialization, Equation (29) sign-discrepancy counterexamples, and
repaired step functional studied in Section 5.2 of `arXiv:2603.12982v2`:

- Hilbert test space `H2DirichletUnitInterval` ($H^2(-1, 1) \cap H^1_0(-1, 1)$) with inner
  product $(v, w)_V = (-v'', -w'')_{L^2(-1, 1)}$, two-sided `Wkp` norm equivalence, and linear
  isometry equivalence `negSecondDerivIso : H2DirichletUnitInterval ≃ₗᵢ[ℝ] L2UnitInterval`.
- Ultra-weak form `ultraWeakPoissonBilin` (trial and test inf--sup constant $1$) and source
  pairing $\langle \delta', v \rangle = -\bar{v}'(0)$ (`negDiracDerivPairing`).
- Exact discontinuous solution $u^*(x) = \tfrac{1}{2}(x + 1) - H(x)$ (`ultraWeakExactSol`),
  $\|u^*\|_{L^2}^2 = 1 / 6$, non-membership in $H^1(-1, 1)$
  (`not_exists_w1p_ae_eq_ultraWeakExactFun`), and unique ultra-weak solvability.
- Adjoint Ritz objective `ultraWeakInitRitzObj`, sign-discrepancy analysis of
  `ultraWeakStepObjPrinted`, and exact error recovery for `ultraWeakStepObj`.

## Main declarations

* `Papers.arxiv_2603_12982.H2DirichletSubmodule`,
  `Papers.arxiv_2603_12982.H2DirichletUnitInterval`,
  `Papers.arxiv_2603_12982.negSecondDerivIso`,
  `Papers.arxiv_2603_12982.negSecondDerivEquiv`, `Papers.arxiv_2603_12982.negSecondDerivOp`.
* `Papers.arxiv_2603_12982.ultraWeakPoissonBilin`,
  `Papers.arxiv_2603_12982.negDiracDerivPairing`, `Papers.arxiv_2603_12982.heavisideStep`,
  `Papers.arxiv_2603_12982.ultraWeakExactFun`, `Papers.arxiv_2603_12982.ultraWeakExactSol`,
  `Papers.arxiv_2603_12982.norm_ultraWeakExactSol_sq`,
  `Papers.arxiv_2603_12982.not_exists_w1p_ae_eq_ultraWeakExactFun`,
  `Papers.arxiv_2603_12982.existsUnique_ultraWeakPoisson`.
* `Papers.arxiv_2603_12982.ultraWeakInitRitzObj`,
  `Papers.arxiv_2603_12982.ultraWeakStepObjPrinted`,
  `Papers.arxiv_2603_12982.ultraWeakStepMinPrinted_exactSol_ne_zero`,
  `Papers.arxiv_2603_12982.ultraWeakStepPrinted_update_exactSol`,
  `Papers.arxiv_2603_12982.not_tendsto_ultraWeakIterPrinted`,
  `Papers.arxiv_2603_12982.ultraWeakStepObj`,
  `Papers.arxiv_2603_12982.isLeast_ultraWeakStepObj`,
  `Papers.arxiv_2603_12982.forall_ultraWeakStepObj_le_iff`.

## Source correspondence

* `main.tex` (`arXiv:2603.12982v2`):
  * `\label{eq:Elliptic-ode-ultraweak}` (Section 5.2, Equations (28)--(29), lines 863--943):
    `H2DirichletUnitInterval`, `negSecondDerivIso`, `ultraWeakPoissonBilin`,
    `negDiracDerivPairing`, `ultraWeakExactSol`, `not_exists_w1p_ae_eq_ultraWeakExactFun`,
    `existsUnique_ultraWeakPoisson`, `ultraWeakInitRitzObj`, `ultraWeakStepObjPrinted`,
    `ultraWeakStepObj`.

## Formalization Notes

* In `arXiv:2603.12982v2`, Section 5.2, Equation (29) (`main.tex`, line 884), the Uzawa step
  functional for the ultra-weak problem is printed with `+ u^k(x) r_\theta''(x)` inside the
  integral:
  $\int_\Omega \bigl[\tfrac{1}{2}(r_\theta''(x))^2 + u^k(x) r_\theta''(x)\bigr]\,dx + r_\theta'(0)$.
  Because $B' r = -r''$ (`main.tex`, line 878), the abstract ultra-weak step functional
  $\tfrac{1}{2}\|B' r\|_{L^2}^2 + b(u^k, r) - \ell(r)$ from Section 2.5.3
  (`\eqref{eq:UzawaUltraweak_ap1}`, `main.tex`, line 374) has $+ b(u^k, r) = +(u^k, -r'')_{L^2} =
  -\int_\Omega u^k(x) r''(x)\,dx$. With the printed `+` sign (`ultraWeakStepObjPrinted`), the
  unique global minimizer (`ultraWeakStepMinPrinted`) satisfies $-r'' = u^k + u^*$ rather than
  $u^* - u^k$: starting at the exact solution $u^0 = u^*$ yields $u^1 = 3 u^* \ne u^*$, and the
  induced iterate sequence `ultraWeakIterPrinted` diverges (`not_tendsto_ultraWeakIterPrinted`).
  Replacing `+ u^k r''` by `- u^k r''` (`ultraWeakStepObj`) restores exact error recovery
  $-r'' = u^* - u^k$ (`negSecondDerivOp_ultraWeakStepMin`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_12982

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

local instance : IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) := ⟨by simp⟩
local instance : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

private lemma intervalIntegrable_split_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable f volume (-1) 0 ∧ IntervalIntegrable f volume 0 1 := by
  have h0 : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le neg_one_lt_one.le]; norm_num
  exact ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc h0),
    hf.mono_set (uIcc_subset_uIcc h0 right_mem_uIcc)⟩

/-! ### Section 5.2: Ultra-weak 1D problem on $L^2(-1, 1) \times (H^2(-1, 1) \cap H^1_0(-1, 1))$ -/

/-- The submodule of `W^{2,2}(-1, 1)` modeling $H^2(-1, 1) \cap H^1_0(-1, 1)$. -/
def H2DirichletSubmodule : Submodule ℝ (TauCeti.Wkp volume unitOpenInterval 2 2) :=
  ((TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule).comap
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := unitOpenInterval) (p := 2) 1).toLinearMap

/-- Definitional unfolding of `H2DirichletSubmodule`. -/
theorem h2DirichletSubmodule_def : H2DirichletSubmodule =
    ((TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule).comap
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := unitOpenInterval) (p := 2) 1).toLinearMap :=
  rfl

theorem mem_h2DirichletSubmodule_iff (v : TauCeti.Wkp volume unitOpenInterval 2 2) :
    v ∈ H2DirichletSubmodule ↔
      TauCeti.Wkp.firstOrder 1 v ∈ TauCeti.w1p0Submodule volume unitOpenInterval 2 := by
  rw [h2DirichletSubmodule_def, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    TauCeti.Wkp.firstOrderL_apply, ClosedSubmodule.mem_toSubmodule_iff]

/-- The Hilbert test space $H^2(-1, 1) \cap H^1_0(-1, 1)$ equipped with the adjoint graph inner
product $(v, w)_V = (-v'', -w'')_{L^2(-1, 1)}$. -/
@[ext]
structure H2DirichletUnitInterval where
  /-- Underlying element of `H2DirichletSubmodule`. -/
  toSubmodule : H2DirichletSubmodule

namespace H2DirichletUnitInterval

/-- Underlying `W^{2,2}(-1, 1)` Sobolev element. -/
def val (v : H2DirichletUnitInterval) : TauCeti.Wkp volume unitOpenInterval 2 2 :=
  v.toSubmodule.1

/-- Homogeneous Dirichlet membership of `v.val`. -/
theorem val_mem (v : H2DirichletUnitInterval) : v.val ∈ H2DirichletSubmodule :=
  v.toSubmodule.2

@[ext]
theorem ext_val {u v : H2DirichletUnitInterval} (h : u.val = v.val) : u = v :=
  H2DirichletUnitInterval.ext (Subtype.ext h)

instance instAddCommGroup : AddCommGroup H2DirichletUnitInterval where
  add u v := ⟨u.toSubmodule + v.toSubmodule⟩
  add_assoc _ _ _ := H2DirichletUnitInterval.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := H2DirichletUnitInterval.ext (zero_add _)
  add_zero _ := H2DirichletUnitInterval.ext (add_zero _)
  nsmul n u := ⟨n • u.toSubmodule⟩
  nsmul_zero _ := H2DirichletUnitInterval.ext (zero_smul ℕ _)
  nsmul_succ n u := H2DirichletUnitInterval.ext (succ_nsmul u.toSubmodule n)
  neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  sub_eq_add_neg _ _ := H2DirichletUnitInterval.ext (sub_eq_add_neg _ _)
  zsmul n u := ⟨n • u.toSubmodule⟩
  zsmul_zero' _ := H2DirichletUnitInterval.ext (zero_smul ℤ _)
  zsmul_succ' n u := H2DirichletUnitInterval.ext (SubNegMonoid.zsmul_succ' n u.toSubmodule)
  zsmul_neg' n u := H2DirichletUnitInterval.ext (SubNegMonoid.zsmul_neg' n u.toSubmodule)
  neg_add_cancel _ := H2DirichletUnitInterval.ext (neg_add_cancel _)
  add_comm _ _ := H2DirichletUnitInterval.ext (add_comm _ _)

instance instModule : Module ℝ H2DirichletUnitInterval where
  smul c u := ⟨c • u.toSubmodule⟩
  one_smul _ := H2DirichletUnitInterval.ext (one_smul ℝ _)
  mul_smul _ _ _ := H2DirichletUnitInterval.ext (mul_smul _ _ _)
  smul_zero _ := H2DirichletUnitInterval.ext (smul_zero _)
  smul_add _ _ _ := H2DirichletUnitInterval.ext (smul_add _ _ _)
  add_smul _ _ _ := H2DirichletUnitInterval.ext (add_smul _ _ _)
  zero_smul _ := H2DirichletUnitInterval.ext (zero_smul ℝ _)

@[simp] theorem val_zero : (0 : H2DirichletUnitInterval).val = 0 := rfl
@[simp] theorem val_add (u v : H2DirichletUnitInterval) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_neg (u : H2DirichletUnitInterval) : (-u).val = -u.val := rfl
@[simp] theorem val_sub (u v : H2DirichletUnitInterval) : (u - v).val = u.val - v.val := rfl
@[simp] theorem val_smul (c : ℝ) (u : H2DirichletUnitInterval) : (c • u).val = c • u.val := rfl

/-- Linear inclusion of `H2DirichletUnitInterval` into `W^{2,2}(-1, 1)`. -/
def valLinear : H2DirichletUnitInterval →ₗ[ℝ] TauCeti.Wkp volume unitOpenInterval 2 2 where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valLinear_apply (v : H2DirichletUnitInterval) : valLinear v = v.val := rfl

end H2DirichletUnitInterval

/-- Continuous linear map extracting $-v'' \in L^2(-1, 1)$ from $v \in W^{2,2}(-1, 1)$. -/
def negSecondDerivWkpL : TauCeti.Wkp volume unitOpenInterval 2 2 →L[ℝ] L2UnitInterval :=
  ((-(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).compLpL 2
    (volume.restrict (Ioo (-1 : ℝ) 1))).comp
    (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := unitOpenInterval) (p := 2) 1)

/-- Almost everywhere formula for `negSecondDerivWkpL v`. -/
theorem coeFn_negSecondDerivWkpL_ae (v : TauCeti.Wkp volume unitOpenInterval 2 2) :
    (negSecondDerivWkpL v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ -TauCeti.Wkp.iteratedGradient 1 v x 1 := by
  rw [negSecondDerivWkpL, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (E := ℝ →L[ℝ] ℝ) (F := ℝ) (p := 2)
    (μ := volume.restrict (Ioo (-1 : ℝ) 1))
    (-(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ)
    (TauCeti.Wkp.iteratedGradient 1 v)] with x hx
  simpa using hx

private lemma norm_negSecondDerivWkpL_eq (v : TauCeti.Wkp volume unitOpenInterval 2 2) :
    ‖negSecondDerivWkpL v‖ = ‖TauCeti.Wkp.iteratedGradient 1 v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable (negSecondDerivWkpL v))
    (Lp.aestronglyMeasurable (TauCeti.Wkp.iteratedGradient 1 v)) ?_)
  filter_upwards [coeFn_negSecondDerivWkpL_ae v] with x hx
  rw [hx, norm_neg, Real.norm_eq_abs]; apply le_antisymm
  · simpa [Real.norm_eq_abs] using (TauCeti.Wkp.iteratedGradient 1 v x).le_opNorm (1 : ℝ)
  · refine (TauCeti.Wkp.iteratedGradient 1 v x).opNorm_le_bound (abs_nonneg _) fun t ↦ ?_
    have ht : TauCeti.Wkp.iteratedGradient 1 v x t = t * TauCeti.Wkp.iteratedGradient 1 v x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (TauCeti.Wkp.iteratedGradient 1 v x).map_smul t (1 : ℝ)
    rw [ht, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]

/-- Linear map $v \mapsto -v''$ on `H2DirichletUnitInterval`. -/
def negSecondDerivLinear : H2DirichletUnitInterval →ₗ[ℝ] L2UnitInterval :=
  negSecondDerivWkpL.toLinearMap.comp H2DirichletUnitInterval.valLinear

@[simp] theorem negSecondDerivLinear_apply (v : H2DirichletUnitInterval) :
    negSecondDerivLinear v = negSecondDerivWkpL v.val := rfl

/-- Upper bound `‖-v''‖_{L^2} ≤ ‖v‖_{W^{2,2}}` for `v : H2DirichletUnitInterval`. -/
theorem norm_negSecondDerivLinear_le_val (v : H2DirichletUnitInterval) :
    ‖negSecondDerivLinear v‖ ≤ ‖v.val‖ := by
  rw [negSecondDerivLinear_apply, norm_negSecondDerivWkpL_eq]
  exact TauCeti.Wkp.norm_iteratedGradient_le 1 v.val

/-- Reverse Poincaré--Sobolev bound `‖v‖_{W^{2,2}} ≤ 13 * ‖-v''‖_{L^2}` on
`H2DirichletUnitInterval`. -/
theorem norm_val_le_mul_norm_negSecondDerivLinear (v : H2DirichletUnitInterval) :
    ‖v.val‖ ≤ 13 * ‖negSecondDerivLinear v‖ := by
  rw [negSecondDerivLinear_apply, norm_negSecondDerivWkpL_eq]
  have hmem : TauCeti.Wkp.lowerOrder 1 v.val ∈ TauCeti.w1p0Submodule volume unitOpenInterval 2 := by
    rw [← TauCeti.Wkp.firstOrder_one]
    exact (mem_h2DirichletSubmodule_iff v.val).mp v.val_mem
  have hlow := TauCeti.Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule neg_one_lt_one v.val hmem
  have hsum := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 v.val
  have hlen : 2 * ((1 : ℝ) - -1) + 2 * ((1 : ℝ) - -1) ^ 2 = 12 := by norm_num
  rw [hlen] at hlow; linarith

/-- Injectivity of $v \mapsto -v''$ on `H2DirichletUnitInterval`. -/
theorem negSecondDerivLinear_injective : Function.Injective negSecondDerivLinear := by
  intro u v huv
  have hsub : negSecondDerivLinear (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hval0 : ‖(u - v).val‖ ≤ 0 := by
    have hle := norm_val_le_mul_norm_negSecondDerivLinear (u - v)
    rwa [hsub, norm_zero, mul_zero] at hle
  have heq : (u - v).val = (0 : H2DirichletUnitInterval).val :=
    norm_eq_zero.mp (le_antisymm hval0 (norm_nonneg _))
  exact sub_eq_zero.mp (H2DirichletUnitInterval.ext_val heq)

/-- Surjectivity of $v \mapsto -v''$ from `H2DirichletUnitInterval` onto `L2UnitInterval`. -/
theorem negSecondDerivLinear_surjective : Function.Surjective negSecondDerivLinear := by
  intro g
  obtain ⟨u, hu0, huae⟩ :=
    TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) neg_one_lt_one (Lp.memLp (-g))
  refine ⟨⟨⟨u, (mem_h2DirichletSubmodule_iff u).mpr hu0⟩⟩, ?_⟩
  rw [negSecondDerivLinear_apply]; dsimp only [H2DirichletUnitInterval.val]; apply Lp.ext
  filter_upwards [coeFn_negSecondDerivWkpL_ae u, huae, Lp.coeFn_neg g] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, Pi.neg_apply, neg_neg]

/-- Normed additive commutative group structure on `H2DirichletUnitInterval` with norm
`‖v‖ = ‖-v''‖_{L^2(-1, 1)}`. -/
instance instNormedAddCommGroupH2DirichletUnitInterval :
    NormedAddCommGroup H2DirichletUnitInterval :=
  NormedAddCommGroup.induced H2DirichletUnitInterval L2UnitInterval
    negSecondDerivLinear negSecondDerivLinear_injective

/-- Real Hilbert-space inner product structure on `H2DirichletUnitInterval` given by
`⟪v, w⟫_ℝ = ⟪-v'', -w''⟫_{L^2(-1, 1)}`. -/
instance instInnerProductSpaceH2DirichletUnitInterval :
    InnerProductSpace ℝ H2DirichletUnitInterval where
  norm_smul_le c v := by
    change ‖negSecondDerivLinear (c • v)‖ ≤ ‖c‖ * ‖negSecondDerivLinear v‖
    rw [map_smul]; exact norm_smul_le c _
  inner v w := ⟪negSecondDerivLinear v, negSecondDerivLinear w⟫_ℝ
  norm_sq_eq_re_inner v := (real_inner_self_eq_norm_sq (negSecondDerivLinear v)).symm
  conj_inner_symm v w := by
    simp only [conj_trivial]
    exact real_inner_comm (negSecondDerivLinear v) (negSecondDerivLinear w)
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

/-- Existence of the linear isometry equivalence `H2DirichletUnitInterval ≃ₗᵢ[ℝ] L2UnitInterval`. -/
theorem exists_negSecondDerivIso : ∃ e : H2DirichletUnitInterval ≃ₗᵢ[ℝ] L2UnitInterval,
    ∀ v : H2DirichletUnitInterval, e v = negSecondDerivLinear v :=
  ⟨{ LinearEquiv.ofBijective negSecondDerivLinear
      ⟨negSecondDerivLinear_injective, negSecondDerivLinear_surjective⟩ with
    norm_map' := fun _ ↦ rfl }, fun _ ↦ rfl⟩

/-- The linear isometry equivalence $B' : H^2(-1, 1) \cap H^1_0(-1, 1) \simeq L^2(-1, 1)$
sending $v \mapsto -v''$. -/
def negSecondDerivIso : H2DirichletUnitInterval ≃ₗᵢ[ℝ] L2UnitInterval :=
  exists_negSecondDerivIso.choose

@[simp, grind =] theorem negSecondDerivIso_apply (v : H2DirichletUnitInterval) :
    negSecondDerivIso v = negSecondDerivLinear v := exists_negSecondDerivIso.choose_spec v

/-- Completeness of `H2DirichletUnitInterval` inherited along `negSecondDerivIso`. -/
instance instCompleteSpaceH2DirichletUnitInterval : CompleteSpace H2DirichletUnitInterval :=
  negSecondDerivIso.toIsometryEquiv.completeSpace

/-- The continuous linear equivalence $B' : H^2(-1, 1) \cap H^1_0(-1, 1) \simeq_L L^2(-1, 1)$. -/
def negSecondDerivEquiv : H2DirichletUnitInterval ≃L[ℝ] L2UnitInterval :=
  negSecondDerivIso.toContinuousLinearEquiv

/-- Definitional unfolding of `negSecondDerivEquiv`. -/
theorem negSecondDerivEquiv_def : negSecondDerivEquiv = negSecondDerivIso.toContinuousLinearEquiv :=
  rfl

/-- The bounded linear operator $B' = -\frac{d^2}{dx^2}$ into `L2UnitInterval`. -/
def negSecondDerivOp : H2DirichletUnitInterval →L[ℝ] L2UnitInterval :=
  negSecondDerivEquiv.toContinuousLinearMap

/-- Definitional unfolding of `negSecondDerivOp`. -/
theorem negSecondDerivOp_def : negSecondDerivOp = negSecondDerivEquiv.toContinuousLinearMap := rfl

@[simp] theorem coe_negSecondDerivEquiv (v : H2DirichletUnitInterval) :
    negSecondDerivEquiv v = negSecondDerivIso v := rfl
@[simp] theorem coe_negSecondDerivOp (v : H2DirichletUnitInterval) :
    negSecondDerivOp v = negSecondDerivIso v := rfl
theorem negSecondDerivOp_iso_symm (u : L2UnitInterval) :
    negSecondDerivOp (negSecondDerivIso.symm u) = u := negSecondDerivIso.apply_symm_apply u
theorem negSecondDerivIso_symm_op (v : H2DirichletUnitInterval) :
    negSecondDerivIso.symm (negSecondDerivOp v) = v := negSecondDerivIso.symm_apply_apply v
theorem norm_negSecondDerivOp (v : H2DirichletUnitInterval) :
    ‖negSecondDerivOp v‖ = ‖v‖ := negSecondDerivIso.norm_map v

/-- Almost everywhere formula for `negSecondDerivOp v`. -/
theorem coeFn_negSecondDerivOp_ae (v : H2DirichletUnitInterval) :
    (negSecondDerivOp v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ -TauCeti.Wkp.iteratedGradient 1 v.val x 1 := by
  rw [coe_negSecondDerivOp, negSecondDerivIso_apply, negSecondDerivLinear_apply]
  exact coeFn_negSecondDerivWkpL_ae v.val

/-- Two-sided norm equivalence between `‖v‖` on `H2DirichletUnitInterval` and `‖v.val‖`. -/
theorem norm_equiv_wkp_h2Dirichlet (v : H2DirichletUnitInterval) :
    ‖v‖ ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ 13 * ‖v‖ :=
  ⟨norm_negSecondDerivLinear_le_val v, norm_val_le_mul_norm_negSecondDerivLinear v⟩

/-- Continuous linear inclusion of `H2DirichletUnitInterval` into `W^{2,2}(-1, 1)`. -/
def H2DirichletUnitInterval.valL :
    H2DirichletUnitInterval →L[ℝ] TauCeti.Wkp volume unitOpenInterval 2 2 :=
  H2DirichletUnitInterval.valLinear.mkContinuous 13 fun v ↦
    norm_val_le_mul_norm_negSecondDerivLinear v

theorem H2DirichletUnitInterval.valL_apply (v : H2DirichletUnitInterval) :
    H2DirichletUnitInterval.valL v = v.val := rfl

/-- `H2DirichletUnitInterval` is nontrivial. -/
instance instNontrivialH2DirichletUnitInterval : Nontrivial H2DirichletUnitInterval := by
  have hL2 : Nontrivial L2UnitInterval := by
    refine ⟨⟨sineForcingL2 1, 0, fun h ↦ (sineModeH1Zero_ne_zero one_ne_zero) ?_⟩⟩
    rw [← weakPoissonSol_sineForcingL2 1, h, weakPoissonSol_def, weakPoissonLoad_def,
      map_zero, ContinuousLinearMap.zero_comp, map_zero]
  exact negSecondDerivIso.symm.injective.nontrivial

/-! ### Ultra-weak bilinear form and distributional source $\delta'$ -/

/-- The ultra-weak 1D Poisson bilinear form $b(u, v) = (u, B' v)_{L^2(-1, 1)}$. -/
def ultraWeakPoissonBilin : L2UnitInterval →L[ℝ] H2DirichletUnitInterval →L[ℝ] ℝ :=
  ((innerSL ℝ (E := L2UnitInterval)).flip.comp negSecondDerivOp).flip

/-- Definitional unfolding of `ultraWeakPoissonBilin`. -/
theorem ultraWeakPoissonBilin_def :
    ultraWeakPoissonBilin = ((innerSL ℝ (E := L2UnitInterval)).flip.comp negSecondDerivOp).flip :=
  rfl

@[simp, grind =] theorem ultraWeakPoissonBilin_apply (u : L2UnitInterval)
    (v : H2DirichletUnitInterval) : ultraWeakPoissonBilin u v = ⟪u, negSecondDerivOp v⟫_ℝ := rfl

/-- Trial inf--sup stability of `ultraWeakPoissonBilin` with sharp constant $1$. -/
theorem ultraWeakPoissonBilin_satisfiesInfSupWith_one :
    ultraWeakPoissonBilin.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : H2DirichletUnitInterval := negSecondDerivIso.symm u
    have hpair : ultraWeakPoissonBilin u w = ‖u‖ ^ 2 := by
      rw [ultraWeakPoissonBilin_apply, negSecondDerivOp_iso_symm, real_inner_self_eq_norm_sq]
    have hle := (Real.norm_eq_abs _).symm.trans_le ((ultraWeakPoissonBilin u).le_opNorm w)
    rw [hpair, abs_of_nonneg (sq_nonneg _), negSecondDerivIso.symm.norm_map] at hle; nlinarith

/-- Test inf--sup stability of `ultraWeakPoissonBilin.flip` with sharp constant $1$. -/
theorem ultraWeakPoissonBilin_flip_satisfiesInfSupWith_one :
    ultraWeakPoissonBilin.flip.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : L2UnitInterval := negSecondDerivOp v
    have hpair : ultraWeakPoissonBilin.flip v u = ‖v‖ ^ 2 := by
      rw [ContinuousLinearMap.flip_apply, ultraWeakPoissonBilin_apply, real_inner_self_eq_norm_sq,
        norm_negSecondDerivOp]
    have hle := (Real.norm_eq_abs _).symm.trans_le ((ultraWeakPoissonBilin.flip v).le_opNorm u)
    rw [hpair, abs_of_nonneg (sq_nonneg _), norm_negSecondDerivOp] at hle; nlinarith

/-- The distributional Dirac-derivative functional $\langle \delta', v \rangle := -\bar{v}'(0)$ in
$H^{-2} = (H^2(-1, 1) \cap H^1_0(-1, 1))^*$. -/
def negDiracDerivPairing : StrongDual ℝ H2DirichletUnitInterval :=
  -((ContinuousMap.evalCLM ℝ (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)).comp
    ((TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (by norm_num : (-1 : ℝ) < 1)).comp
      H2DirichletUnitInterval.valL))

/-- Definitional unfolding of `negDiracDerivPairing`. -/
theorem negDiracDerivPairing_def :
    negDiracDerivPairing =
      -((ContinuousMap.evalCLM ℝ (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)).comp
        ((TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (by norm_num : (-1 : ℝ) < 1)).comp
          H2DirichletUnitInterval.valL)) := rfl

@[simp, grind =]
theorem negDiracDerivPairing_apply (v : H2DirichletUnitInterval) :
    negDiracDerivPairing v =
      -TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (by norm_num : (-1 : ℝ) < 1) v.val
        ⟨0, by norm_num⟩ := rfl

/-- Existence of a `H2DirichletUnitInterval` lift of a classical $C^2(\mathbb{R})$ function
vanishing at $-1$ and $1$. -/
theorem exists_h2Dirichlet_of_contDiff_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hleft : φ (-1) = 0) (hright : φ 1 = 0) :
    ∃ v : H2DirichletUnitInterval,
      (TauCeti.Wkp.value 2 v.val : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] φ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.val) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] deriv φ ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 v.val x 1) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        iteratedDeriv 2 φ := by
  have h0 : MemLp φ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hφ.continuous.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have h1 : MemLp (deriv φ) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (hφ.continuous_deriv (by norm_num)).continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have h2 : MemLp (iteratedDeriv 2 φ) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (hφ.continuous_iteratedDeriv 2 le_rfl).continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hφ.contDiffOn h0 h1 h2
  have hw_mem : w ∈ H2DirichletSubmodule := by
    rw [mem_h2DirichletSubmodule_iff]
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (by simpa using Metric.isBounded_Ioo (-1 : ℝ) 1) hφ.continuous.continuousOn
      (fun x hx ↦ ?_) (by rw [TauCeti.Wkp.value_firstOrder]; exact hw0)
    simp only [Opens.coe_mk, frontier_Ioo neg_one_lt_one, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  exact ⟨⟨⟨w, hw_mem⟩⟩, hw0, hw1, hw2⟩

/-- Canonical lift of a classical $C^2(\mathbb{R})$ Dirichlet test function. -/
def ofContDiffTwoH2Dirichlet (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hleft : φ (-1) = 0) (hright : φ 1 = 0) : H2DirichletUnitInterval :=
  (exists_h2Dirichlet_of_contDiff_two hφ hleft hright).choose

/-- On any classical $C^2(\mathbb{R})$ Dirichlet test function $\varphi$,
`negDiracDerivPairing` evaluates to $-\varphi'(0)$. -/
theorem negDiracDerivPairing_ofContDiffTwo {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hleft : φ (-1) = 0) (hright : φ 1 = 0) :
    negDiracDerivPairing (ofContDiffTwoH2Dirichlet φ hφ hleft hright) = -deriv φ 0 := by
  let dφMap : C(Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ deriv φ t.1, (hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val⟩
  have hrep : TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) neg_one_lt_one
      (ofContDiffTwoH2Dirichlet φ hφ hleft hright).val = dφMap := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one _ _).2
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [(exists_h2Dirichlet_of_contDiff_two hφ hleft hright).choose_spec.2.1,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact ht.trans (by simp [dφMap, projIcc_of_mem neg_one_lt_one.le (Ioo_subset_Icc_self htI)])
  rw [negDiracDerivPairing_apply, hrep]; rfl

/-! ### Discontinuous exact solution and low-regularity separation -/

/-- The right-continuous Heaviside step function $H(x) = \mathbf{1}_{[0, \infty)}(x)$. -/
def heavisideStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `heavisideStep`. -/
theorem heavisideStep_def (x : ℝ) : heavisideStep x = if 0 ≤ x then 1 else 0 := rfl

/-- Pointwise formula $u^*(x) = \tfrac{1}{2}(x + 1) - H(x)$ for the exact ultra-weak solution. -/
def ultraWeakExactFun (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x + 1) - heavisideStep x

/-- Definitional unfolding of `ultraWeakExactFun`. -/
theorem ultraWeakExactFun_def (x : ℝ) :
    ultraWeakExactFun x = (1 / 2 : ℝ) * (x + 1) - heavisideStep x := rfl

private lemma ultraWeakExactFun_of_lt_zero {x : ℝ} (hx : x < 0) :
    ultraWeakExactFun x = (1 / 2 : ℝ) * (x + 1) := by
  simp only [ultraWeakExactFun_def, heavisideStep_def, not_le.mpr hx, ↓reduceIte, sub_zero]

private lemma ultraWeakExactFun_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ultraWeakExactFun x = (1 / 2 : ℝ) * (x - 1) := by
  simp only [ultraWeakExactFun_def, heavisideStep_def, hx, ↓reduceIte]; ring

/-- Existence of the $L^2(-1, 1)$ class representing `ultraWeakExactFun`. -/
theorem exists_ultraWeakExactSol : ∃ u : L2UnitInterval,
    (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ultraWeakExactFun := by
  have hmeas : Measurable ultraWeakExactFun :=
    (measurable_const.mul (measurable_id.add measurable_const)).sub
      (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hm : MemLp ultraWeakExactFun 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rcases lt_or_ge x 0 with hlt | hge
    · rw [ultraWeakExactFun_of_lt_zero hlt, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [ultraWeakExactFun_of_nonneg hge, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨hm.toLp ultraWeakExactFun, hm.coeFn_toLp⟩

/-- The exact discontinuous ultra-weak solution $u^* \in L^2(-1, 1)$ of $-u'' = \delta'$. -/
def ultraWeakExactSol : L2UnitInterval := exists_ultraWeakExactSol.choose

/-- Almost everywhere identification of `ultraWeakExactSol` with `ultraWeakExactFun`. -/
theorem coeFn_ultraWeakExactSol_ae :
    (ultraWeakExactSol : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ultraWeakExactFun :=
  exists_ultraWeakExactSol.choose_spec

private lemma integral_half_affine_sq (a b c : ℝ) :
    ∫ x in a..b, ((1 / 2 : ℝ) * (x + c)) ^ 2 = (b + c) ^ 3 / 12 - (a + c) ^ 3 / 12 := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t + c) ^ 3 / 12) (((1 / 2 : ℝ) * (x + c)) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 x := by simpa using (hasDerivAt_id x).add_const c
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 3 / 12)
        (((3 : ℕ) * (x + c) ^ (3 - 1) * 1 : ℝ) / 12) x := (h1.pow 3).div_const 12
    have hsc : ((3 : ℕ) * (x + c) ^ (3 - 1) * 1 : ℝ) / 12 = ((1 / 2 : ℝ) * (x + c)) ^ 2 := by
      push_cast; ring
    rwa [hsc] at h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (continuous_id.add continuous_const)).pow 2).intervalIntegrable _ _)

/-- Exact squared $L^2(-1, 1)$ norm `‖ultraWeakExactSol‖^2 = 1 / 6`. -/
theorem norm_ultraWeakExactSol_sq : ‖ultraWeakExactSol‖ ^ 2 = 1 / 6 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq ultraWeakExactSol]
  have hae : (fun x ↦ ‖ultraWeakExactSol x‖ ^ 2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ ultraWeakExactFun x ^ 2 := by
    filter_upwards [coeFn_ultraWeakExactSol_ae] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le neg_one_lt_one.le]
  have hint : IntervalIntegrable (fun x ↦ ultraWeakExactFun x ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one.le).2
      (((Lp.memLp ultraWeakExactSol).norm.integrable_sq).congr hae)
  obtain ⟨hI1, hI2⟩ := intervalIntegrable_split_zero hint
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have hL : ∫ x in (-1 : ℝ)..0, ultraWeakExactFun x ^ 2 = 1 / 12 := by
    have hc : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 0 →
        ultraWeakExactFun x ^ 2 = ((1 / 2 : ℝ) * (x + 1)) ^ 2 := by
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hne hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      rw [ultraWeakExactFun_of_lt_zero (lt_of_le_of_ne hx.2 hne)]
    rw [intervalIntegral.integral_congr_ae hc, integral_half_affine_sq]; norm_num
  have hR : ∫ x in (0 : ℝ)..1, ultraWeakExactFun x ^ 2 = 1 / 12 := by
    have hc : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        ultraWeakExactFun x ^ 2 = ((1 / 2 : ℝ) * (x + (-1))) ^ 2 := by
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [ultraWeakExactFun_of_nonneg hx.1.le, sub_eq_add_neg]
    rw [intervalIntegral.integral_congr_ae hc, integral_half_affine_sq]; norm_num
  rw [hL, hR]; norm_num

/-- `ultraWeakExactSol` is nonzero in $L^2(-1, 1)$. -/
theorem ultraWeakExactSol_ne_zero : ultraWeakExactSol ≠ 0 := by
  intro h0
  have hsq := norm_ultraWeakExactSol_sq
  rw [h0, norm_zero] at hsq; norm_num at hsq

/-- Low-regularity separation: `ultraWeakExactFun` cannot agree almost everywhere on $(-1, 1)$
with any element of `W^{1,2}(-1, 1)`. -/
theorem not_exists_w1p_ae_eq_ultraWeakExactFun :
    ¬ ∃ u : TauCeti.W1p volume unitOpenInterval 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ultraWeakExactFun := by
  rintro ⟨u, hu⟩
  set F : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL neg_one_lt_one u (projIcc (-1) 1 neg_one_lt_one.le t)
  have hFcont : Continuous F :=
    (TauCeti.W1p.intervalRepresentativeL neg_one_lt_one u).continuous.comp continuous_projIcc
  have hFu : F =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ultraWeakExactFun :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one u).symm.trans hu
  have hEqL : EqOn F (fun x ↦ (1 / 2 : ℝ) * (x + 1)) (Ioo (-1 : ℝ) 0) := by
    have haeL : F =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] fun x ↦ (1 / 2 : ℝ) * (x + 1) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right zero_le_one) hFu, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, ultraWeakExactFun_of_lt_zero hxI.2]
    exact Measure.eqOn_open_of_ae_eq haeL isOpen_Ioo hFcont.continuousOn
      (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
  have hEqR : EqOn F (fun x ↦ (1 / 2 : ℝ) * (x - 1)) (Ioo (0 : ℝ) 1) := by
    have haeR : F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (1 / 2 : ℝ) * (x - 1) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hFu,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, ultraWeakExactFun_of_nonneg hxI.1.le]
    exact Measure.eqOn_open_of_ae_eq haeR isOpen_Ioo hFcont.continuousOn
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hLimL : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + 1)) 0 :=
      (continuous_const.mul (continuous_id.add continuous_const)).continuousAt
    rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ) * ((0 : ℝ) + 1) by ring]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with x hx using (hEqL hx).symm
  have hLimR : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1)) 0 :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
    rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) * ((0 : ℝ) - 1) by ring]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using (hEqR hx).symm
  have hF0L : F 0 = 1 / 2 :=
    tendsto_nhds_unique (hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hLimL
  have hF0R : F 0 = -1 / 2 :=
    tendsto_nhds_unique (hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hLimR
  linarith

/-- Corollary of `not_exists_w1p_ae_eq_ultraWeakExactFun` on `H1ZeroUnitInterval`. -/
theorem not_exists_h1Zero_ae_eq_ultraWeakExactFun :
    ¬ ∃ u : H1ZeroUnitInterval,
      TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ultraWeakExactFun :=
  fun ⟨u, hu⟩ ↦ not_exists_w1p_ae_eq_ultraWeakExactFun ⟨u.1, hu⟩

private lemma integral_affine_mul_derivW1pL_subinterval (v : H2DirichletUnitInterval)
    {α β : ℝ} (hαβ : α < β) (hα : -1 ≤ α) (hβ : β ≤ 1) (c : ℝ) :
    ∫ x in α..β, ((1 / 2 : ℝ) * (x - c)) *
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 v.val) x =
      ((1 / 2 : ℝ) * (β - c)) *
          TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) neg_one_lt_one v.val
            ⟨β, ⟨hα.trans hαβ.le, hβ⟩⟩ -
        ((1 / 2 : ℝ) * (α - c)) *
          TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) neg_one_lt_one v.val
            ⟨α, ⟨hα, hαβ.le.trans hβ⟩⟩ -
        (1 / 2 : ℝ) *
          (TauCeti.W1p.intervalRepresentativeL neg_one_lt_one (TauCeti.Wkp.lowerOrder 1 v.val)
              ⟨β, ⟨hα.trans hαβ.le, hβ⟩⟩ -
            TauCeti.W1p.intervalRepresentativeL neg_one_lt_one (TauCeti.Wkp.lowerOrder 1 v.val)
              ⟨α, ⟨hα, hαβ.le.trans hβ⟩⟩) := by
  let w₁ : TauCeti.W1p volume unitOpenInterval 2 := TauCeti.Wkp.derivW1pL (-1) 1 2 v.val
  let V1 : C(Icc (-1 : ℝ) 1, ℝ) :=
    TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) neg_one_lt_one v.val
  let f1 : ℝ → ℝ := fun t ↦ V1 (projIcc (-1) 1 neg_one_lt_one.le t)
  have hf1_cont : Continuous f1 := V1.continuous.comp continuous_projIcc
  have hw₁_val : (TauCeti.W1p.value w₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] f1 := by
    dsimp only [f1, V1]
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one w₁
  have hw₁_weak : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (TauCeti.W1p.value w₁) (TauCeti.W1p.gradient w₁) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn w₁).hasWeakLineDerivOn (1 : ℝ)
  have hsub : Ioo α β ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo hα hβ
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t - c)
  have hφ : ContDiff ℝ 1 φ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hdφ : deriv φ = fun _ ↦ (1 / 2 : ℝ) := by
    ext t
    have hd : HasDerivAt φ ((1 / 2 : ℝ) * 1) t :=
      ((hasDerivAt_id t).sub_const c).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hw₁_int : IntegrableOn (TauCeti.W1p.gradient w₁) (Ioo α β) volume :=
    IntegrableOn.mono_set ((Lp.memLp (TauCeti.W1p.gradient w₁)).integrable Fact.out) hsub
  have hibp := (hw₁_weak.mono (Ω' := ⟨Ioo α β, isOpen_Ioo⟩) hsub).integral_deriv_smul_eq_sub
    hw₁_int hf1_cont.continuousOn (ae_restrict_of_ae_restrict_of_subset hsub hw₁_val) hαβ.le hφ
  simp only [smul_eq_mul, hdφ, φ] at hibp
  have hf1_α : f1 α = V1 ⟨α, ⟨hα, hαβ.le.trans hβ⟩⟩ := by
    simp [f1, projIcc_of_mem neg_one_lt_one.le (⟨hα, hαβ.le.trans hβ⟩ : α ∈ Icc (-1) 1)]
  have hf1_β : f1 β = V1 ⟨β, ⟨hα.trans hαβ.le, hβ⟩⟩ := by
    simp [f1, projIcc_of_mem neg_one_lt_one.le (⟨hα.trans hαβ.le, hβ⟩ : β ∈ Icc (-1) 1)]
  have hint_f1 : ∫ t in α..β, (1 / 2 : ℝ) * f1 t = (1 / 2 : ℝ) *
      (TauCeti.W1p.intervalRepresentativeL neg_one_lt_one (TauCeti.Wkp.lowerOrder 1 v.val)
          ⟨β, ⟨hα.trans hαβ.le, hβ⟩⟩ -
        TauCeti.W1p.intervalRepresentativeL neg_one_lt_one (TauCeti.Wkp.lowerOrder 1 v.val)
          ⟨α, ⟨hα, hαβ.le.trans hβ⟩⟩) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub neg_one_lt_one
      (TauCeti.Wkp.lowerOrder 1 v.val) ⟨α, ⟨hα, hαβ.le.trans hβ⟩⟩ ⟨β, ⟨hα.trans hαβ.le, hβ⟩⟩
    have hcg : ∫ r in α..β, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.val) r =
        ∫ t in α..β, f1 t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL neg_one_lt_one v.val)
      filter_upwards [hae, volume.ae_ne β] with s hs hne hsI
      rw [uIoc_of_le hαβ.le] at hsI; exact hs (hsub ⟨hsI.1, lt_of_le_of_ne hsI.2 hne⟩)
    rw [← hcg, hftc]
  rw [hf1_α, hf1_β, hint_f1] at hibp; linarith

/-- `ultraWeakExactSol` satisfies the ultra-weak variational equation against every
`v : H2DirichletUnitInterval`. -/
theorem ultraWeakPoissonBilin_ultraWeakExactSol (v : H2DirichletUnitInterval) :
    ultraWeakPoissonBilin ultraWeakExactSol v = negDiracDerivPairing v := by
  rw [ultraWeakPoissonBilin_apply, L2.inner_def, negDiracDerivPairing_apply]
  let w₁ : TauCeti.W1p volume unitOpenInterval 2 := TauCeti.Wkp.derivW1pL (-1) 1 2 v.val
  have hw₁_grad : (TauCeti.W1p.gradient w₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 v.val x 1 := TauCeti.Wkp.gradient_derivW1pL_ae v.val
  have hmem0 : TauCeti.Wkp.lowerOrder 1 v.val ∈
      TauCeti.w1p0Submodule volume unitOpenInterval 2 := by
    rw [← TauCeti.Wkp.firstOrder_one]; exact (mem_h2DirichletSubmodule_iff v.val).mp v.val_mem
  have htrace_eq :=
    (TauCeti.W1p.intervalTraceL_apply neg_one_lt_one (TauCeti.Wkp.lowerOrder 1 v.val)).symm.trans
      (TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule neg_one_lt_one hmem0)
  have hV0_left := (Prod.mk_eq_zero.mp htrace_eq).1
  have hV0_right := (Prod.mk_eq_zero.mp htrace_eq).2
  have hae_prod : (fun x ↦ ultraWeakExactFun x * TauCeti.W1p.gradient w₁ x) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ -inner ℝ (ultraWeakExactSol x) (negSecondDerivOp v x) := by
    filter_upwards [coeFn_ultraWeakExactSol_ae, coeFn_negSecondDerivOp_ae v, hw₁_grad]
      with x hu hv' hw'
    rw [hu, hv', hw']; simp [RCLike.inner_apply, mul_comm]
  have hint_prod : IntegrableOn (fun x ↦ ultraWeakExactFun x * TauCeti.W1p.gradient w₁ x)
      (Ioo (-1 : ℝ) 1) volume :=
    (L2.integrable_inner ultraWeakExactSol (negSecondDerivOp v)).neg.congr hae_prod.symm
  have hLHS : ∫ x in Ioo (-1 : ℝ) 1, inner ℝ (ultraWeakExactSol x) (negSecondDerivOp v x) =
      -∫ x in (-1 : ℝ)..1, ultraWeakExactFun x * TauCeti.W1p.gradient w₁ x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg]
    exact integral_congr_ae (hae_prod.mono fun x hx ↦ by linarith)
  obtain ⟨hI1, hI2⟩ := intervalIntegrable_split_zero
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one.le).2 hint_prod)
  have hL : ∫ x in (-1 : ℝ)..0, ultraWeakExactFun x * TauCeti.W1p.gradient w₁ x =
      ∫ x in (-1 : ℝ)..0, ((1 / 2 : ℝ) * (x - (-1))) * TauCeti.W1p.gradient w₁ x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hne hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    rw [ultraWeakExactFun_of_lt_zero (lt_of_le_of_ne hx.2 hne), sub_neg_eq_add]
  have hR : ∫ x in (0 : ℝ)..1, ultraWeakExactFun x * TauCeti.W1p.gradient w₁ x =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (x - 1)) * TauCeti.W1p.gradient w₁ x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx; rw [ultraWeakExactFun_of_nonneg hx.1.le]
  have hL_eval := integral_affine_mul_derivW1pL_subinterval v
    (by norm_num : (-1 : ℝ) < 0) le_rfl zero_le_one (-1)
  have hR_eval := integral_affine_mul_derivW1pL_subinterval v
    zero_lt_one (by norm_num) le_rfl 1
  rw [hLHS, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hL, hR, hL_eval, hR_eval,
    hV0_left, hV0_right]; ring

/-- Uniqueness characterization of `ultraWeakExactSol`. -/
theorem eq_ultraWeakExactSol {u : L2UnitInterval}
    (hu : ∀ v : H2DirichletUnitInterval, ultraWeakPoissonBilin u v = negDiracDerivPairing v) :
    u = ultraWeakExactSol := by
  let v : H2DirichletUnitInterval := negSecondDerivIso.symm (u - ultraWeakExactSol)
  have hdiff : ⟪u - ultraWeakExactSol, negSecondDerivOp v⟫_ℝ = 0 := by
    rw [inner_sub_left, ← ultraWeakPoissonBilin_apply, ← ultraWeakPoissonBilin_apply,
      hu v, ultraWeakPoissonBilin_ultraWeakExactSol v, sub_self]
  rw [negSecondDerivOp_iso_symm, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Unique ultra-weak solvability of $-u'' = \delta'$ on $(-1, 1)$ in `L2UnitInterval`. -/
theorem existsUnique_ultraWeakPoisson :
    ∃! u : L2UnitInterval, ∀ v : H2DirichletUnitInterval,
      ultraWeakPoissonBilin u v = negDiracDerivPairing v :=
  ⟨ultraWeakExactSol, ultraWeakPoissonBilin_ultraWeakExactSol, fun _ hu ↦ eq_ultraWeakExactSol hu⟩

/-! ### Adjoint Ritz initialization, Equation (29) sign discrepancy, and repaired step functional -/

private lemma isLeast_and_unique_of_eq_norm_sub_sq {J : H2DirichletUnitInterval → ℝ}
    (w : L2UnitInterval) (c : ℝ)
    (hJ : ∀ r, J r = (1 / 2 : ℝ) * ‖negSecondDerivOp r - w‖ ^ 2 - c) :
    IsLeast (range J) (J (negSecondDerivIso.symm w)) ∧
      ∀ r, (∀ v, J r ≤ J v) ↔ r = negSecondDerivIso.symm w := by
  have hleast : IsLeast (range J) (J (negSecondDerivIso.symm w)) :=
    ⟨⟨negSecondDerivIso.symm w, rfl⟩, fun _ ⟨r, hr⟩ ↦ by
      rw [← hr, hJ r, hJ (negSecondDerivIso.symm w), negSecondDerivOp_iso_symm, sub_self, norm_zero]
      nlinarith [sq_nonneg ‖negSecondDerivOp r - w‖]⟩
  refine ⟨hleast, fun r ↦ ⟨fun h ↦ ?_, fun h v ↦ h ▸ hleast.2 ⟨v, rfl⟩⟩⟩
  have hle := h (negSecondDerivIso.symm w)
  rw [hJ r, hJ (negSecondDerivIso.symm w), negSecondDerivOp_iso_symm, sub_self, norm_zero] at hle
  have heq : negSecondDerivOp r = w := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  rw [← negSecondDerivIso_symm_op r, heq]

/-- The Adjoint Ritz initialization functional
$\mathcal{J}_0(v) = \tfrac{1}{2}\|B' v\|_{L^2}^2 - \langle \delta', v \rangle$. -/
def ultraWeakInitRitzObj (v : H2DirichletUnitInterval) : ℝ :=
  (1 / 2 : ℝ) * ‖negSecondDerivOp v‖ ^ 2 - negDiracDerivPairing v

/-- Definitional unfolding of `ultraWeakInitRitzObj`. -/
theorem ultraWeakInitRitzObj_def (v : H2DirichletUnitInterval) :
    ultraWeakInitRitzObj v = (1 / 2 : ℝ) * ‖negSecondDerivOp v‖ ^ 2 - negDiracDerivPairing v := rfl

/-- Completion of the square for `ultraWeakInitRitzObj`. -/
theorem ultraWeakInitRitzObj_eq_error_sq (v : H2DirichletUnitInterval) :
    ultraWeakInitRitzObj v =
      (1 / 2 : ℝ) * ‖negSecondDerivOp v - ultraWeakExactSol‖ ^ 2 -
        (1 / 2 : ℝ) * ‖ultraWeakExactSol‖ ^ 2 := by
  rw [ultraWeakInitRitzObj_def, ← ultraWeakPoissonBilin_ultraWeakExactSol v,
    ultraWeakPoissonBilin_apply, norm_sub_sq_real,
    real_inner_comm ultraWeakExactSol (negSecondDerivOp v)]; ring

/-- The unique global minimizer $v_0 \in H^2(-1, 1) \cap H^1_0(-1, 1)$ of `ultraWeakInitRitzObj`. -/
def ultraWeakInitMin : H2DirichletUnitInterval := negSecondDerivIso.symm ultraWeakExactSol

theorem negSecondDerivOp_ultraWeakInitMin :
    negSecondDerivOp ultraWeakInitMin = ultraWeakExactSol :=
  negSecondDerivOp_iso_symm ultraWeakExactSol

/-- `ultraWeakInitMin` attains the global minimum of `ultraWeakInitRitzObj`. -/
theorem isLeast_ultraWeakInitRitzObj :
    IsLeast (range ultraWeakInitRitzObj) (ultraWeakInitRitzObj ultraWeakInitMin) :=
  (isLeast_and_unique_of_eq_norm_sub_sq ultraWeakExactSol _ ultraWeakInitRitzObj_eq_error_sq).1

/-- `ultraWeakInitMin` is the unique global minimizer of `ultraWeakInitRitzObj`. -/
theorem forall_ultraWeakInitRitzObj_le_iff (v : H2DirichletUnitInterval) :
    (∀ w : H2DirichletUnitInterval, ultraWeakInitRitzObj v ≤ ultraWeakInitRitzObj w) ↔
      v = ultraWeakInitMin :=
  (isLeast_and_unique_of_eq_norm_sub_sq ultraWeakExactSol _ ultraWeakInitRitzObj_eq_error_sq).2 v

/-- The printed ultra-weak Uzawa step functional
$\tfrac{1}{2}\|B' r\|_{L^2}^2 - (u_k, B' r)_{L^2} - \langle \delta', r \rangle$. -/
def ultraWeakStepObjPrinted (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) : ℝ :=
  (1 / 2 : ℝ) * ‖negSecondDerivOp r‖ ^ 2 - ⟪u_k, negSecondDerivOp r⟫_ℝ - negDiracDerivPairing r

/-- Definitional unfolding of `ultraWeakStepObjPrinted`. -/
theorem ultraWeakStepObjPrinted_def (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) :
    ultraWeakStepObjPrinted u_k r = (1 / 2 : ℝ) * ‖negSecondDerivOp r‖ ^ 2 -
      ⟪u_k, negSecondDerivOp r⟫_ℝ - negDiracDerivPairing r := rfl

/-- Completion of the square for `ultraWeakStepObjPrinted` around $u_k + u^*$. -/
theorem ultraWeakStepObjPrinted_eq_sq (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) :
    ultraWeakStepObjPrinted u_k r =
      (1 / 2 : ℝ) * ‖negSecondDerivOp r - (u_k + ultraWeakExactSol)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖u_k + ultraWeakExactSol‖ ^ 2 := by
  rw [ultraWeakStepObjPrinted_def, ← ultraWeakPoissonBilin_ultraWeakExactSol r,
    ultraWeakPoissonBilin_apply, norm_sub_sq_real, inner_add_right,
    real_inner_comm u_k (negSecondDerivOp r),
    real_inner_comm ultraWeakExactSol (negSecondDerivOp r)]; ring

/-- The unique global minimizer of `ultraWeakStepObjPrinted u_k`. -/
def ultraWeakStepMinPrinted (u_k : L2UnitInterval) : H2DirichletUnitInterval :=
  negSecondDerivIso.symm (u_k + ultraWeakExactSol)

theorem negSecondDerivOp_ultraWeakStepMinPrinted (u_k : L2UnitInterval) :
    negSecondDerivOp (ultraWeakStepMinPrinted u_k) = u_k + ultraWeakExactSol :=
  negSecondDerivOp_iso_symm (u_k + ultraWeakExactSol)

/-- `ultraWeakStepMinPrinted u_k` attains the global minimum of `ultraWeakStepObjPrinted u_k`. -/
theorem isLeast_ultraWeakStepObjPrinted (u_k : L2UnitInterval) :
    IsLeast (range (ultraWeakStepObjPrinted u_k))
      (ultraWeakStepObjPrinted u_k (ultraWeakStepMinPrinted u_k)) :=
  (isLeast_and_unique_of_eq_norm_sub_sq (u_k + ultraWeakExactSol) _
    (ultraWeakStepObjPrinted_eq_sq u_k)).1

/-- Unique global minimizer characterization for `ultraWeakStepObjPrinted u_k`. -/
theorem forall_ultraWeakStepObjPrinted_le_iff (u_k : L2UnitInterval)
    (r : H2DirichletUnitInterval) :
    (∀ w : H2DirichletUnitInterval,
        ultraWeakStepObjPrinted u_k r ≤ ultraWeakStepObjPrinted u_k w) ↔
      r = ultraWeakStepMinPrinted u_k :=
  (isLeast_and_unique_of_eq_norm_sub_sq (u_k + ultraWeakExactSol) _
    (ultraWeakStepObjPrinted_eq_sq u_k)).2 r

/-- Counterexample at $u_k = u^*$: `ultraWeakStepMinPrinted` is nonzero at the exact solution. -/
theorem ultraWeakStepMinPrinted_exactSol_ne_zero :
    ultraWeakStepMinPrinted ultraWeakExactSol ≠ 0 := by
  intro h0
  have hop : negSecondDerivOp (ultraWeakStepMinPrinted ultraWeakExactSol) = 0 := by
    rw [h0, map_zero]
  rw [negSecondDerivOp_ultraWeakStepMinPrinted, ← two_smul ℝ ultraWeakExactSol] at hop
  rcases smul_eq_zero.mp hop with h2 | hu
  · norm_num at h2
  · exact ultraWeakExactSol_ne_zero hu

/-- Counterexample at $u_k = u^*$: one Uzawa update step under `ultraWeakStepMinPrinted` moves the
exact solution to $3 u^* \ne u^*$. -/
theorem ultraWeakStepPrinted_update_exactSol :
    ultraWeakExactSol + negSecondDerivOp (ultraWeakStepMinPrinted ultraWeakExactSol) =
      (3 : ℝ) • ultraWeakExactSol ∧ (3 : ℝ) • ultraWeakExactSol ≠ ultraWeakExactSol := by
  refine ⟨by rw [negSecondDerivOp_ultraWeakStepMinPrinted]; module, fun h ↦ ?_⟩
  have h2 : (2 : ℝ) • ultraWeakExactSol = 0 := by
    calc (2 : ℝ) • ultraWeakExactSol = (3 : ℝ) • ultraWeakExactSol - ultraWeakExactSol := by module
      _ = 0 := sub_eq_zero.mpr h
  rcases smul_eq_zero.mp h2 with hc | hu
  · norm_num at hc
  · exact ultraWeakExactSol_ne_zero hu

/-- Uzawa iterate sequence generated by exact minimization of `ultraWeakStepObjPrinted`. -/
def ultraWeakIterPrinted (u_0 : L2UnitInterval) : ℕ → L2UnitInterval
  | 0 => u_0
  | k + 1 => ultraWeakIterPrinted u_0 k +
      negSecondDerivOp (ultraWeakStepMinPrinted (ultraWeakIterPrinted u_0 k))

private lemma ultraWeakIterPrinted_exactSol_formula (k : ℕ) :
    ultraWeakIterPrinted ultraWeakExactSol k = ((2 : ℝ) ^ (k + 1) - 1) • ultraWeakExactSol := by
  induction k with
  | zero => change ultraWeakExactSol = ((2 : ℝ) ^ 1 - 1) • ultraWeakExactSol; norm_num
  | succ k ih =>
    change ultraWeakIterPrinted ultraWeakExactSol k +
      negSecondDerivOp (ultraWeakStepMinPrinted (ultraWeakIterPrinted ultraWeakExactSol k)) = _
    rw [negSecondDerivOp_ultraWeakStepMinPrinted, ih]
    calc ((2 : ℝ) ^ (k + 1) - 1) • ultraWeakExactSol +
          (((2 : ℝ) ^ (k + 1) - 1) • ultraWeakExactSol + ultraWeakExactSol)
        = (2 * (2 : ℝ) ^ (k + 1) - 1) • ultraWeakExactSol := by module
      _ = ((2 : ℝ) ^ (k + 2) - 1) • ultraWeakExactSol := by congr 1; ring

/-- Divergence counterexample: starting from $u^0 = u^*$, `ultraWeakIterPrinted` fails to converge
to `ultraWeakExactSol`. -/
theorem not_tendsto_ultraWeakIterPrinted :
    ¬ Tendsto (ultraWeakIterPrinted ultraWeakExactSol) atTop (𝓝 ultraWeakExactSol) := by
  intro htend
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hpos : 0 < ‖ultraWeakExactSol‖ := norm_pos_iff.mpr ultraWeakExactSol_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually (gt_mem_nhds hpos))
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hbound := hN m (le_max_left N 1)
  rw [ultraWeakIterPrinted_exactSol_formula m] at hbound
  have hsub : ((2 : ℝ) ^ (m + 1) - 1) • ultraWeakExactSol - ultraWeakExactSol =
      ((2 : ℝ) ^ (m + 1) - 2) • ultraWeakExactSol := by module
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hbound; nlinarith

/-- The repaired ultra-weak Uzawa step functional
$\tfrac{1}{2}\|B' r\|_{L^2}^2 + (u_k, B' r)_{L^2} - \langle \delta', r \rangle$. -/
def ultraWeakStepObj (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) : ℝ :=
  (1 / 2 : ℝ) * ‖negSecondDerivOp r‖ ^ 2 + ⟪u_k, negSecondDerivOp r⟫_ℝ - negDiracDerivPairing r

/-- Definitional unfolding of `ultraWeakStepObj`. -/
theorem ultraWeakStepObj_def (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) :
    ultraWeakStepObj u_k r = (1 / 2 : ℝ) * ‖negSecondDerivOp r‖ ^ 2 +
      ⟪u_k, negSecondDerivOp r⟫_ℝ - negDiracDerivPairing r := rfl

/-- Exact $L^2$-error completion of the square for `ultraWeakStepObj`. -/
theorem ultraWeakStepObj_eq_error_sq (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) :
    ultraWeakStepObj u_k r =
      (1 / 2 : ℝ) * ‖negSecondDerivOp r - (ultraWeakExactSol - u_k)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖ultraWeakExactSol - u_k‖ ^ 2 := by
  rw [ultraWeakStepObj_def, ← ultraWeakPoissonBilin_ultraWeakExactSol r,
    ultraWeakPoissonBilin_apply, norm_sub_sq_real, inner_sub_right,
    real_inner_comm u_k (negSecondDerivOp r),
    real_inner_comm ultraWeakExactSol (negSecondDerivOp r)]; ring

/-- The unique global minimizer $r_{\mathrm{opt}}$ of `ultraWeakStepObj u_k`. -/
def ultraWeakStepMin (u_k : L2UnitInterval) : H2DirichletUnitInterval :=
  negSecondDerivIso.symm (ultraWeakExactSol - u_k)

theorem negSecondDerivOp_ultraWeakStepMin (u_k : L2UnitInterval) :
    negSecondDerivOp (ultraWeakStepMin u_k) = ultraWeakExactSol - u_k :=
  negSecondDerivOp_iso_symm (ultraWeakExactSol - u_k)

theorem add_negSecondDerivOp_ultraWeakStepMin (u_k : L2UnitInterval) :
    u_k + negSecondDerivOp (ultraWeakStepMin u_k) = ultraWeakExactSol := by
  rw [negSecondDerivOp_ultraWeakStepMin, add_sub_cancel]

/-- `ultraWeakStepMin u_k` attains the global minimum of `ultraWeakStepObj u_k`. -/
theorem isLeast_ultraWeakStepObj (u_k : L2UnitInterval) :
    IsLeast (range (ultraWeakStepObj u_k)) (ultraWeakStepObj u_k (ultraWeakStepMin u_k)) :=
  (isLeast_and_unique_of_eq_norm_sub_sq (ultraWeakExactSol - u_k) _
    (ultraWeakStepObj_eq_error_sq u_k)).1

/-- `ultraWeakStepMin u_k` is the unique global minimizer of `ultraWeakStepObj u_k`. -/
theorem forall_ultraWeakStepObj_le_iff (u_k : L2UnitInterval) (r : H2DirichletUnitInterval) :
    (∀ w : H2DirichletUnitInterval, ultraWeakStepObj u_k r ≤ ultraWeakStepObj u_k w) ↔
      r = ultraWeakStepMin u_k :=
  (isLeast_and_unique_of_eq_norm_sub_sq (ultraWeakExactSol - u_k) _
    (ultraWeakStepObj_eq_error_sq u_k)).2 r

end Papers.arxiv_2603_12982

end
