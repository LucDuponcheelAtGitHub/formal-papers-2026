module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.PDE.DirichletSemigroup.BoundarySemigroup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.EllipticWater
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import Papers.arxiv_2601_06681.LocalWellPosedness
public import Papers.arxiv_2601_06681.WaterDuhamel
public import Papers.arxiv_2601_06681.WaterProfileRegularity

import PaperLib.Analysis.EllipticPDE.DirichletExistence
import PaperLib.Analysis.EllipticPDE.DirichletLocal
import PaperLib.Analysis.PDE.DirichletSemigroup.Domination
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Classical Regularity, Linearized Reaction, and Boundary-Layer Errata (`arXiv:2601.06681v2`)

Counterexamples and repaired companion bounds for three statement discrepancies in Tadej,
Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

1. **Failure of $C^1([0, T), C_0(\Omega))$ water regularity at $t = 0$**: for $A \neq 0$ and
   $w_0 = 0$, the mild Duhamel trajectory has right derivative $A \mathbf{1}_\Omega \notin
   C_0(\Omega)$ in $L^2(\Omega)$ at $t = 0$, hence no right derivative in $C_0(\Omega)$
   (`DirichletC0Space`).
2. **Valid $d_w$-independent $C^2$ bound and spike counterexample for $f'(v_*)$**: proves Fr\'echet
   derivative formulas for $f(v) = v^2 W(v) - B v$ and $\|D^2 f(v)\| \le
   (2 + 10 \|v\|_\infty^2 + 8 \|v\|_\infty^4) |A|$, while showing $W'(v)$ is
   $L^{n+1}(\Omega)$-bounded and $(f'(v_{*,3}) h)(x_0) \ge B / 2 > 0$ on concentrated spikes.
3. **Boundary-layer nonexistence of $L^\infty$-close coupled stationary solutions**: for $d_w > 0$,
   $R_* \ge 0$, and $2 d_v R_* < B (v_* - R_*)$, no coupled stationary profile satisfies
   $\|V - v_* \mathbf{1}_\Omega\|_\infty \le R_*$.

## Main declarations

- `not_exists_dirichletC0_eq_on_domain`, `not_exists_dirichletC0_eq_constIndicator`,
  `toLp_two_waterDuhamel`, `hasDerivWithinAt_toLp_two_waterDuhamel_zero`,
  `not_hasDerivWithinAt_waterDuhamel_zero`, `isMildKlausmeierSolution_zero_biomass`,
  `not_hasDerivWithinAt_mildKlausmeierSolution_zero`
- `reducedReactionDeriv`, `reducedReactionDeriv_apply`, `hasFDerivAt_reducedReaction`,
  `fderiv_reducedReaction_eq`, `fderiv_reducedReaction_apply`,
  `fderiv_fderiv_reducedReaction_apply`, `norm_fderiv_fderiv_reducedReaction_le`,
  `norm_iteratedFDeriv_two_reducedReaction_le`
- `exists_norm_waterResolvent_le_mul_eLpNorm`, `exists_norm_waterProfileDeriv_le_mul_eLpNorm`,
  `opNorm_waterProfileDeriv_sub_smul_id_ge`, `exists_fderiv_reducedReaction_vStar3_ge`,
  `not_exists_neg_bound_fderiv_reducedReaction_vStar3`
- `not_exists_coupled_stationary_in_closedBall`,
  `not_exists_coupled_stationary_in_closedBall_of_mul_lt`

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{thm:Well-Posedness}`): failure of classical
    $C^1([0, T), C_0(\Omega))$ time regularity at $t = 0$ for $w_0 = 0$, $A \neq 0$, contrasted
    with $L^2(\Omega)$ right-differentiability.
  - Section 3.2 (`\label{prp:nonlinearity_f_properties_at_v_star}`): valid $C^2$ Fr\'echet
    derivatives and $d_w$-uniform bound $\|D^2 f(v)\|$, $L^{n+1}(\Omega) \to C_0(\Omega)$
    compact smoothing of $W'(v)$, and interior spike counterexample at $v_{*,3}$.
  - Section 3.2 and Section 5 (`\label{thm:Stationary-Solutions-Existence}` and third numerical
    observation): boundary-layer obstruction to $L^\infty$-close coupled stationary profiles.

### Statement Discrepancies Documented

- **Section 2.1 (`\label{thm:Well-Posedness}`)**: for $(v_0, w_0) = (0, 0)$ and $A \neq 0$, the
  forcing $A \mathbf{1}_\Omega \notin C_0(\Omega)$ (`not_exists_dirichletC0_eq_on_domain`,
  `not_exists_dirichletC0_eq_constIndicator`), so the mild water solution has right derivative
  $A \mathbf{1}_\Omega$ in $L^2(\Omega)$ (`hasDerivWithinAt_toLp_two_waterDuhamel_zero`) and
  admits no right derivative in $C_0(\Omega)$ at $t = 0$
  (`not_hasDerivWithinAt_waterDuhamel_zero`, `not_hasDerivWithinAt_mildKlausmeierSolution_zero`).
- **Section 3.2 (`\label{prp:nonlinearity_f_properties_at_v_star}`)**: while $f$ is $C^\infty$ with
  the uniform bound `norm_iteratedFDeriv_two_reducedReaction_le`, $W'(v)$ is $L^{n+1}$-bounded
  (`exists_norm_waterProfileDeriv_le_mul_eLpNorm`) and cannot approximate $c\,\mathrm{Id}$ in
  operator norm (`opNorm_waterProfileDeriv_sub_smul_id_ge`), yielding
  $(f'(v_{*,3}) h)(x_0) \ge B / 2 > 0$ on small interior spikes
  (`exists_fderiv_reducedReaction_vStar3_ge`, `not_exists_neg_bound_fderiv_reducedReaction_vStar3`).
- **Section 3.2 & Section 5 (`\label{thm:Stationary-Solutions-Existence}`)**: whenever
  $2 d_v R_* < B (v_* - R_*)$, the boundary condition $W(V) = 0$ on $\partial\Omega$ prevents any
  coupled stationary solution $V \in C_{0,\Omega}(\mathbb{R}^n)$ from satisfying
  $\|V - v_* \mathbf{1}_\Omega\|_\infty \le R_*$ (`not_exists_coupled_stationary_in_closedBall`,
  `not_exists_coupled_stationary_in_closedBall_of_mul_lt`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti TauCeti.PDE TauCeti.PDE.DirichletW2p TauCeti.Semigroups

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Part 1: Failure of $C^1([0, T), C_0(\Omega))$ water regularity at $t = 0$ -/

section InitialTimeRegularity

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0}

/-- On any bounded nonempty open $C^{1,1}$ domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$), no
function $w \in C_0(\Omega)$ takes a nonzero constant value $A$ throughout $\Omega$. -/
theorem not_exists_dirichletC0_eq_on_domain {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {A : ℝ} (hA : A ≠ 0) :
    ¬ ∃ w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), w.extendZero x = A := by
  rintro ⟨w, hw⟩
  obtain ⟨z, hz⟩ := frontier_nonempty_of_isC11Domain hΩ
  have hz0 : w.extendZero z = 0 := by
    rw [w.extendZero_of_mem_closure (frontier_subset_closure hz), w.eq_zero_of_mem_frontier hz]
  have hmem : Metric.ball (w.extendZero z) |A| ∈ 𝓝 (w.extendZero z) :=
    Metric.ball_mem_nhds _ (abs_pos.2 hA)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.1 (w.continuous_extendZero.continuousAt.preimage_mem_nhds hmem)
  obtain ⟨x, hxΩ, hxδ⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_ball).1
    (frontier_subset_closure hz) δ hδ
  have hlt : |w.extendZero x - w.extendZero z| < |A| := by
    simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hball hxδ
  rw [hw x hxΩ, hz0, sub_zero] at hlt
  exact lt_irrefl |A| hlt

/-- For $A \neq 0$ on a $C^{1,1}$ domain $\Omega$, $A \mathbf{1}_\Omega$ does not lie in the image
of $C_0(\Omega) \hookrightarrow C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem not_exists_dirichletC0_eq_constIndicator {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {A : ℝ} (hA : A ≠ 0) :
    ¬ ∃ w : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      dirichletC0ToCZeroOmega Ω w = CZeroOmega.constIndicator Ω A := by
  rintro ⟨w, hw⟩
  refine not_exists_dirichletC0_eq_on_domain hΩ hA ⟨w, fun x hx ↦ ?_⟩
  simpa only [dirichletC0ToCZeroOmega_apply, CZeroOmega.constIndicator_apply_mem Ω A hx]
    using congrArg (fun u : CZeroOmega Ω ↦ u x) hw

private lemma continuous_contractionSemigroup_realOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : ContractionSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨r₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc1 : Continuous (fun p : ℝ × X ↦ ‖p.2 - x₀‖) := (continuous_snd.sub continuous_const).norm
  have hc2 : Continuous (fun p : ℝ × X ↦ ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖) :=
    (((S.continuous_realOperator_apply x₀).comp continuous_fst).sub continuous_const).norm
  have h0 : Tendsto (fun p : ℝ × X ↦ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖)
      (𝓝 (r₀, x₀)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using
      (hc1.continuousAt (x := (r₀, x₀))).tendsto.add (hc2.continuousAt (x := (r₀, x₀))).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h0
  calc ‖S.realOperator p.1 p.2 - S.realOperator r₀ x₀‖
      = ‖S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator r₀ x₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖p.2 - x₀‖ + ‖S.realOperator p.1 x₀ - S.realOperator r₀ x₀‖ :=
        (norm_add_le _ _).trans (add_le_add (((S.realOperator p.1).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real p.1))) le_rfl)

private def picardClamp {T : ℝ} (hT : 0 < T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private theorem continuous_picardClamp {T : ℝ} (hT : 0 < T) : Continuous (picardClamp hT) :=
  Continuous.subtype_mk
    ((continuous_const (y := (0 : ℝ))).max ((continuous_id (X := ℝ)).min continuous_const)) _

private theorem picardClamp_eq {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    picardClamp hT s = ⟨s, hs⟩ := by
  ext; dsimp [picardClamp]; rw [min_eq_left hs.2, max_eq_right hs.1]

private lemma lpTwoToOne_injective {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Function.Injective (lpTwoToOne hΩb) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    (coeFn_lpTwoToOne hΩb f).symm.trans
      (hf ▸ Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  exact Lp.ext (h1.trans
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).symm)

private lemma lpTwoToOne_cZeroOmega_toLp {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    lpTwoToOne hΩb (CZeroOmega.toLp Ω 2 hΩb v) = CZeroOmega.toLp Ω 1 hΩb v :=
  Lp.ext <| (coeFn_lpTwoToOne hΩb _).trans
    ((CZeroOmega.coeFn_toLp Ω 2 hΩb v).trans (CZeroOmega.coeFn_toLp Ω 1 hΩb v).symm)

private lemma lpTwoToOne_dirichletSemigroupL2 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (τ : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    lpTwoToOne hΩb (dirichletSemigroupL2 Ω τ f) =
      dirichletSemigroupL1 (Ω := Ω) hΩb τ (lpTwoToOne hΩb f) := by
  have hf2 : MemLp (lpTwoToOne hΩb f : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (Ω : Set _)) := (Lp.memLp f).ae_eq (coeFn_lpTwoToOne hΩb f).symm
  have htoLp : hf2.toLp (lpTwoToOne hΩb f) = f :=
    Lp.ext (hf2.coeFn_toLp.trans (coeFn_lpTwoToOne hΩb f))
  refine Lp.ext ((coeFn_lpTwoToOne hΩb _).trans ?_)
  have hd := (dirichletSemigroupL1_apply_of_memLp_two (Ω := Ω) hΩb τ (lpTwoToOne hΩb f) hf2).symm
  rwa [htoLp] at hd

/-- Identification of `waterDuhamel` in $L^2(\Omega)$ with the Bochner Duhamel integral of
`dirichletSemigroupL2 Ω` on $(0, T]$. -/
theorem toLp_two_waterDuhamel (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    (w₀ : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    dirichletC0ToL2 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT w₀ hg t) =
      Real.exp (-t) • dirichletSemigroupL2 Ω
        (d_w * t).toNNReal (dirichletC0ToL2 hΩ.isBounded w₀) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • dirichletSemigroupL2 Ω
          (d_w * (t - s)).toNNReal (CZeroOmega.toLp Ω 2 hΩ.isBounded (g s)) := by
  apply lpTwoToOne_injective hΩ.isBounded
  let S₂ := dirichletSemigroupL2 Ω
  let F₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun s ↦
    Real.exp (-(t - s)) • S₂.realOperator (d_w * (t - s)) (CZeroOmega.toLp Ω 2 hΩ.isBounded (g s))
  have hF₂_cont : ContinuousOn F₂ (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.smul
      ((continuous_contractionSemigroup_realOperator S₂).comp_continuousOn
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).prodMk
          ((CZeroOmega.toLp Ω 2 hΩ.isBounded).continuous.comp_continuousOn
            (hg.mono (Set.Icc_subset_Icc_right ht.2)))))
  have hF₂_eq : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) • S₂ (d_w * (t - s)).toNNReal
        (CZeroOmega.toLp Ω 2 hΩ.isBounded (g s)) = ∫ s in (0 : ℝ)..t, F₂ s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [F₂]
      rw [S₂.toStronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [lpTwoToOne_dirichletC0ToL2, toLp_one_waterDuhamel hα hα1 hΩ hd_w hT w₀ hg ht, hF₂_eq,
    map_add, map_smul, lpTwoToOne_dirichletSemigroupL2, lpTwoToOne_dirichletC0ToL2,
    ← (lpTwoToOne hΩ.isBounded).intervalIntegral_comp_comm
      (hF₂_cont.intervalIntegrable_of_Icc ht.1.le)]
  exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by
    dsimp only [F₂]
    rw [S₂.toStronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply, map_smul,
      lpTwoToOne_dirichletSemigroupL2, lpTwoToOne_cZeroOmega_toLp])

/-- Viewed in $L^2(\Omega)$, `waterDuhamel` starting from $w_0 = 0$ is right-differentiable at
$t = 0$ with right derivative $g(0)$ in $L^2(\Omega)$. -/
theorem hasDerivWithinAt_toLp_two_waterDuhamel_zero (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T : ℝ} (hd_w : 0 < d_w) (hT : 0 < T)
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T)) :
    HasDerivWithinAt
      (fun t ↦ dirichletC0ToL2 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT 0 hg t))
      (CZeroOmega.toLp Ω 2 hΩ.isBounded (g 0)) (Set.Ici 0) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S₂ := dirichletSemigroupL2 Ω
  let κ₂ := CZeroOmega.toLp Ω 2 hΩ.isBounded
  let a : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun s ↦ κ₂ (g (picardClamp hT s).1)
  have ha_cont : Continuous a := κ₂.continuous.comp (hg.comp_continuous
    (continuous_subtype_val.comp (continuous_picardClamp hT)) fun s ↦ (picardClamp hT s).2)
  let Ψ : ℝ × ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) := fun p ↦
    Real.exp (-(p.1 - p.2)) • S₂.realOperator (d_w * (p.1 - p.2)) (a p.2)
  have hΨ_cont : Continuous Ψ :=
    (Real.continuous_exp.comp (continuous_fst.sub continuous_snd).neg).smul
      ((continuous_contractionSemigroup_realOperator S₂).comp
        ((continuous_const.mul (continuous_fst.sub continuous_snd)).prodMk
          (ha_cont.comp continuous_snd)))
  have hΨ0 : Ψ (0, 0) = κ₂ (g 0) := by
    dsimp only [Ψ, a]
    rw [sub_self, neg_zero, Real.exp_zero, mul_zero, one_smul,
      StronglyContinuousSemigroup.realOperator_zero_apply, picardClamp_eq hT ⟨le_rfl, hT.le⟩]
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hΨ_ball⟩ := Metric.continuousAt_iff.1 (hΨ_cont.continuousAt (x := (0, 0))) ε hε
  have hnhds : Set.Ico 0 (min T δ) ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio (min T δ), isOpen_Iio, lt_min hT hδ, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1⟩⟩
  filter_upwards [hnhds] with t ht
  simp only [waterDuhamel_zero, map_zero, sub_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have htT : t ≤ T := ht.2.le.trans (min_le_left _ _)
    have htδ : t < δ := ht.2.trans_le (min_le_right _ _)
    have hwt : dirichletC0ToL2 hΩ.isBounded (waterDuhamel hα hα1 hΩ hd_w hT 0 hg t) =
        ∫ s in (0 : ℝ)..t, Ψ (t, s) := by
      rw [toLp_two_waterDuhamel hα hα1 hΩ hd_w hT 0 hg ⟨ht_pos, htT⟩, map_zero, map_zero,
        smul_zero, zero_add]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht_pos.le] at hs
      dsimp only [Ψ, a]
      rw [picardClamp_eq hT ⟨hs.1, hs.2.trans htT⟩,
        S₂.toStronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    have hint : IntervalIntegrable (fun s ↦ Ψ (t, s)) volume 0 t :=
      (hΨ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t
    rw [hwt, show t • κ₂ (g 0) = ∫ _s in (0 : ℝ)..t, κ₂ (g 0) by
      rw [intervalIntegral.integral_const, sub_zero],
      ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun s hs ↦ by
      rw [Set.uIoc_of_le ht_pos.le] at hs
      have hlt := hΨ_ball (x := (t, s)) (by
        rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_pos ht_pos,
          abs_of_pos hs.1]
        exact max_lt htδ (hs.2.trans_lt htδ))
      rw [hΨ0, dist_eq_norm] at hlt
      exact hlt.le
    simpa only [sub_zero, Real.norm_eq_abs] using hle

private lemma not_hasDerivWithinAt_waterDuhamel_zero_of_eq (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T A : ℝ} (hd_w : 0 < d_w) (hT : 0 < T) (hA : A ≠ 0)
    {g : ℝ → CZeroOmega Ω} (hg : ContinuousOn g (Set.Icc 0 T))
    (hg0 : g 0 = CZeroOmega.constIndicator Ω A) :
    ¬ ∃ w' : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasDerivWithinAt (waterDuhamel hα hα1 hΩ hd_w hT 0 hg) w' (Set.Ici 0) 0 := by
  rintro ⟨w', hw'⟩
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0)
    ((dirichletC0ToL2 hΩ.isBounded).hasFDerivAt.comp_hasDerivWithinAt 0 hw')
    (hg0 ▸ hasDerivWithinAt_toLp_two_waterDuhamel_zero hα hα1 hΩ hd_w hT hg)
  have hae : w'.extendZero =ᵐ[volume.restrict (Ω : Set _)] CZeroOmega.constIndicator Ω A :=
    (coeFn_dirichletC0ToL2 hΩ.isBounded w').symm.trans ((Lp.ext_iff.1 heq).trans
      (CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω A)))
  have hon := Measure.eqOn_open_of_ae_eq hae Ω.isOpen w'.continuous_extendZero.continuousOn
    (CZeroOmega.constIndicator Ω A).continuousOn
  exact not_exists_dirichletC0_eq_on_domain hΩ.isC11Domain hA
    ⟨w', fun x hx ↦ (hon hx).trans (CZeroOmega.constIndicator_apply_mem Ω A hx)⟩

/-- For $A \neq 0$, the water Duhamel trajectory starting from $w_0 = 0$ under constant rainfall
forcing $A \mathbf{1}_\Omega$ is not right-differentiable in $C_0(\Omega)$ at $t = 0$. -/
theorem not_hasDerivWithinAt_waterDuhamel_zero (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_w T A : ℝ} (hd_w : 0 < d_w) (hT : 0 < T) (hA : A ≠ 0) :
    ¬ ∃ w' : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasDerivWithinAt (waterDuhamel hα hα1 hΩ hd_w hT 0
        (continuousOn_const : ContinuousOn (fun _ ↦ CZeroOmega.constIndicator Ω A) (Set.Icc 0 T)))
        w' (Set.Ici 0) 0 :=
  not_hasDerivWithinAt_waterDuhamel_zero_of_eq hα hα1 hΩ hd_w hT hA continuousOn_const rfl

/-- Global-in-time mild Klausmeier solution starting from $(v_0, w_0) = (0, 0)$ on $[0, T]$:
$v \equiv 0$ and $w$ is the linear water Duhamel trajectory forced by $A \mathbf{1}_\Omega$. -/
theorem isMildKlausmeierSolution_zero_biomass (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (A B : ℝ) (hB : 0 ≤ B) {T : ℝ} (hT : 0 < T) :
    IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT 0 0 (fun _ ↦ 0)
      (waterDuhamel hα hα1 hΩ hd_w hT 0 (continuousOn_const :
        ContinuousOn (fun _ ↦ CZeroOmega.constIndicator Ω A) (Set.Icc 0 T))) := by
  let gc : ContinuousOn (fun _ ↦ CZeroOmega.constIndicator Ω A) (Set.Icc 0 T) := continuousOn_const
  let w := waterDuhamel hα hα1 hΩ hd_w hT 0 gc
  have hzero_mul : ∀ s : ℝ,
      (((0 : CZeroOmega Ω).mul 0).mul (dirichletC0ToCZeroOmega Ω (w s))) = 0 :=
    fun _ ↦ by ext x; simp
  refine (isMildKlausmeierSolution_iff hα hα1 hJ hΩ hd_v hd_w A B hB hT 0 0 (fun _ ↦ 0) w).2
    ⟨continuousOn_const, continuousOn_waterDuhamel hα hα1 hΩ hd_w hT 0 gc, ?_,
      fun t ht ↦ ⟨by simp [hzero_mul], ?_⟩⟩
  · exact gc.congr fun s _ ↦ by rw [hzero_mul s, neg_zero, zero_add]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [w]
    · apply dirichletC0ToL1_injective Ω.isOpen hΩ.isBounded
      rw [toLp_one_waterDuhamel hα hα1 hΩ hd_w hT 0 _ ⟨ht_pos, ht.2⟩,
        toLp_one_waterDuhamel hα hα1 hΩ hd_w hT 0 _ ⟨ht_pos, ht.2⟩]
      exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by simp [hzero_mul s])

/-- Any mild Klausmeier solution with $w_0 = 0 \in C_0(\Omega)$ and $A \neq 0$ fails to be
right-differentiable in $C_0(\Omega)$ on $[0, T)$ at $t = 0$. -/
theorem not_hasDerivWithinAt_mildKlausmeierSolution_zero (hα : 0 < α) (hα1 : α < 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn (Ω : Set (EuclideanSpace ℝ (Fin n))) α)
    {d_v d_w : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) {A B : ℝ} (hA : A ≠ 0) (hB : 0 ≤ B)
    {T : ℝ} (hT : 0 < T) (v₀ : CZeroOmega Ω) {v : ℝ → CZeroOmega Ω}
    {w : ℝ → DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    (hmild : IsMildKlausmeierSolution hα hα1 hJ hΩ hd_v hd_w A B hB hT v₀ 0 v w) :
    ¬ ∃ w' : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))),
      HasDerivWithinAt w w' (Set.Ico 0 T) 0 := by
  rintro ⟨w', hw'⟩
  have hnhds : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hT, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1⟩⟩
  have hcongr : w =ᶠ[𝓝[Set.Ici 0] 0]
      waterDuhamel hα hα1 hΩ hd_w hT 0 hmild.continuousOn_waterForcing := by
    filter_upwards [hnhds] with t ht
    exact hmild.w_eq ⟨ht.1, ht.2.le⟩ hmild.continuousOn_waterForcing
  have hduh := (hw'.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hcongr.symm
    (by rw [hmild.apply_zero_snd, waterDuhamel_zero])
  have hg0 : -(((v 0).mul (v 0)).mul (dirichletC0ToCZeroOmega Ω (w 0))) +
      CZeroOmega.constIndicator Ω A = CZeroOmega.constIndicator Ω A := by
    ext x
    simp only [CZeroOmega.add_apply, CZeroOmega.neg_apply, CZeroOmega.mul_apply, add_eq_right,
      neg_eq_zero, mul_eq_zero]
    right; simp [hmild.apply_zero_snd]
  exact not_hasDerivWithinAt_waterDuhamel_zero_of_eq hα hα1 hΩ hd_w hT hA
    hmild.continuousOn_waterForcing hg0 ⟨w', hduh⟩

end InitialTimeRegularity

/-! ### Part 2: Fréchet derivatives, $C^2$ bound, and counterexample for $f'(v_*)$ -/

section ReducedReactionProperties

variable {n : ℕ} {hn : 0 < n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private def mulCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    CZeroOmega Ω →L[ℝ] CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  LinearMap.mkContinuous₂
    { toFun u := { toFun v := u.mul v, map_add' _ _ := by ext; simp [mul_add]
                   map_smul' _ _ := by ext; simp; ring }
      map_add' _ _ := by ext; simp [add_mul]
      map_smul' _ _ := by ext; simp; ring }
    1 fun u v ↦ by
      change ‖u.mul v‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using CZeroOmega.norm_mul_le u v

@[simp] private lemma mulCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u v : CZeroOmega Ω) :
    mulCLM Ω u v = u.mul v := rfl

private lemma norm_mul3_le (a b c : CZeroOmega Ω) : ‖a.mul (b.mul c)‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (CZeroOmega.norm_mul_le a _).trans ((mul_le_mul_of_nonneg_left (CZeroOmega.norm_mul_le b c)
    (norm_nonneg a)).trans_eq (mul_assoc _ _ _).symm)

/-- First Fr\'echet derivative $f'(v) : C_{0,\Omega}(\mathbb{R}^n) \toL[\mathbb{R}]
C_{0,\Omega}(\mathbb{R}^n)$ of $f(v) = v^2 W(v) - B v$. -/
def reducedReactionDeriv (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) :
    CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  let ι := (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap
  (2 : ℝ) • ((mulCLM Ω v).comp ((mulCLM Ω).flip (ι (waterProfile hΩ hd_w A v)))) +
    (mulCLM Ω (v.mul v)).comp (ι.comp (waterProfileDeriv hΩ hd_w A v)) -
    B • ContinuousLinearMap.id ℝ (CZeroOmega Ω)

/-- Evaluation formula for `reducedReactionDeriv`. -/
@[simp] theorem reducedReactionDeriv_apply
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v h : CZeroOmega Ω) :
    reducedReactionDeriv hΩ hd_w A B v h =
      (2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)))) +
        (v.mul v).mul (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)) -
        B • h := by
  ext x
  simp only [reducedReactionDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap, mulCLM_apply,
    CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply, CZeroOmega.mul_apply,
    dirichletC0ToCZeroOmega_apply]

/-- First Fr\'echet derivative of `reducedReaction` at any $v \in C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem hasFDerivAt_reducedReaction (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) :
    HasFDerivAt (reducedReaction hΩ hd_w A B) (reducedReactionDeriv hΩ hd_w A B v) v := by
  let ι := (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap
  have hsq := (mulCLM Ω).hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v)
  have hW : HasFDerivAt (fun u ↦ ι (waterProfile hΩ hd_w A u))
      (ι.comp (waterProfileDeriv hΩ hd_w A v)) v :=
    ι.hasFDerivAt.comp v (hasFDerivAt_waterProfile hΩ hd_w A v)
  refine (((mulCLM Ω).hasFDerivAt_of_bilinear hsq hW).sub
    ((hasFDerivAt_id v).const_smul B)).congr_fderiv ?_
  ext h x
  simp only [ι, sub_apply, add_apply, smul_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
    LinearIsometry.coe_toContinuousLinearMap, mulCLM_apply, reducedReactionDeriv_apply,
    CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply, CZeroOmega.mul_apply,
    dirichletC0ToCZeroOmega_apply]
  ring

/-- Identification of `fderiv ℝ (reducedReaction hΩ hd_w A B) v` with `reducedReactionDeriv`. -/
theorem fderiv_reducedReaction_eq (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) :
    fderiv ℝ (reducedReaction hΩ hd_w A B) v = reducedReactionDeriv hΩ hd_w A B v :=
  (hasFDerivAt_reducedReaction hΩ hd_w A B v).fderiv

/-- Formula for `fderiv ℝ (reducedReaction hΩ hd_w A B) v h`. -/
theorem fderiv_reducedReaction_apply (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v h : CZeroOmega Ω) :
    fderiv ℝ (reducedReaction hΩ hd_w A B) v h =
      (2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)))) +
        (v.mul v).mul (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)) -
        B • h := by
  rw [fderiv_reducedReaction_eq, reducedReactionDeriv_apply]

/-- Second Fr\'echet derivative formula for `reducedReaction`:
$f''(v)[k, h] = 2 W(v) h k + 2 v (W'(v) h \cdot k + W'(v) k \cdot h) + v^2 W''(v)[k, h]$. -/
theorem fderiv_fderiv_reducedReaction_apply
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v k h : CZeroOmega Ω) :
    fderiv ℝ (fderiv ℝ (reducedReaction hΩ hd_w A B)) v k h =
      (2 : ℝ) • ((dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)).mul (h.mul k)) +
        (2 : ℝ) • (v.mul
          ((dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)).mul k +
            (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)).mul h)) +
        (v.mul v).mul (dirichletC0ToCZeroOmega Ω
          (fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v k h)) := by
  have hfeq := funext (fderiv_reducedReaction_eq hΩ hd_w A B)
  have hWeq := funext (fderiv_waterProfile_eq hΩ hd_w A)
  rw [hfeq]
  have hcdR : ContDiff ℝ 1 (reducedReactionDeriv hΩ hd_w A B) := by
    rw [← hfeq]; exact (contDiff_succ_iff_fderiv.1 (contDiff_two_reducedReaction hΩ hd_w A B)).2.2
  have hcdW : ContDiff ℝ 1 (waterProfileDeriv hΩ hd_w A) := by
    rw [← hWeq]; exact (contDiff_succ_iff_fderiv.1 (contDiff_two_waterProfile hΩ hd_w A)).2.2
  have happ : fderiv ℝ (reducedReactionDeriv hΩ hd_w A B) v k h =
      fderiv ℝ (fun u ↦ reducedReactionDeriv hΩ hd_w A B u h) v k := by
    have ha := (ContinuousLinearMap.apply ℝ (CZeroOmega Ω) h).hasFDerivAt.comp v
      (hcdR.differentiable one_ne_zero v).hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe ha.fderiv) k).symm
  rw [happ]
  let ι := (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap
  have hW_h : HasFDerivAt (fun u ↦ ι (waterProfileDeriv hΩ hd_w A u h))
      (ι.comp ((ContinuousLinearMap.apply ℝ
        (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) h).comp
        (fderiv ℝ (waterProfileDeriv hΩ hd_w A) v))) v :=
    (ι.comp (ContinuousLinearMap.apply ℝ
      (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) h)).hasFDerivAt.comp v
      (hcdW.differentiable one_ne_zero v).hasFDerivAt
  have hp : HasFDerivAt (fun u ↦ h.mul (ι (waterProfile hΩ hd_w A u)))
      ((mulCLM Ω h).comp (ι.comp (waterProfileDeriv hΩ hd_w A v))) v :=
    ((mulCLM Ω h).comp ι).hasFDerivAt.comp v (hasFDerivAt_waterProfile hΩ hd_w A v)
  have hterm1 := ((mulCLM Ω).hasFDerivAt_of_bilinear (hasFDerivAt_id v) hp).const_smul (2 : ℝ)
  have hsq := (mulCLM Ω).hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v)
  have hterm2 := (mulCLM Ω).hasFDerivAt_of_bilinear hsq hW_h
  have hall : HasFDerivAt (fun u ↦ reducedReactionDeriv hΩ hd_w A B u h) _ v :=
    ((hterm1.add hterm2).sub (hasFDerivAt_const (B • h) v)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by
        simp only [ι, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, id_eq, mulCLM_apply,
          reducedReactionDeriv_apply, LinearIsometry.coe_toContinuousLinearMap])
  rw [hall.fderiv, hWeq]
  ext x
  simp only [ι, sub_zero, add_apply, smul_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.id_apply, id_eq, LinearIsometry.coe_toContinuousLinearMap,
    mulCLM_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply, CZeroOmega.mul_apply,
    dirichletC0ToCZeroOmega_apply]
  ring

/-- Operator-norm bound $\|D^2 f(v)\| \le (2 + 10 \|v\|_\infty^2 + 8 \|v\|_\infty^4) |A|$,
uniform in $d_w > 0$ and independent of $B$. -/
theorem norm_fderiv_fderiv_reducedReaction_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) :
    ‖fderiv ℝ (fderiv ℝ (reducedReaction hΩ hd_w A B)) v‖ ≤
      (2 + 10 * ‖v‖ ^ 2 + 8 * ‖v‖ ^ 4) * |A| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [fderiv_fderiv_reducedReaction_apply hΩ hd_w A B v k h]
  let ι := dirichletC0ToCZeroOmega Ω
  have hW : ‖ι (waterProfile hΩ hd_w A v)‖ ≤ |A| :=
    (ι.norm_map _).trans_le (norm_waterProfile_le hΩ hd_w A v)
  have hW' : ∀ w, ‖ι (waterProfileDeriv hΩ hd_w A v w)‖ ≤ 2 * |A| * ‖v‖ * ‖w‖ := fun w ↦ by
    rw [ι.norm_map, ← fderiv_waterProfile_eq hΩ hd_w A v]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_waterProfile_le hΩ hd_w A v) (norm_nonneg w))
  have ht1 : ‖(2 : ℝ) • ((ι (waterProfile hΩ hd_w A v)).mul (h.mul k))‖ ≤ 2 * |A| * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have hm := (norm_mul3_le _ h k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (norm_nonneg h)) (norm_nonneg k))
    linarith [show 2 * (|A| * ‖h‖ * ‖k‖) = 2 * |A| * ‖k‖ * ‖h‖ by ring]
  have ht2 : ‖(2 : ℝ) • (v.mul ((ι (waterProfileDeriv hΩ hd_w A v h)).mul k +
      (ι (waterProfileDeriv hΩ hd_w A v k)).mul h))‖ ≤ 8 * |A| * ‖v‖ ^ 2 * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    have hs : ‖(ι (waterProfileDeriv hΩ hd_w A v h)).mul k +
        (ι (waterProfileDeriv hΩ hd_w A v k)).mul h‖ ≤ 4 * |A| * ‖v‖ * ‖k‖ * ‖h‖ :=
      (norm_add_le _ _).trans (by
        linarith [(CZeroOmega.norm_mul_le _ k).trans
            (mul_le_mul_of_nonneg_right (hW' h) (norm_nonneg k)),
          (CZeroOmega.norm_mul_le _ h).trans
            (mul_le_mul_of_nonneg_right (hW' k) (norm_nonneg h))])
    exact (mul_le_mul_of_nonneg_left
      ((CZeroOmega.norm_mul_le v _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg v)))
      zero_le_two).trans_eq (by ring)
  have ht3 : ‖(v.mul v).mul (ι (fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v k h))‖ ≤
      ‖v‖ ^ 2 * ((2 + 8 * ‖v‖ ^ 2) * |A| * ‖k‖ * ‖h‖) :=
    (CZeroOmega.norm_mul_le _ _).trans (mul_le_mul
      ((CZeroOmega.norm_mul_le v v).trans_eq (sq ‖v‖).symm)
      ((ι.norm_map _).trans_le (((fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v k).le_opNorm
        h).trans (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A))
          v).le_opNorm k).trans (mul_le_mul_of_nonneg_right
            (norm_fderiv_fderiv_waterProfile_le hΩ hd_w A v) (norm_nonneg k))) (norm_nonneg h))))
      (norm_nonneg _) (sq_nonneg ‖v‖))
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))

/-- Uniform $d_w$-independent second Fr\'echet derivative bound on `iteratedFDeriv ℝ 2` of
`reducedReaction`, confirming the valid $C^2$ bound of the reduced reaction map. -/
theorem norm_iteratedFDeriv_two_reducedReaction_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) :
    ‖iteratedFDeriv ℝ 2 (reducedReaction hΩ hd_w A B) v‖ ≤
      (2 + 10 * ‖v‖ ^ 2 + 8 * ‖v‖ ^ 4) * |A| := by
  rw [← (TauCeti.continuousMultilinearCurryFin2 ℝ (CZeroOmega Ω) (CZeroOmega Ω)).norm_map,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  exact norm_fderiv_fderiv_reducedReaction_le hΩ hd_w A B v

private lemma exists_morrey_bound_w1p0 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : (Module.finrank ℝ E : ℝ≥0) < q)
    {v₀ : E} (hv₀ : v₀ ≠ 0) {Omega : Opens E} (hΩb : IsBounded (Omega : Set E)) :
    ∃ C_m > 0, ∀ w₀ : W1p0 mu Omega (q : ℝ≥0∞),
      ∃ rep : E → ℝ, Continuous rep ∧
        (W1p.value (w₀ : W1p mu Omega (q : ℝ≥0∞)) : E → ℝ) =ᵐ[mu.restrict Omega] rep ∧
        ∀ x ∈ (Omega : Set E), |rep x| ≤ C_m * ‖w₀‖ := by
  let ext : W1p0 mu Omega (q : ℝ≥0∞) →L[ℝ] W1p mu ⊤ (q : ℝ≥0∞) :=
    (w1p0Submodule mu ⊤ (q : ℝ≥0∞)).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top)
  obtain ⟨R, hR⟩ := hΩb.isCompact_closure.isBounded.subset_closedBall (0 : E)
  let x₀ : E := ((max R 0 + 1) / ‖v₀‖) • v₀
  have hx₀_norm : ‖x₀‖ = max R 0 + 1 := by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.2 hv₀).ne']
  have hx₀_out : x₀ ∈ (closure (Omega : Set E))ᶜ := fun hmem ↦ by
    have hle : ‖x₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
    linarith [hx₀_norm, le_max_left R 0]
  let C_M : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ E + 1) /
      (Module.finrank ℝ E * mu.real (ball (0 : E) 1)) *
      (Module.finrank ℝ E * mu.real (ball (0 : E) 1) * (q - 1) /
        (q - Module.finrank ℝ E)) ^ (1 - 1 / (q : ℝ)) *
      2 ^ (1 - Module.finrank ℝ E / (q : ℝ)))
  let β : ℝ≥0 := 1 - (Module.finrank ℝ E : ℝ≥0) / q
  let D : ℝ := 2 * max R 0 + 1
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hprod_nn : 0 ≤ (C_M : ℝ) * ‖ext‖ * D ^ (β : ℝ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg C_M) (norm_nonneg ext)) (Real.rpow_nonneg hD_nn _)
  refine ⟨(C_M : ℝ) * ‖ext‖ * D ^ (β : ℝ) + 1, add_pos_of_nonneg_of_pos hprod_nn zero_lt_one,
    fun w₀ ↦ ?_⟩
  let rep : E → ℝ := W1p.morreyRepresentative (ext w₀) hq
  have hrep_x₀ : W1p.morreyRepresentative (ext w₀) hq x₀ = 0 := by
    by_contra hne
    have hopen : IsOpen ((closure (Omega : Set E))ᶜ ∩ {x | rep x ≠ 0}) :=
      isClosed_closure.isOpen_compl.inter
        (isOpen_ne_fun (W1p.continuous_morreyRepresentative (ext w₀) hq) continuous_const)
    have hpos := hopen.measure_pos mu ⟨x₀, hx₀_out, hne⟩
    have hzero : mu ((closure (Omega : Set E))ᶜ ∩ {x | rep x ≠ 0}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [W1p.value_ae_eq_morreyRepresentative (ext w₀) hq,
        W1p0.value_extendByZeroL_ae_eq_zero_compl w₀] with x h1 h2 ⟨hx, hxg⟩
      exact hxg (by dsimp only [rep]; rw [← h1]; exact h2 fun hxΩ ↦ hx (subset_closure hxΩ))
    exact hpos.ne' hzero
  have hval_ext : (W1p.value (ext w₀) : E → ℝ) =ᵐ[mu.restrict Omega]
      W1p.value (w₀ : W1p mu Omega (q : ℝ≥0∞)) := by
    change (W1p.value (W1p0.extendByZeroL le_top w₀ : W1p mu ⊤ (q : ℝ≥0∞)) : E → ℝ)
      =ᵐ[mu.restrict Omega] _
    rw [W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _
  have hae := hval_ext.symm.trans (ae_restrict_of_ae (μ := mu) (s := (Omega : Set E))
    (W1p.value_ae_eq_morreyRepresentative (ext w₀) hq))
  refine ⟨rep, W1p.continuous_morreyRepresentative (ext w₀) hq, hae, fun x hx ↦ ?_⟩
  have hdist_x : dist x x₀ ≤ D := by
    have hxR : ‖x‖ ≤ max R 0 :=
      (by simpa [mem_closedBall, dist_zero_right] using hR (subset_closure hx) : ‖x‖ ≤ R).trans
        (le_max_left R 0)
    exact (dist_le_norm_add_norm x x₀).trans
      ((add_le_add hxR hx₀_norm.le).trans_eq (by dsimp only [D]; ring))
  have hhold := (W1p.holderWith_morreyRepresentative (ext w₀) hq).dist_le x x₀
  rw [hrep_x₀, Real.dist_0_eq_abs, NNReal.coe_mul, coe_nnNorm] at hhold
  have hgrad : ‖W1p.gradient (ext w₀)‖ ≤ ‖ext‖ * ‖w₀‖ :=
    (W1p.norm_gradient_le _).trans (ext.le_opNorm w₀)
  have h1 : ((C_M : ℝ) * ‖W1p.gradient (ext w₀)‖) * dist x x₀ ^ (β : ℝ) ≤
      ((C_M : ℝ) * (‖ext‖ * ‖w₀‖)) * D ^ (β : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hgrad (NNReal.coe_nonneg C_M))
      (Real.rpow_le_rpow dist_nonneg hdist_x (NNReal.coe_nonneg β))
      (Real.rpow_nonneg dist_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg C_M) (mul_nonneg (norm_nonneg ext) (norm_nonneg w₀)))
  have h2 : ((C_M : ℝ) * (‖ext‖ * ‖w₀‖)) * D ^ (β : ℝ) =
      ((C_M : ℝ) * ‖ext‖ * D ^ (β : ℝ)) * ‖w₀‖ := by ring
  exact hhold.trans (h1.trans (h2.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg w₀))))

/-- Elliptic $L^{n+1}(\Omega) \to C_0(\Omega)$ smoothing bound $\|S_v g\|_\infty \le
C \|g\|_{L^{n+1}(\Omega)}$ for `waterResolvent`. -/
theorem exists_norm_waterResolvent_le_mul_eLpNorm
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    ∃ C > 0, ∀ g : CZeroOmega Ω,
      ‖waterResolvent hΩ hd_w v g‖ ≤
        C * (eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℝ) (n + 1)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  let q : ℝ≥0 := (n + 1 : ℕ)
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by dsimp only [q]; exact_mod_cast Nat.succ_pos n⟩
  have hp : (1 : ℝ≥0∞) < (q : ℝ≥0∞) := by dsimp only [q]; exact_mod_cast Nat.succ_lt_succ hn
  have hq : (Module.finrank ℝ E : ℝ≥0) < q := by
    rw [finrank_euclideanSpace_fin]; dsimp only [q]; exact_mod_cast Nat.lt_succ_self n
  have h2q : (2 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by dsimp only [q]; exact_mod_cast Nat.succ_le_succ hn
  have hc_meas : AEStronglyMeasurable (fun x ↦ -(v x ^ 2 + 1)) (volume.restrict (Ω : Set E)) :=
    (((v.continuousOn.pow 2).add continuousOn_const).aestronglyMeasurable
      Ω.isOpen.measurableSet).neg
  have hc_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |-(v x ^ 2 + 1)| ≤ ‖v‖ ^ 2 + 1 :=
    ae_of_all _ fun x ↦ by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [v.norm_apply_le x, sq_abs (v x), abs_nonneg (v x), norm_nonneg v]
  obtain ⟨C_cz, hC_cz, hcz⟩ := calderonZygmund_dirichlet_w2p_existsUnique_volume hn hp
    ENNReal.coe_ne_top hΩ (a := fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) (b := 0)
    (c := fun x ↦ -(v x ^ 2 + 1)) (lam := d_w) (Lam := d_w) (β := 0) (γ := ‖v‖ ^ 2 + 1)
    continuousOn_const (uniformlyEllipticOn_const_smul_one_self _ hd_w) aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by simp) hc_meas hc_bdd
    (ae_of_all _ fun x ↦ by nlinarith [sq_nonneg (v x)])
  obtain ⟨C_m, hC_m, hmorrey⟩ := exists_morrey_bound_w1p0 (mu := volume) hq
    (by simp : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0) hΩ.isBounded
  let firstL : Wkp volume Ω (q : ℝ≥0∞) 2 →L[ℝ] W1p volume Ω (q : ℝ≥0∞) := Wkp.firstOrderL 1
  have hfl_pos : 0 < ‖firstL‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg firstL) zero_lt_one
  have hCtot_pos : 0 < C_m * (‖firstL‖ + 1) * C_cz := mul_pos (mul_pos hC_m hfl_pos) hC_cz
  refine ⟨C_m * (‖firstL‖ + 1) * C_cz, hCtot_pos, fun g ↦ ?_⟩
  obtain ⟨⟨u, ⟨hu0, hueq⟩, -⟩, hubound⟩ := hcz (CZeroOmega.toLp Ω (q : ℝ≥0∞) hΩ.isBounded (-g))
  have hq_eq : (q : ℝ≥0∞) = (n : ℝ≥0∞) + 1 := by
    dsimp only [q]; rw [ENNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
  have hu_norm : ‖u‖ ≤
      C_cz * (eLpNorm (g : E → ℝ) (n + 1) (volume.restrict (Ω : Set E))).toReal := by
    rw [← hq_eq, ← eLpNorm_congr_ae (CZeroOmega.coeFn_toLp Ω (q : ℝ≥0∞) hΩ.isBounded g),
      ← Lp.norm_def]
    simpa only [map_neg, norm_neg] using hubound u hu0 hueq
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W1p0 volume Ω (q : ℝ≥0∞),
      (w₀ : W1p volume Ω (q : ℝ≥0∞)) = Wkp.firstOrder 1 u := ⟨⟨Wkp.firstOrder 1 u, hu0⟩, rfl⟩
  obtain ⟨rep, hrep_cont, hrep_val, hrep_le⟩ := hmorrey w₀
  obtain ⟨u₂_raw, hu₂_val, hu₂_tr⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded h2q u
  obtain ⟨u₂_wr, hu₂_wr_val, hu₂_wr_eq⟩ := exists_strongWkp2_waterResolvent hΩ hd_w v g
  have hu₂_eq_wr : u₂_raw = u₂_wr.1 := by
    obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hu₂_val
    refine (existsUnique_strongWater_w2p hΩ hd_w v ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (CZeroOmega.toLp Ω 2 hΩ.isBounded (-g))).unique ⟨hu₂_tr hu0, ?_⟩
      ⟨mem_zeroTraceW2pSubmodule.1 u₂_wr.2, ?_⟩
    · filter_upwards [hu₂_val, hgr, hhe, hueq,
        CZeroOmega.coeFn_toLp Ω (q : ℝ≥0∞) hΩ.isBounded (-g),
        CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (-g)] with x h1 h2 h3 h4 h5 h6
      rw [h6, ← h5, ← h4, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, h1, h2, h3]
    · filter_upwards [hu₂_wr_eq, CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded (-g)] with x h1 h2
      rw [h1, h2, CZeroOmega.neg_apply]
  have hrep_ae : rep =ᵐ[volume.restrict (Ω : Set E)] (waterResolvent hΩ hd_w v g).extendZero := by
    have hv1 : (W1p.value (w₀ : W1p volume Ω (q : ℝ≥0∞)) : E → ℝ) = Wkp.value 2 u := by
      rw [hw₀, Wkp.value_firstOrder]
    exact hrep_val.symm.trans ((hv1 ▸ hu₂_val.symm).trans (hu₂_eq_wr ▸ hu₂_wr_val))
  have hw₀_le : ‖w₀‖ ≤ (‖firstL‖ + 1) * ‖u‖ := by
    have h1 : ‖w₀‖ = ‖firstL u‖ := by
      change ‖(w₀ : W1p volume Ω (q : ℝ≥0∞))‖ = _; rw [hw₀, Wkp.firstOrderL_apply]
    exact h1.le.trans ((firstL.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u)))
  refine (dirichletC0_norm_le_iff_mem Ω).2
    ⟨mul_nonneg hCtot_pos.le ENNReal.toReal_nonneg, fun x hx ↦ ?_⟩
  rw [(Measure.eqOn_open_of_ae_eq hrep_ae Ω.isOpen hrep_cont.continuousOn
    (waterResolvent hΩ hd_w v g).continuous_extendZero.continuousOn hx).symm]
  exact (hrep_le x hx).trans ((mul_le_mul_of_nonneg_left
    (hw₀_le.trans (mul_le_mul_of_nonneg_left hu_norm hfl_pos.le)) hC_m.le).trans_eq (by ring))

/-- Elliptic $L^{n+1}(\Omega) \to C_0(\Omega)$ smoothing bound $\|W'(v) h\|_\infty \le
C \|h\|_{L^{n+1}(\Omega)}$ for `waterProfileDeriv`. -/
theorem exists_norm_waterProfileDeriv_le_mul_eLpNorm
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ∃ C > 0, ∀ h : CZeroOmega Ω,
      ‖waterProfileDeriv hΩ hd_w A v h‖ ≤
        C * (eLpNorm (h : EuclideanSpace ℝ (Fin n) → ℝ) (n + 1)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := volume.restrict (Ω : Set E)
  have : Fact (1 ≤ ((n + 1 : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast Nat.succ_pos n⟩
  obtain ⟨C₀, hC₀, hres⟩ := exists_norm_waterResolvent_le_mul_eLpNorm hΩ hd_w v
  let K : ℝ≥0 := Real.toNNReal (2 * ‖v‖ * |A|)
  refine ⟨C₀ * ((K : ℝ) + 1), by positivity, fun h ↦ ?_⟩
  let G : CZeroOmega Ω :=
    (2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v))))
  rw [waterProfileDeriv_apply, norm_neg]
  have hae : ∀ᵐ x ∂μ, ‖G x‖₊ ≤ K * ‖h x‖₊ := ae_of_all _ fun x ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
      Real.norm_eq_abs]
    dsimp only [G]
    rw [CZeroOmega.smul_apply, CZeroOmega.mul_apply, CZeroOmega.mul_apply,
      dirichletC0ToCZeroOmega_apply, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    have hWx := ((waterProfile hΩ hd_w A v).abs_extendZero_le x).trans
      (norm_waterProfile_le hΩ hd_w A v)
    have hprod := mul_le_mul (v.norm_apply_le x)
      (mul_le_mul_of_nonneg_left hWx (abs_nonneg (h x))) (by positivity) (norm_nonneg v)
    exact (mul_le_mul_of_nonneg_left hprod zero_le_two).trans
      ((by ring : 2 * (‖v‖ * (|h x| * |A|)) = (2 * ‖v‖ * |A|) * |h x|).le.trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)))
  have heLp := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (G.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) hae ((n : ℝ≥0∞) + 1)
  rw [ENNReal.smul_def, smul_eq_mul] at heLp
  have hh_fin : eLpNorm (h : E → ℝ) (n + 1) μ ≠ ⊤ := by
    have h1 := Lp.eLpNorm_ne_top (CZeroOmega.toLp Ω ((n + 1 : ℕ) : ℝ≥0∞) hΩ.isBounded h)
    rwa [eLpNorm_congr_ae (CZeroOmega.coeFn_toLp Ω _ hΩ.isBounded h), Nat.cast_add,
      Nat.cast_one] at h1
  have hG_lp : (eLpNorm (G : E → ℝ) (n + 1) μ).toReal ≤
      (K : ℝ) * (eLpNorm (h : E → ℝ) (n + 1) μ).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hh_fin) heLp
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hto
  exact (hres G).trans ((mul_le_mul_of_nonneg_left hG_lp hC₀.le).trans
    (by nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (h : E → ℝ) (n + 1) μ), hC₀.le]))

private def tentSpike (Ω : Opens (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    CZeroOmega Ω where
  toFun x := max 0 (1 - dist x x₀ / r)
  continuousOn' := (continuous_const.max (continuous_const.sub
    ((continuous_id.dist continuous_const).div_const r))).continuousOn
  bddAbove' := ⟨1, by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hr.le))⟩
  zero_outside' x hx := max_eq_left <| sub_nonpos.2 <| (one_le_div hr).2 <|
    not_lt.1 fun hlt ↦ hx (hball (Metric.mem_ball.2 hlt))

private lemma exists_tentSpike_eLpNorm_lt (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : CZeroOmega Ω, ‖h‖ = 1 ∧ (∀ x, 0 ≤ h x) ∧ h x₀ = 1 ∧
      (eLpNorm (h : EuclideanSpace ℝ (Fin n) → ℝ) (n + 1)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal < δ := by
  let E := EuclideanSpace ℝ (Fin n)
  let p : ℝ≥0∞ := (n : ℝ≥0∞) + 1
  have : Nontrivial E :=
    ⟨0, _, (by simp : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0).symm⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let ω₁ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hp_toReal : p.toReal = (n : ℝ) + 1 := by
    dsimp only [p]
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one]
  have hexp_pos : (0 : ℝ) < (p.toReal)⁻¹ := inv_pos.2 (by rw [hp_toReal]; positivity)
  have hcont_r : Continuous (fun r : ℝ ↦ (max r 0 ^ n * ω₁) ^ (p.toReal)⁻¹) :=
    (((continuous_id.max continuous_const).pow n).mul continuous_const).rpow_const
      fun _ ↦ Or.inr hexp_pos.le
  have hval0 : (max (0 : ℝ) 0 ^ n * ω₁) ^ (p.toReal)⁻¹ = 0 := by
    rw [max_self, zero_pow hn.ne', zero_mul, Real.zero_rpow hexp_pos.ne']
  obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.1 hcont_r.continuousAt δ hδ
  let r : ℝ := min (r₀ / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hη)
  have hball : Metric.ball x₀ r ⊆ (Ω : Set E) :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr₀).le)).trans hball₀
  let h := tentSpike Ω x₀ hr hball
  have hh_nn : ∀ x, 0 ≤ h x := fun _ ↦ le_max_left _ _
  have hh_le : ∀ x, h x ≤ 1 := fun _ ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hr.le))
  have hh_self : h x₀ = 1 := by
    change max 0 (1 - dist x₀ x₀ / r) = 1
    rw [dist_self, zero_div, sub_zero, max_eq_right zero_le_one]
  have hh_norm : ‖h‖ = 1 := le_antisymm
    (CZeroOmega.norm_le_iff.2 ⟨zero_le_one, fun x ↦ (abs_of_nonneg (hh_nn x)).trans_le (hh_le x)⟩)
    (by simpa only [hh_self, abs_one] using h.norm_apply_le x₀)
  refine ⟨h, hh_norm, hh_nn, hh_self, ?_⟩
  have hr_small : (r ^ n * ω₁) ^ (p.toReal)⁻¹ < δ := by
    have h1 := hη_lt (x := r) (by
      rw [Real.dist_0_eq_abs, abs_of_pos hr]; exact (min_le_right _ _).trans_lt (half_lt_self hη))
    rwa [hval0, Real.dist_0_eq_abs, max_eq_left hr.le,
      abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (pow_nonneg hr.le n) ENNReal.toReal_nonneg) _)]
      at h1
  have hh_cont : Continuous (h : E → ℝ) := continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hind_le : ∀ x : E, ‖(h : E → ℝ) x‖ ≤
      (Metric.ball x₀ r : Set E).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn x)]
    by_cases hxb : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxb]; exact hh_le x
    · rw [Set.indicator_of_notMem hxb]
      exact (max_eq_left (sub_nonpos.2 ((one_le_div hr).2
        (not_lt.1 (Metric.mem_ball.not.1 hxb))))).le
  have heLp_le : eLpNorm (h : E → ℝ) p (volume.restrict (Ω : Set E)) ≤
      (volume (Metric.ball x₀ r)) ^ (p.toReal)⁻¹ := by
    have h3 : eLpNorm ((Metric.ball x₀ r : Set E).indicator (fun _ ↦ (1 : ℝ))) p volume ≤
        (volume (Metric.ball x₀ r)) ^ (p.toReal)⁻¹ := by
      simpa only [eNorm_one, one_mul, one_div] using eLpNorm_indicator_const_le (c := (1 : ℝ))
        (μ := volume) p measurableSet_ball.nullMeasurableSet
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_mono_real (μ := volume) (p := p) hh_cont.aestronglyMeasurable hind_le).trans h3)
  have hball_vol : volume (Metric.ball x₀ r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : E) 1) := by
    simpa only [finrank_euclideanSpace_fin] using Measure.addHaar_ball_of_pos (μ := volume) x₀ hr
  have hball_fin : (volume (Metric.ball x₀ r)) ^ (p.toReal)⁻¹ ≠ ⊤ := hball_vol ▸
    ENNReal.rpow_ne_top_of_nonneg hexp_pos.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Metric.isBounded_ball.measure_lt_top.ne)
  exact ((ENNReal.toReal_mono hball_fin heLp_le).trans_eq (by
    rw [← ENNReal.toReal_rpow, hball_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n)])).trans_lt hr_small

/-- **Operator-norm lower bound against scalar multiplication**: $\|\iota \circ W'(v) -
c \cdot \mathrm{Id}\|_{\mathrm{op}} \ge |c|$ for all $d_w > 0$, $v \in C_{0,\Omega}(\mathbb{R}^n)$,
and $c \in \mathbb{R}$. -/
theorem opNorm_waterProfileDeriv_sub_smul_id_ge
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {d_w : ℝ} (hd_w : 0 < d_w)
    (A : ℝ) (v : CZeroOmega Ω) (c : ℝ) :
    |c| ≤ ‖(dirichletC0ToCZeroOmega Ω).toContinuousLinearMap.comp
        (waterProfileDeriv hΩ hd_w A v) - c • ContinuousLinearMap.id ℝ (CZeroOmega Ω)‖ := by
  let ι := dirichletC0ToCZeroOmega Ω
  let T := ι.toContinuousLinearMap.comp (waterProfileDeriv hΩ hd_w A v) -
    c • ContinuousLinearMap.id ℝ (CZeroOmega Ω)
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨C, hC, hW'_bound⟩ := exists_norm_waterProfileDeriv_le_mul_eLpNorm hΩ hd_w A v
  obtain ⟨h, hh_norm, -, -, hh_lp⟩ :=
    exists_tentSpike_eLpNorm_lt hn hx₀ (div_pos (sub_pos.2 ht) hC)
  have hW'_lt : ‖waterProfileDeriv hΩ hd_w A v h‖ < |c| - t :=
    (hW'_bound h).trans_lt ((mul_lt_mul_of_pos_left hh_lp hC).trans_eq
      (mul_div_cancel₀ (|c| - t) hC.ne'))
  have htri := norm_sub_norm_le (c • h) (ι (waterProfileDeriv hΩ hd_w A v h))
  rw [norm_smul, Real.norm_eq_abs, hh_norm, mul_one, ι.norm_map] at htri
  have hrev : ‖T h‖ = ‖c • h - ι (waterProfileDeriv hΩ hd_w A v h)‖ := by
    dsimp only [T]
    rw [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, norm_sub_rev]
  linarith [show ‖T h‖ ≤ ‖T‖ by simpa only [hh_norm, mul_one] using T.le_opNorm h]

/-- **Positive interior spike counterexample for $f'(v_{*,3})$**: for $0 < B$, $2 B < A$, and all
sufficiently small $d_w > 0$, some $x_0 \in \Omega$ and nonnegative unit spike $h$ with
$h(x_0) = 1$ satisfy $(f'(v_{*,3}) h)(x_0) \ge B / 2 > 0$. -/
theorem exists_fderiv_reducedReaction_vStar3_ge
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {A B : ℝ} (hB : 0 < B)
    (hAB : 2 * B < A) :
    ∃ d₀ > 0, ∀ {d_w : ℝ} (hd_w : 0 < d_w), d_w < d₀ →
      ∃ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ h : CZeroOmega Ω, ‖h‖ = 1 ∧
        (∀ x, 0 ≤ h x) ∧ h x₀ = 1 ∧ B / 2 ≤ fderiv ℝ (reducedReaction hΩ hd_w A B)
          (CZeroOmega.constIndicator Ω (vStar3 A B)) h x₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  set v_star := vStar3 A B
  set w_star := wStar3 A B
  have hv_pos : 0 < v_star := zero_lt_one.trans (one_lt_vStar3 hB hAB)
  have hvw : v_star * w_star = B := vStar3_mul_wStar3 hB hAB
  have hw_pos : 0 < w_star := pos_of_mul_pos_right (hvw.symm ▸ hB) hv_pos.le
  have hvol_pos : 0 < (volume (Ω : Set E)).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ.nonempty).ne' hΩ.isBounded.measure_lt_top.ne
  let ε : ℝ := (w_star / 8) * Real.sqrt (volume (Ω : Set E)).toReal
  have hε : 0 < ε := mul_pos (div_pos hw_pos (by positivity)) (Real.sqrt_pos.2 hvol_pos)
  obtain ⟨d₀, hd₀, hd_bound⟩ := exists_norm_waterProfile_toLp_sub_lt_of_isConstantSteadyState hΩ
    (isConstantSteadyState_vStar3 hB hAB) hε
  refine ⟨d₀, hd₀, fun {d_w} hd_w hd_lt ↦ ?_⟩
  set v_c := CZeroOmega.constIndicator Ω v_star
  set W := waterProfile hΩ hd_w A v_c
  let w_c := CZeroOmega.constIndicator Ω w_star
  have hW_gt : ∃ x₀ ∈ (Ω : Set E), (7 / 8 : ℝ) * w_star < W.extendZero x₀ := by
    by_contra! hall
    let D₂ := dirichletC0ToL2 hΩ.isBounded W - CZeroOmega.toLp Ω 2 hΩ.isBounded w_c
    have hD_sq_lt : ‖D₂‖ ^ 2 < ε ^ 2 := by nlinarith [hd_bound hd_w hd_lt, norm_nonneg D₂]
    have hD_sq_eq : ‖D₂‖ ^ 2 = ∫ x, (D₂ x) ^ 2 ∂volume.restrict (Ω : Set E) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
    have hae_ge : ∀ᵐ x ∂volume.restrict (Ω : Set E), (w_star / 8) ^ 2 ≤ (D₂ x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (dirichletC0ToL2 hΩ.isBounded W)
          (CZeroOmega.toLp Ω 2 hΩ.isBounded w_c), coeFn_dirichletC0ToL2 hΩ.isBounded W,
        CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded w_c,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx_sub hxW hxw hxΩ
      rw [hx_sub, Pi.sub_apply, hxW, hxw, CZeroOmega.constIndicator_apply_mem Ω w_star hxΩ]
      nlinarith [hall x hxΩ]
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
    have hint_D : Integrable (fun x ↦ (D₂ x) ^ 2) (volume.restrict (Ω : Set E)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp D₂).norm.integrable_sq
    have hint_ge := integral_mono_ae (integrable_const ((w_star / 8) ^ 2)) hint_D hae_ge
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hint_ge
    have hε_sq : ε ^ 2 = (volume (Ω : Set E)).toReal * (w_star / 8) ^ 2 := by
      dsimp only [ε]; rw [mul_pow, Real.sq_sqrt hvol_pos.le, mul_comm]
    linarith
  obtain ⟨x₀, hx₀, hx₀_gt⟩ := hW_gt
  obtain ⟨C, hC, hW'_le⟩ := exists_norm_waterProfileDeriv_le_mul_eLpNorm hΩ hd_w A v_c
  obtain ⟨h, hh_norm, hh_nn, hh_x₀, hh_lp⟩ :=
    exists_tentSpike_eLpNorm_lt hn hx₀ (by positivity : 0 < (B / 4) / (v_star ^ 2 * C))
  refine ⟨x₀, hx₀, h, hh_norm, hh_nn, hh_x₀, ?_⟩
  have hW'_small : v_star ^ 2 * |(waterProfileDeriv hΩ hd_w A v_c h).extendZero x₀| ≤ B / 4 :=
    (mul_le_mul_of_nonneg_left
      (((waterProfileDeriv hΩ hd_w A v_c h).abs_extendZero_le x₀).trans (hW'_le h))
      (sq_nonneg v_star)).trans ((by ring : v_star ^ 2 * (C * _) = (v_star ^ 2 * C) * _).le.trans
        ((mul_le_mul_of_nonneg_left hh_lp.le (by positivity)).trans_eq
          (mul_div_cancel₀ (B / 4) (by positivity))))
  rw [fderiv_reducedReaction_apply]
  have hv_c_x₀ : v_c x₀ = v_star := CZeroOmega.constIndicator_apply_mem Ω v_star hx₀
  simp only [CZeroOmega.sub_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply,
    CZeroOmega.mul_apply, dirichletC0ToCZeroOmega_apply, hv_c_x₀, hh_x₀, one_mul, mul_one]
  nlinarith [neg_abs_le ((waterProfileDeriv hΩ hd_w A v_c h).extendZero x₀), sq_nonneg v_star,
    hx₀_gt, hvw, hv_pos]

/-- Refutation of uniform negative definiteness of $f'(v_{*,3})$ on nonnegative perturbations for
small $d_w > 0$. -/
theorem not_exists_neg_bound_fderiv_reducedReaction_vStar3
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) {A B : ℝ} (hB : 0 < B)
    (hAB : 2 * B < A) :
    ∃ d₀ > 0, ∀ {d_w : ℝ} (hd_w : 0 < d_w), d_w < d₀ →
      ¬ ∃ m > 0, ∀ (h : CZeroOmega Ω), (∀ x, 0 ≤ h x) →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ (reducedReaction hΩ hd_w A B)
          (CZeroOmega.constIndicator Ω (vStar3 A B)) h x ≤ -m * h x := by
  obtain ⟨d₀, hd₀, hex⟩ := exists_fderiv_reducedReaction_vStar3_ge hΩ hB hAB
  refine ⟨d₀, hd₀, fun {d_w} hd_w hd_lt ⟨m, hm, hbound⟩ ↦ ?_⟩
  obtain ⟨x₀, hx₀, h, -, hh_nn, hh_x₀, hge⟩ := hex hd_w hd_lt
  linarith [hh_x₀ ▸ hbound h hh_nn x₀ hx₀]

end ReducedReactionProperties

/-! ### Part 3: Boundary-layer nonexistence of $L^\infty$-close coupled stationary solutions -/

section BoundaryLayerNonexistence

variable {n : ℕ} {hn : 0 < n} {J : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Boundary-layer nonexistence of $L^\infty$-close coupled stationary profiles**: for $d_w > 0$,
$B > 0$, $v_* > 0$, $R_* \ge 0$, and $d_v \ge 0$ with $2 d_v R_* < B (v_* - R_*)$, no
$V \in C_{0,\Omega}(\mathbb{R}^n)$ with $\|V - v_* \mathbf{1}_\Omega\|_\infty \le R_*$ solves
$d_v \mathcal{L} V + f(V) = 0$. -/
theorem not_exists_coupled_stationary_in_closedBall
    (hJ : IsKlausmeierKernel J) (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v d_w A B v_star R_star : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hB : 0 < B)
    (hv_star : 0 < v_star) (hR : 0 ≤ R_star)
    (hdv_lt : 2 * d_v * R_star < B * (v_star - R_star)) :
    ¬ ∃ V : CZeroOmega Ω,
      ‖V - CZeroOmega.constIndicator Ω v_star‖ ≤ R_star ∧
      d_v • dispersalOp hJ Ω hΩ.isBounded V + reducedReaction hΩ hd_w A B V = 0 := by
  rintro ⟨V, hV_ball, hV_eq⟩
  let v_c := CZeroOmega.constIndicator Ω v_star
  have hV_norm : ‖V‖ ≤ v_star + R_star := by
    rw [show V = (V - v_c) + v_c by abel]
    linarith [norm_add_le (V - v_c) v_c,
      (CZeroOmega.norm_constIndicator_le Ω v_star).trans_eq (abs_of_pos hv_star)]
  let W := waterProfile hΩ hd_w A V
  let η : ℝ := B * (v_star - R_star) - 2 * d_v * R_star
  have hden : 0 < (v_star + R_star) ^ 2 := by positivity
  obtain ⟨z, hz⟩ := frontier_nonempty_of_isC11Domain hΩ
  have hz0 : W.extendZero z = 0 := by
    rw [W.extendZero_of_mem_closure (frontier_subset_closure hz), W.eq_zero_of_mem_frontier hz]
  have hmem : Metric.ball (W.extendZero z) (η / (v_star + R_star) ^ 2) ∈ 𝓝 (W.extendZero z) :=
    Metric.ball_mem_nhds _ (div_pos (sub_pos.2 hdv_lt) hden)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.1 (W.continuous_extendZero.continuousAt.preimage_mem_nhds hmem)
  obtain ⟨x, hxΩ, hxδ⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_ball).1
    (frontier_subset_closure hz) δ hδ
  have hWx_lt : (v_star + R_star) ^ 2 * |W.extendZero x| < η :=
    (mul_lt_mul_of_pos_left (by
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, hz0,
        sub_zero] using hball hxδ) hden).trans_eq (mul_div_cancel₀ η hden.ne')
  have hVx_abs : |V x - v_star| ≤ R_star := by
    simpa only [v_c, CZeroOmega.sub_apply, CZeroOmega.constIndicator_apply_mem Ω v_star hxΩ] using
      ((V - v_c).norm_apply_le x).trans hV_ball
  have hVx_lo : v_star - R_star ≤ V x := by linarith [(abs_le.1 hVx_abs).1]
  have hVx_hi : V x ≤ v_star + R_star := by linarith [(abs_le.1 hVx_abs).2]
  have hKVx : dispersalKernelOp hJ Ω hΩ.isBounded V x ≤ v_star + R_star :=
    (le_abs_self _).trans (((dispersalKernelOp hJ Ω hΩ.isBounded V).norm_apply_le x).trans
      (((dispersalKernelOp hJ Ω hΩ.isBounded).le_opNorm V).trans
        ((mul_le_of_le_one_left (norm_nonneg V)
          (norm_dispersalKernelOp_le hJ Ω hΩ.isBounded)).trans hV_norm)))
  have hLVx : d_v * dispersalOp hJ Ω hΩ.isBounded V x ≤ 2 * d_v * R_star :=
    (mul_le_mul_of_nonneg_left
      (show dispersalKernelOp hJ Ω hΩ.isBounded V x - V x ≤ 2 * R_star by linarith) hd_v).trans_eq
      (by ring)
  have hV2Wx : V x ^ 2 * W.extendZero x < η := by
    have hR_lt : 0 < v_star - R_star := pos_of_mul_pos_right (by nlinarith) hB.le
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans_lt
      ((mul_le_mul_of_nonneg_right (by nlinarith : V x ^ 2 ≤ (v_star + R_star) ^ 2)
        (abs_nonneg _)).trans_lt hWx_lt)
  have heval := congrArg (fun u : CZeroOmega Ω ↦ u x) hV_eq
  rw [CZeroOmega.add_apply, CZeroOmega.smul_apply, reducedReaction_apply,
    CZeroOmega.zero_apply] at heval
  linarith [mul_le_mul_of_nonneg_left hVx_lo hB.le,
    show η = B * (v_star - R_star) - 2 * d_v * R_star from rfl]

/-- Stationary nonexistence under $d_v (v_* + R_*) < B (v_* - R_*)$. -/
theorem not_exists_coupled_stationary_in_closedBall_of_mul_lt
    (hJ : IsKlausmeierKernel J) (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_v d_w A B v_star R_star : ℝ} (hd_v : 0 ≤ d_v) (hd_w : 0 < d_w) (hB : 0 < B)
    (hv_star : 0 < v_star) (hR : 0 ≤ R_star) (hR_lt : R_star < v_star)
    (hdv_lt : d_v * (v_star + R_star) < B * (v_star - R_star)) :
    ¬ ∃ V : CZeroOmega Ω,
      ‖V - CZeroOmega.constIndicator Ω v_star‖ ≤ R_star ∧
      d_v • dispersalOp hJ Ω hΩ.isBounded V + reducedReaction hΩ hd_w A B V = 0 :=
  not_exists_coupled_stationary_in_closedBall hJ hΩ hd_v hd_w hB hv_star hR (by nlinarith)

end BoundaryLayerNonexistence

end Papers.arxiv_2601_06681
