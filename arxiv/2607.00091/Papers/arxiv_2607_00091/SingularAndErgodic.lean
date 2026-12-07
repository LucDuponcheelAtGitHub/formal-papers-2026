module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00091.Basic

import Papers.arxiv_2607_00091.EmpiricalMeasure
import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Properties of the Singular Set and Ergodic Step 0

This module proves the basic geometric, measure-theoretic, and ergodic properties of the singular
locus $Z = \{x \in K : Q(x) = 0\}$ and its sublevel neighborhoods
$W_\delta = \{x \in K : |Q(x)| < \delta\}$ for conservative polynomial ODEs on a compact invariant
domain $K \subset \mathbb{R}^n$:

1. **Hyperplane trajectories lie in the singular set**
   (`trajectory_in_hyperplane_subset_singularSet`): if a trajectory $t \mapsto \Phi^t(x)$ with
   $x \in K$ lies entirely in an affine hyperplane $H(a, b) = \{y : a \cdot y + b = 0\}$
   ($a \ne 0$), then $\Phi^t(x) \in Z$ for all $t \in \mathbb{R}$.
2. **Polynomial representation of the observability determinant**
   (`observabilityDet_eq_mvPolynomial_eval`): $Q(x) = \det M(x)$ is the evaluation of a
   multivariate polynomial $Q_{\mathrm{poly}} \in \mathbb{R}[X_0,\dots,X_{n-1}]$.
3. **Nullity of the singular set and continuity from above** (`singularSet_volume_zero`,
   `singularSet_measure_zero`, `tendsto_measure_singularSublevel_zero`): under `(A3)`,
   $\lambda(Z) = 0$, $\mu(Z) = 0$, and $\mu(W_\delta) \to 0$ as $\delta \downarrow 0$.
4. **Full-measure invariant ergodic set** (`exists_fullMeasure_invariant_ergodicSet`): via the
   continuous-time Birkhoff ergodic theorem on a countable dense subset of $C(K, \mathbb{R})$,
   Riesz–Markov–Kakutani empirical limit measures, and the Novikov–Yakovenko identity principle for
   $Q(\Phi^t x)$, there exists a measurable $\Phi$-invariant subset $X_0 \subseteq K$ with
   $\mu(X_0) = 1$ on which $b_\delta(x) = \lim_{T \to \infty} \frac{1}{T}\int_0^T
   \mathbf{1}_{W_\delta}(\Phi^t x)\,\mathrm{d}t$ exists simultaneously for all real $\delta > 0$
   and satisfies $\lim_{\delta \downarrow 0} b_\delta(x) = 0$.

## Main declarations

- `Papers.arxiv_2607_00091.observabilityDet_eq_mvPolynomial_eval`: polynomial representation of
  $Q(x) = \det M(x)$.
- `Papers.arxiv_2607_00091.trajectory_in_hyperplane_subset_singularSet`: trajectories contained
  in an affine hyperplane lie in the singular set $Z$.
- `Papers.arxiv_2607_00091.singularSet_volume_zero`,
  `Papers.arxiv_2607_00091.singularSet_measure_zero`,
  `Papers.arxiv_2607_00091.tendsto_measure_singularSublevel_zero`: Lebesgue and invariant-measure
  nullity of $Z$ and $\mu(W_\delta) \to 0$ as $\delta \downarrow 0$.
- `Papers.arxiv_2607_00091.exists_fullMeasure_invariant_ergodicSet`: existence of the full-measure
  invariant set $X_0 \subseteq K$ with simultaneous limits $b_\delta(x)$ for all $\delta > 0$ and
  $\lim_{\delta \downarrow 0} b_\delta(x) = 0$.

## Source correspondence

Corresponds to `main_34_.tex`:

- Lemma 7:
  `trajectory_in_hyperplane_subset_singularSet`, `observabilityDet_eq_mvPolynomial_eval`,
  `singularSet_volume_zero`, `singularSet_measure_zero`, `tendsto_measure_singularSublevel_zero`.
- Proposition 8, Eq. (14): `exists_fullMeasure_invariant_ergodicSet`.

## Formalization Notes

- In `main_34_.tex` Proposition 8 (`prop:step0_X0_2`), the proof applies the Birkhoff–Khinchin
  theorem separately for each $\delta > 0$ and intersects over all uncountably many $\delta > 0$.
  To obtain the same simultaneous full-measure conclusion rigorously without an uncountable
  intersection of null sets, `exists_fullMeasure_invariant_ergodicSet` applies Birkhoff–Khinchin
  to a countable dense family in $C(K, \mathbb{R})$ to obtain empirical limit measures $\nu_x$,
  shows $\nu_x(\{y \in K : |Q(y)| = \delta\}) = 0$ for all $\delta > 0$ outside the invariant
  constant-$Q$ locus using the Novikov–Yakovenko identity principle, and concludes that
  $b_\delta(x) = \lim_{T \to \infty} \frac{1}{T}\int_0^T \mathbf{1}_{W_\delta}(\Phi^t x)\,
  \mathrm{d}t$ exists simultaneously for all $\delta > 0$ with $\lim_{\delta \downarrow 0}
  b_\delta(x) = 0$.
-/

public section

open Filter MeasureTheory MultiIndex Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_00091

section PolynomialJets

variable {n : ℕ}

/-- Symbolic iterated Lie-derivative polynomial vector field associated with `P`. -/
private noncomputable def polyJet (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ℕ → Fin n → MvPolynomial (Fin n) ℝ
  | 0 => MvPolynomial.X
  | k + 1 => fun i ↦ ∑ j : Fin n, MvPolynomial.pderiv j (polyJet P k i) * P j

private lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ x i) :=
      contDiff_pi.mp contDiff_id i
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

private lemma coordDeriv_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) (j : Fin n)
    (x : Fin n → ℝ) :
    coordDeriv ℝ j (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact ODE.coordDeriv_const a j x
  | add p q hp hq =>
    have hdp : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hdq : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y q) x :=
      (contDiff_mvPolynomial_eval q).differentiable (by simp) x
    simp only [map_add]
    rw [ODE.coordDeriv_add hdp hdq, hp, hq]
  | mul_X p i hp =>
    have hdp : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hdi : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).differentiableAt
    simp only [map_mul, MvPolynomial.eval_X]
    rw [ODE.coordDeriv_mul hdp hdi, ODE.coordDeriv_proj, hp, MvPolynomial.pderiv_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_X]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, MvPolynomial.pderiv_X_of_ne hij]

private lemma contDiff_polyVecFieldEval (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (polyVecFieldEval P) :=
  contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (P i)

private lemma autonomousJet_polyVecFieldEval_eq_eval (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ∀ (k : ℕ) (x : Fin n → ℝ) (i : Fin n),
      ODE.autonomousJet (polyVecFieldEval P) k x i = MvPolynomial.eval x (polyJet P k i)
  | 0, x, i => by
    simp [polyJet]
  | k + 1, x, i => by
    have hjk : ODE.autonomousJet (polyVecFieldEval P) k =
        fun y : Fin n → ℝ ↦ fun r : Fin n ↦ MvPolynomial.eval y (polyJet P k r) := by
      ext y r
      exact autonomousJet_polyVecFieldEval_eq_eval P k y r
    have hjk_diff : DifferentiableAt ℝ (ODE.autonomousJet (polyVecFieldEval P) k) x := by
      rw [hjk]
      exact differentiableAt_pi.mpr fun r ↦
        (contDiff_mvPolynomial_eval (polyJet P k r)).differentiable (by simp) x
    let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hcomp :
        fderiv ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (polyJet P k i)) x =
          proj.comp (fderiv ℝ (ODE.autonomousJet (polyVecFieldEval P) k) x) := by
      have hfun : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (polyJet P k i)) =
          proj ∘ ODE.autonomousJet (polyVecFieldEval P) k := by
        ext y
        simp [proj, hjk]
      rw [hfun]
      exact (proj.hasFDerivAt.comp x hjk_diff.hasFDerivAt).fderiv
    rw [ODE.autonomousJet_succ]
    have hval :
        fderiv ℝ (ODE.autonomousJet (polyVecFieldEval P) k) x (polyVecFieldEval P x) i =
          fderiv ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (polyJet P k i)) x
            (polyVecFieldEval P x) := by
      rw [hcomp, ContinuousLinearMap.comp_apply]
      rfl
    rw [hval, ODE.fderiv_apply_eq_sum_coordDeriv_real]
    simp only [polyJet, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordDeriv_mvPolynomial_eval, polyVecFieldEval_apply]

/-- The observability determinant $Q(x) = \det M(x)$ is the evaluation of a multivariate
polynomial $Q_{\mathrm{poly}} \in \mathbb{R}[X_0,\dots,X_{n-1}]$ (`lem:singular`). -/
theorem observabilityDet_eq_mvPolynomial_eval (sys : ConservativePolyODESystem n) :
    ∃ Qpoly : MvPolynomial (Fin n) ℝ,
      ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x := by
  let Mpoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun i k ↦ polyJet sys.polyField (k.1 + 1) i
  refine ⟨Mpoly.det, fun x ↦ ?_⟩
  have hmat : observabilityMatrix sys.polyField x = (MvPolynomial.eval x).mapMatrix Mpoly := by
    ext i k
    simp [Mpoly, autonomousJet_polyVecFieldEval_eq_eval]
  rw [observabilityDet_def, hmat, RingHom.map_det]

end PolynomialJets

section SingularSet

variable {n : ℕ}

private noncomputable def linFunctional (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, a i • ContinuousLinearMap.proj (R := ℝ) i

private lemma linFunctional_apply (a y : Fin n → ℝ) : linFunctional a y = dotProduct a y := by
  simp [linFunctional, dotProduct]

private lemma iteratedDeriv_dotProduct_add_const (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain) (a : Fin n → ℝ) (b : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv (k + 1) (fun s : ℝ ↦ dotProduct a (sys.flow s x) + b) t =
        dotProduct a (iteratedDeriv (k + 1) (fun s : ℝ ↦ sys.flow s x) t)
  | 0, t => by
    have hfun : (fun s : ℝ ↦ dotProduct a (sys.flow s x) + b) =
        fun s : ℝ ↦ linFunctional a (sys.flow s x) + b :=
      funext fun s ↦ by rw [linFunctional_apply]
    have hd1 : HasDerivAt (fun s : ℝ ↦ linFunctional a (sys.flow s x) + b)
        (linFunctional a (polyVecFieldEval sys.polyField (sys.flow t x))) t :=
      ((linFunctional a).hasFDerivAt.comp_hasDerivAt t (sys.hasDerivAt_flow x hx t)).add_const b
    rw [hfun, iteratedDeriv_one, iteratedDeriv_one, hd1.deriv, (sys.hasDerivAt_flow x hx t).deriv,
      linFunctional_apply]
  | k + 1, t => by
    have hfun :
        iteratedDeriv (k + 1) (fun s : ℝ ↦ dotProduct a (sys.flow s x) + b) =
          fun s : ℝ ↦ linFunctional a (iteratedDeriv (k + 1) (fun u : ℝ ↦ sys.flow u x) s) := by
      ext s
      rw [iteratedDeriv_dotProduct_add_const sys hx a b k s, linFunctional_apply]
    have hjet :
        iteratedDeriv (k + 1) (fun u : ℝ ↦ sys.flow u x) =
          fun u : ℝ ↦ ODE.autonomousJet (polyVecFieldEval sys.polyField) (k + 1) (sys.flow u x) :=
      funext fun u ↦ ODE.iteratedDeriv_eq_autonomousJet (n := k + 1) (sys.hasDerivAt_flow x hx)
        (contDiff_polyVecFieldEval sys.polyField) (by simp) u
    have hdiff_jet :
        DifferentiableAt ℝ
          (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k + 1)) (sys.flow t x) :=
      (ODE.contDiff_autonomousJet_top (contDiff_polyVecFieldEval sys.polyField) (k + 1))
        |>.differentiable (by simp) (sys.flow t x)
    have hdiff_inner : DifferentiableAt ℝ (iteratedDeriv (k + 1) (fun u : ℝ ↦ sys.flow u x)) t := by
      rw [hjet]
      exact hdiff_jet.comp t (sys.hasDerivAt_flow x hx t).differentiableAt
    rw [iteratedDeriv_succ, hfun]
    exact ((linFunctional a).hasFDerivAt.comp_hasDerivAt t hdiff_inner.hasDerivAt).deriv.trans
      (by rw [← iteratedDeriv_succ, linFunctional_apply])

/-- **Lemma `lem:singular` (part 1)**: if a trajectory $t \mapsto \Phi^t(x)$ with $x \in K$ lies
entirely in an affine hyperplane $H(a, b) = \{y : a \cdot y + b = 0\}$ ($a \ne 0$), then
$\Phi^t(x) \in Z = \{y \in K : Q(y) = 0\}$ for all $t \in \mathbb{R}$. -/
theorem trajectory_in_hyperplane_subset_singularSet (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain) {a : Fin n → ℝ} (ha : a ≠ 0) (b : ℝ)
    (hb : ∀ t : ℝ, sys.flow t x ∈ affineHyperplane a b) :
    ∀ t : ℝ, sys.flow t x ∈ singularSet sys.polyField sys.domain := by
  intro t
  refine ⟨sys.mapsTo_flow t hx, ?_⟩
  have hzero : (fun s : ℝ ↦ dotProduct a (sys.flow s x) + b) = 0 :=
    funext fun s ↦ (mem_affineHyperplane_iff a b (sys.flow s x)).mp (hb s)
  have horth : (observabilityMatrix sys.polyField (sys.flow t x))ᵀ *ᵥ a = 0 := by
    ext k
    have hd0 : iteratedDeriv (k.1 + 1) (fun s : ℝ ↦ dotProduct a (sys.flow s x) + b) t = 0 := by
      rw [hzero]
      simp
    rw [iteratedDeriv_dotProduct_add_const sys hx a b k.1 t,
      ODE.iteratedDeriv_eq_autonomousJet (n := k.1 + 1) (sys.hasDerivAt_flow x hx)
        (contDiff_polyVecFieldEval sys.polyField) (by simp) t] at hd0
    simp only [Matrix.mulVec, Matrix.transpose_apply, observabilityMatrix_apply, Pi.zero_apply]
    simpa only [dotProduct, mul_comm] using hd0
  have hdetT : (observabilityMatrix sys.polyField (sys.flow t x))ᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, ha, horth⟩
  rwa [observabilityDet_def, ← Matrix.det_transpose]

private lemma measurable_observabilityDet (sys : ConservativePolyODESystem n) :
    Measurable (observabilityDet sys.polyField) := by
  obtain ⟨Qpoly, hQ⟩ := observabilityDet_eq_mvPolynomial_eval sys
  have heq : observabilityDet sys.polyField = fun x ↦ MvPolynomial.eval x Qpoly :=
    funext fun x ↦ (hQ x).symm
  rw [heq]
  exact MvPolynomial.measurable_eval Qpoly

private lemma measurableSet_singularSet (sys : ConservativePolyODESystem n) :
    MeasurableSet (singularSet sys.polyField sys.domain) :=
  sys.isCompact_domain.measurableSet.inter
    ((measurable_observabilityDet sys) (measurableSet_singleton 0))

private lemma measurableSet_singularSublevel (sys : ConservativePolyODESystem n) (δ : ℝ) :
    MeasurableSet (singularSublevel sys.polyField sys.domain δ) :=
  sys.isCompact_domain.measurableSet.inter
    ((measurable_observabilityDet sys).norm measurableSet_Iio)

/-- **Lemma `lem:singular` (part 2a)**: the singular locus $Z = \{x \in K : Q(x) = 0\}$ has zero
Lebesgue measure. -/
theorem singularSet_volume_zero (sys : ConservativePolyODESystem n) :
    volume (singularSet sys.polyField sys.domain) = 0 := by
  obtain ⟨Qpoly, hQ⟩ := observabilityDet_eq_mvPolynomial_eval sys
  obtain ⟨xstar, _, hxstar⟩ := sys.exists_nondegenerate
  have hQne : Qpoly ≠ 0 := by
    intro h0
    apply hxstar
    rw [← hQ xstar, h0, map_zero]
  have hsub : singularSet sys.polyField sys.domain ⊆
      {x : Fin n → ℝ | MvPolynomial.eval x Qpoly = 0} := by
    intro x hx
    rw [mem_ofPred_eq, hQ x]
    exact hx.2
  exact measure_mono_null hsub (MvPolynomial.volume_setOfPred_eval_eq_zero Qpoly hQne)

/-- **Lemma `lem:singular` (part 2b)**: the singular locus $Z = \{x \in K : Q(x) = 0\}$ has zero
$\mu$-measure. -/
theorem singularSet_measure_zero (sys : ConservativePolyODESystem n) :
    sys.measure (singularSet sys.polyField sys.domain) = 0 := by
  have hvol : (volume.restrict sys.domain) (singularSet sys.polyField sys.domain) = 0 :=
    nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le sys.domain _).trans_eq (singularSet_volume_zero sys))
  rw [sys.measure_eq_withDensity, withDensity_apply _ (measurableSet_singularSet sys)]
  exact setLIntegral_measure_zero _ _ hvol

/-- **Lemma `lem:singular` (part 2c)**: $\mu(W_\delta) \to 0$ as $\delta \downarrow 0$. -/
theorem tendsto_measure_singularSublevel_zero (sys : ConservativePolyODESystem n) :
    Tendsto (fun δ : ℝ ↦ sys.measure (singularSublevel sys.polyField sys.domain δ))
      (𝓝[>] 0) (𝓝 0) := by
  have := sys.isProbabilityMeasure
  let S : ℕ → Set (Fin n → ℝ) := fun k ↦
    singularSublevel sys.polyField sys.domain (1 / ((k : ℝ) + 1))
  have hS_anti : Antitone S := by
    intro k m hkm x hx
    refine (mem_singularSublevel_iff _ _ _ _).mpr ⟨hx.1, hx.2.trans_le ?_⟩
    gcongr
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    measurableSet_singularSublevel sys (1 / ((k : ℝ) + 1))
  have hS_inter : (⋂ k : ℕ, S k) = singularSet sys.polyField sys.domain := by
    ext x
    simp only [S, mem_iInter, mem_singularSublevel_iff, mem_singularSet_iff]
    refine ⟨fun h ↦ ⟨(h 0).1, abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))⟩,
      fun ⟨hxK, hxQ⟩ k ↦ ⟨hxK, by rw [hxQ, abs_zero]; positivity⟩⟩
    refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦ (h k).2.le
  have hS_tendsto : Tendsto (fun k : ℕ ↦ sys.measure (S k)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top sys.measure (S 0)⟩
    rwa [hS_inter, singularSet_measure_zero sys] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hS_tendsto ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))] with δ hδ
  refine (measure_mono fun x hx ↦ ?_).trans hk
  exact (mem_singularSublevel_iff _ _ _ _).mpr ⟨hx.1, hx.2.trans hδ.2⟩

end SingularSet

section ErgodicStepZero

variable {n : ℕ}

private noncomputable def sublevelTimeAvg (sys : ConservativePolyODESystem n) (r T : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T,
    (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)

private lemma sublevelTimeAvg_nonneg (sys : ConservativePolyODESystem n) (r : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x : Fin n → ℝ) :
    0 ≤ sublevelTimeAvg sys r T x := by
  rw [sublevelTimeAvg]
  refine mul_nonneg (inv_nonneg.mpr hT) ?_
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma intervalIntegrable_sublevel_flow (sys : ConservativePolyODESystem n)
    (r a b : ℝ) (x : Fin n → ℝ) :
    IntervalIntegrable
      (fun t ↦ (singularSublevel sys.polyField sys.domain r).indicator
        (fun _ ↦ (1 : ℝ)) (sys.flow t x)) volume a b := by
  have hg_sm :
      StronglyMeasurable
        ((singularSublevel sys.polyField sys.domain r).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (measurableSet_singularSublevel sys r)
  have hg_comp :
      Measurable
        (fun t : ℝ ↦ (singularSublevel sys.polyField sys.domain r).indicator
          (fun _ ↦ (1 : ℝ)) (sys.flow t x)) :=
    hg_sm.measurable.comp
      (sys.continuous_flow.measurable.comp (measurable_id.prodMk measurable_const))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hg_comp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

private lemma sublevelTimeAvg_le_one (sys : ConservativePolyODESystem n) (r : ℝ)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    sublevelTimeAvg sys r T x ≤ 1 := by
  rw [sublevelTimeAvg]
  have hint :
      (∫ t in (0 : ℝ)..T,
        (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
      ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_sublevel_flow sys r 0 T x)
      intervalIntegrable_const
      fun t _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
  calc
    T⁻¹ * ∫ t in (0 : ℝ)..T,
        (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
      ≤ T⁻¹ * T := by gcongr
    _ = 1 := inv_mul_cancel₀ hT.ne'

private lemma abs_sublevelTimeAvg_sub_floor_le (sys : ConservativePolyODESystem n) (r : ℝ)
    {T : ℝ} (hT : 1 ≤ T) (x : Fin n → ℝ) :
    |sublevelTimeAvg sys r T x - sublevelTimeAvg sys r (⌊T⌋₊ : ℝ) x| ≤ 2 / T := by
  set N : ℝ := (⌊T⌋₊ : ℝ)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
  have hNT : N ≤ T := Nat.floor_le hT_pos.le
  have hTN1 : T - N ≤ 1 := by linarith [Nat.lt_floor_add_one T]
  let g : ℝ → ℝ := fun t ↦
    (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  have hsplit : (∫ t in (0 : ℝ)..T, g t) = (∫ t in (0 : ℝ)..N, g t) + ∫ t in N..T, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sublevel_flow sys r 0 N x)
      (intervalIntegrable_sublevel_flow sys r N T x)).symm
  have hrem : |∫ t in N..T, g t| ≤ 1 := by
    have hnonneg : 0 ≤ ∫ t in N..T, g t :=
      intervalIntegral.integral_nonneg hNT fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hle : (∫ t in N..T, g t) ≤ ∫ _t in N..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hNT
        (intervalIntegrable_sublevel_flow sys r N T x)
        intervalIntegrable_const
        fun t _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    rw [abs_of_nonneg hnonneg]
    exact hle.trans hTN1
  have hmain_nonneg : 0 ≤ ∫ t in (0 : ℝ)..N, g t :=
    intervalIntegral.integral_nonneg hN_pos.le fun t _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hmain_le : (∫ t in (0 : ℝ)..N, g t) ≤ N := by
    have hle : (∫ t in (0 : ℝ)..N, g t) ≤ ∫ _t in (0 : ℝ)..N, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hN_pos.le
        (intervalIntegrable_sublevel_flow sys r 0 N x)
        intervalIntegrable_const
        fun t _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle
  have hdiff_eq : sublevelTimeAvg sys r T x - sublevelTimeAvg sys r N x =
      (T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t) + T⁻¹ * (∫ t in N..T, g t) := by
    simp only [sublevelTimeAvg, g]
    rw [hsplit]
    ring
  rw [hdiff_eq]
  have hterm1 : |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t)| ≤ 1 / T := by
    rw [abs_mul, abs_of_nonneg hmain_nonneg]
    have hinv_diff : |T⁻¹ - N⁻¹| = (T - N) / (T * N) := by
      have hle_inv : T⁻¹ ≤ N⁻¹ := inv_anti₀ hN_pos hNT
      rw [abs_of_nonpos (sub_nonpos.mpr hle_inv)]
      field_simp [hT_pos.ne', hN_pos.ne']
      ring
    rw [hinv_diff]
    calc
      (T - N) / (T * N) * (∫ t in (0 : ℝ)..N, g t)
        ≤ 1 / (T * N) * N := by gcongr
      _ = 1 / T := by field_simp [hT_pos.ne', hN_pos.ne']
  have hterm2 : |T⁻¹ * (∫ t in N..T, g t)| ≤ 1 / T := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), inv_eq_one_div]
    calc
      1 / T * |∫ t in N..T, g t| ≤ 1 / T * 1 := by gcongr
      _ = 1 / T := mul_one _
  calc
    |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t) + T⁻¹ * (∫ t in N..T, g t)|
      ≤ |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t)| + |T⁻¹ * (∫ t in N..T, g t)| := abs_add_le _ _
    _ ≤ 1 / T + 1 / T := add_le_add hterm1 hterm2
    _ = 2 / T := by ring

private lemma limsup_le_limsup_of_tendsto_sub_zero {α : Type*} {l : Filter α} [NeBot l]
    {u v : α → ℝ} {M : ℝ} (hu_bdd : ∀ᶠ a in l, |u a| ≤ M) (hv_bdd : ∀ᶠ a in l, |v a| ≤ M)
    (hdiff : Tendsto (fun a ↦ u a - v a) l (𝓝 0)) :
    Filter.limsup u l ≤ Filter.limsup v l := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huv : ∀ᶠ a in l, u a ≤ v a + ε := by
    filter_upwards [Metric.tendsto_nhds.mp hdiff ε hε] with a ha
    rw [Real.dist_eq, sub_zero] at ha
    linarith [(abs_lt.mp ha).2]
  have hne_u : {b : ℝ | ∀ᶠ a in l, u a ≤ b}.Nonempty :=
    ⟨M, hu_bdd.mono fun _ ha ↦ (abs_le.mp ha).2⟩
  have hne_v : {b : ℝ | ∀ᶠ a in l, v a ≤ b}.Nonempty :=
    ⟨M, hv_bdd.mono fun _ ha ↦ (abs_le.mp ha).2⟩
  rw [Filter.limsup_eq, Filter.limsup_eq, ← sub_le_iff_le_add]
  refine le_csInf hne_v fun b hb ↦ ?_
  rw [sub_le_iff_le_add]
  refine csInf_le ⟨-M, fun c hc ↦ ?_⟩ ?_
  · obtain ⟨a, ha1, ha2⟩ := (hu_bdd.and hc).exists
    linarith [(abs_le.mp ha1).1]
  · filter_upwards [huv, hb] with a ha1 ha2
    linarith

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    [NeBot l₁] {u : β → ℝ} {g : α → β} {M : ℝ}
    (hu_bdd : ∀ᶠ y in l₂, |u y| ≤ M) (hg : Tendsto g l₁ l₂) :
    Filter.limsup (u ∘ g) l₁ ≤ Filter.limsup u l₂ := by
  have hne_u : {b : ℝ | ∀ᶠ y in l₂, u y ≤ b}.Nonempty :=
    ⟨M, hu_bdd.mono fun _ hy ↦ (abs_le.mp hy).2⟩
  have hbd_ug : BddBelow {b : ℝ | ∀ᶠ x in l₁, (u ∘ g) x ≤ b} := by
    refine ⟨-M, fun b hb ↦ ?_⟩
    obtain ⟨x, hx1, hx2⟩ := ((hg.eventually hu_bdd).and hb).exists
    dsimp only [Function.comp_apply] at hx2
    linarith [(abs_le.mp hx1).1]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine le_csInf hne_u fun b hb ↦ ?_
  exact csInf_le hbd_ug (hg.eventually hb)

private lemma limsup_sublevelTimeAvg_eq_nat (sys : ConservativePolyODESystem n) (r : ℝ)
    (x : Fin n → ℝ) :
    Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop =
      Filter.limsup (fun m : ℕ ↦ sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x) atTop := by
  let u : ℝ → ℝ := fun T ↦ sublevelTimeAvg sys r T x
  let v : ℝ → ℝ := fun T ↦ sublevelTimeAvg sys r (⌊T⌋₊ : ℝ) x
  have hu_bdd : ∀ᶠ T : ℝ in atTop, |u T| ≤ 1 :=
    (eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦ by
      rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r (by linarith) x)]
      exact sublevelTimeAvg_le_one sys r (by linarith) x
  have hv_bdd : ∀ᶠ T : ℝ in atTop, |v T| ≤ 1 :=
    (eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦ by
      have hN : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hT
      rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r (by linarith) x)]
      exact sublevelTimeAvg_le_one sys r (by linarith) x
  have hdiff : Tendsto (fun T : ℝ ↦ u T - v T) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      ((eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦ abs_sublevelTimeAvg_sub_floor_le sys r hT x) ?_
    exact tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Filter.limsup u atTop ≤ Filter.limsup v atTop :=
    limsup_le_limsup_of_tendsto_sub_zero hu_bdd hv_bdd hdiff
  have hnat_ge :
      Filter.limsup (fun m : ℕ ↦ sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x) atTop ≤
        Filter.limsup u atTop :=
    limsup_comp_le_of_tendsto hu_bdd
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hnat_le :
      Filter.limsup v atTop ≤
        Filter.limsup (fun m : ℕ ↦ sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x) atTop := by
    have hsub :
        (fun T : ℝ ↦ v T) =ᶠ[atTop]
          (fun T : ℝ ↦ sublevelTimeAvg sys r (((⌊T⌋₊ - 1) + 1 : ℕ) : ℝ) x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hpos : 1 ≤ ⌊T⌋₊ := Nat.floor_pos.mpr hT
      simp [v, Nat.sub_add_cancel hpos]
    rw [Filter.limsup_congr hsub]
    have hnat_bdd : ∀ᶠ m : ℕ in atTop, |sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x| ≤ 1 :=
      Eventually.of_forall fun m ↦ by
        rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r (Nat.cast_nonneg _) x)]
        exact sublevelTimeAvg_le_one sys r (by positivity) x
    exact limsup_comp_le_of_tendsto hnat_bdd
      ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)
  exact le_antisymm (h1.trans hnat_le) hnat_ge

private lemma measurable_sublevelTimeAvg_nat (sys : ConservativePolyODESystem n) (r : ℝ) (m : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x) := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  let g : (Fin n → ℝ) → ℝ :=
    (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))
  have hg : StronglyMeasurable g :=
    stronglyMeasurable_const.indicator (measurableSet_singularSublevel sys r)
  have heq : (fun x : Fin n → ℝ ↦ sublevelTimeAvg sys r N x) =
      fun x : Fin n → ℝ ↦ N⁻¹ • ∫ t in Ioc (0 : ℝ) N, g (sys.flow t x) := by
    ext x
    change N⁻¹ * ∫ t in (0 : ℝ)..N, g (sys.flow t x) =
      N⁻¹ • ∫ t in Ioc (0 : ℝ) N, g (sys.flow t x)
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _), smul_eq_mul]
  rw [heq]
  have hjoint :
      StronglyMeasurable (Function.uncurry fun t (x : Fin n → ℝ) ↦ g (sys.flow t x)) :=
    hg.comp_measurable sys.continuous_flow.measurable
  exact ((hjoint.integral_prod_left
    (μ := volume.restrict (Ioc (0 : ℝ) N))).const_smul N⁻¹).measurable

private lemma measurable_limsup_sublevelTimeAvg (sys : ConservativePolyODESystem n) (r : ℝ) :
    Measurable
      (fun x : Fin n → ℝ ↦ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop) := by
  have heq :
      (fun x : Fin n → ℝ ↦ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop) =
        fun x : Fin n → ℝ ↦
          Filter.limsup (fun m : ℕ ↦ sublevelTimeAvg sys r ((m + 1 : ℕ) : ℝ) x) atTop :=
    funext fun x ↦ limsup_sublevelTimeAvg_eq_nat sys r x
  rw [heq]
  exact Measurable.limsup fun m ↦ measurable_sublevelTimeAvg_nat sys r m

private lemma limsup_sublevelTimeAvg_flow (sys : ConservativePolyODESystem n) (r t : ℝ)
    (x : Fin n → ℝ) :
    Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T (sys.flow t x)) atTop =
      Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop := by
  let g : ℝ → ℝ := fun u ↦
    (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ)) (sys.flow u x)
  let C : ℝ := ∫ u in (0 : ℝ)..t, g u
  have hshift_eq :
      (fun T : ℝ ↦ sublevelTimeAvg sys r T (sys.flow t x)) =ᶠ[atTop]
        (fun T : ℝ ↦ ((T + t) / T) * sublevelTimeAvg sys r (T + t) x - T⁻¹ * C) := by
    filter_upwards [eventually_gt_atTop (max 0 (-t) + 1)] with T hT
    have hT_pos : 0 < T := by linarith [le_max_left (0 : ℝ) (-t)]
    have hTt_pos : 0 < T + t := by linarith [le_max_right (0 : ℝ) (-t)]
    have hcomp :
        (∫ s in (0 : ℝ)..T, g (t + s)) = ∫ u in t..(t + T), g u := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left g t (a := 0) (b := T)
    have hadj : (∫ u in (0 : ℝ)..t, g u) + (∫ u in t..(t + T), g u) =
        ∫ u in (0 : ℝ)..(T + t), g u := by
      rw [add_comm t T]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sublevel_flow sys r 0 t x)
        (intervalIntegrable_sublevel_flow sys r t (T + t) x)
    have hint_flow :
        (∫ s in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain r).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow s (sys.flow t x))) =
          (∫ u in (0 : ℝ)..(T + t), g u) - C := by
      have hflow_eq :
          (fun s ↦ (singularSublevel sys.polyField sys.domain r).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow s (sys.flow t x))) = fun s ↦ g (t + s) :=
        funext fun s ↦ by simp only [g, sys.flow_add t s x]
      rw [hflow_eq, hcomp]
      linarith [hadj]
    simp only [sublevelTimeAvg, g, C] at hint_flow ⊢
    rw [hint_flow]
    field_simp [hT_pos.ne', hTt_pos.ne']
  let u₁ : ℝ → ℝ := fun T ↦ sublevelTimeAvg sys r T (sys.flow t x)
  let u₂ : ℝ → ℝ := fun T ↦ sublevelTimeAvg sys r (T + t) x
  have hu₁_bdd : ∀ᶠ T : ℝ in atTop, |u₁ T| ≤ 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r hT.le (sys.flow t x))]
      exact sublevelTimeAvg_le_one sys r hT (sys.flow t x)
  have hu₂_bdd : ∀ᶠ T : ℝ in atTop, |u₂ T| ≤ 1 :=
    (eventually_gt_atTop (-t)).mono fun T hT ↦ by
      have hTt : 0 < T + t := by linarith
      rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r hTt.le x)]
      exact sublevelTimeAvg_le_one sys r hTt x
  have hu_bdd : ∀ᶠ T : ℝ in atTop, |sublevelTimeAvg sys r T x| ≤ 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      rw [abs_of_nonneg (sublevelTimeAvg_nonneg sys r hT.le x)]
      exact sublevelTimeAvg_le_one sys r hT x
  have hdiff_zero : Tendsto (fun T : ℝ ↦ u₁ T - u₂ T) atTop (𝓝 0) := by
    have hrewrite :
        (fun T : ℝ ↦ u₁ T - u₂ T) =ᶠ[atTop]
          (fun T : ℝ ↦ (t / T) * u₂ T - T⁻¹ * C) := by
      filter_upwards [hshift_eq, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
      dsimp only [u₁, u₂]
      rw [hT]
      field_simp [hTpos.ne']
      ring
    rw [tendsto_congr' hrewrite]
    have htT : Tendsto (fun T : ℝ ↦ t / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have htT_abs : Tendsto (fun T : ℝ ↦ |t / T|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, abs_zero] using htT.norm
    have hprod : Tendsto (fun T : ℝ ↦ (t / T) * u₂ T) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (hu₂_bdd.mono fun T hT ↦ ?_) htT_abs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hT
    have hrem : Tendsto (fun T : ℝ ↦ T⁻¹ * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := C))
    simpa only [sub_zero] using hprod.sub hrem
  have hlim_eq : Filter.limsup u₁ atTop = Filter.limsup u₂ atTop :=
    le_antisymm (limsup_le_limsup_of_tendsto_sub_zero hu₁_bdd hu₂_bdd hdiff_zero)
      (limsup_le_limsup_of_tendsto_sub_zero hu₂_bdd hu₁_bdd
        (by simpa only [neg_sub, neg_zero] using hdiff_zero.neg))
  have hshift_top :
      Filter.limsup u₂ atTop = Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop := by
    have h1 :
        Filter.limsup u₂ atTop ≤ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop :=
      limsup_comp_le_of_tendsto hu_bdd (tendsto_atTop_add_const_right atTop t tendsto_id)
    have h2 :
        Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys r T x) atTop ≤ Filter.limsup u₂ atTop := by
      have hcomp :
          (fun T : ℝ ↦ sublevelTimeAvg sys r T x) = fun T : ℝ ↦ u₂ (T - t) :=
        funext fun T ↦ by simp [u₂]
      rw [hcomp]
      exact limsup_comp_le_of_tendsto hu₂_bdd
        (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    exact le_antisymm h1 h2
  exact hlim_eq.trans hshift_top

private lemma ae_tendsto_limsup_sublevelTimeAvg_zero (sys : ConservativePolyODESystem n) :
    ∀ᵐ x ∂sys.measure,
      Tendsto (fun k : ℕ ↦
        Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys (1 / ((k : ℝ) + 1)) T x) atTop)
        atTop (𝓝 0) := by
  have := sys.isProbabilityMeasure
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let g : ℕ → (Fin n → ℝ) → ℝ := fun k ↦
    (singularSublevel sys.polyField sys.domain (δ k)).indicator (fun _ ↦ (1 : ℝ))
  have hg_int : ∀ k : ℕ, Integrable (g k) sys.measure := fun k ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_singularSublevel sys (δ k))
  let b : ℕ → (Fin n → ℝ) → ℝ := fun k ↦ sys.measure[g k | semiflowInvariants sys.flow]
  have hb_tendsto :
      ∀ k : ℕ, ∀ᵐ x ∂sys.measure,
        Tendsto (fun T : ℝ ↦ sublevelTimeAvg sys (δ k) T x) atTop (𝓝 (b k x)) := fun k ↦
    ae_tendsto_flowBirkhoffAverage_condExp sys.flow_zero
      (fun s t _ _ x ↦ sys.flow_add s t x)
      sys.continuous_flow.measurable
      (fun t _ ↦ sys.measurePreserving_flow t)
      (hg_int k)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ᵐ[sys.measure] b k := fun k ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hb_anti : ∀ k : ℕ, b (k + 1) ≤ᵐ[sys.measure] b k := fun k ↦ by
    refine condExp_mono (hg_int (k + 1)) (hg_int k) (Eventually.of_forall fun x ↦ ?_)
    refine indicator_le_indicator_of_subset (fun y hy ↦ ?_) (fun _ ↦ zero_le_one) x
    refine (mem_singularSublevel_iff _ _ _ _).mpr ⟨hy.1, hy.2.trans ?_⟩
    dsimp only [δ]
    gcongr
    linarith
  let bmin : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦ max 0 (⨅ j : Fin (k + 1), b j.1 x)
  have hb_meas : ∀ j : ℕ, Measurable (b j) := fun j ↦
    (stronglyMeasurable_condExp.measurable).mono (semiflowInvariants_le sys.flow) le_rfl
  have hbmin_meas : ∀ k : ℕ, Measurable (bmin k) := fun k ↦
    measurable_const.max (Measurable.iInf fun j : Fin (k + 1) ↦ hb_meas j.1)
  have hbmin_eq : ∀ k : ℕ, bmin k =ᵐ[sys.measure] b k := by
    have hall : ∀ᵐ x ∂sys.measure, ∀ k : ℕ, bmin k x = b k x := by
      filter_upwards [ae_all_iff.mpr hb_nonneg, ae_all_iff.mpr hb_anti] with x h0 hanti k
      simp only [Pi.zero_apply] at h0
      have hmono : ∀ (j₀ d : ℕ), b (j₀ + d) x ≤ b j₀ x := fun j₀ d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Nat.add_succ]
          exact (hanti (j₀ + d)).trans ih
      have hle : ∀ j : Fin (k + 1), b k x ≤ b j.1 x := by
        rintro ⟨j₀, hj⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hj)
        dsimp only
        rw [hd]
        exact hmono j₀ d
      have hinf : (⨅ j : Fin (k + 1), b j.1 x) = b k x :=
        le_antisymm (ciInf_le (Finite.bddBelow_range _) (Fin.last k)) (le_ciInf hle)
      simp [bmin, hinf, max_eq_right (h0 k)]
    exact ae_all_iff.mp hall
  let b0 : (Fin n → ℝ) → ℝ := fun x ↦ ⨅ k : ℕ, bmin k x
  have hbmin_anti_all : ∀ x : Fin n → ℝ, Antitone (fun k : ℕ ↦ bmin k x) := by
    intro x k m hkm
    dsimp only [bmin]
    refine max_le_max_left 0 ?_
    refine le_ciInf fun j : Fin (k + 1) ↦ ?_
    exact ciInf_le (Finite.bddBelow_range fun i : Fin (m + 1) ↦ b i.1 x)
      ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hkm)⟩
  have hbmin_nonneg_all : ∀ (k : ℕ) (x : Fin n → ℝ), 0 ≤ bmin k x := fun k x ↦ le_max_left 0 _
  have hbdd_bmin : ∀ x : Fin n → ℝ, BddBelow (Set.range fun k : ℕ ↦ bmin k x) := fun x ↦
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hbmin_nonneg_all k x⟩
  have hbmin_le_zero_all : ∀ (k : ℕ) (x : Fin n → ℝ), bmin k x ≤ bmin 0 x := fun k x ↦
    hbmin_anti_all x (Nat.zero_le k)
  have hb0_tendsto_all : ∀ x : Fin n → ℝ, Tendsto (fun k : ℕ ↦ bmin k x) atTop (𝓝 (b0 x)) := fun x ↦
    tendsto_atTop_ciInf (hbmin_anti_all x) (hbdd_bmin x)
  have hbmin0_eq : bmin 0 = fun x ↦ max 0 (b 0 x) := by
    ext x
    simp [bmin, ciInf_unique]
  have hbmin0_int : Integrable (fun x ↦ bmin 0 x) sys.measure := by
    have heq : (fun x ↦ bmin 0 x) = fun x ↦ max 0 (b 0 x) := hbmin0_eq
    rw [heq]
    exact (integrable_const (0 : ℝ)).sup integrable_condExp
  have hint_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ x, bmin k x ∂sys.measure) atTop (𝓝 (∫ x, b0 x ∂sys.measure)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ bmin 0 x)
      (fun k ↦ (hbmin_meas k).aestronglyMeasurable) hbmin0_int
      (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ hb0_tendsto_all x)
    rw [Real.norm_of_nonneg (hbmin_nonneg_all k x)]
    exact hbmin_le_zero_all k x
  have hint_eq_meas : ∀ k : ℕ, ∫ x, bmin k x ∂sys.measure =
      (sys.measure (singularSublevel sys.polyField sys.domain (δ k))).toReal := fun k ↦ by
    rw [integral_congr_ae (hbmin_eq k), integral_condExp (semiflowInvariants_le sys.flow)]
    simp [g, integral_indicator (measurableSet_singularSublevel sys (δ k)), measureReal_def]
  have hint_zero : Tendsto (fun k : ℕ ↦ ∫ x, bmin k x ∂sys.measure) atTop (𝓝 0) := by
    simp_rw [hint_eq_meas]
    have hsub_seq : Tendsto (fun k : ℕ ↦ δ k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k ↦ by change 0 < 1 / ((k : ℝ) + 1); positivity)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((tendsto_measure_singularSublevel_zero sys).comp hsub_seq)
  have hb0_int_zero : ∫ x, b0 x ∂sys.measure = 0 :=
    tendsto_nhds_unique hint_tendsto hint_zero
  have hb0_nonneg : ∀ x : Fin n → ℝ, 0 ≤ b0 x := fun x ↦
    le_ciInf fun k ↦ hbmin_nonneg_all k x
  have hb0_int : Integrable b0 sys.measure :=
    hbmin0_int.mono' (Measurable.iInf hbmin_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hb0_nonneg x)]
        exact ciInf_le (hbdd_bmin x) 0)
  have hb0_ae_zero : b0 =ᵐ[sys.measure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hb0_nonneg) hb0_int).mp hb0_int_zero
  filter_upwards [ae_all_iff.mpr hb_tendsto, ae_all_iff.mpr hbmin_eq, hb0_ae_zero]
    with x hx_lim hx_min hx_b0
  simp only [Pi.zero_apply] at hx_b0
  have heq_limsup :
      (fun k : ℕ ↦ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg sys (δ k) T x) atTop) =
        fun k : ℕ ↦ bmin k x := by
    ext k
    rw [(hx_lim k).limsup_eq, hx_min k]
  rw [heq_limsup, ← hx_b0]
  exact hb0_tendsto_all x

/-- **Proposition `prop:step0_X0_2` (`eq:step0_X0_2`)**: there exists a measurable $\Phi$-invariant
subset $X_0 \subseteq K$ of full measure ($\mu(X_0) = 1$) such that for every $x \in X_0$:
1. For every $\eta > 0$ there exists $\delta > 0$ with
   $\frac{1}{T}\int_0^T \mathbf{1}_{W_\delta}(\Phi^t x)\,\mathrm{d}t < \eta$ for large $T$.
2. $\lim_{\delta \downarrow 0} \limsup_{T \to \infty}
   \frac{1}{T}\int_0^T \mathbf{1}_{W_\delta}(\Phi^t x)\,\mathrm{d}t = 0$.
3. The genuine limit $b(\delta) = \lim_{T \to \infty} \frac{1}{T}\int_0^T
   \mathbf{1}_{W_\delta}(\Phi^t x)\,\mathrm{d}t$ exists simultaneously for every real $\delta > 0$,
   and $\lim_{\delta \downarrow 0} b(\delta) = 0$. -/
theorem exists_fullMeasure_invariant_ergodicSet (sys : ConservativePolyODESystem n) :
    ∃ X₀ : Set (Fin n → ℝ),
      X₀ ⊆ sys.domain ∧
      MeasurableSet X₀ ∧
      sys.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (sys.flow t) X₀ X₀) ∧
      (∀ x ∈ X₀, ∀ η > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
            (sys.flow t x) < η) ∧
      (∀ x ∈ X₀, Tendsto (fun δ : ℝ ↦ Filter.limsup (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
            (sys.flow t x)) atTop) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ x ∈ X₀, ∃ b : ℝ → ℝ,
        (∀ δ : ℝ, 0 < δ →
          Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
            (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
              (sys.flow t x)) atTop (𝓝 (b δ))) ∧
        Tendsto b (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨Qpoly, hQ⟩ := observabilityDet_eq_mvPolynomial_eval sys
  exact exists_simultaneous_sublevel_ergodicSet sys Qpoly hQ
    (ae_tendsto_limsup_sublevelTimeAvg_zero sys)

end ErgodicStepZero

end Papers.arxiv_2607_00091
