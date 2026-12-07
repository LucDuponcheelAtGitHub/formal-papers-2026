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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2607_00091.Basic
public import Papers.arxiv_2607_00091.NovikovYakovenkoMultiplicity

import PaperLib.Analysis.ODE.NovikovYakovenko
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2607_00091.ExitTime
import Papers.arxiv_2607_00091.MainAssembly
import Papers.arxiv_2607_00091.SingularAndErgodic

/-!
# Absence of Sticking to Affine Hyperplanes and A Priori Affine IPE

This module completes the proof of the main theorem and its affine integral persistent excitation
(IPE) corollary for conservative polynomial ODEs on a compact invariant set $K \subset
\mathbb{R}^n$:

1. **Euclidean distance identity** (`hyperplaneNbhd_eq_infDist`): for a unit normal
   $a \in S^{n-1}$, the algebraic neighborhood $U_\varepsilon(H) = \{y \in K : |a \cdot y + b| <
   \varepsilon\}$ coincides with the Euclidean metric neighborhood $\{y \in K : \mathrm{dist}_2(y,
   H) < \varepsilon\}$.
2. **Uniform boundary intersections** (`uniform_boundary_intersections`,
   `uniform_boundary_intersections_multiplicity`): via the compact-set Novikov–Yakovenko bound,
   the number of isolated intersections (and intersections counted with multiplicity) of any
   trajectory segment $\Phi^{[t_0, t_0 + T_0]}(x)$ ($x \in K$) with each boundary hyperplane
   $\{a \cdot y + b = \pm \varepsilon\}$ is uniformly bounded by a constant $N \in \mathbb{N}$.
3. **Unit-block sojourn bound** (`unit_block_sojourn_bound`): combining the uniform boundary
   intersection bound with the uniform exit-time bound outside $W_\delta$, the sojourn time in
   $U_\varepsilon(H)$ on each unit time block $[j, j + 1]$ is bounded by the sojourn time in
   $W_\delta$ plus $(2N + 1) T_*$ for all sufficiently small $\varepsilon > 0$.
4. **Main nonsticking theorem and affine IPE corollary** (`main_nonsticking`,
   `main_nonsticking_and_affine_ipe`): there exists a measurable $\Phi$-invariant subset
   $X_0 \subseteq K$ of full measure ($\mu(X_0) = 1$) such that every trajectory starting in $X_0$
   avoids sticking to every affine hyperplane and is affinely integrally exciting.

## Main declarations

- `Papers.arxiv_2607_00091.hyperplaneNbhd_eq_infDist`: identification of `hyperplaneNbhd` with
  the Euclidean $\varepsilon$-neighborhood via `Metric.infDist`.
- `Papers.arxiv_2607_00091.uniform_boundary_intersections`: uniform Novikov–Yakovenko bound on
  intersections with the boundary hyperplanes $\{a \cdot y + b = \pm \varepsilon\}$.
- `Papers.arxiv_2607_00091.uniform_boundary_intersections_multiplicity`: multiplicity-counted
  uniform Novikov–Yakovenko bound on intersections with $\{a \cdot y + b = \pm \varepsilon\}$.
- `Papers.arxiv_2607_00091.unit_block_sojourn_bound`: uniform unit-block sojourn inequality
  relating visits to $U_\varepsilon(H)$ and visits to $W_\delta$.
- `Papers.arxiv_2607_00091.main_nonsticking`: absence of sticking to affine hyperplanes on a
  full-measure invariant set $X_0 \subseteq K$.
- `Papers.arxiv_2607_00091.main_nonsticking_infDist`: Euclidean `Metric.infDist` formulation of
  `main_nonsticking`.
- `Papers.arxiv_2607_00091.main_nonsticking_and_affine_ipe`: combined nonsticking theorem and
  a priori affine IPE corollary on $X_0$.

## Source correspondence

Corresponds to `main_34_.tex`:

- Proposition 11:
  `ODE.novikovYakovenko_hyperplane_intersections` and
  `ODE.novikovYakovenko_compact_uniform_intersections` in `PaperLib.Analysis.ODE.NovikovYakovenko`
  (distinct intersection count), upgraded to intersections counted with multiplicity in
  `Papers.arxiv_2607_00091.NovikovYakovenkoMultiplicity`
  (`novikovYakovenko_hyperplane_intersections_multiplicity` and
  `novikovYakovenko_compact_uniform_intersections_multiplicity`).
- Eq. (5) (Euclidean distance formulation): `hyperplaneNbhd_eq_infDist`,
  `main_nonsticking_infDist`.
- Lemma 12: `uniform_boundary_intersections`,
  `uniform_boundary_intersections_multiplicity`.
- Appendix D, Steps 3–6: `unit_block_sojourn_bound`.
- Theorem 4, Eq. (5): `main_nonsticking`,
  `main_nonsticking_infDist`.
- Theorem 4, Corollary 5 (Eq. (6)):
  `main_nonsticking_and_affine_ipe`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2607_00091

section EuclideanDistance

variable {n : ℕ}

private lemma toLp_norm_eq_one_of_sum_sq_eq_one {a : Fin n → ℝ}
    (ha : (∑ i : Fin n, a i ^ 2) = 1) :
    ‖WithLp.toLp 2 a‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using ha
  nlinarith [norm_nonneg (WithLp.toLp 2 a)]

private lemma inner_toLp_eq_dotProduct (a v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 v⟫ = dotProduct a v := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (a i)

private lemma infDist_toLp_affineHyperplane {a : Fin n → ℝ}
    (ha : (∑ i : Fin n, a i ^ 2) = 1) (b : ℝ) (y : Fin n → ℝ) :
    Metric.infDist (WithLp.toLp 2 y) (WithLp.toLp 2 '' affineHyperplane a b) =
      |dotProduct a y + b| := by
  have hnorm_a : ‖WithLp.toLp 2 a‖ = 1 := toLp_norm_eq_one_of_sum_sq_eq_one ha
  let y₀ : Fin n → ℝ := y - (dotProduct a y + b) • a
  have hy₀_mem : y₀ ∈ affineHyperplane a b := by
    rw [mem_affineHyperplane_iff]
    have haa : dotProduct a a = 1 := by simpa [dotProduct, sq] using ha
    have hdot : dotProduct a y₀ = dotProduct a y - (dotProduct a y + b) * dotProduct a a := by
      simp [y₀, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hdot, haa]
    ring
  have hs_ne : (WithLp.toLp 2 '' affineHyperplane a b).Nonempty :=
    ⟨WithLp.toLp 2 y₀, mem_image_of_mem _ hy₀_mem⟩
  refine le_antisymm ?_ ?_
  · have hle := Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 y)
      (mem_image_of_mem (WithLp.toLp 2) hy₀_mem)
    have hdist : dist (WithLp.toLp 2 y) (WithLp.toLp 2 y₀) = |dotProduct a y + b| := by
      rw [dist_eq_norm, ← WithLp.toLp_sub, show y - y₀ = (dotProduct a y + b) • a by simp [y₀],
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, hnorm_a, mul_one]
    exact hle.trans_eq hdist
  · rw [Metric.le_infDist hs_ne]
    rintro _ ⟨z, hz, rfl⟩
    have hz_eq : dotProduct a z + b = 0 := (mem_affineHyperplane_iff a b z).mp hz
    have hdiff_eq :
        dotProduct a y + b = ⟪WithLp.toLp 2 a, WithLp.toLp 2 y - WithLp.toLp 2 z⟫ := by
      rw [← WithLp.toLp_sub, inner_toLp_eq_dotProduct, dotProduct_sub]
      linarith
    rw [hdiff_eq]
    calc
      |⟪WithLp.toLp 2 a, WithLp.toLp 2 y - WithLp.toLp 2 z⟫|
          ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 y - WithLp.toLp 2 z‖ :=
        abs_real_inner_le_norm _ _
      _ = dist (WithLp.toLp 2 y) (WithLp.toLp 2 z) := by
        rw [hnorm_a, one_mul, dist_eq_norm]

/-- For a unit normal $a \in \mathbb{R}^n$ with $\sum_i a_i^2 = 1$, the algebraic hyperplane
neighborhood `hyperplaneNbhd K a b ε` coincides with the Euclidean $\varepsilon$-neighborhood
$\{y \in K : \mathrm{dist}_2(y, H(a, b)) < \varepsilon\}$. -/
theorem hyperplaneNbhd_eq_infDist (K : Set (Fin n → ℝ))
    (a : Fin n → ℝ) (ha : (∑ i : Fin n, a i ^ 2) = 1) (b ε : ℝ) :
    hyperplaneNbhd K a b ε =
      {y ∈ K | Metric.infDist (WithLp.toLp 2 y) (WithLp.toLp 2 '' affineHyperplane a b) < ε} := by
  ext y
  simp only [mem_hyperplaneNbhd_iff, mem_ofPred_eq, infDist_toLp_affineHyperplane ha b y]

end EuclideanDistance

section BoundaryIntersections

variable {n : ℕ}

private lemma shifted_intersections_bound (sys : ConservativePolyODESystem n)
    {T₀ : ℝ} {N : ℕ}
    (hN : ∀ {t₀ : ℝ} {Γ : ℝ → Fin n → ℝ},
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀),
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (sys.polyField i)) t) →
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀), Γ t ∈ sys.domain) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (Γ t) + b = 0}
        Z.Finite ∧ Z.ncard ≤ N)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain) (t₀ : ℝ) (a : Fin n → ℝ) (b c : ℝ)
    (hne : ∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ c) :
    let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = c}
    Z.Finite ∧ Z.ncard ≤ N := by
  have hne' : ∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + (b - c) ≠ 0 := by
    obtain ⟨t, ht, hne_t⟩ := hne
    exact ⟨t, ht, fun h ↦ hne_t (by linarith)⟩
  have hderiv : ∀ t ∈ Set.Icc t₀ (t₀ + T₀),
      HasDerivAt (fun s ↦ sys.flow s x)
        (fun i ↦ MvPolynomial.eval (sys.flow t x) (sys.polyField i)) t := fun t _ ↦ by
    simpa only [polyVecFieldEval_def] using sys.hasDerivAt_flow x hx t
  have hres := hN hderiv (fun t _ ↦ sys.mapsTo_flow t hx) a (b - c) hne'
  have hset :
      {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + (b - c) = 0} =
        {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = c} := by
    ext t
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨ht, h⟩ <;> exact ⟨ht, by linarith⟩
  simpa only [hset] using hres

/-- Uniform upper bound on the number of isolated intersections of any trajectory segment
$\Phi^{[t_0, t_0 + T_0]}(x)$ ($x \in K$) with the shifted boundary hyperplanes
$\{y : a \cdot y + b = \pm \varepsilon\}$, obtained from the compact-set Novikov–Yakovenko
intersection bound. -/
theorem uniform_boundary_intersections (sys : ConservativePolyODESystem n)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ N : ℕ, ∀ {x : Fin n → ℝ}, x ∈ sys.domain → ∀ (t₀ : ℝ) (a : Fin n → ℝ) (b ε : ℝ),
      ((∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ ε) →
        let Z_pos := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = ε}
        Z_pos.Finite ∧ Z_pos.ncard ≤ N) ∧
      ((∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ -ε) →
        let Z_neg := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = -ε}
        Z_neg.Finite ∧ Z_neg.ncard ≤ N) := by
  obtain ⟨N, hN⟩ :=
    ODE.novikovYakovenko_compact_uniform_intersections sys.polyField sys.isCompact_domain hT₀
  exact ⟨N, fun {x} hx t₀ a b ε ↦
    ⟨shifted_intersections_bound sys hN hx t₀ a b ε,
      shifted_intersections_bound sys hN hx t₀ a b (-ε)⟩⟩

private lemma shifted_intersections_bound_multiplicity (sys : ConservativePolyODESystem n)
    {T₀ : ℝ} {N : ℕ}
    (hN : ∀ {t₀ : ℝ} {Γ : ℝ → Fin n → ℝ},
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀),
        HasDerivAt Γ (fun i ↦ MvPolynomial.eval (Γ t) (sys.polyField i)) t) →
      (∀ t ∈ Set.Icc t₀ (t₀ + T₀), Γ t ∈ sys.domain) →
      ∀ (a : Fin n → ℝ) (b : ℝ),
        (∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (Γ t) + b ≠ 0) →
        let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (Γ t) + b = 0}
        ∃ hZ : Z.Finite,
          (∑ t ∈ hZ.toFinset, intersectionMultiplicity Γ a b t₀ (t₀ + T₀) t) ≤ N)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain) (t₀ : ℝ) (a : Fin n → ℝ) (b c : ℝ)
    (hne : ∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ c) :
    let Z : Set ℝ := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = c}
    ∃ hZ : Z.Finite,
      (∑ t ∈ hZ.toFinset,
        intersectionMultiplicity (fun s ↦ sys.flow s x) a (b - c) t₀ (t₀ + T₀) t) ≤ N := by
  have hne' : ∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + (b - c) ≠ 0 := by
    obtain ⟨t, ht, hne_t⟩ := hne
    exact ⟨t, ht, fun h ↦ hne_t (by linarith)⟩
  have hderiv : ∀ t ∈ Set.Icc t₀ (t₀ + T₀),
      HasDerivAt (fun s ↦ sys.flow s x)
        (fun i ↦ MvPolynomial.eval (sys.flow t x) (sys.polyField i)) t := fun t _ ↦ by
    simpa only [polyVecFieldEval_def] using sys.hasDerivAt_flow x hx t
  obtain ⟨hZ, hsum⟩ := hN hderiv (fun t _ ↦ sys.mapsTo_flow t hx) a (b - c) hne'
  have hset :
      {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + (b - c) = 0} =
        {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = c} := by
    ext t
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨ht, h⟩ <;> exact ⟨ht, by linarith⟩
  rw [← hset]
  exact ⟨hZ, hsum⟩

/-- Uniform upper bound on the multiplicity-counted number of intersections of any trajectory
segment $\Phi^{[t_0, t_0 + T_0]}(x)$ ($x \in K$) with the shifted boundary hyperplanes
$\{y : a \cdot y + b = \pm \varepsilon\}$. -/
theorem uniform_boundary_intersections_multiplicity (sys : ConservativePolyODESystem n)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ N : ℕ, ∀ {x : Fin n → ℝ}, x ∈ sys.domain → ∀ (t₀ : ℝ) (a : Fin n → ℝ) (b ε : ℝ),
      ((∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ ε) →
        let Z_pos := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = ε}
        ∃ hZ : Z_pos.Finite,
          (∑ t ∈ hZ.toFinset,
            intersectionMultiplicity (fun s ↦ sys.flow s x) a (b - ε) t₀ (t₀ + T₀) t) ≤ N) ∧
      ((∃ t ∈ Set.Icc t₀ (t₀ + T₀), dotProduct a (sys.flow t x) + b ≠ -ε) →
        let Z_neg := {t ∈ Set.Icc t₀ (t₀ + T₀) | dotProduct a (sys.flow t x) + b = -ε}
        ∃ hZ : Z_neg.Finite,
          (∑ t ∈ hZ.toFinset,
            intersectionMultiplicity (fun s ↦ sys.flow s x) a (b - -ε) t₀ (t₀ + T₀) t) ≤ N) := by
  obtain ⟨N, hN⟩ := novikovYakovenko_compact_uniform_intersections_multiplicity
    sys.polyField sys.isCompact_domain hT₀
  exact ⟨N, fun {x} hx t₀ a b ε ↦
    ⟨shifted_intersections_bound_multiplicity sys hN hx t₀ a b ε,
      shifted_intersections_bound_multiplicity sys hN hx t₀ a b (-ε)⟩⟩

end BoundaryIntersections

section UnitBlockSojourn

variable {n : ℕ}

private lemma continuous_flow_time (sys : ConservativePolyODESystem n) (x : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ sys.flow t x) :=
  sys.continuous_flow.comp (continuous_id.prodMk continuous_const)

private lemma continuous_dotProduct_const (a : Fin n → ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ dotProduct a y) := by
  change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, a i * y i)
  fun_prop

private lemma continuous_mvPolynomial_eval' (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hsum : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (p + q)) =
        fun y : Fin n → ℝ ↦ MvPolynomial.eval y p + MvPolynomial.eval y q :=
      funext fun y ↦ map_add _ p q
    rw [hsum]
    exact hp.add hq
  | mul_X p i hp =>
    have hprod : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
        fun y : Fin n → ℝ ↦ MvPolynomial.eval y p * y i :=
      funext fun y ↦ by rw [map_mul, MvPolynomial.eval_X]
    rw [hprod]
    exact hp.mul (continuous_apply i)

private lemma intervalIntegrable_ind_flow (sys : ConservativePolyODESystem n)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (u v : ℝ) (x : Fin n → ℝ) :
    IntervalIntegrable (fun t ↦ S.indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) volume u v := by
  have hcomp : Measurable (fun t : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) :=
    (stronglyMeasurable_const.indicator hS).measurable.comp
      (continuous_flow_time sys x).measurable
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hcomp.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

private lemma measurableSet_abs_dot_lt (a : Fin n → ℝ) (b ε : ℝ) :
    MeasurableSet {y : Fin n → ℝ | |dotProduct a y + b| < ε} :=
  (isOpen_lt ((continuous_dotProduct_const a).add continuous_const).abs
    continuous_const).measurableSet

private lemma measurableSet_hyperplaneNbhd' (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε : ℝ) :
    MeasurableSet (hyperplaneNbhd sys.domain a b ε) :=
  sys.isCompact_domain.measurableSet.inter (measurableSet_abs_dot_lt a b ε)

private lemma measurableSet_singularSublevel'' (sys : ConservativePolyODESystem n) (δ : ℝ) :
    MeasurableSet (singularSublevel sys.polyField sys.domain δ) := by
  obtain ⟨Qpoly, hQ⟩ := observabilityDet_eq_mvPolynomial_eval sys
  have hcont : Continuous (fun y : Fin n → ℝ ↦ |observabilityDet sys.polyField y|) := by
    have heq : observabilityDet sys.polyField = fun y ↦ MvPolynomial.eval y Qpoly :=
      funext fun y ↦ (hQ y).symm
    rw [heq]
    exact (continuous_mvPolynomial_eval' Qpoly).abs
  exact sys.isCompact_domain.measurableSet.inter (isOpen_lt hcont continuous_const).measurableSet

private lemma intervalIntegral_eq_const_of_Ioo {f : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hf : ∀ t ∈ Ioo u v, f t = c) :
    (∫ t in u..v, f t) = (v - u) * c := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc u v → f t = c := by
    have hne : ∀ᵐ t ∂volume, t ≠ v := by
      rw [ae_iff]
      simp [MeasureTheory.measure_singleton]
    filter_upwards [hne] with t htv ht_mem
    rw [uIoc_of_le huv] at ht_mem
    exact hf t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htv⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

private lemma single_interval_nbhd_bound (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain)
    {a : Fin n → ℝ} {b δ T_star ε : ℝ} (hT : 0 < T_star)
    (hexit : ∀ {t_entry : ℝ},
      sys.flow t_entry x ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
      ∀ {L : ℝ}, T_star < L →
        ¬ ∀ t ∈ Icc t_entry (t_entry + L), sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε)
    {u v : ℝ} (huv : u ≤ v)
    (hinside : ∀ t ∈ Ioo u v, |dotProduct a (sys.flow t x) + b| < ε) :
    v - u ≤
      (∫ t in u..v, (singularSublevel sys.polyField sys.domain δ).indicator
        (fun _ ↦ (1 : ℝ)) (sys.flow t x)) + T_star := by
  let indW : ℝ → ℝ := fun t ↦
    (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  change v - u ≤ (∫ t in u..v, indW t) + T_star
  let S : Set ℝ := {t ∈ Ioo u v | sys.flow t x ∉ singularSublevel sys.polyField sys.domain δ}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hallW : ∀ t ∈ Ioo u v, indW t = 1 := fun t ht ↦ indicator_of_mem
      (by by_contra hnot; exact Set.notMem_empty t (hS_empty ▸ ⟨ht, hnot⟩)) _
    rw [intervalIntegral_eq_const_of_Ioo huv hallW, mul_one]
    linarith
  · have hS_bdd : BddBelow S := ⟨u, fun t ht ↦ ht.1.1.le⟩
    let s : ℝ := sInf S
    have hus : u ≤ s := le_csInf hS_ne fun t ht ↦ ht.1.1.le
    have hsv : s ≤ v := by
      obtain ⟨t₀, ht₀⟩ := hS_ne
      exact (csInf_le hS_bdd ht₀).trans ht₀.1.2.le
    have hleft_eq : (∫ t in u..s, indW t) = s - u := by
      have hall : ∀ t ∈ Ioo u s, indW t = 1 := fun t ht ↦ indicator_of_mem
        (by
          by_contra hnot
          exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans_le hsv⟩, hnot⟩)) _
      rw [intervalIntegral_eq_const_of_Ioo hus hall, mul_one]
    have hsplit : (∫ t in u..v, indW t) = (∫ t in u..s, indW t) + ∫ t in s..v, indW t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ind_flow sys (measurableSet_singularSublevel'' sys δ) u s x)
        (intervalIntegrable_ind_flow sys (measurableSet_singularSublevel'' sys δ) s v x)).symm
    have hright_nonneg : 0 ≤ ∫ t in s..v, indW t :=
      intervalIntegral.integral_nonneg hsv fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hvs_le : v - s ≤ T_star := by
      by_contra hgt
      push Not at hgt
      let η : ℝ := (v - s - T_star) / 3
      have hη : 0 < η := by positivity
      obtain ⟨t₁, ht₁S, ht₁_lt⟩ := Real.lt_sInf_add_pos hS_ne hη
      let L : ℝ := T_star + η
      apply hexit ⟨sys.mapsTo_flow t₁ hx, ht₁S.2⟩ (by linarith : T_star < L)
      intro t ht
      have ht_oo : t ∈ Ioo u v := ⟨ht₁S.1.1.trans_le ht.1,
        ht.2.trans_lt (by dsimp only [L, η, s] at ht₁_lt ⊢; linarith)⟩
      exact (mem_hyperplaneNbhd_iff sys.domain a b ε _).mpr
        ⟨sys.mapsTo_flow t hx, hinside t ht_oo⟩
    linarith

private lemma no_boundary_crossing_bound (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain)
    {a : Fin n → ℝ} {b δ T_star ε : ℝ} (hT : 0 < T_star)
    (hexit : ∀ {t_entry : ℝ},
      sys.flow t_entry x ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
      ∀ {L : ℝ}, T_star < L →
        ¬ ∀ t ∈ Icc t_entry (t_entry + L), sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε)
    {u v : ℝ} (huv : u ≤ v)
    (hno : ∀ t ∈ Ioo u v, |dotProduct a (sys.flow t x) + b| ≠ ε) :
    (∫ t in u..v, (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
      (∫ t in u..v, (singularSublevel sys.polyField sys.domain δ).indicator
        (fun _ ↦ (1 : ℝ)) (sys.flow t x)) + T_star := by
  let g : ℝ → ℝ := fun t ↦ |dotProduct a (sys.flow t x) + b|
  let indU : ℝ → ℝ := fun t ↦
    (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  let indW : ℝ → ℝ := fun t ↦
    (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  change (∫ t in u..v, indU t) ≤ (∫ t in u..v, indW t) + T_star
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp [hT.le]
  · have hg_cont : Continuous g :=
      (((continuous_dotProduct_const a).comp (continuous_flow_time sys x)).add
        continuous_const).abs
    have himg_conn : IsPreconnected (g '' Ioo u v) :=
      isPreconnected_Ioo.image g hg_cont.continuousOn
    let m : ℝ := (u + v) / 2
    have hm_oo : m ∈ Ioo u v := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    rcases lt_or_gt_of_ne (hno m hm_oo) with hm_lt | hm_gt
    · have hinside : ∀ t ∈ Ioo u v, g t < ε := by
        intro t ht
        by_contra hge
        push Not at hge
        obtain ⟨c, hc_oo, hc_eq⟩ := himg_conn.Icc_subset
          (mem_image_of_mem g hm_oo) (mem_image_of_mem g ht) ⟨hm_lt.le, hge⟩
        exact hno c hc_oo hc_eq
      have hU_le : (∫ t in u..v, indU t) ≤ v - u := by
        have hle := intervalIntegral.integral_mono_on huv
          (intervalIntegrable_ind_flow sys (measurableSet_hyperplaneNbhd' sys a b ε) u v x)
          intervalIntegrable_const (fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _)
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hle
      exact hU_le.trans (single_interval_nbhd_bound sys hx hT hexit huv hinside)
    · have houtside : ∀ t ∈ Ioo u v, indU t = 0 := by
        intro t ht
        have hgt_t : ε < g t := by
          by_contra hle
          push Not at hle
          obtain ⟨c, hc_oo, hc_eq⟩ := himg_conn.Icc_subset
            (mem_image_of_mem g ht) (mem_image_of_mem g hm_oo) ⟨hle, hm_gt.le⟩
          exact hno c hc_oo hc_eq
        exact indicator_of_notMem (fun hmem ↦
          not_lt_of_gt hgt_t ((mem_hyperplaneNbhd_iff sys.domain a b ε _).mp hmem).2) _
      rw [intervalIntegral_eq_const_of_Ioo huv houtside, mul_zero]
      have hW_nonneg : 0 ≤ ∫ t in u..v, indW t :=
        intervalIntegral.integral_nonneg huv fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith

private lemma integral_nbhd_le_of_finset_boundary (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain)
    {a : Fin n → ℝ} {b δ T_star ε : ℝ} (hT : 0 < T_star)
    (hexit : ∀ {t_entry : ℝ},
      sys.flow t_entry x ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
      ∀ {L : ℝ}, T_star < L →
        ¬ ∀ t ∈ Icc t_entry (t_entry + L), sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε) :
    ∀ (k : ℕ) (S : Finset ℝ) {u v : ℝ}, S.card ≤ k → u ≤ v →
      (∀ t ∈ Ioo u v, |dotProduct a (sys.flow t x) + b| = ε → t ∈ S) →
      (∫ t in u..v, (hyperplaneNbhd sys.domain a b ε).indicator
        (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
        (∫ t in u..v, (singularSublevel sys.polyField sys.domain δ).indicator
          (fun _ ↦ (1 : ℝ)) (sys.flow t x)) + ((k + 1 : ℕ) : ℝ) * T_star
  | 0, S, u, v, hcard, huv, hS => by
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hno : ∀ t ∈ Ioo u v, |dotProduct a (sys.flow t x) + b| ≠ ε := fun t ht heq ↦
      Finset.notMem_empty t (hS_empty ▸ hS t ht heq)
    simpa only [zero_add, Nat.cast_one, one_mul] using
      no_boundary_crossing_bound sys hx hT hexit huv hno
  | k + 1, S, u, v, hcard, huv, hS => by
    classical
    let S' : Finset ℝ := S.filter (fun t ↦ u < t ∧ t < v)
    rcases S'.eq_empty_or_nonempty with hS'_empty | hS'_ne
    · have hno : ∀ t ∈ Ioo u v, |dotProduct a (sys.flow t x) + b| ≠ ε := fun t ht heq ↦
        Finset.notMem_empty t (hS'_empty ▸ Finset.mem_filter.mpr ⟨hS t ht heq, ht.1, ht.2⟩)
      have hbase := no_boundary_crossing_bound sys hx hT hexit huv hno
      have h1 : (1 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + 1)
      nlinarith
    · let c : ℝ := S'.min' hS'_ne
      have hc_mem : c ∈ S' := Finset.min'_mem S' hS'_ne
      have hc_S : c ∈ S := (Finset.mem_filter.mp hc_mem).1
      have huc : u < c := (Finset.mem_filter.mp hc_mem).2.1
      have hcv : c < v := (Finset.mem_filter.mp hc_mem).2.2
      have hleft := no_boundary_crossing_bound sys hx hT hexit huc.le fun t ht heq ↦
        not_le_of_gt ht.2 (Finset.min'_le S' t
          (Finset.mem_filter.mpr ⟨hS t ⟨ht.1, ht.2.trans hcv⟩ heq, ht.1, ht.2.trans hcv⟩))
      have hcard_erase : (S.erase c).card ≤ k := by
        rw [Finset.card_erase_of_mem hc_S]
        omega
      have hright := integral_nbhd_le_of_finset_boundary sys hx hT hexit k (S.erase c)
        hcard_erase hcv.le fun t ht heq ↦
          Finset.mem_erase.mpr ⟨ht.1.ne', hS t ⟨huc.trans ht.1, ht.2⟩ heq⟩
      have hsplitU := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ind_flow sys (measurableSet_hyperplaneNbhd' sys a b ε) u c x)
        (intervalIntegrable_ind_flow sys (measurableSet_hyperplaneNbhd' sys a b ε) c v x)).symm
      have hsplitW := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ind_flow sys (measurableSet_singularSublevel'' sys δ) u c x)
        (intervalIntegrable_ind_flow sys (measurableSet_singularSublevel'' sys δ) c v x)).symm
      rw [hsplitU, hsplitW]
      have hcast : T_star + ((k + 1 : ℕ) : ℝ) * T_star = ((k + 1 + 1 : ℕ) : ℝ) * T_star := by
        push_cast
        ring
      linarith

/-- Uniform unit-block sojourn inequality: for any trajectory starting in $K$, any unit-normal
affine hyperplane $H(a, b)$, and any singular threshold $\delta > 0$, there exists an entry-count
bound $M_{\mathrm{entry}} \in \mathbb{N}$ such that for every exit-time tolerance $T_* > 0$ and
all sufficiently small $\varepsilon > 0$, the sojourn time in $U_\varepsilon(H)$ on every unit
block $[j, j + 1]$ does not exceed the sojourn time in $W_\delta$ plus
$M_{\mathrm{entry}} T_*$. -/
theorem unit_block_sojourn_bound (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain)
    (a : Fin n → ℝ) (b : ℝ) (hab : (∑ i : Fin n, a i ^ 2) = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M_entry : ℕ, ∀ T_star > 0, ∃ ε_0 > 0,
      ∀ ε ∈ Set.Ioo 0 ε_0, ∀ j : ℕ,
        (∫ t in (j : ℝ)..(j + 1 : ℝ),
          (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
          (∫ t in (j : ℝ)..(j + 1 : ℝ),
            (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
              (sys.flow t x)) +
            (M_entry : ℝ) * T_star := by
  classical
  obtain ⟨N, hN⟩ := uniform_boundary_intersections sys (T₀ := 1) zero_le_one
  refine ⟨2 * N + 1, fun T_star hT_star ↦ ?_⟩
  obtain ⟨ε_star, hε_star, hexit_all⟩ := uniform_exit_time_from sys hδ hT_star
  refine ⟨ε_star, hε_star, fun ε hε j ↦ ?_⟩
  have huv : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
  by_cases hboth :
      (∃ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), dotProduct a (sys.flow t x) + b ≠ ε) ∧
      (∃ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), dotProduct a (sys.flow t x) + b ≠ -ε)
  · obtain ⟨hpos, hneg⟩ := hN hx (j : ℝ) a b ε
    obtain ⟨hpos_fin, hpos_card⟩ := hpos hboth.1
    obtain ⟨hneg_fin, hneg_card⟩ := hneg hboth.2
    let S : Finset ℝ := hpos_fin.toFinset ∪ hneg_fin.toFinset
    have hS_card : S.card ≤ 2 * N := by
      have hpos_eq : hpos_fin.toFinset.card =
          ({t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) |
            dotProduct a (sys.flow t x) + b = ε} : Set ℝ).ncard :=
        (Set.ncard_eq_toFinset_card _ hpos_fin).symm
      have hneg_eq : hneg_fin.toFinset.card =
          ({t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) |
            dotProduct a (sys.flow t x) + b = -ε} : Set ℝ).ncard :=
        (Set.ncard_eq_toFinset_card _ hneg_fin).symm
      have hunion : S.card ≤ hpos_fin.toFinset.card + hneg_fin.toFinset.card :=
        Finset.card_union_le _ _
      omega
    have hS_cover : ∀ t ∈ Ioo (j : ℝ) ((j : ℝ) + 1),
        |dotProduct a (sys.flow t x) + b| = ε → t ∈ S := by
      intro t ht heq
      have ht_Icc : t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨ht.1.le, ht.2.le⟩
      rcases (abs_eq hε.1.le).mp heq with hpeq | hneq
      · exact Finset.mem_union_left _ (hpos_fin.mem_toFinset.mpr ⟨ht_Icc, hpeq⟩)
      · exact Finset.mem_union_right _ (hneg_fin.mem_toFinset.mpr ⟨ht_Icc, hneq⟩)
    exact integral_nbhd_le_of_finset_boundary sys hx hT_star
      (fun {t_entry} ht_entry {L} hL ↦ hexit_all hε.2.le ht_entry hab b hL)
      (2 * N) S hS_card huv hS_cover
  · have hzero : ∀ t ∈ Ioo (j : ℝ) ((j : ℝ) + 1),
        (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x) = 0 := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨ht.1.le, ht.2.le⟩
      have habs_eq : |dotProduct a (sys.flow t x) + b| = ε := by
        rw [not_and_or] at hboth
        rcases hboth with h1 | h2
        · push Not at h1
          rw [h1 t ht_Icc, abs_of_pos hε.1]
        · push Not at h2
          rw [h2 t ht_Icc, abs_neg, abs_of_pos hε.1]
      exact indicator_of_notMem (fun hmem ↦ by
        linarith [((mem_hyperplaneNbhd_iff sys.domain a b ε _).mp hmem).2]) _
    rw [intervalIntegral_eq_const_of_Ioo huv hzero, mul_zero]
    have hW_nonneg :
        0 ≤ ∫ t in (j : ℝ)..(j + 1 : ℝ),
          (singularSublevel sys.polyField sys.domain δ).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow t x) :=
      intervalIntegral.integral_nonneg huv fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hMT_nonneg : 0 ≤ ((2 * N + 1 : ℕ) : ℝ) * T_star := by positivity
    linarith

end UnitBlockSojourn

section MainResults

variable {n : ℕ}

/-- **Absence of sticking to affine hyperplanes**: for every conservative polynomial ODE system on
a compact invariant set $K \subset \mathbb{R}^n$ satisfying the standing assumptions, there exists
a measurable $\Phi$-invariant subset $X_0 \subseteq K$ of full measure ($\mu(X_0) = 1$) such that
for every $x \in X_0$ and every unit-normal affine hyperplane $H(a, b)$, the asymptotic upper
visit frequency to $U_\varepsilon(H)$ vanishes as $\varepsilon \downarrow 0$. -/
theorem main_nonsticking (sys : ConservativePolyODESystem n) :
    ∃ X₀ : Set (Fin n → ℝ),
      X₀ ⊆ sys.domain ∧
      MeasurableSet X₀ ∧
      sys.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (sys.flow t) X₀ X₀) ∧
      (∀ x ∈ X₀, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
          atTop) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, hstep0, _⟩ :=
    exists_fullMeasure_invariant_ergodicSet sys
  refine ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, fun x hx ↦ ?_⟩
  exact nonsticking_of_block_sojourn_bound sys (hX₀_sub hx) (hstep0 x hx)
    (fun a b hab δ hδ ↦ unit_block_sojourn_bound sys (hX₀_sub hx) a b hab hδ)

/-- **Euclidean `Metric.infDist` formulation of hyperplane nonsticking**: restates
`main_nonsticking` directly in terms of the Euclidean distance
$\mathrm{dist}_2(y, H) = \mathrm{infDist}(\mathrm{toLp}\ 2\ y, \mathrm{toLp}\ 2\ ''\ H(a, b))$
for any nonzero normal $a \ne 0$ and offset $b \in \mathbb{R}$. -/
theorem main_nonsticking_infDist (sys : ConservativePolyODESystem n) :
    ∃ X₀ : Set (Fin n → ℝ),
      X₀ ⊆ sys.domain ∧
      MeasurableSet X₀ ∧
      sys.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (sys.flow t) X₀ X₀) ∧
      (∀ x ∈ X₀, ∀ (a : Fin n → ℝ) (b : ℝ), a ≠ 0 →
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          {y ∈ sys.domain |
            Metric.infDist (WithLp.toLp 2 y)
              (WithLp.toLp 2 '' affineHyperplane a b) < ε}.indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow t x)) atTop) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, hnonstick⟩ := main_nonsticking sys
  refine ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, fun x hx a b ha ↦ ?_⟩
  have hsum_pos : 0 < ∑ i : Fin n, a i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    exact (sq_pos_of_ne_zero hi₀).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i₀))
  let c : ℝ := Real.sqrt (∑ i : Fin n, a i ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hsum_pos
  let a₀ : Fin n → ℝ := fun i ↦ c⁻¹ * a i
  let b₀ : ℝ := c⁻¹ * b
  have ha₀_unit : (∑ i : Fin n, a₀ i ^ 2) = 1 := by
    calc
      (∑ i : Fin n, (c⁻¹ * a i) ^ 2) = c⁻¹ ^ 2 * ∑ i : Fin n, a i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = c⁻¹ ^ 2 * c ^ 2 := by rw [Real.sq_sqrt hsum_pos.le]
      _ = 1 := by field_simp [hc_pos.ne']
  have hH_eq : affineHyperplane a b = affineHyperplane a₀ b₀ := by
    ext y
    simp only [mem_affineHyperplane_iff, a₀, b₀, dotProduct]
    have hmul : (∑ i : Fin n, c⁻¹ * a i * y i) + c⁻¹ * b =
        c⁻¹ * ((∑ i : Fin n, a i * y i) + b) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, mul_eq_zero]
    simp [hc_pos.ne']
  have hnbhd_eq : ∀ ε : ℝ,
      {y ∈ sys.domain |
        Metric.infDist (WithLp.toLp 2 y) (WithLp.toLp 2 '' affineHyperplane a b) < ε} =
        hyperplaneNbhd sys.domain a₀ b₀ ε := fun ε ↦ by
    rw [hH_eq, ← hyperplaneNbhd_eq_infDist sys.domain a₀ ha₀_unit b₀ ε]
  simpa only [hnbhd_eq] using hnonstick x hx a₀ b₀ ha₀_unit

private lemma continuous_affineRegressor_entry (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ) (i : Fin (n + 1)) :
    Continuous (fun t : ℝ ↦ affineRegressor (fun s ↦ sys.flow s x) t i) := by
  refine Fin.lastCases ?_ ?_ i
  · simp only [affineRegressor_last]
    exact continuous_const
  · intro k
    simp only [affineRegressor_castSucc]
    exact (continuous_apply k).comp (continuous_flow_time sys x)

/-- **Absence of sticking to affine hyperplanes and a priori affine IPE**: for every conservative
polynomial ODE system on a compact invariant set $K \subset \mathbb{R}^n$ satisfying the standing
assumptions, there exists a measurable $\Phi$-invariant full-measure set $X_0 \subseteq K$ on
which every trajectory both avoids sticking to every affine hyperplane and is affinely integrally
exciting (`IsAffinelyIntegrallyExciting`). -/
theorem main_nonsticking_and_affine_ipe (sys : ConservativePolyODESystem n) :
    ∃ X₀ : Set (Fin n → ℝ),
      X₀ ⊆ sys.domain ∧
      MeasurableSet X₀ ∧
      sys.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (sys.flow t) X₀ X₀) ∧
      (∀ x ∈ X₀, ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
        Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
          atTop) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ x ∈ X₀, IsAffinelyIntegrallyExciting (fun t ↦ sys.flow t x)) := by
  obtain ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, hnonstick⟩ := main_nonsticking sys
  refine ⟨X₀, hX₀_sub, hX₀_meas, hX₀_prob, hX₀_inv, hnonstick, fun x hx ↦ ?_⟩
  have hxK : x ∈ sys.domain := hX₀_sub hx
  have hbdd : ∃ R : ℝ, ∀ t : ℝ, ‖sys.flow t x‖ ≤ R := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp sys.isCompact_domain.isBounded
    exact ⟨R, fun t ↦ hR (sys.flow t x) (sys.mapsTo_flow t hxK)⟩
  have hint_outer : ∀ (i j : Fin (n + 1)) (T : ℝ), 0 ≤ T →
      IntervalIntegrable (fun t ↦ regressorOuterProd (fun s ↦ sys.flow s x) t i j)
        volume 0 T := by
    intro i j T _
    have hcont : Continuous (fun t : ℝ ↦ regressorOuterProd (fun s ↦ sys.flow s x) t i j) := by
      simp only [regressorOuterProd_apply]
      exact (continuous_affineRegressor_entry sys x i).mul
        (continuous_affineRegressor_entry sys x j)
    exact hcont.intervalIntegrable 0 T
  have hint_ind : ∀ (a : Fin n → ℝ) (b ε T : ℝ), 0 ≤ T →
      IntervalIntegrable
        (fun t ↦ {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ))
          (sys.flow t x)) volume 0 T :=
    fun a b ε T _ ↦ intervalIntegrable_ind_flow sys (measurableSet_abs_dot_lt a b ε) 0 T x
  have hint_sq : ∀ (a : Fin n → ℝ) (b T : ℝ), 0 ≤ T →
      IntervalIntegrable (fun t ↦ (dotProduct a (sys.flow t x) + b) ^ 2) volume 0 T := by
    intro a b T _
    have hcont : Continuous (fun t : ℝ ↦ (dotProduct a (sys.flow t x) + b) ^ 2) :=
      (((continuous_dotProduct_const a).comp (continuous_flow_time sys x)).add
        continuous_const).pow 2
    exact hcont.intervalIntegrable 0 T
  have hnonstick_unrestricted : ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
      Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
        atTop) (𝓝[>] 0) (𝓝 0) := by
    intro a b hab
    have heq_fun :
        (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
          atTop) =
        (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (hyperplaneNbhd sys.domain a b ε).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow t x)) atTop) := by
      ext ε
      congr 1
      ext T
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases hlt : |dotProduct a (sys.flow t x) + b| < ε
      · have hmem : sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε :=
          (mem_hyperplaneNbhd_iff sys.domain a b ε _).mpr ⟨sys.mapsTo_flow t hxK, hlt⟩
        rw [indicator_of_mem hlt, indicator_of_mem hmem]
      · have hnot : sys.flow t x ∉ hyperplaneNbhd sys.domain a b ε := fun hmem ↦
          hlt ((mem_hyperplaneNbhd_iff sys.domain a b ε _).mp hmem).2
        rw [indicator_of_notMem hlt, indicator_of_notMem hnot]
    rw [heq_fun]
    exact hnonstick x hx a b hab
  exact affine_ipe_of_nonsticking (fun t ↦ sys.flow t x) hbdd hint_outer hint_ind hint_sq
    hnonstick_unrestricted

end MainResults

end Papers.arxiv_2607_00091
