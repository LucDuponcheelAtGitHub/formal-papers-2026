module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2609_30173.CurvatureBounds

import Papers.arxiv_2609_30173.ElasticTopology
import Papers.arxiv_2609_30173.ExactPenalty

/-!
# Local Reach Growth (Lemma 3) and Well-Posedness of AC-OPF Feasibility Projection (Theorem 1)

Quadratic distance growth and local projection well-posedness for the lifted AC-OPF feasible set
`F` in `arXiv:2609.30173v2`, proved under standard Lean axioms:

1. **Cross-term bound and Lemma 3 (`lem:reach`)**: for any stationary point
   `ξ ∈ F ∩ closedBall xStar R₀` of the Euclidean feasibility projection of `xHat` and any
   competitor `ζ ∈ F ∩ closedBall xStar R₀`,
   `‖xHat - ξ‖^2 + (1 - ‖xHat - ξ‖ / δ) ‖ζ - ξ‖^2 ≤ ‖xHat - ζ‖^2`, proved in both
   arbitrary-`v̄` (`sharpReachScale`) and Assumption-1 per-unit (`vUpperMax ≤ 2`) forms
   (`reachScale`, full-admittance, and passive zero-shunt variants).
2. **Local projection operator and Theorem 1 (`thm:proj`)**: for every `xHat ∈ ball xStar (δ / 2)`,
   existence and uniqueness of a KKT stationary point `Π^{loc}_F(xHat)` in `F ∩ closedBall xStar R₀`
   within radius `δ`, coincidence with the global Euclidean projection `nearestPts`, membership in
   the connected component `connectedComponentIn grid.feasibleSet xStar`, explicit Lipschitz bound
   `(1 - s₀ / δ)⁻¹ ‖xHat₁ - xHat₂‖`, and strict factor-`2` bound when `xHat₁ ≠ xHat₂`.

## Main declarations

- `Papers.arxiv_2609_30173.ACOPFGrid.lemma3_reach_growth_of_curvature`,
  `lemma3_reach_growth_sharp`, `lemma3_reach_growth_fullAdmittance`, `lemma3_reach_growth`,
  `lemma3_reach_growth_zeroShunt`
- `Papers.arxiv_2609_30173.ACOPFGrid.localProj`, `localProj_spec`, `LocalProjWellPosed`,
  `localProjWellPosed_iff`, `thm1_projection_sharp`, `thm1_projection_fullAdmittance`,
  `thm1_projection`, `thm1_projection_zeroShunt`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{lem:reach}`, `\label{eq:cross}`: `lemma3_reach_growth_sharp`,
  `lemma3_reach_growth_fullAdmittance`, `lemma3_reach_growth`, `lemma3_reach_growth_zeroShunt`.
- `\label{thm:proj}` (`main.tex:1520-1575`): `localProj`, `localProj_spec`,
  `thm1_projection_sharp`, `thm1_projection_fullAdmittance`, `thm1_projection`,
  `thm1_projection_zeroShunt`.

## Formalization Notes

See `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`) regarding `vUpperMax ≤ 2`,
diagonal self-admittances `|Y_{ii}|` in Assumption 1 / Lemma 3 / Theorem 1, and `xHat₁ ≠ xHat₂`
for the strict `< 2` inequality in Theorem 1(iii).
-/

public section

namespace Papers.arxiv_2609_30173

open VariationalAnalysis
open scoped BigOperators Gradient InnerProductSpace

namespace ACOPFGrid

section ReachAndProjection
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-! ### 1. Cross-Term Bound and Quadratic Reach Growth (Lemma 3) -/

private theorem inner_stationary_sub_le_of_curvature
    {xHat ξ ζ : LiftedState n_b n_g n_ℓ} {σMin M_curv : ℝ}
    (hξ : ξ ∈ grid.feasibleSet) (hζ : ζ ∈ grid.feasibleSet)
    (hstat : grid.IsProjStationaryPoint xHat ξ)
    (hσ_pos : 0 < σMin) (hσ : σMin ≤ minSingularValue (grid.activeJacobian ξ))
    (hM_pos : 0 < M_curv)
    (hcurv : ∀ (lam : EqConIdx n_b n_ℓ → ℝ) (z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ),
      (∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) →
      |⟪ζ - ξ, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
          (ζ - ξ)⟫_ℝ| ≤
        M_curv * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖ζ - ξ‖ ^ 2) :
    ⟪xHat - ξ, ζ - ξ⟫_ℝ ≤ (‖xHat - ξ‖ * M_curv / (2 * σMin)) * ‖ζ - ξ‖ ^ 2 := by
  rcases (grid.isProjStationaryPoint_iff xHat ξ).mp hstat with ⟨_, lam, mu, hmu0, hcompl, hgrad⟩
  have hinner :
      ⟪xHat - ξ, ζ - ξ⟫_ℝ =
        (∑ j : EqConIdx n_b n_ℓ, lam j * ⟪∇ (grid.tildeG j) ξ, ζ - ξ⟫_ℝ) +
          (∑ k : IneqConIdx n_b n_g n_ℓ, mu k * ⟪∇ (grid.tildeH k) ξ, ζ - ξ⟫_ℝ) := by
    nth_rw 1 [hgrad]
    rw [inner_add_left, sum_inner, sum_inner]
    simp [inner_smul_left]
  have hIneq_nonpos :
      ∑ k : IneqConIdx n_b n_g n_ℓ, mu k * ⟪∇ (grid.tildeH k) ξ, ζ - ξ⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      grid.inner_gradient_tildeH_nonpos_of_compl hζ (hmu0 k) (hcompl k)
  choose z hz_seg hz_tay using fun j : EqConIdx n_b n_ℓ ↦
    grid.exists_taylor_tildeG_on_segment j ξ ζ
  have hξ_eq := (grid.mem_feasibleSet_iff.mp hξ).1
  have hζ_eq := (grid.mem_feasibleSet_iff.mp hζ).1
  have hgradG : ∀ j : EqConIdx n_b n_ℓ,
      ⟪∇ (grid.tildeG j) ξ, ζ - ξ⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪ζ - ξ, (grid.tildeGHessian j (z j)).toEuclideanLin (ζ - ξ)⟫_ℝ := by
    intro j
    have ht := hz_tay j
    rw [hξ_eq j, hζ_eq j, zero_add] at ht
    linarith
  have hEq_sum :
      (∑ j : EqConIdx n_b n_ℓ, lam j * ⟪∇ (grid.tildeG j) ξ, ζ - ξ⟫_ℝ) =
        -(1 / 2 : ℝ) *
          ⟪ζ - ξ,
            (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
              (ζ - ξ)⟫_ℝ := by
    simp_rw [hgradG]
    rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    ring
  have hz_box : ∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax :=
    fun j i ↦ (grid.voltage_bounds_on_segment hξ hζ (hz_seg j) i).2.2.1
  have hquad := hcurv lam z hz_box
  have hlam := (grid.projStationaryPoint_multiplier_bound hcompl hgrad hσ_pos hσ).1
  have hA_le :
      (∑ j : EqConIdx n_b n_ℓ, lam j * ⟪∇ (grid.tildeG j) ξ, ζ - ξ⟫_ℝ) ≤
        (1 / 2 : ℝ) * (M_curv * (‖xHat - ξ‖ / σMin) * ‖ζ - ξ‖ ^ 2) := by
    rw [hEq_sum]
    have hneg :
        -(1 / 2 : ℝ) *
            ⟪ζ - ξ,
              (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
                (ζ - ξ)⟫_ℝ ≤
          (1 / 2 : ℝ) *
            |⟪ζ - ξ,
              (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
                (ζ - ξ)⟫_ℝ| := by
      linarith [neg_le_abs
        ⟪ζ - ξ,
          (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin (ζ - ξ)⟫_ℝ]
    have hmul1 :
        M_curv * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖ζ - ξ‖ ^ 2 ≤
          M_curv * (‖xHat - ξ‖ / σMin) * ‖ζ - ξ‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam hM_pos.le) (sq_nonneg _)
    linarith [hquad]
  have hrhs :
      (1 / 2 : ℝ) * (M_curv * (‖xHat - ξ‖ / σMin) * ‖ζ - ξ‖ ^ 2) =
        (‖xHat - ξ‖ * M_curv / (2 * σMin)) * ‖ζ - ξ‖ ^ 2 := by
    ring
  linarith

/-- Generic quadratic reach-growth bound (`Lemma 3`, `eq:reach-growth`) for any curvature bound
`M_curv` holding on the segment `[ξ, ζ]`. -/
theorem lemma3_reach_growth_of_curvature
    {xStar xHat ξ ζ : LiftedState n_b n_g n_ℓ} {R₀ σMin M_curv : ℝ}
    (hAssump : grid.GeneralLICQAssumption xStar R₀ σMin M_curv)
    (hξ : ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hζ : ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hstat : grid.IsProjStationaryPoint xHat ξ)
    (hcurv : ∀ (lam : EqConIdx n_b n_ℓ → ℝ) (z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ),
      (∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) →
      |⟪ζ - ξ, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
          (ζ - ξ)⟫_ℝ| ≤
        M_curv * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖ζ - ξ‖ ^ 2) :
    ‖xHat - ξ‖ ^ 2 + (1 - ‖xHat - ξ‖ / (σMin / M_curv)) * ‖ζ - ξ‖ ^ 2 ≤ ‖xHat - ζ‖ ^ 2 := by
  have hcross := grid.inner_stationary_sub_le_of_curvature hξ.1 hζ.1 hstat
    hAssump.σMin_pos (hAssump.licq_bound ξ hξ) hAssump.M_pos hcurv
  have hexpand :
      ‖xHat - ζ‖ ^ 2 = ‖xHat - ξ‖ ^ 2 - 2 * ⟪xHat - ξ, ζ - ξ⟫_ℝ + ‖ζ - ξ‖ ^ 2 := by
    have hsub : xHat - ζ = (xHat - ξ) - (ζ - ξ) := by abel
    rw [hsub, norm_sub_sq_real]
  have hdelta : ‖xHat - ξ‖ / (σMin / M_curv) = 2 * (‖xHat - ξ‖ * M_curv / (2 * σMin)) := by
    field_simp [hAssump.σMin_pos.ne', hAssump.M_pos.ne']
  rw [hexpand, hdelta]
  linarith

/-- **Lemma 3 (arbitrary voltage and diagonal shunt version)**: local quadratic distance growth
around any projection stationary point using `sharpReachScale σMin`. -/
theorem lemma3_reach_growth_sharp
    {xStar xHat ξ ζ : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.GeneralLICQAssumption xStar R₀ σMin grid.sharpCurvatureBound)
    (hξ : ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hζ : ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hstat : grid.IsProjStationaryPoint xHat ξ) :
    ‖xHat - ξ‖ ^ 2 + (1 - ‖xHat - ξ‖ / grid.sharpReachScale σMin) * ‖ζ - ξ‖ ^ 2 ≤
      ‖xHat - ζ‖ ^ 2 := by
  simpa only [sharpReachScale_def] using
    grid.lemma3_reach_growth_of_curvature hAssump hξ hζ hstat
      (fun lam z hz ↦ grid.abs_inner_sum_tildeGHessian_le_sharpCurvatureBound lam hz (ζ - ξ))

/-- **Lemma 3 (per-unit voltage cap with arbitrary diagonal shunts)**: quadratic reach growth
under `vUpperMax ≤ 2` using the full row admittance sum `maxFullAdmittanceSum`. -/
theorem lemma3_reach_growth_fullAdmittance
    {xStar xHat ξ ζ : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hv2 : grid.vUpperMax ≤ 2)
    (hAssump :
      grid.GeneralLICQAssumption xStar R₀ σMin (grid.kappaFactor * grid.maxFullAdmittanceSum))
    (hξ : ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hζ : ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hstat : grid.IsProjStationaryPoint xHat ξ) :
    ‖xHat - ξ‖ ^ 2 +
        (1 - ‖xHat - ξ‖ / (σMin / (grid.kappaFactor * grid.maxFullAdmittanceSum))) * ‖ζ - ξ‖ ^ 2 ≤
      ‖xHat - ζ‖ ^ 2 := by
  exact grid.lemma3_reach_growth_of_curvature hAssump hξ hζ hstat
    (fun lam z hz ↦ grid.abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance hv2 lam hz (ζ - ξ))

/-- **Lemma 3 (`lem:reach`, exact Assumption-1 constant)**: local quadratic reach growth
`‖xHat - ξ‖^2 + (1 - ‖xHat - ξ‖ / δ) ‖ζ - ξ‖^2 ≤ ‖xHat - ζ‖^2` with `δ = reachScale σMin`, under
`MainAssumption`, per-unit voltage bound `vUpperMax ≤ 2`, and off-diagonal shunt dominance. -/
theorem lemma3_reach_growth
    {xStar xHat ξ ζ : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.MainAssumption xStar R₀ σMin)
    (hv2 : grid.vUpperMax ≤ 2)
    (hdiag : ∀ i : Fin (n_b + 1),
      grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k)
    (hξ : ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hζ : ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hstat : grid.IsProjStationaryPoint xHat ξ) :
    ‖xHat - ξ‖ ^ 2 + (1 - ‖xHat - ξ‖ / grid.reachScale σMin) * ‖ζ - ξ‖ ^ 2 ≤
      ‖xHat - ζ‖ ^ 2 := by
  simpa only [reachScale_def] using
    grid.lemma3_reach_growth_of_curvature hAssump.toGeneralLICQAssumption hξ hζ hstat
      (fun lam z hz ↦ grid.abs_inner_sum_tildeGHessian_le_curvatureBound hv2 hdiag lam hz (ζ - ξ))

/-- **Lemma 3 (passive zero-shunt grid)**: specialization of `lemma3_reach_growth` when every
diagonal admittance equals `-∑_{k ≠ i} Y_{ik}`. -/
theorem lemma3_reach_growth_zeroShunt
    {xStar xHat ξ ζ : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.MainAssumption xStar R₀ σMin)
    (hv2 : grid.vUpperMax ≤ 2)
    (hshunt : ∀ i : Fin (n_b + 1),
      grid.G i i = -∑ k ∈ Finset.univ.erase i, grid.G i k ∧
        grid.B i i = -∑ k ∈ Finset.univ.erase i, grid.B i k)
    (hξ : ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hζ : ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀)
    (hstat : grid.IsProjStationaryPoint xHat ξ) :
    ‖xHat - ξ‖ ^ 2 + (1 - ‖xHat - ξ‖ / grid.reachScale σMin) * ‖ζ - ξ‖ ^ 2 ≤
      ‖xHat - ζ‖ ^ 2 := by
  exact grid.lemma3_reach_growth hAssump hv2
    (fun i ↦ grid.admittanceMag_self_le_of_zero_shunt (hshunt i).1 (hshunt i).2)
    hξ hζ hstat

/-! ### 2. Local Projection Operator and Theorem 1 (`thm:proj`) -/

/-- Local stationary feasibility projection `Π^{loc}_F(xHat)` selecting the unique KKT stationary
point in `F ∩ closedBall xStar R₀` within open distance `δ` of `xHat`, when it exists. -/
noncomputable def localProj (xStar : LiftedState n_b n_g n_ℓ) (R₀ δ : ℝ)
    (xHat : LiftedState n_b n_g n_ℓ) : LiftedState n_b n_g n_ℓ := by
  classical
  exact if h : ∃! ξ : LiftedState n_b n_g n_ℓ,
      ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ
    then Classical.choose h.exists
    else xStar

/-- Characterization of `ACOPFGrid.localProj`: whenever a unique KKT stationary point exists in
`F ∩ closedBall xStar R₀` within distance `δ` of `xHat`, `localProj` returns that point. -/
theorem localProj_spec {xStar xHat : LiftedState n_b n_g n_ℓ} {R₀ δ : ℝ}
    (hu : ∃! ξ : LiftedState n_b n_g n_ℓ,
      ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ) :
    let ξ := grid.localProj xStar R₀ δ xHat
    (ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
      ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ) ∧
      ∀ η : LiftedState n_b n_g n_ℓ,
        (η ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
          ‖xHat - η‖ < δ ∧ grid.IsProjStationaryPoint xHat η) → η = ξ := by
  classical
  have hdef : grid.localProj xStar R₀ δ xHat = Classical.choose hu.exists := by
    unfold localProj
    split_ifs
    rfl
  rw [hdef]
  exact ⟨Classical.choose_spec hu.exists, fun η hη ↦ hu.unique hη (Classical.choose_spec hu.exists)⟩

/-- Well-posedness predicate for Theorem 1 (`thm:proj`): on `Metric.ball xStar (δ / 2)`, every
`xHat` admits a unique KKT projection stationary point in `F ∩ closedBall xStar R₀` within distance
`δ`, coinciding with the global Euclidean projection `nearestPts`, lying in the connected component
of `xStar` in `F`, and satisfying the explicit Lipschitz bound `(1 - s₀ / δ)⁻¹ < 2`. -/
def LocalProjWellPosed (xStar : LiftedState n_b n_g n_ℓ) (R₀ δ : ℝ) : Prop :=
  (∀ xHat ∈ Metric.ball xStar (δ / 2),
    ∃! ξ : LiftedState n_b n_g n_ℓ,
      ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ) ∧
  (∀ xHat ∈ Metric.ball xStar (δ / 2),
    nearestPts grid.feasibleSet xHat = {grid.localProj xStar R₀ δ xHat}) ∧
  (∀ xHat ∈ Metric.ball xStar (δ / 2),
    grid.localProj xStar R₀ δ xHat ∈ connectedComponentIn grid.feasibleSet xStar) ∧
  (∀ xHat₁ ∈ Metric.ball xStar (δ / 2), ∀ xHat₂ ∈ Metric.ball xStar (δ / 2),
    let s₀ := max (Metric.infDist xHat₁ grid.feasibleSet)
      (Metric.infDist xHat₂ grid.feasibleSet)
    s₀ < δ / 2 ∧
      (1 - s₀ / δ)⁻¹ < 2 ∧
      ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ ≤
        (1 - s₀ / δ)⁻¹ * ‖xHat₁ - xHat₂‖ ∧
      (xHat₁ ≠ xHat₂ →
        ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ <
          2 * ‖xHat₁ - xHat₂‖))

/-- Definitional equivalence unfolding `LocalProjWellPosed`. -/
theorem localProjWellPosed_iff (xStar : LiftedState n_b n_g n_ℓ) (R₀ δ : ℝ) :
    grid.LocalProjWellPosed xStar R₀ δ ↔
      (∀ xHat ∈ Metric.ball xStar (δ / 2),
        ∃! ξ : LiftedState n_b n_g n_ℓ,
          ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
            ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ) ∧
      (∀ xHat ∈ Metric.ball xStar (δ / 2),
        nearestPts grid.feasibleSet xHat = {grid.localProj xStar R₀ δ xHat}) ∧
      (∀ xHat ∈ Metric.ball xStar (δ / 2),
        grid.localProj xStar R₀ δ xHat ∈ connectedComponentIn grid.feasibleSet xStar) ∧
      (∀ xHat₁ ∈ Metric.ball xStar (δ / 2), ∀ xHat₂ ∈ Metric.ball xStar (δ / 2),
        let s₀ := max (Metric.infDist xHat₁ grid.feasibleSet)
          (Metric.infDist xHat₂ grid.feasibleSet)
        s₀ < δ / 2 ∧
          (1 - s₀ / δ)⁻¹ < 2 ∧
          ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ ≤
            (1 - s₀ / δ)⁻¹ * ‖xHat₁ - xHat₂‖ ∧
          (xHat₁ ≠ xHat₂ →
            ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ <
              2 * ‖xHat₁ - xHat₂‖)) := by rfl

private theorem isProjStationaryPoint_self {x : LiftedState n_b n_g n_ℓ}
    (hx : x ∈ grid.feasibleSet) : grid.IsProjStationaryPoint x x := by
  rw [grid.isProjStationaryPoint_iff]
  refine ⟨hx, 0, 0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
  simp

private theorem localProj_self {xStar : LiftedState n_b n_g n_ℓ} {R₀ δ : ℝ}
    (hxStar : xStar ∈ grid.feasibleSet) (hR₀ : 0 ≤ R₀) (hδ : 0 < δ)
    (hu : ∃! ξ : LiftedState n_b n_g n_ℓ,
      ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xStar - ξ‖ < δ ∧ grid.IsProjStationaryPoint xStar ξ) :
    grid.localProj xStar R₀ δ xStar = xStar := by
  have hself :
      xStar ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xStar - xStar‖ < δ ∧ grid.IsProjStationaryPoint xStar xStar := by
    refine ⟨⟨hxStar, Metric.mem_closedBall_self hR₀⟩, ?_, grid.isProjStationaryPoint_self hxStar⟩
    simpa using hδ
  exact ((grid.localProj_spec hu).2 xStar hself).symm

private theorem thm1_projection_of_curvature
    {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin M_curv : ℝ}
    (hAssump : grid.GeneralLICQAssumption xStar R₀ σMin M_curv)
    (hcurv : ∀ ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      ∀ ζ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀,
      ∀ (lam : EqConIdx n_b n_ℓ → ℝ) (z : EqConIdx n_b n_ℓ → LiftedState n_b n_g n_ℓ),
        (∀ j : EqConIdx n_b n_ℓ, ∀ i : Fin (n_b + 1), |z j (.v i)| ≤ grid.vUpperMax) →
        |⟪ζ - ξ, (∑ j : EqConIdx n_b n_ℓ, lam j • grid.tildeGHessian j (z j)).toEuclideanLin
            (ζ - ξ)⟫_ℝ| ≤
          M_curv * Real.sqrt (∑ j : EqConIdx n_b n_ℓ, lam j ^ 2) * ‖ζ - ξ‖ ^ 2) :
    grid.LocalProjWellPosed xStar R₀ (σMin / M_curv) := by
  let δ := σMin / M_curv
  have hδ_pos : 0 < δ := div_pos hAssump.σMin_pos hAssump.M_pos
  have hmem_global : ∀ {xHat y : LiftedState n_b n_g n_ℓ},
      xHat ∈ Metric.ball xStar (δ / 2) → y ∈ nearestPts grid.feasibleSet xHat →
      y ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
        ‖xHat - y‖ < δ / 2 ∧ grid.IsProjStationaryPoint xHat y := by
    intro xHat y hxHat hy
    rcases mem_nearestPts_iff.mp hy with ⟨hyF, hyDist⟩
    have hxHat_lt : dist xHat xStar < δ / 2 := Metric.mem_ball.mp hxHat
    have hxy_le : dist xHat y ≤ dist xHat xStar := hyDist xStar hAssump.xStar_feasible
    have hxy_lt : ‖xHat - y‖ < δ / 2 := by
      simpa only [dist_eq_norm] using hxy_le.trans_lt hxHat_lt
    have hyStar_lt : dist y xStar < δ := by
      have htri := dist_triangle y xHat xStar
      rw [dist_comm y xHat] at htri
      linarith
    have hy_in_FR₀ : y ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ :=
      ⟨hyF, Metric.mem_closedBall.mpr (hyStar_lt.le.trans hAssump.delta_le_R₀)⟩
    have hy_stat : grid.IsProjStationaryPoint xHat y :=
      grid.isProjStationaryPoint_of_mem_nearestPts hy
        (hAssump.σMin_pos.trans_le (hAssump.licq_bound y hy_in_FR₀))
    exact ⟨hy_in_FR₀, hxy_lt, hy_stat⟩
  have huniq : ∀ xHat ∈ Metric.ball xStar (δ / 2),
      ∃! ξ : LiftedState n_b n_g n_ℓ,
        ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
          ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ := by
    intro xHat hxHat
    obtain ⟨barXi, hbarXi⟩ := nonempty_nearestPts_of_isClosed
      ⟨xStar, hAssump.xStar_feasible⟩ grid.isClosed_feasibleSet xHat
    obtain ⟨hbar_in, hbar_lt, hbar_stat⟩ := hmem_global hxHat hbarXi
    refine ⟨barXi, ⟨hbar_in, by linarith, hbar_stat⟩, ?_⟩
    rintro ξ ⟨hξ_in, hξ_lt, hξ_stat⟩
    have hreach := grid.lemma3_reach_growth_of_curvature hAssump hξ_in hbar_in hξ_stat
      (hcurv ξ hξ_in barXi hbar_in)
    have hnear_le : ‖xHat - barXi‖ ≤ ‖xHat - ξ‖ := by
      simpa only [dist_eq_norm] using (mem_nearestPts_iff.mp hbarXi).2 ξ hξ_in.1
    have hsq_le : ‖xHat - barXi‖ ^ 2 ≤ ‖xHat - ξ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnear_le 2
    have hpos_coef : 0 < 1 - ‖xHat - ξ‖ / δ := by
      rw [sub_pos, div_lt_one hδ_pos]
      exact hξ_lt
    have hprod_nonpos : (1 - ‖xHat - ξ‖ / δ) * ‖barXi - ξ‖ ^ 2 ≤ 0 := by
      dsimp only [δ] at hreach ⊢
      linarith
    have hnorm_sq_nonpos : ‖barXi - ξ‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod_nonpos hpos_coef
    have hnorm0 : ‖barXi - ξ‖ = 0 := by nlinarith [sq_nonneg ‖barXi - ξ‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hglobal : ∀ xHat ∈ Metric.ball xStar (δ / 2),
      nearestPts grid.feasibleSet xHat = {grid.localProj xStar R₀ δ xHat} := by
    intro xHat hxHat
    obtain ⟨barXi, hbarXi⟩ := nonempty_nearestPts_of_isClosed
      ⟨xStar, hAssump.xStar_feasible⟩ grid.isClosed_feasibleSet xHat
    have hspec := grid.localProj_spec (huniq xHat hxHat)
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨hy_in, hy_lt, hy_stat⟩ := hmem_global hxHat hy
      exact hspec.2 y ⟨hy_in, by linarith, hy_stat⟩
    · rintro rfl
      obtain ⟨hbar_in, hbar_lt, hbar_stat⟩ := hmem_global hxHat hbarXi
      have heq : barXi = grid.localProj xStar R₀ δ xHat :=
        hspec.2 barXi ⟨hbar_in, by linarith, hbar_stat⟩
      rwa [← heq]
  have hmem_near : ∀ {xHat : LiftedState n_b n_g n_ℓ},
      xHat ∈ Metric.ball xStar (δ / 2) →
      grid.localProj xStar R₀ δ xHat ∈ nearestPts grid.feasibleSet xHat := by
    intro xHat hxHat
    rw [hglobal xHat hxHat]
    exact Set.mem_singleton _
  have hlipschitz :
      ∀ xHat₁ ∈ Metric.ball xStar (δ / 2), ∀ xHat₂ ∈ Metric.ball xStar (δ / 2),
        let s₀ := max (Metric.infDist xHat₁ grid.feasibleSet)
          (Metric.infDist xHat₂ grid.feasibleSet)
        s₀ < δ / 2 ∧
          (1 - s₀ / δ)⁻¹ < 2 ∧
          ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ ≤
            (1 - s₀ / δ)⁻¹ * ‖xHat₁ - xHat₂‖ ∧
          (xHat₁ ≠ xHat₂ →
            ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ <
              2 * ‖xHat₁ - xHat₂‖) := by
    intro xHat₁ hx₁ xHat₂ hx₂
    let ξ₁ := grid.localProj xStar R₀ δ xHat₁
    let ξ₂ := grid.localProj xStar R₀ δ xHat₂
    let s₀ := max (Metric.infDist xHat₁ grid.feasibleSet) (Metric.infDist xHat₂ grid.feasibleSet)
    have hnear₁ := hmem_near hx₁
    have hnear₂ := hmem_near hx₂
    have hspec₁ := (grid.localProj_spec (huniq xHat₁ hx₁)).1
    have hspec₂ := (grid.localProj_spec (huniq xHat₂ hx₂)).1
    have hd₁ : ‖xHat₁ - ξ₁‖ = Metric.infDist xHat₁ grid.feasibleSet := by
      simpa only [dist_eq_norm] using (mem_nearestPts_iff_dist_eq_infDist.mp hnear₁).2
    have hd₂ : ‖xHat₂ - ξ₂‖ = Metric.infDist xHat₂ grid.feasibleSet := by
      simpa only [dist_eq_norm] using (mem_nearestPts_iff_dist_eq_infDist.mp hnear₂).2
    have hd₁_lt : ‖xHat₁ - ξ₁‖ < δ / 2 := (hmem_global hx₁ hnear₁).2.1
    have hd₂_lt : ‖xHat₂ - ξ₂‖ < δ / 2 := (hmem_global hx₂ hnear₂).2.1
    have hs₀_nonneg : 0 ≤ s₀ :=
      (norm_nonneg (xHat₁ - ξ₁)).trans (by rw [hd₁]; exact le_max_left _ _)
    have hs₀_lt : s₀ < δ / 2 := by
      dsimp only [s₀]
      rw [← hd₁, ← hd₂]
      exact max_lt hd₁_lt hd₂_lt
    have hs₀_div_lt : s₀ / δ < 1 / 2 := by
      rw [div_lt_div_iff₀ hδ_pos zero_lt_two]
      linarith
    have hcoef_gt_half : (1 / 2 : ℝ) < 1 - s₀ / δ := by linarith
    have hcoef_pos : 0 < 1 - s₀ / δ := by linarith
    have hinv_lt_two : (1 - s₀ / δ)⁻¹ < 2 := by
      simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 / 2) hcoef_gt_half
    have hcross₁ : ⟪xHat₁ - ξ₁, ξ₂ - ξ₁⟫_ℝ ≤ (s₀ / (2 * δ)) * ‖ξ₁ - ξ₂‖ ^ 2 := by
      have h1 := grid.inner_stationary_sub_le_of_curvature hspec₁.1.1 hspec₂.1.1 hspec₁.2.2
        hAssump.σMin_pos (hAssump.licq_bound ξ₁ hspec₁.1) hAssump.M_pos
        (hcurv ξ₁ hspec₁.1 ξ₂ hspec₂.1)
      have hs1 : ‖xHat₁ - ξ₁‖ ≤ s₀ := by rw [hd₁]; exact le_max_left _ _
      have hdelta1 : ‖xHat₁ - ξ₁‖ * M_curv / (2 * σMin) ≤ s₀ / (2 * δ) := by
        have heq : ‖xHat₁ - ξ₁‖ * M_curv / (2 * σMin) = ‖xHat₁ - ξ₁‖ / (2 * δ) := by
          dsimp only [δ]; field_simp [hAssump.σMin_pos.ne', hAssump.M_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right hs1 (by positivity)
      have hnorm_symm : ‖ξ₂ - ξ₁‖ ^ 2 = ‖ξ₁ - ξ₂‖ ^ 2 := by rw [norm_sub_rev]
      rw [hnorm_symm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hdelta1 (sq_nonneg _))
    have hcross₂ : ⟪xHat₂ - ξ₂, ξ₁ - ξ₂⟫_ℝ ≤ (s₀ / (2 * δ)) * ‖ξ₁ - ξ₂‖ ^ 2 := by
      have h2 := grid.inner_stationary_sub_le_of_curvature hspec₂.1.1 hspec₁.1.1 hspec₂.2.2
        hAssump.σMin_pos (hAssump.licq_bound ξ₂ hspec₂.1) hAssump.M_pos
        (hcurv ξ₂ hspec₂.1 ξ₁ hspec₁.1)
      have hs2 : ‖xHat₂ - ξ₂‖ ≤ s₀ := by rw [hd₂]; exact le_max_right _ _
      have hdelta2 : ‖xHat₂ - ξ₂‖ * M_curv / (2 * σMin) ≤ s₀ / (2 * δ) := by
        have heq : ‖xHat₂ - ξ₂‖ * M_curv / (2 * σMin) = ‖xHat₂ - ξ₂‖ / (2 * δ) := by
          dsimp only [δ]; field_simp [hAssump.σMin_pos.ne', hAssump.M_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right hs2 (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right hdelta2 (sq_nonneg _))
    have hsum_inner :
        ⟪xHat₁ - ξ₁, ξ₂ - ξ₁⟫_ℝ + ⟪xHat₂ - ξ₂, ξ₁ - ξ₂⟫_ℝ =
          ‖ξ₁ - ξ₂‖ ^ 2 - ⟪xHat₁ - xHat₂, ξ₁ - ξ₂⟫_ℝ := by
      have hid : ⟪xHat₁ - ξ₁, ξ₂ - ξ₁⟫_ℝ = ⟪ξ₁ - xHat₁, ξ₁ - ξ₂⟫_ℝ := by
        rw [← inner_neg_neg, neg_sub, neg_sub]
      rw [hid, ← inner_add_left, ← real_inner_self_eq_norm_sq, ← inner_sub_left]
      congr 1
      abel
    have hsq_bound : (1 - s₀ / δ) * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ‖xHat₁ - xHat₂‖ * ‖ξ₁ - ξ₂‖ := by
      have hcs : ⟪xHat₁ - xHat₂, ξ₁ - ξ₂⟫_ℝ ≤ ‖xHat₁ - xHat₂‖ * ‖ξ₁ - ξ₂‖ :=
        real_inner_le_norm _ _
      have htwo :
          s₀ / (2 * δ) * ‖ξ₁ - ξ₂‖ ^ 2 + s₀ / (2 * δ) * ‖ξ₁ - ξ₂‖ ^ 2 =
            (s₀ / δ) * ‖ξ₁ - ξ₂‖ ^ 2 := by
        field_simp [hδ_pos.ne']
        ring
      have hone : (1 - s₀ / δ) * ‖ξ₁ - ξ₂‖ ^ 2 = ‖ξ₁ - ξ₂‖ ^ 2 - (s₀ / δ) * ‖ξ₁ - ξ₂‖ ^ 2 := by
        ring
      linarith [hcross₁, hcross₂, hsum_inner, hcs, htwo, hone]
    have hlin_bound : (1 - s₀ / δ) * ‖ξ₁ - ξ₂‖ ≤ ‖xHat₁ - xHat₂‖ := by
      by_cases hzero : ‖ξ₁ - ξ₂‖ = 0
      · rw [hzero, mul_zero]; exact norm_nonneg _
      · have hpos : 0 < ‖ξ₁ - ξ₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
        have hmul : ((1 - s₀ / δ) * ‖ξ₁ - ξ₂‖) * ‖ξ₁ - ξ₂‖ ≤ ‖xHat₁ - xHat₂‖ * ‖ξ₁ - ξ₂‖ := by
          linarith [show ((1 - s₀ / δ) * ‖ξ₁ - ξ₂‖) * ‖ξ₁ - ξ₂‖ =
            (1 - s₀ / δ) * ‖ξ₁ - ξ₂‖ ^ 2 by ring]
        exact le_of_mul_le_mul_right hmul hpos
    have hlip : ‖ξ₁ - ξ₂‖ ≤ (1 - s₀ / δ)⁻¹ * ‖xHat₁ - xHat₂‖ := by
      have := mul_le_mul_of_nonneg_left hlin_bound (inv_nonneg.mpr hcoef_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcoef_pos.ne', one_mul] at this
    refine ⟨hs₀_lt, hinv_lt_two, hlip, fun hne ↦ ?_⟩
    have hnorm_pos : 0 < ‖xHat₁ - xHat₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact hlip.trans_lt (mul_lt_mul_of_pos_right hinv_lt_two hnorm_pos)
  have hcomp : ∀ xHat ∈ Metric.ball xStar (δ / 2),
      grid.localProj xStar R₀ δ xHat ∈ connectedComponentIn grid.feasibleSet xStar := by
    have hcont : ContinuousOn (grid.localProj xStar R₀ δ) (Metric.ball xStar (δ / 2)) := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε / 2, half_pos hε, fun y hy hxy ↦ ?_⟩
      obtain ⟨_, hinv, hlip, _⟩ := hlipschitz y hy x hx
      rw [dist_eq_norm] at hxy ⊢
      have h2 : ‖grid.localProj xStar R₀ δ y - grid.localProj xStar R₀ δ x‖ ≤ 2 * ‖y - x‖ :=
        hlip.trans (mul_le_mul_of_nonneg_right hinv.le (norm_nonneg _))
      linarith
    have hball_pre : IsPreconnected (Metric.ball xStar (δ / 2)) :=
      (convex_ball xStar (δ / 2)).isPreconnected
    have himg_pre : IsPreconnected (grid.localProj xStar R₀ δ '' Metric.ball xStar (δ / 2)) :=
      IsPreconnected.image hball_pre _ hcont
    have hxStar_mem : xStar ∈ Metric.ball xStar (δ / 2) := Metric.mem_ball_self (half_pos hδ_pos)
    have hself_eq : grid.localProj xStar R₀ δ xStar = xStar :=
      grid.localProj_self hAssump.xStar_feasible hAssump.R₀_pos.le hδ_pos (huniq xStar hxStar_mem)
    have himg_xStar : xStar ∈ grid.localProj xStar R₀ δ '' Metric.ball xStar (δ / 2) :=
      ⟨xStar, hxStar_mem, hself_eq⟩
    have himg_sub : grid.localProj xStar R₀ δ '' Metric.ball xStar (δ / 2) ⊆ grid.feasibleSet := by
      rintro y ⟨xHat, hxHat, rfl⟩
      exact (grid.localProj_spec (huniq xHat hxHat)).1.1.1
    have hsub := himg_pre.subset_connectedComponentIn himg_xStar himg_sub
    intro xHat hxHat
    exact hsub ⟨xHat, hxHat, rfl⟩
  exact ⟨huniq, hglobal, hcomp, hlipschitz⟩

/-- **Theorem 1 (arbitrary voltage and diagonal shunt version)**: local well-posedness of
Euclidean feasibility projection with `δ = sharpReachScale σMin`. -/
theorem thm1_projection_sharp
    {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.GeneralLICQAssumption xStar R₀ σMin grid.sharpCurvatureBound) :
    grid.LocalProjWellPosed xStar R₀ (grid.sharpReachScale σMin) := by
  simpa only [sharpReachScale_def] using
    grid.thm1_projection_of_curvature hAssump
      (fun ξ _ ζ _ lam z hz ↦
        grid.abs_inner_sum_tildeGHessian_le_sharpCurvatureBound lam hz (ζ - ξ))

/-- **Theorem 1 (per-unit voltage cap with arbitrary diagonal shunts)**: local well-posedness
of Euclidean feasibility projection under `vUpperMax ≤ 2` and `kappaFactor * maxFullAdmittanceSum`.
-/
theorem thm1_projection_fullAdmittance
    {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hv2 : grid.vUpperMax ≤ 2)
    (hAssump :
      grid.GeneralLICQAssumption xStar R₀ σMin (grid.kappaFactor * grid.maxFullAdmittanceSum)) :
    grid.LocalProjWellPosed xStar R₀ (σMin / (grid.kappaFactor * grid.maxFullAdmittanceSum)) := by
  exact grid.thm1_projection_of_curvature hAssump
    (fun ξ _ ζ _ lam z hz ↦
      grid.abs_inner_sum_tildeGHessian_le_kappa_fullAdmittance hv2 lam hz (ζ - ξ))

/-- **Theorem 1 (passive zero-shunt grid, bundled form)**: specialization of
`thm1_projection_of_curvature` to `reachScale σMin` under `vUpperMax ≤ 2` and passive zero-shunt
cancellation `Y_{ii} = -∑_{k ≠ i} Y_{ik}`. -/
theorem thm1_projection_zeroShunt
    {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.MainAssumption xStar R₀ σMin)
    (hv2 : grid.vUpperMax ≤ 2)
    (hshunt : ∀ i : Fin (n_b + 1),
      grid.G i i = -∑ k ∈ Finset.univ.erase i, grid.G i k ∧
        grid.B i i = -∑ k ∈ Finset.univ.erase i, grid.B i k) :
    grid.LocalProjWellPosed xStar R₀ (grid.reachScale σMin) := by
  simpa only [reachScale_def] using
    grid.thm1_projection_of_curvature hAssump.toGeneralLICQAssumption
      (fun ξ _ ζ _ lam z hz ↦
        grid.abs_inner_sum_tildeGHessian_le_curvatureBound hv2
          (fun i ↦ grid.admittanceMag_self_le_of_zero_shunt (hshunt i).1 (hshunt i).2)
          lam hz (ζ - ξ))

/-- **Theorem 1 (`thm:proj`, exact Assumption-1 constant)**: for `δ = reachScale σMin` under
`MainAssumption`, `vUpperMax ≤ 2`, and off-diagonal shunt dominance, every
`xHat ∈ ball xStar (δ / 2)` admits a unique KKT stationary projection coinciding with the global
Euclidean projection `nearestPts`, lying in the connected component `B_{x^*}`, and satisfying the
explicit Lipschitz bound `(1 - s₀ / δ)⁻¹ < 2`. -/
theorem thm1_projection
    {xStar : LiftedState n_b n_g n_ℓ} {R₀ σMin : ℝ}
    (hAssump : grid.MainAssumption xStar R₀ σMin)
    (hv2 : grid.vUpperMax ≤ 2)
    (hdiag : ∀ i : Fin (n_b + 1),
      grid.admittanceMag i i ≤ ∑ k ∈ Finset.univ.erase i, grid.admittanceMag i k) :
    let δ := grid.reachScale σMin
    (∀ xHat ∈ Metric.ball xStar (δ / 2),
      ∃! ξ : LiftedState n_b n_g n_ℓ,
        ξ ∈ grid.feasibleSet ∩ Metric.closedBall xStar R₀ ∧
          ‖xHat - ξ‖ < δ ∧ grid.IsProjStationaryPoint xHat ξ) ∧
    (∀ xHat ∈ Metric.ball xStar (δ / 2),
      nearestPts grid.feasibleSet xHat = {grid.localProj xStar R₀ δ xHat}) ∧
    (∀ xHat ∈ Metric.ball xStar (δ / 2),
      grid.localProj xStar R₀ δ xHat ∈ connectedComponentIn grid.feasibleSet xStar) ∧
    (∀ xHat₁ ∈ Metric.ball xStar (δ / 2), ∀ xHat₂ ∈ Metric.ball xStar (δ / 2),
      let s₀ := max (Metric.infDist xHat₁ grid.feasibleSet)
        (Metric.infDist xHat₂ grid.feasibleSet)
      s₀ < δ / 2 ∧
        (1 - s₀ / δ)⁻¹ < 2 ∧
        ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ ≤
          (1 - s₀ / δ)⁻¹ * ‖xHat₁ - xHat₂‖ ∧
        (xHat₁ ≠ xHat₂ →
          ‖grid.localProj xStar R₀ δ xHat₁ - grid.localProj xStar R₀ δ xHat₂‖ <
            2 * ‖xHat₁ - xHat₂‖)) := by
  simpa only [reachScale_def, localProjWellPosed_iff] using
    grid.thm1_projection_of_curvature hAssump.toGeneralLICQAssumption
      (fun ξ _ ζ _ lam z hz ↦
        grid.abs_inner_sum_tildeGHessian_le_curvatureBound hv2 hdiag lam hz (ζ - ξ))

end ReachAndProjection

end ACOPFGrid

end Papers.arxiv_2609_30173
