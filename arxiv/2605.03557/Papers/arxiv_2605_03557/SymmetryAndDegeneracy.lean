module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarNormalForm.Basic
public import PaperLib.Analysis.ODE.PlanarNormalForm.Symmetry
public import Papers.arxiv_2605_03557.Equilibria

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Parameter/Phase-Space Symmetries, Canonical Wedges, and Normal-Form Degeneracies

Formalization under standard Lean axioms of Section 2.1 (lines 174–196)
and Section 2.2 (lines 198–228) of `arXiv:2605.03557v1` (`main-new.tex` in
`arXiv:2605.03557`):

1. **Isotropic rescaling (Eq. (7), lines 177–187)**: `vectorField_rescale`, polar
   representation `polar_param_representation`, constant-radius normalization
   `exists_rescale_norm_sq_eq`, trajectory/global-solution equivalences, and scaling of
   `IsEquilibrium`, `jacobian`, `lambdaTr0`, and `muParam`.
2. **Discrete space-time negation (lines 190, 196)**: `(α, β, x, y, t) ↦ (-α, -β, -x, -y, -t)`
   invariance, reversed-time trajectory equivalence, Hurwitz sink-to-source instability reversal,
   and negation of `ODE.firstLyapunovGH` and `ODE.firstLyapunovKuznetsov`.
3. **Coordinate/parameter swap conjugacy (line 193)**: `(α, β, x, y, γ) ↦ (β, α, y, x, -γ)`
   conjugacy `prodComm_vectorField` and forward-time equivalences for trajectories, periodic
   orbits, stability, equilibria, `jacobian`, `lambdaTr0`, and `muParam`.
4. **Canonical parameter wedges (line 195)**: `kleinOrbit`, `paramSymmetryOrbit`, non-strict
   mutualistic/mixed reductions, and `|α| ≠ |β|` characterizations of strict wedges.
5. **Degeneracies of the normal form (Section 2.2, lines 198–228)**: skew-product decoupling at
   `α * β = 0`; reversing symmetry Eq. (8) (`β = -α`, `gam = 0`) via
   `antiDiagReflect` with resonant saddles, off-line attractor/repellor pairs, neutrally stable
   periodic orbits, and local `C¹` 1-parameter families; diagonal swap symmetry
   Eq. (9) (`β = α`, `gam = 0`) with flow-invariant `x = y` and
   `scalarSaddleNodeField` reduction; and cubic symmetry persistence vs. quartic breaking by
   `(x ^ 4, 0)`.

## Main declarations

- `Papers.arxiv_2605_03557.vectorField_rescale`,
  `Papers.arxiv_2605_03557.polar_param_representation`,
  `Papers.arxiv_2605_03557.exists_rescale_norm_sq_eq`,
  `Papers.arxiv_2605_03557.hasDerivAt_vectorField_rescale_iff`,
  `Papers.arxiv_2605_03557.isGlobalForwardODESol_vectorField_rescale_iff`.
- `Papers.arxiv_2605_03557.vectorField_neg_params_neg_point`,
  `Papers.arxiv_2605_03557.hasDerivAt_vectorField_neg_iff`,
  `Papers.arxiv_2605_03557.sink_to_source_under_neg`,
  `Papers.arxiv_2605_03557.firstLyapunovGH_vectorField_neg`,
  `Papers.arxiv_2605_03557.firstLyapunovKuznetsov_vectorField_neg`,
  `Papers.arxiv_2605_03557.hopf_criticality_flip_under_neg`.
- `Papers.arxiv_2605_03557.prodComm_vectorField`,
  `Papers.arxiv_2605_03557.hasDerivAt_vectorField_swap_iff`,
  `Papers.arxiv_2605_03557.isPeriodicOrbit_vectorField_swap_iff`,
  `Papers.arxiv_2605_03557.isLyapunovStable_vectorField_swap_iff`,
  `Papers.arxiv_2605_03557.isLocallyAsymptoticallyStable_vectorField_swap_iff`.
- `Papers.arxiv_2605_03557.kleinOrbit`, `Papers.arxiv_2605_03557.paramSymmetryOrbit`,
  `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mutualistic`,
  `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mutualistic_lt_iff`,
  `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mixed`,
  `Papers.arxiv_2605_03557.exists_mem_paramSymmetryOrbit_mixed_lt_iff`.
- `Papers.arxiv_2605_03557.vectorField_zero_left_skew_product`,
  `Papers.arxiv_2605_03557.vectorField_zero_right_skew_product`,
  `Papers.arxiv_2605_03557.antiDiagReflect`,
  `Papers.arxiv_2605_03557.isReversingSymmetry_vectorField`,
  `Papers.arxiv_2605_03557.reversing_resonant_saddle_on_line`,
  `Papers.arxiv_2605_03557.reversing_not_asymptoticallyStable_on_line`,
  `Papers.arxiv_2605_03557.reversing_attractor_repellor_pair_iff`,
  `Papers.arxiv_2605_03557.reversing_periodicOrbit_neutral_stability`,
  `Papers.arxiv_2605_03557.reversing_exists_periodicOrbit_family`,
  `Papers.arxiv_2605_03557.isPositivelyInvariant_diagonal_vectorField`,
  `Papers.arxiv_2605_03557.diagonal_hasDerivAt_iff_scalarSaddleNodeField`,
  `Papers.arxiv_2605_03557.cubic_persistence_and_quartic_symmetry_breaking`.

## Source correspondence

- Section 2.1 (Eq. (7), `main-new.tex`, lines 174–196):
  isotropic rescaling, discrete symmetries, stability/criticality reversal, and canonical wedges.
- Section 2.2 (Eq. (8), Eq. (9), `main-new.tex`, lines 198–228):
  skew-product decoupling, anti-diagonal reversing symmetry, diagonal swap symmetry, and cubic
  persistence vs. quartic symmetry breaking.

## Formalization Notes

- Section 2.1, line 195: `(α, β) ↦ (-α, -β)`, `(α, β) ↦ (β, α)`, and positive isotropic rescaling
  preserve `|α| = |β|`, so without excluding `|α| = |β|` the canonical parameter wedges are
  non-strict, and strict wedges hold iff `|α| ≠ |β|` (see `README.md#formalization-notes`).
-/

public section

open Asymptotics Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2605_03557

/-! ### 1. Isotropic Parameter and Space-Time Rescaling -/

section Rescaling

/-- Quadratic scaling of `vectorField` under `(α, β, lam, gam, p) ↦ (ρ * α, ρ * β, ρ^2 * lam,
ρ^2 * gam, ρ • p)`. -/
theorem vectorField_rescale (ρ α β lam gam : ℝ) (p : ℝ × ℝ) :
    vectorField (ρ * α) (ρ * β) (ρ ^ 2 * lam) (ρ ^ 2 * gam) (ρ • p) =
      ρ ^ 2 • vectorField α β lam gam p := by
  rcases p with ⟨x, y⟩; ext <;> simp <;> ring

/-- Polar parameter representation: `α ^ 2 + β ^ 2 ≠ 0` (`↔ ¬ (α = 0 ∧ β = 0)`) gives
`ρ = √(α ^ 2 + β ^ 2) > 0`, `θ ∈ (-π, π]`, and `(lamHat, gamHat)` rescaling `vectorField` to the
unit-circle family `(cos θ, sin θ)`. -/
theorem polar_param_representation (α β lam gam : ℝ) :
    (α ^ 2 + β ^ 2 ≠ 0 ↔ ¬ (α = 0 ∧ β = 0)) ∧
    (α ^ 2 + β ^ 2 ≠ 0 →
      let ρ : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
      0 < ρ ∧ ∃ θ ∈ Ioc (-Real.pi) Real.pi, ∃ lamHat gamHat : ℝ,
        α = ρ * Real.cos θ ∧ β = ρ * Real.sin θ ∧
        gam = ρ ^ 2 * gamHat ∧ lam = ρ ^ 2 * lamHat ∧
        ∀ p : ℝ × ℝ,
          vectorField α β lam gam (ρ • p) =
            ρ ^ 2 • vectorField (Real.cos θ) (Real.sin θ) lamHat gamHat p) := by
  refine ⟨⟨fun h ⟨hα, hβ⟩ ↦ h (by simp [hα, hβ]),
    fun h h0 ↦ h ⟨by nlinarith [sq_nonneg α, sq_nonneg β],
      by nlinarith [sq_nonneg α, sq_nonneg β]⟩⟩, fun hab ↦ ?_⟩
  intro ρ
  have hpos_sq : 0 < α ^ 2 + β ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos_sq
  let z : ℂ := ⟨α, β⟩
  have hnorm : ‖z‖ = ρ := by rw [Complex.norm_def, Complex.normSq_mk]; dsimp [ρ]; congr 1; ring
  have hcos : α = ρ * Real.cos z.arg := by
    simpa only [z, hnorm] using (Complex.norm_mul_cos_arg z).symm
  have hsin : β = ρ * Real.sin z.arg := by
    simpa only [z, hnorm] using (Complex.norm_mul_sin_arg z).symm
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_pos.ne'
  refine ⟨hρ_pos, z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩,
    lam / ρ ^ 2, gam / ρ ^ 2, hcos, hsin,
    (mul_div_cancel₀ gam hρ2).symm, (mul_div_cancel₀ lam hρ2).symm, fun p ↦ ?_⟩
  conv_lhs => rw [hcos, hsin, ← mul_div_cancel₀ lam hρ2, ← mul_div_cancel₀ gam hρ2]
  exact vectorField_rescale ρ (Real.cos z.arg) (Real.sin z.arg) (lam / ρ ^ 2) (gam / ρ ^ 2) p

/-- Constant-radius normalization: any `(α, β)` with `α ^ 2 + β ^ 2 ≠ 0` and `c > 0` rescales via
`ρ > 0` to `(α', β', lam', gam')` satisfying `α' ^ 2 + β' ^ 2 = c ^ 2`. -/
theorem exists_rescale_norm_sq_eq {α β : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0) {c : ℝ} (hc : 0 < c)
    (lam gam : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ α' β' lam' gam' : ℝ,
      α' ^ 2 + β' ^ 2 = c ^ 2 ∧
      α = ρ * α' ∧ β = ρ * β' ∧ lam = ρ ^ 2 * lam' ∧ gam = ρ ^ 2 * gam' ∧
      ∀ p : ℝ × ℝ, vectorField α β lam gam (ρ • p) = ρ ^ 2 • vectorField α' β' lam' gam' p := by
  have hpos_sq : 0 < α ^ 2 + β ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) hab.symm
  let ρ : ℝ := Real.sqrt (α ^ 2 + β ^ 2) / c
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.mpr hpos_sq) hc
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  refine ⟨ρ, hρ, α / ρ, β / ρ, lam / ρ ^ 2, gam / ρ ^ 2, ?_,
    (mul_div_cancel₀ α hρ.ne').symm, (mul_div_cancel₀ β hρ.ne').symm,
    (mul_div_cancel₀ lam hρ2).symm, (mul_div_cancel₀ gam hρ2).symm, fun p ↦ ?_⟩
  · have hsq := Real.sq_sqrt hpos_sq.le
    dsimp [ρ]; field_simp [hc.ne', (Real.sqrt_pos.mpr hpos_sq).ne']; nlinarith [hsq]
  · conv_lhs =>
      rw [← mul_div_cancel₀ α hρ.ne', ← mul_div_cancel₀ β hρ.ne',
        ← mul_div_cancel₀ lam hρ2, ← mul_div_cancel₀ gam hρ2]
    exact vectorField_rescale ρ (α / ρ) (β / ρ) (lam / ρ ^ 2) (gam / ρ ^ 2) p

/-- Space-time trajectory derivative equivalence under nonzero isotropic rescaling `ρ ≠ 0`. -/
theorem hasDerivAt_vectorField_rescale_iff {ρ : ℝ} (hρ : ρ ≠ 0) (α β lam gam : ℝ)
    (u : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ • u (ρ * s))
        (vectorField (ρ * α) (ρ * β) (ρ ^ 2 * lam) (ρ ^ 2 * gam) (ρ • u (ρ * t))) t ↔
      HasDerivAt u (vectorField α β lam gam (u (ρ * t))) (ρ * t) :=
  ODE.hasDerivAt_rescale_sq_iff hρ (vectorField_rescale ρ α β lam gam) u t

/-- Global forward ODE solution equivalence under positive isotropic rescaling `0 < ρ`. -/
theorem isGlobalForwardODESol_vectorField_rescale_iff {ρ : ℝ} (hρ : 0 < ρ) (α β lam gam : ℝ)
    (p₀ : ℝ × ℝ) (u : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (vectorField (ρ * α) (ρ * β) (ρ ^ 2 * lam) (ρ ^ 2 * gam))
        univ (ρ • p₀) (fun t ↦ ρ • u (ρ * t)) ↔
      ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ p₀ u := by
  have hdiv : ρ ^ 2 / ρ = ρ := by rw [sq, mul_div_cancel_left₀ ρ hρ.ne']
  simpa only [hdiv] using ODE.isGlobalForwardODESol_rescale_univ_iff hρ (sq_pos_of_pos hρ)
    (vectorField_rescale ρ α β lam gam) p₀ u

/-- Equilibrium equivalence under nonzero isotropic rescaling `ρ ≠ 0`. -/
theorem isEquilibrium_rescale_iff {ρ : ℝ} (hρ : ρ ≠ 0) (α β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium (ρ * α) (ρ * β) (ρ ^ 2 * lam) (ρ ^ 2 * gam) (ρ • p) ↔
      IsEquilibrium α β lam gam p := by
  rw [isEquilibrium_def, isEquilibrium_def, vectorField_rescale,
    smul_eq_zero_iff_right (pow_ne_zero 2 hρ)]

/-- Linear scaling of `jacobian` under `(α, β, x, y) ↦ (ρ * α, ρ * β, ρ * x, ρ * y)`. -/
theorem jacobian_rescale (ρ α β x y : ℝ) :
    jacobian (ρ * α) (ρ * β) (ρ * x) (ρ * y) = ρ • jacobian α β x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Linear scaling of `(jacobian α β x y).trace` by `ρ`. -/
theorem jacobian_rescale_trace (ρ α β x y : ℝ) :
    (jacobian (ρ * α) (ρ * β) (ρ * x) (ρ * y)).trace = ρ * (jacobian α β x y).trace := by
  simp only [jacobian_trace]; ring

/-- Quadratic scaling of `(jacobian α β x y).det` by `ρ ^ 2`. -/
theorem jacobian_rescale_det (ρ α β x y : ℝ) :
    (jacobian (ρ * α) (ρ * β) (ρ * x) (ρ * y)).det = ρ ^ 2 * (jacobian α β x y).det := by
  simp only [jacobian_det]; ring

/-- Quadratic scaling of `lambdaTr0` under nonzero rescaling
`(gam, α, β) ↦ (ρ ^ 2 * gam, ρ * α, ρ * β)` when `α + β ≠ 0`. -/
theorem lambdaTr0_rescale {ρ : ℝ} (hρ : ρ ≠ 0) (gam : ℝ) {α β : ℝ} (hab : α + β ≠ 0) :
    lambdaTr0 (ρ ^ 2 * gam) (ρ * α) (ρ * β) = ρ ^ 2 * lambdaTr0 gam α β := by
  rw [lambdaTr0_def, lambdaTr0_def]
  have hden : (ρ * α + ρ * β) ^ 2 = ρ ^ 2 * (α + β) ^ 2 := by ring
  rw [hden]
  field_simp [hρ, hab]

/-- Quadratic scaling of `muParam` under nonzero isotropic parameter rescaling when
`α + β ≠ 0`. -/
theorem muParam_rescale {ρ : ℝ} (hρ : ρ ≠ 0) {α β : ℝ} (hab : α + β ≠ 0) (lam gam : ℝ) :
    muParam (ρ * α) (ρ * β) (ρ ^ 2 * lam) (ρ ^ 2 * gam) = ρ ^ 2 * muParam α β lam gam := by
  rw [muParam_def, muParam_def, lambdaTr0_rescale hρ gam hab]; ring

end Rescaling

/-! ### 2. Discrete Space-Time Negation -/

section DiscreteNegation

/-- Space-parameter negation identity `vectorField (-α) (-β) lam gam (-p) = vectorField α β lam
gam p`. -/
theorem vectorField_neg_params_neg_point (α β lam gam : ℝ) (p : ℝ × ℝ) :
    vectorField (-α) (-β) lam gam (-p) = vectorField α β lam gam p := by
  rcases p with ⟨x, y⟩; ext <;> simp

/-- Reversed-time trajectory equivalence under `(α, β, x, y, t) ↦ (-α, -β, -x, -y, -t)`. -/
theorem hasDerivAt_vectorField_neg_iff (α β lam gam : ℝ) (u : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt u (vectorField α β lam gam (u t)) t ↔
      HasDerivAt (fun s ↦ -u (-s)) (vectorField (-α) (-β) lam gam (-u (-(-t)))) (-t) := by
  have hstep : ∀ (α' β' : ℝ) (w : ℝ → ℝ × ℝ) (r : ℝ),
      HasDerivAt w (vectorField α' β' lam gam (w r)) r →
        HasDerivAt (fun s ↦ -w (-s)) (vectorField (-α') (-β') lam gam (-w (-(-r)))) (-r) := by
    intro α' β' w r hw
    have hw' : HasDerivAt w (vectorField α' β' lam gam (w (-(-r)))) (-(-r)) := by
      simpa only [neg_neg] using hw
    have hcomp : HasDerivAt (fun s ↦ w (-s)) (-vectorField α' β' lam gam (w (-(-r)))) (-r) := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        hw'.scomp (-r) (hasDerivAt_neg (-r))
    simpa only [neg_neg, vectorField_neg_params_neg_point] using hcomp.fun_neg
  exact ⟨hstep α β u t, fun h ↦ by
    simpa only [neg_neg] using hstep (-α) (-β) (fun s ↦ -u (-s)) (-t) h⟩

/-- Equilibrium equivalence under `(α, β, p) ↦ (-α, -β, -p)`. -/
theorem isEquilibrium_neg_iff (α β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium (-α) (-β) lam gam (-p) ↔ IsEquilibrium α β lam gam p := by
  rw [isEquilibrium_def, isEquilibrium_def, vectorField_neg_params_neg_point]

/-- Negation of `jacobian` under `(α, β, x, y) ↦ (-α, -β, -x, -y)`. -/
theorem jacobian_neg (α β x y : ℝ) :
    jacobian (-α) (-β) (-x) (-y) = -jacobian α β x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace sign reversal `(jacobian (-α) (-β) (-x) (-y)).trace = -(jacobian α β x y).trace`. -/
theorem jacobian_neg_trace (α β x y : ℝ) :
    (jacobian (-α) (-β) (-x) (-y)).trace = -(jacobian α β x y).trace := by
  simp only [jacobian_trace]; ring

/-- Determinant invariance `(jacobian (-α) (-β) (-x) (-y)).det = (jacobian α β x y).det`. -/
theorem jacobian_neg_det (α β x y : ℝ) :
    (jacobian (-α) (-β) (-x) (-y)).det = (jacobian α β x y).det := by
  simp only [jacobian_det]; ring

/-- Invariance of `lambdaTr0` under `(α, β) ↦ (-α, -β)`. -/
theorem lambdaTr0_neg (gam α β : ℝ) :
    lambdaTr0 gam (-α) (-β) = lambdaTr0 gam α β := by
  rw [lambdaTr0_def, lambdaTr0_def, show (-α + -β) ^ 2 = (α + β) ^ 2 by ring]; congr 1; ring

/-- Invariance of `muParam` under `(α, β) ↦ (-α, -β)`. -/
theorem muParam_neg (α β lam gam : ℝ) :
    muParam (-α) (-β) lam gam = muParam α β lam gam := by
  rw [muParam_def, muParam_def, lambdaTr0_neg]

private lemma not_isLyapunovStable_of_backward_asymptoticallyStable
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {q₀ : ℝ × ℝ}
    (hf : LocallyLipschitzOn univ f) (hbwd : ODE.IsLocallyAsymptoticallyStable (-f) q₀)
    (hfwd : ODE.IsLyapunovStable f q₀) : False := by
  obtain ⟨δ₀, hδ₀, hattr⟩ := hbwd.2
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := hbwd.1.2 1 zero_lt_one
  let r : ℝ := min (min (δ₀ / 2) (δ₁ / 2)) (1 / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁)) (by norm_num)
  let q : ℝ × ℝ := q₀ + (r, 0)
  have hq_norm : ‖q - q₀‖ = r := by simp [q, Prod.norm_def, abs_of_pos hr_pos, hr_pos.le]
  have hq_mem : q ∈ closedBall q₀ 1 := by
    rw [mem_closedBall, dist_eq_norm, hq_norm]; exact (min_le_right _ _).trans (by norm_num)
  have htrap : ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol (-f) univ q T z →
      ∀ t ∈ Icc 0 T, z t ∈ closedBall q₀ 1 := fun T hT z hz t ht ↦ by
    have hlt := htrap₁ T hT z (by rw [hz.apply_zero]; exact hz)
      (by rw [hz.apply_zero, hq_norm]
          exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))) t ht
    rw [mem_closedBall, dist_eq_norm]; exact hlt.le
  obtain ⟨x, hx_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ hf.neg
    (isCompact_closedBall q₀ 1) (subset_univ _) hq_mem htrap
  have hx_tend : Tendsto x atTop (𝓝 q₀) := hattr x (by rw [hx_sol.apply_zero]; exact hx_sol)
    (by rw [hx_sol.apply_zero, hq_norm]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
  obtain ⟨δ₂, hδ₂, hstab₂⟩ := hfwd.2 r hr_pos
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_tend δ₂ hδ₂
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hxT : ‖x T - q₀‖ < δ₂ := by simpa only [dist_eq_norm] using hT₀ T (le_max_left _ _)
  let y : ℝ → ℝ × ℝ := fun t ↦ x (T - t)
  have hy_sol : ODE.IsLocalForwardODESol f univ (x T) T y := by
    refine ⟨hT_nn, by simp [y], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
    have hcomp : HasDerivWithinAt (fun s ↦ x (T - s)) (-((-f) (x (T - t)))) (Icc 0 T) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hx_sol.hasDerivWithinAt (hmaps ht)).scomp t
          ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt hmaps
    simpa only [Pi.neg_apply, neg_neg] using hcomp
  have hbad := hstab₂ T hT_nn y (by simpa only [y, sub_zero] using hy_sol)
    (by simpa only [y, sub_zero] using hxT) T ⟨hT_nn, le_rfl⟩
  simp only [y, sub_self, hx_sol.apply_zero, hq_norm] at hbad
  exact lt_irrefl r hbad

/-- Sink-to-source stability reversal: a Hurwitz sink `p₀` (`trace < 0`, `0 < det`) of
`vectorField α β lam gam` maps under `(α, β, p₀) ↦ (-α, -β, -p₀)` to a hyperbolic source
(`0 < trace`, `0 < det`) that is backward asymptotically stable and forward Lyapunov unstable. -/
theorem sink_to_source_under_neg {α β lam gam : ℝ} {p₀ : ℝ × ℝ}
    (heq : IsEquilibrium α β lam gam p₀)
    (htr : (jacobian α β p₀.1 p₀.2).trace < 0)
    (hdet : 0 < (jacobian α β p₀.1 p₀.2).det) :
    ODE.IsLocallyAsymptoticallyStable (vectorField α β lam gam) p₀ ∧
      IsEquilibrium (-α) (-β) lam gam (-p₀) ∧
      0 < (jacobian (-α) (-β) (-p₀).1 (-p₀).2).trace ∧
      0 < (jacobian (-α) (-β) (-p₀).1 (-p₀).2).det ∧
      ODE.IsLocallyAsymptoticallyStable (-vectorField (-α) (-β) lam gam) (-p₀) ∧
      ¬ ODE.IsLyapunovStable (vectorField (-α) (-β) lam gam) (-p₀) := by
  have heq' : IsEquilibrium (-α) (-β) lam gam (-p₀) :=
    (isEquilibrium_neg_iff α β lam gam p₀).mpr heq
  have htr' : 0 < (jacobian (-α) (-β) (-p₀).1 (-p₀).2).trace := by
    rw [Prod.fst_neg, Prod.snd_neg, jacobian_neg_trace]; linarith
  have hdet' : 0 < (jacobian (-α) (-β) (-p₀).1 (-p₀).2).det := by
    rwa [Prod.fst_neg, Prod.snd_neg, jacobian_neg_det]
  have hfd : HasFDerivAt (-vectorField (-α) (-β) lam gam)
      (ODE.prodMatrixCLM (-jacobian (-α) (-β) (-p₀).1 (-p₀).2)) (-p₀) :=
    (hasFDerivAt_vectorField (-α) (-β) lam gam (-p₀)).neg.congr_fderiv
      (ODE.prodMatrixCLM_neg _).symm
  have hbwd : ODE.IsLocallyAsymptoticallyStable (-vectorField (-α) (-β) lam gam) (-p₀) :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (by simp [(isEquilibrium_def (-α) (-β) lam gam (-p₀)).mp heq']) hfd
      (by rw [Matrix.trace_neg]; linarith)
      (by rw [Matrix.det_fin_two]; simpa [Matrix.det_fin_two] using hdet')
  exact ⟨isLocallyAsymptoticallyStable_of_hurwitz heq htr hdet, heq', htr', hdet', hbwd,
    fun hfwd ↦ not_isLyapunovStable_of_backward_asymptoticallyStable
      (locallyLipschitzOn_vectorField (-α) (-β) lam gam univ) hbwd hfwd⟩

/-- First Lyapunov coefficient (`ODE.firstLyapunovGH`) sign reversal under discrete negation. -/
theorem firstLyapunovGH_vectorField_neg (α β lam gam : ℝ) (p₀ e₁ : ℝ × ℝ) (ω : ℝ) :
    ODE.firstLyapunovGH (vectorField (-α) (-β) lam gam) (-p₀) (-e₁)
        (jacobian (-α) (-β) (-p₀).1 (-p₀).2) ω =
      -ODE.firstLyapunovGH (vectorField α β lam gam) p₀ e₁ (jacobian α β p₀.1 p₀.2) ω := by
  set f := vectorField α β lam gam
  set g := vectorField (-α) (-β) lam gam
  set J := jacobian α β p₀.1 p₀.2
  rw [show jacobian (-α) (-β) (-p₀).1 (-p₀).2 = -J from jacobian_neg α β p₀.1 p₀.2,
    ← ODE.firstLyapunovGH_neg f p₀ e₁ J ω]
  have he2 : ODE.hopfBasisSecond (-J) ω (-e₁) = -ODE.hopfBasisSecond (-J) ω e₁ := by
    ext <;> simp [ODE.hopfBasisSecond_apply] <;> ring
  have hdet_eq : ODE.hopfBasisDet (-J) ω (-e₁) = ODE.hopfBasisDet (-J) ω e₁ := by
    rw [ODE.hopfBasisDet_def, ODE.hopfBasisDet_def, he2]; simp
  have hjet_eq : ∀ j k : ℕ,
      iteratedFDeriv ℝ (j + k) g (-p₀)
          (fun i : Fin (j + k) ↦ if (i : ℕ) < j then -e₁ else ODE.hopfBasisSecond (-J) ω (-e₁)) =
        -iteratedFDeriv ℝ (j + k) (-f) p₀
          (fun i : Fin (j + k) ↦ if (i : ℕ) < j then e₁ else ODE.hopfBasisSecond (-J) ω e₁) := by
    intro j k
    have hg_cd : ContDiff ℝ (j + k) g := (contDiff_vectorField (-α) (-β) lam gam).of_le le_top
    have hf_cd : ContDiff ℝ (j + k) (-f) := ((contDiff_vectorField α β lam gam).of_le le_top).neg
    rw [ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv hg_cd (-p₀) (-e₁) _,
      ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv hf_cd p₀ e₁ _]
    have hpt : ∀ s : ℝ,
        (fun t : ℝ ↦ g (-p₀ + s • (-e₁) + t • ODE.hopfBasisSecond (-J) ω (-e₁))) =
          -(fun t : ℝ ↦ (-f) (p₀ + s • e₁ + t • ODE.hopfBasisSecond (-J) ω e₁)) := fun s ↦ by
      funext t
      rw [he2, show -p₀ + s • (-e₁) + t • (-ODE.hopfBasisSecond (-J) ω e₁) =
          -(p₀ + s • e₁ + t • ODE.hopfBasisSecond (-J) ω e₁) from by ext <;> simp <;> ring,
        Pi.neg_apply, Pi.neg_apply, neg_neg]
      exact vectorField_neg_params_neg_point α β lam gam _
    have hinner : (fun s : ℝ ↦ iteratedDeriv k
          (fun t : ℝ ↦ g (-p₀ + s • (-e₁) + t • ODE.hopfBasisSecond (-J) ω (-e₁))) 0) =
        -(fun s : ℝ ↦ iteratedDeriv k
          (fun t : ℝ ↦ (-f) (p₀ + s • e₁ + t • ODE.hopfBasisSecond (-J) ω e₁)) 0) := by
      funext s; rw [hpt s, iteratedDeriv_neg, Pi.neg_apply]
    rw [hinner, iteratedDeriv_neg]
  have hF : ∀ j k, ODE.hopfJetFst g (-p₀) (-e₁) (-J) ω j k =
      ODE.hopfJetFst (-f) p₀ e₁ (-J) ω j k := fun j k ↦ by
    rw [ODE.hopfJetFst_def, ODE.hopfJetFst_def, hjet_eq j k, ODE.hopfCoordFst_def,
      ODE.hopfCoordFst_def, he2, hdet_eq]; simp
  have hG : ∀ j k, ODE.hopfJetSnd g (-p₀) (-e₁) (-J) ω j k =
      ODE.hopfJetSnd (-f) p₀ e₁ (-J) ω j k := fun j k ↦ by
    rw [ODE.hopfJetSnd_def, ODE.hopfJetSnd_def, hjet_eq j k, ODE.hopfCoordSnd_def,
      ODE.hopfCoordSnd_def, hdet_eq]; simp
  rw [ODE.firstLyapunovGH_def, ODE.firstLyapunovGH_def]; simp only [hF, hG]

/-- Kuznetsov first Lyapunov coefficient (`ODE.firstLyapunovKuznetsov`) sign reversal. -/
theorem firstLyapunovKuznetsov_vectorField_neg (α β lam gam : ℝ) (p₀ e₁ : ℝ × ℝ) (ω : ℝ) :
    ODE.firstLyapunovKuznetsov (vectorField (-α) (-β) lam gam) (-p₀) (-e₁)
        (jacobian (-α) (-β) (-p₀).1 (-p₀).2) ω =
      -ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ e₁ (jacobian α β p₀.1 p₀.2) ω := by
  rw [ODE.firstLyapunovKuznetsov_def, ODE.firstLyapunovKuznetsov_def,
    firstLyapunovGH_vectorField_neg]; ring

/-- Hopf criticality flip under discrete negation: at any Hopf equilibrium `p₀`
(`ODE.IsHopfLinear`), `(α, β, p₀, e₁) ↦ (-α, -β, -p₀, -e₁)` preserves `IsHopfLinear` with
frequency `ω` while flipping supercritical (`ℓ₁ < 0`) and subcritical (`0 < ℓ₁`) criticality. -/
theorem hopf_criticality_flip_under_neg {α β lam gam ω : ℝ} {p₀ : ℝ × ℝ} (e₁ : ℝ × ℝ)
    (heq : IsEquilibrium α β lam gam p₀)
    (hJ : ODE.IsHopfLinear (jacobian α β p₀.1 p₀.2) ω) :
    IsEquilibrium (-α) (-β) lam gam (-p₀) ∧
      ODE.IsHopfLinear (jacobian (-α) (-β) (-p₀).1 (-p₀).2) ω ∧
      (ODE.firstLyapunovGH (vectorField (-α) (-β) lam gam) (-p₀) (-e₁)
          (jacobian (-α) (-β) (-p₀).1 (-p₀).2) ω < 0 ↔
        0 < ODE.firstLyapunovGH (vectorField α β lam gam) p₀ e₁ (jacobian α β p₀.1 p₀.2) ω) ∧
      (ODE.firstLyapunovKuznetsov (vectorField (-α) (-β) lam gam) (-p₀) (-e₁)
          (jacobian (-α) (-β) (-p₀).1 (-p₀).2) ω < 0 ↔
        0 < ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ e₁
          (jacobian α β p₀.1 p₀.2) ω) :=
  ⟨(isEquilibrium_neg_iff α β lam gam p₀).mpr heq,
    by simpa only [Prod.fst_neg, Prod.snd_neg, jacobian_neg] using hJ.neg,
    by rw [firstLyapunovGH_vectorField_neg, neg_lt_zero],
    by rw [firstLyapunovKuznetsov_vectorField_neg, neg_lt_zero]⟩

end DiscreteNegation

/-! ### 3. Coordinate/Parameter Swap Conjugacy -/

section SwapConjugacy

/-- Coordinate/parameter swap conjugacy `Prod.swap (vectorField α β lam gam p) =
vectorField β α lam (-gam) (Prod.swap p)`. -/
theorem prodComm_vectorField (α β lam gam : ℝ) (p : ℝ × ℝ) :
    Prod.swap (vectorField α β lam gam p) = vectorField β α lam (-gam) (Prod.swap p) := by
  rcases p with ⟨x, y⟩; simp [vectorField_apply]; ring

private lemma prodComm_conj_vectorField (α β lam gam : ℝ) :
    (fun q : ℝ × ℝ ↦ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
      (vectorField α β lam gam ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).symm q))) =
      vectorField β α lam (-gam) := by
  funext q
  change Prod.swap (vectorField α β lam gam (Prod.swap q)) = vectorField β α lam (-gam) q
  rw [prodComm_vectorField, Prod.swap_swap]

/-- Forward-time trajectory equivalence under `(α, β, x, y, gam) ↦ (β, α, y, x, -gam)`. -/
theorem hasDerivAt_vectorField_swap_iff (α β lam gam : ℝ) (u : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Prod.swap (u s)) (vectorField β α lam (-gam) (Prod.swap (u t))) t ↔
      HasDerivAt u (vectorField α β lam gam (u t)) t := by
  rw [← prodComm_vectorField]
  exact ODE.hasDerivAt_conj_iff (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

/-- Periodic-orbit equivalence under `(α, β, x, y, gam) ↦ (β, α, y, x, -gam)`. -/
theorem isPeriodicOrbit_vectorField_swap_iff (α β lam gam T : ℝ) (γ : ℝ → ℝ × ℝ) :
    ODE.IsPeriodicOrbit (vectorField β α lam (-gam)) T (fun t ↦ Prod.swap (γ t)) ↔
      ODE.IsPeriodicOrbit (vectorField α β lam gam) T γ := by
  have h := ODE.isPeriodicOrbit_conj_iff (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    (vectorField α β lam gam) T γ
  rwa [prodComm_conj_vectorField] at h

/-- Lyapunov stability equivalence under `(α, β, x, y, gam) ↦ (β, α, y, x, -gam)`. -/
theorem isLyapunovStable_vectorField_swap_iff (α β lam gam : ℝ) (p : ℝ × ℝ) :
    ODE.IsLyapunovStable (vectorField β α lam (-gam)) (Prod.swap p) ↔
      ODE.IsLyapunovStable (vectorField α β lam gam) p := by
  have h := ODE.isLyapunovStable_conj_iff (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    (vectorField α β lam gam) p
  rwa [prodComm_conj_vectorField] at h

/-- Local asymptotic stability equivalence under `(α, β, x, y, gam) ↦ (β, α, y, x, -gam)`. -/
theorem isLocallyAsymptoticallyStable_vectorField_swap_iff (α β lam gam : ℝ) (p : ℝ × ℝ) :
    ODE.IsLocallyAsymptoticallyStable (vectorField β α lam (-gam)) (Prod.swap p) ↔
      ODE.IsLocallyAsymptoticallyStable (vectorField α β lam gam) p := by
  have h := ODE.isLocallyAsymptoticallyStable_conj_iff (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    (vectorField α β lam gam) p
  rwa [prodComm_conj_vectorField] at h

/-- Equilibrium equivalence under `(α, β, p, gam) ↦ (β, α, Prod.swap p, -gam)`. -/
theorem isEquilibrium_swap_iff (α β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium β α lam (-gam) (Prod.swap p) ↔ IsEquilibrium α β lam gam p := by
  rcases p with ⟨x, y⟩; simp only [isEquilibrium_iff, Prod.swap_prod_mk]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Trace invariance `(jacobian β α y x).trace = (jacobian α β x y).trace`. -/
theorem jacobian_swap_trace (α β x y : ℝ) :
    (jacobian β α y x).trace = (jacobian α β x y).trace := by
  simp only [jacobian_trace]; ring

/-- Determinant invariance `(jacobian β α y x).det = (jacobian α β x y).det`. -/
theorem jacobian_swap_det (α β x y : ℝ) :
    (jacobian β α y x).det = (jacobian α β x y).det := by
  simp only [jacobian_det]; ring

/-- Invariance of `lambdaTr0` under `(gam, α, β) ↦ (-gam, β, α)`. -/
theorem lambdaTr0_swap (gam α β : ℝ) :
    lambdaTr0 (-gam) β α = lambdaTr0 gam α β := by
  rw [lambdaTr0_def, lambdaTr0_def, show (β + α) ^ 2 = (α + β) ^ 2 by ring]; congr 1; ring

/-- Invariance of `muParam` under `(α, β, gam) ↦ (β, α, -gam)`. -/
theorem muParam_swap (α β lam gam : ℝ) :
    muParam β α lam (-gam) = muParam α β lam gam := by
  rw [muParam_def, muParam_def, lambdaTr0_swap]

end SwapConjugacy

/-! ### 4. Parameter Symmetry Orbit and Sharp Canonical Wedges -/

section CanonicalWedges

/-- Four-element parameter orbit under `(α, β) ↦ (-α, -β)` and `(α, β) ↦ (β, α)`. -/
def kleinOrbit (α β : ℝ) : Set (ℝ × ℝ) := {(α, β), (-α, -β), (β, α), (-β, -α)}

/-- Defining equality for `kleinOrbit`. -/
theorem kleinOrbit_def (α β : ℝ) :
    kleinOrbit α β = {(α, β), (-α, -β), (β, α), (-β, -α)} := by rfl

/-- Membership characterization for `kleinOrbit`. -/
@[simp, grind =] theorem mem_kleinOrbit_iff {α β : ℝ} {p : ℝ × ℝ} :
    p ∈ kleinOrbit α β ↔ p = (α, β) ∨ p = (-α, -β) ∨ p = (β, α) ∨ p = (-β, -α) := by
  simp [kleinOrbit_def]

/-- Full parameter symmetry orbit combining `kleinOrbit α β` with positive rescaling `ρ > 0`. -/
def paramSymmetryOrbit (α β : ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ ρ > (0 : ℝ), ∃ p ∈ kleinOrbit α β, q = ρ • p}

/-- Defining equality for `paramSymmetryOrbit`. -/
theorem paramSymmetryOrbit_def (α β : ℝ) :
    paramSymmetryOrbit α β = {q | ∃ ρ > (0 : ℝ), ∃ p ∈ kleinOrbit α β, q = ρ • p} := by rfl

/-- Membership characterization for `paramSymmetryOrbit`. -/
@[grind =] theorem mem_paramSymmetryOrbit_iff {α β : ℝ} {q : ℝ × ℝ} :
    q ∈ paramSymmetryOrbit α β ↔ ∃ ρ > (0 : ℝ), ∃ p ∈ kleinOrbit α β, q = ρ • p := by rfl

private lemma kleinOrbit_subset (α β : ℝ) : kleinOrbit α β ⊆ paramSymmetryOrbit α β :=
  fun p hp ↦ ⟨(1 : ℝ), zero_lt_one, p, hp, (one_smul ℝ p).symm⟩

private lemma abs_eq_iff_of_mem_kleinOrbit {α β : ℝ} {p : ℝ × ℝ} (hp : p ∈ kleinOrbit α β) :
    |p.1| = |p.2| ↔ |α| = |β| := by
  rcases mem_kleinOrbit_iff.mp hp with rfl | rfl | rfl | rfl <;> simp [eq_comm]

private lemma abs_eq_iff_of_mem_paramSymmetryOrbit {α β : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ paramSymmetryOrbit α β) : |q.1| = |q.2| ↔ |α| = |β| := by
  obtain ⟨ρ, hρ, p, hp, rfl⟩ := mem_paramSymmetryOrbit_iff.mp hq
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos hρ,
    mul_eq_mul_left_iff, or_iff_left hρ.ne', abs_eq_iff_of_mem_kleinOrbit hp]

/-- Repaired mutualistic canonical wedge: every `IsMutualistic α β` pair has a representative
`q ∈ kleinOrbit α β ⊆ paramSymmetryOrbit α β` satisfying `0 < q.2 ≤ q.1`. -/
theorem exists_mem_paramSymmetryOrbit_mutualistic {α β : ℝ} (h : IsMutualistic α β) :
    ∃ q ∈ kleinOrbit α β, q ∈ paramSymmetryOrbit α β ∧ 0 < q.2 ∧ q.2 ≤ q.1 := by
  rcases mul_pos_iff.mp (isMutualistic_iff.mp h) with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · rcases le_total β α with hle | hle
    · exact ⟨(α, β), by simp, kleinOrbit_subset α β (by simp), hβ, hle⟩
    · exact ⟨(β, α), by simp, kleinOrbit_subset α β (by simp), hα, hle⟩
  · rcases le_total (-β) (-α) with hle | hle
    · exact ⟨(-α, -β), by simp, kleinOrbit_subset α β (by simp), neg_pos.mpr hβ, hle⟩
    · exact ⟨(-β, -α), by simp, kleinOrbit_subset α β (by simp), neg_pos.mpr hα, hle⟩

/-- Sharp strict mutualistic wedge: for `IsMutualistic α β`, `paramSymmetryOrbit α β` intersects
`0 < q.2 < q.1` if and only if `|α| ≠ |β|`. -/
theorem exists_mem_paramSymmetryOrbit_mutualistic_lt_iff {α β : ℝ} (h : IsMutualistic α β) :
    (∃ q ∈ paramSymmetryOrbit α β, 0 < q.2 ∧ q.2 < q.1) ↔ |α| ≠ |β| := by
  refine ⟨fun ⟨q, hq, hq2, hlt⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · have habs := (abs_eq_iff_of_mem_paramSymmetryOrbit hq).mpr heq
    rw [abs_of_pos (hq2.trans hlt), abs_of_pos hq2] at habs; exact hlt.ne' habs
  · obtain ⟨q, hqk, hqo, hq2, hle⟩ := exists_mem_paramSymmetryOrbit_mutualistic h
    exact ⟨q, hqo, hq2, lt_of_le_of_ne hle fun h12 ↦
      hne ((abs_eq_iff_of_mem_kleinOrbit hqk).mp (by rw [h12]))⟩

/-- Repaired mixed canonical wedge: every `IsMixed α β` pair has a representative
`q ∈ kleinOrbit α β ⊆ paramSymmetryOrbit α β` satisfying `q.2 < 0 < q.1` and `|q.2| ≤ q.1`. -/
theorem exists_mem_paramSymmetryOrbit_mixed {α β : ℝ} (h : IsMixed α β) :
    ∃ q ∈ kleinOrbit α β, q ∈ paramSymmetryOrbit α β ∧ q.2 < 0 ∧ 0 < q.1 ∧ |q.2| ≤ q.1 := by
  rcases mul_neg_iff.mp (isMixed_iff.mp h) with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · rcases le_total (-β) α with hle | hle
    · exact ⟨(α, β), by simp, kleinOrbit_subset α β (by simp), hβ, hα, by rwa [abs_of_neg hβ]⟩
    · exact ⟨(-β, -α), by simp, kleinOrbit_subset α β (by simp), neg_lt_zero.mpr hα,
        neg_pos.mpr hβ, by dsimp; rwa [abs_neg, abs_of_pos hα]⟩
  · rcases le_total β (-α) with hle | hle
    · exact ⟨(-α, -β), by simp, kleinOrbit_subset α β (by simp), neg_lt_zero.mpr hβ,
        neg_pos.mpr hα, by dsimp; rwa [abs_neg, abs_of_pos hβ]⟩
    · exact ⟨(β, α), by simp, kleinOrbit_subset α β (by simp), hα, hβ, by rwa [abs_of_neg hα]⟩

/-- Sharp strict mixed wedge: for `IsMixed α β`, `paramSymmetryOrbit α β` intersects
`q.2 < 0 < q.1 ∧ |q.2| < q.1` if and only if `|α| ≠ |β|`. -/
theorem exists_mem_paramSymmetryOrbit_mixed_lt_iff {α β : ℝ} (h : IsMixed α β) :
    (∃ q ∈ paramSymmetryOrbit α β, q.2 < 0 ∧ 0 < q.1 ∧ |q.2| < q.1) ↔ |α| ≠ |β| := by
  refine ⟨fun ⟨q, hq, _, hq1, hlt⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · have habs := (abs_eq_iff_of_mem_paramSymmetryOrbit hq).mpr heq
    rw [abs_of_pos hq1] at habs; exact hlt.ne' habs
  · obtain ⟨q, hqk, hqo, hq2, hq1, hle⟩ := exists_mem_paramSymmetryOrbit_mixed h
    exact ⟨q, hqo, hq2, hq1, lt_of_le_of_ne hle fun h12 ↦
      hne ((abs_eq_iff_of_mem_kleinOrbit hqk).mp (by rw [abs_of_pos hq1, h12]))⟩

end CanonicalWedges

/-! ### 5. Degeneracies of the Normal Form -/

section SkewProductDegeneracy

private lemma hasDerivAt_prod_iff (u : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt u v t ↔ HasDerivAt (fun s ↦ (u s).1) v.1 t ∧ HasDerivAt (fun s ↦ (u s).2) v.2 t :=
  ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩,
    fun ⟨h1, h2⟩ ↦ by simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt⟩

/-- Skew-product decoupling at `α = 0` (`x` drives `y`): `(vectorField 0 β lam gam (x, y)).1`
equals `scalarSaddleNodeField (-lam - gam) x` independently of `y`, and in `perturbedVectorField`
the `y`-independence of `x'` holds if and only if `eps₁ = 0`. -/
theorem vectorField_zero_left_skew_product (β lam gam eps₁ eps₂ : ℝ) :
    (∀ x y : ℝ, (vectorField 0 β lam gam (x, y)).1 = scalarSaddleNodeField (-lam - gam) x) ∧
    (∀ (u : ℝ → ℝ × ℝ) (t : ℝ),
      HasDerivAt u (vectorField 0 β lam gam (u t)) t ↔
        HasDerivAt (fun s ↦ (u s).1) (scalarSaddleNodeField (-lam - gam) (u t).1) t ∧
          HasDerivAt (fun s ↦ (u s).2) ((u t).2 ^ 2 - lam + gam + 2 * β * (u t).1) t) ∧
    ((∀ x y₁ y₂ : ℝ,
        (perturbedVectorField 0 β lam gam eps₁ eps₂ 0 (x, y₁)).1 =
          (perturbedVectorField 0 β lam gam eps₁ eps₂ 0 (x, y₂)).1) ↔ eps₁ = 0) := by
  refine ⟨fun x y ↦ by simp [scalarSaddleNodeField_apply]; ring, fun u t ↦ ?_,
    ⟨fun h ↦ by have h01 := h 0 1 0; simp at h01; linarith, fun h x y₁ y₂ ↦ by simp [h]⟩⟩
  rw [hasDerivAt_prod_iff, vectorField_def, scalarSaddleNodeField_apply]
  simp only [mul_zero, zero_mul, add_zero]
  rw [show (u t).1 ^ 2 + (-lam - gam) = (u t).1 ^ 2 - lam - gam by ring]

/-- Skew-product decoupling at `β = 0` (`y` drives `x`): `(vectorField α 0 lam gam (x, y)).2`
equals `scalarSaddleNodeField (-lam + gam) y` independently of `x`, and in `perturbedVectorField`
the `x`-independence of `y'` holds if and only if `eps₂ = 0`. -/
theorem vectorField_zero_right_skew_product (α lam gam eps₁ eps₂ : ℝ) :
    (∀ x y : ℝ, (vectorField α 0 lam gam (x, y)).2 = scalarSaddleNodeField (-lam + gam) y) ∧
    (∀ (u : ℝ → ℝ × ℝ) (t : ℝ),
      HasDerivAt u (vectorField α 0 lam gam (u t)) t ↔
        HasDerivAt (fun s ↦ (u s).1) ((u t).1 ^ 2 - lam - gam + 2 * α * (u t).2) t ∧
          HasDerivAt (fun s ↦ (u s).2) (scalarSaddleNodeField (-lam + gam) (u t).2) t) ∧
    ((∀ x₁ x₂ y : ℝ,
        (perturbedVectorField α 0 lam gam eps₁ eps₂ 0 (x₁, y)).2 =
          (perturbedVectorField α 0 lam gam eps₁ eps₂ 0 (x₂, y)).2) ↔ eps₂ = 0) := by
  refine ⟨fun x y ↦ by simp [scalarSaddleNodeField_apply]; ring, fun u t ↦ ?_,
    ⟨fun h ↦ by have h10 := h 1 0 0; simp at h10; linarith, fun h x₁ x₂ y ↦ by simp [h]⟩⟩
  rw [hasDerivAt_prod_iff, vectorField_def, scalarSaddleNodeField_apply]
  simp only [mul_zero, zero_mul, add_zero]
  rw [show (u t).2 ^ 2 + (-lam + gam) = (u t).2 ^ 2 - lam + gam by ring]

end SkewProductDegeneracy

section ReversingDegeneracy

/-- Anti-diagonal reflection `(x, y) ↦ (-y, -x)` across the line `x = -y`. -/
def antiDiagReflect : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Defining equality for `antiDiagReflect`. -/
theorem antiDiagReflect_def :
    antiDiagReflect = (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rfl

/-- Coordinate evaluation of `antiDiagReflect`. -/
@[simp, grind =] theorem antiDiagReflect_apply (p : ℝ × ℝ) :
    antiDiagReflect p = (-p.2, -p.1) := by rfl

/-- Pointwise involution `antiDiagReflect (antiDiagReflect p) = p`. -/
theorem antiDiagReflect_involutive (p : ℝ × ℝ) :
    antiDiagReflect (antiDiagReflect p) = p := by rcases p with ⟨x, y⟩; simp

/-- Involutive operator identity `antiDiagReflect ∘L antiDiagReflect = id`. -/
theorem antiDiagReflect_comp_self :
    antiDiagReflect.comp antiDiagReflect = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.ext antiDiagReflect_involutive

/-- Fixed-point characterization `antiDiagReflect p = p ↔ p.1 = -p.2`. -/
theorem antiDiagReflect_eq_self_iff {p : ℝ × ℝ} :
    antiDiagReflect p = p ↔ p.1 = -p.2 := by
  rcases p with ⟨x, y⟩; simp only [antiDiagReflect_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, by linarith⟩⟩

/-- Fixed locus `{p | antiDiagReflect p = p} = {p | p.1 = -p.2}`. -/
theorem fixedPoints_antiDiagReflect :
    {p : ℝ × ℝ | antiDiagReflect p = p} = {p : ℝ × ℝ | p.1 = -p.2} := by
  ext p; exact antiDiagReflect_eq_self_iff

private lemma antiDiagReflect_ne_id : antiDiagReflect ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  fun h ↦ by have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (L (1, 0)).1) h; norm_num at h1

private lemma antiDiagReflect_ne_neg_id : antiDiagReflect ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  fun h ↦ by have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (L (1, 0)).1) h; norm_num at h1

/-- Reversing symmetry: at `β = -α` and `gam = 0`, `antiDiagReflect` reverses
`vectorField α (-α) lam 0`. -/
theorem isReversingSymmetry_vectorField (α lam : ℝ) :
    ODE.IsReversingSymmetry (vectorField α (-α) lam 0) antiDiagReflect :=
  ⟨antiDiagReflect_involutive, fun ⟨x, y⟩ ↦ by simp [vectorField_apply]⟩

/-- Exact parameter locus where `antiDiagReflect` reverses `vectorField α β lam gam`. -/
theorem isReversingSymmetry_vectorField_iff (α β lam gam : ℝ) :
    ODE.IsReversingSymmetry (vectorField α β lam gam) antiDiagReflect ↔ β = -α ∧ gam = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hβ, hgam⟩ ↦ by rw [hβ, hgam]; exact isReversingSymmetry_vectorField ..⟩
  have h00 := congrArg Prod.fst (h.2 (0, 0)); have h10 := congrArg Prod.fst (h.2 (1, 0))
  simp at h00 h10; exact ⟨by linarith, by linarith⟩

/-- Zero-trace and resonant-saddle consequence on `x = -y`: points on `p.1 = -p.2` have zero
Jacobian trace, and saddles (`det < 0`) have resonant eigenvalues `±√(-det J)` summing to `0`. -/
theorem reversing_resonant_saddle_on_line (α lam : ℝ) {p : ℝ × ℝ} (hp : p.1 = -p.2) :
    (jacobian α (-α) p.1 p.2).trace = 0 ∧
      ((jacobian α (-α) p.1 p.2).det < 0 →
        let σ : ℝ := Real.sqrt (-(jacobian α (-α) p.1 p.2).det)
        0 < σ ∧ σ + (-σ) = 0 ∧
          ∀ μ : ℂ,
            ((jacobian α (-α) p.1 p.2).map Complex.ofReal).charpoly.eval μ = 0 ↔
              μ = (σ : ℂ) ∨ μ = -(σ : ℂ)) := by
  have htr : (jacobian α (-α) p.1 p.2).trace = 0 :=
    ODE.trace_eq_zero_of_isReversingSymmetry (isReversingSymmetry_vectorField α lam)
      (antiDiagReflect_eq_self_iff.mpr hp) (hasFDerivAt_vectorField α (-α) lam 0 p)
  refine ⟨htr, fun hdet ↦ ?_⟩
  intro σ
  have hσ_sq : σ ^ 2 = -(jacobian α (-α) p.1 p.2).det := Real.sq_sqrt (neg_nonneg.mpr hdet.le)
  refine ⟨Real.sqrt_pos.mpr (neg_pos.mpr hdet), add_neg_cancel σ, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have htr' : jacobian α (-α) p.1 p.2 0 0 + jacobian α (-α) p.1 p.2 1 1 = 0 := by
    simpa only [Matrix.trace_fin_two] using htr
  have hdet' : jacobian α (-α) p.1 p.2 0 0 * jacobian α (-α) p.1 p.2 1 1 -
      jacobian α (-α) p.1 p.2 0 1 * jacobian α (-α) p.1 p.2 1 0 = -(σ ^ 2) := by
    rw [← Matrix.det_fin_two, hσ_sq, neg_neg]
  rw [htr', hdet', show μ ^ 2 - ((0 : ℝ) : ℂ) * μ + ((-(σ ^ 2) : ℝ) : ℂ) =
      (μ - (σ : ℂ)) * (μ - (-(σ : ℂ))) by push_cast; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- No point on `p.1 = -p.2` is locally asymptotically stable in forward or backward time. -/
theorem reversing_not_asymptoticallyStable_on_line (α lam : ℝ) {p : ℝ × ℝ} (hp : p.1 = -p.2) :
    ¬ ODE.IsLocallyAsymptoticallyStable (vectorField α (-α) lam 0) p ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (-vectorField α (-α) lam 0) p :=
  ODE.not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed
    (locallyLipschitzOn_vectorField α (-α) lam 0 univ)
    (isReversingSymmetry_vectorField α lam) (antiDiagReflect_eq_self_iff.mpr hp)

/-- Off-line attractor/repellor pairing: `p` is a forward attractor if and only if
`antiDiagReflect p` is a backward attractor, and any such pair lies strictly off `x = -y`. -/
theorem reversing_attractor_repellor_pair_iff (α lam : ℝ) (p : ℝ × ℝ) :
    (ODE.IsLocallyAsymptoticallyStable (vectorField α (-α) lam 0) p ↔
      ODE.IsLocallyAsymptoticallyStable (-vectorField α (-α) lam 0) (antiDiagReflect p)) ∧
    (ODE.IsLocallyAsymptoticallyStable (vectorField α (-α) lam 0) p →
      p.1 ≠ -p.2 ∧ antiDiagReflect p ≠ p) := by
  have hiff : ODE.IsLocallyAsymptoticallyStable (vectorField α (-α) lam 0) p ↔
      ODE.IsLocallyAsymptoticallyStable (-vectorField α (-α) lam 0) (antiDiagReflect p) := by
    simpa only [antiDiagReflect_involutive] using
      ODE.isLocallyAsymptoticallyStable_reversing_iff
        (isReversingSymmetry_vectorField α lam) (antiDiagReflect p)
  refine ⟨hiff, fun hstab ↦ ?_⟩
  have hne : p.1 ≠ -p.2 := fun hp ↦ (reversing_not_asymptoticallyStable_on_line α lam hp).1 hstab
  exact ⟨hne, mt antiDiagReflect_eq_self_iff.mp hne⟩

/-- Neutral Floquet stability of symmetric periodic orbits: every nonconstant `T`-periodic orbit
crossing `x = -y` at `t = 0` satisfies `γ (-t) = antiDiagReflect (γ t)`, crosses `x = -y` at
`T / 2`, and has zero trace integral, monodromy `det = 1`, monodromy `trace = 2`, and unit Floquet
multipliers. -/
theorem reversing_periodicOrbit_neutral_stability {α lam T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsPeriodicOrbit (vectorField α (-α) lam 0) T γ)
    (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂) (hfix : (γ 0).1 = -(γ 0).2) :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ jacobian α (-α) (γ t).1 (γ t).2
    (∀ t, γ (-t) = antiDiagReflect (γ t)) ∧ (γ (T / 2)).1 = -(γ (T / 2)).2 ∧
      ∫ t in (0 : ℝ)..T, (A t).trace = 0 ∧ (TauCeti.monodromyOp A T 0).det = 1 ∧
      (TauCeti.monodromyOp A T 0).trace = 2 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ TauCeti.monodromyOp A T 0 *ᵥ v = v) ∧
      ∀ μ : ℂ, ((TauCeti.monodromyOp A T 0).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 1 := by
  intro A
  have hf : ContDiff ℝ 1 (vectorField α (-α) lam 0) :=
    (contDiff_vectorField α (-α) lam 0).of_le le_top
  have hR := isReversingSymmetry_vectorField α lam
  have hfixR : antiDiagReflect (γ 0) = γ 0 := antiDiagReflect_eq_self_iff.mpr hfix
  have hA : ∀ t, HasFDerivAt (vectorField α (-α) lam 0) (ODE.prodMatrixCLM (A t)) (γ t) :=
    fun t ↦ hasFDerivAt_vectorField α (-α) lam 0 (γ t)
  obtain ⟨hsymm, hhalf⟩ := ODE.periodic_reversing_symm_of_fixed
    (locallyLipschitzOn_vectorField α (-α) lam 0 univ) hR hγ hfixR
  have hdet := ODE.det_monodromyOp_eq_one_of_isReversingSymmetry hf hR hγ hfixR hA
  have htr := ODE.trace_monodromyOp_eq_two_of_isReversingSymmetry hf hR hγ hfixR hnc hA
  refine ⟨hsymm, antiDiagReflect_eq_self_iff.mp hhalf,
    ODE.integral_trace_eq_zero_of_isReversingSymmetry hf hR hγ hfixR hA, hdet, htr,
    ODE.exists_ne_zero_monodromyOp_mulVec_of_isReversingSymmetry hf hγ hnc hA, fun μ ↦ ?_⟩
  let M := TauCeti.monodromyOp A T 0
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have htrM : M 0 0 + M 1 1 = 2 := by simpa only [Matrix.trace_fin_two] using htr
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa only [Matrix.det_fin_two] using hdet
  have hfac : μ ^ 2 - ((2 : ℝ) : ℂ) * μ + ((1 : ℝ) : ℂ) = (μ - 1) ^ 2 := by push_cast; ring
  rw [htrM, hdetM, hfac, sq_eq_zero_iff, sub_eq_zero]

/-- Local `C¹` 1-parameter family of symmetric periodic orbits: every nonconstant `T`-periodic
orbit starting on `x = -y` embeds into a `C¹` family `Γ s` starting at `(s, -s)` with half-period
`τ s`. -/
theorem reversing_exists_periodicOrbit_family {α lam T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsPeriodicOrbit (vectorField α (-α) lam 0) T γ)
    (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂) (hfix : (γ 0).1 = -(γ 0).2) :
    ∃ ε > 0, ∃ τ : ℝ → ℝ, ∃ Γ : ℝ → ℝ → ℝ × ℝ,
      τ (γ 0).1 = T / 2 ∧ ContDiffAt ℝ 1 τ (γ 0).1 ∧
      ∀ s ∈ Ioo ((γ 0).1 - ε) ((γ 0).1 + ε),
        0 < τ s ∧ Γ s 0 = (s, -s) ∧ (Γ s (τ s)).1 = -(Γ s (τ s)).2 ∧
          ODE.IsPeriodicOrbit (vectorField α (-α) lam 0) (2 * τ s) (Γ s) ∧
          ∃ t₁ t₂, Γ s t₁ ≠ Γ s t₂ := by
  have hs₀ : γ 0 = (γ 0).1 • ((1 : ℝ), (-1 : ℝ)) := by ext <;> simp; linarith
  obtain ⟨ε, hε, τ, Γ, hτ0, hτ_cd, hfam⟩ :=
    ODE.exists_periodicOrbit_family_of_isReversingSymmetry_of_fixed
      ((contDiff_vectorField α (-α) lam 0).of_le le_top) (isReversingSymmetry_vectorField α lam)
      antiDiagReflect_ne_id antiDiagReflect_ne_neg_id hγ hnc (by simp) hs₀
  refine ⟨ε, hε, τ, Γ, hτ0, hτ_cd, fun s hs ↦ ?_⟩
  obtain ⟨hτs, hΓ0, hΓhalf, hper, hnc_s⟩ := hfam s hs
  exact ⟨hτs, by simpa using hΓ0, antiDiagReflect_eq_self_iff.mp hΓhalf, hper, hnc_s⟩

end ReversingDegeneracy

section SwapSymmetryAndQuarticBreaking

/-- Exact swap-symmetry parameter locus: `vectorField α β lam gam` commutes with `Prod.swap` iff
`β = α ∧ gam = 0`. -/
theorem prodSwap_vectorField_eq_iff (α β lam gam : ℝ) :
    (∀ p : ℝ × ℝ, Prod.swap (vectorField α β lam gam p) = vectorField α β lam gam (Prod.swap p)) ↔
      β = α ∧ gam = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hβ, hgam⟩ p ↦ by rw [hβ, hgam, prodComm_vectorField, neg_zero]⟩
  have h00 := congrArg Prod.fst (h (0, 0)); have h10 := congrArg Prod.fst (h (1, 0))
  simp at h00 h10; exact ⟨by linarith, by linarith⟩

/-- Flow-invariance of the diagonal `x = y`: for `β = α` and `gam = 0`, `{p | p.1 = p.2}` is
positively flow-invariant via `ODE.eqOn_Ici_of_locallyLipschitzOn`. -/
theorem isPositivelyInvariant_diagonal_vectorField (α lam : ℝ) :
    ODE.IsPositivelyInvariant (vectorField α α lam 0) {p : ℝ × ℝ | p.1 = p.2} ∧
      ∀ (x : ℝ → ℝ × ℝ),
        ODE.IsGlobalForwardODESol (vectorField α α lam 0) univ (x 0) x →
          (x 0).1 = (x 0).2 → ∀ t ≥ 0, (x t).1 = (x t).2 := by
  have hinv : ∀ (x : ℝ → ℝ × ℝ),
      ODE.IsGlobalForwardODESol (vectorField α α lam 0) univ (x 0) x →
        (x 0).1 = (x 0).2 → ∀ t ≥ 0, (x t).1 = (x t).2 := fun x hx hx0 t ht ↦ by
    let y : ℝ → ℝ × ℝ := fun s ↦ Prod.swap (x s)
    have hy : ODE.IsGlobalForwardODESol (vectorField α α lam 0) univ (x 0) y := by
      refine ⟨Prod.ext hx0.symm hx0, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have hd := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
        |>.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      exact hd.congr_deriv (by
        change Prod.swap (vectorField α α lam 0 (x s)) = vectorField α α lam 0 (Prod.swap (x s))
        rw [prodComm_vectorField, neg_zero])
    exact congrArg Prod.fst (ODE.eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_vectorField α α lam 0 univ) hx hy ht)
  exact ⟨ODE.isPositivelyInvariant_iff.mpr hinv, hinv⟩

/-- Diagonal reduction to `scalarSaddleNodeField`: along `(u t, u t)`, completing the square
`w = u + α` reduces `vectorField α α lam 0` to `scalarSaddleNodeField (-(lam + α ^ 2))`. -/
theorem diagonal_hasDerivAt_iff_scalarSaddleNodeField (α lam : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (u s, u s)) (vectorField α α lam 0 (u t, u t)) t ↔
      HasDerivAt (fun s ↦ u s + α) (scalarSaddleNodeField (-(lam + α ^ 2)) (u t + α)) t := by
  have halg : u t ^ 2 - lam + 2 * α * u t = scalarSaddleNodeField (-(lam + α ^ 2)) (u t + α) := by
    rw [scalarSaddleNodeField_apply]; ring
  rw [hasDerivAt_prod_iff]
  simp only [vectorField_apply, sub_zero, add_zero, halg, and_self]
  exact ⟨fun hu ↦ hu.add_const α,
    fun hw ↦ by simpa only [add_sub_cancel_right] using hw.sub_const α⟩

private lemma isLittleO_monomial_pair {n : ℕ} (hn : 3 ≤ n) (c d : ℝ) :
    (fun p : ℝ × ℝ ↦ (c * p.1 ^ n, d * p.2 ^ n)) =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := max |c| |d| + 1
  have hM : 0 < M := by positivity
  filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) (lt_min zero_lt_one (div_pos hε hM))] with p hp
  rw [mem_ball_zero_iff] at hp
  have hp1 : ‖p‖ ≤ 1 := hp.le.trans (min_le_left _ _)
  have hpε : M * ‖p‖ ≤ ε := (le_div_iff₀' hM).mp (hp.le.trans (min_le_right _ _))
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 + k := ⟨n - 3, by omega⟩
  have hpow : ∀ r : ℝ, |r| ≤ ‖p‖ → |r| ^ (3 + k) ≤ ‖p‖ ^ 3 := fun r hr ↦ by
    have hk1 : ‖p‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg p) hp1
    calc |r| ^ (3 + k) ≤ ‖p‖ ^ (3 + k) := pow_le_pow_left₀ (abs_nonneg r) hr (3 + k)
      _ = ‖p‖ ^ 3 * ‖p‖ ^ k := pow_add ‖p‖ 3 k
      _ ≤ ‖p‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = ‖p‖ ^ 3 := mul_one _
  have hbnd : ‖(c * p.1 ^ (3 + k), d * p.2 ^ (3 + k))‖ ≤ M * ‖p‖ ^ 3 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    exact max_le
      (mul_le_mul (by dsimp [M]; linarith [le_max_left |c| |d|])
        (hpow p.1 (le_max_left _ _)) (by positivity) hM.le)
      (mul_le_mul (by dsimp [M]; linarith [le_max_right |c| |d|])
        (hpow p.2 (le_max_right _ _)) (by positivity) hM.le)
  rw [norm_pow, norm_norm]
  nlinarith [sq_nonneg ‖p‖, show M * ‖p‖ ^ 3 = (M * ‖p‖) * ‖p‖ ^ 2 by ring]

/-- Cubic symmetry persistence vs. explicit quartic symmetry breaking:
nonzero odd/symmetric cubic higher-order terms `(c * x ^ 3, -c * y ^ 3)` and
`(c * x ^ 3, c * y ^ 3)` (`c ≠ 0`, `o(‖p‖ ^ 2)`) preserve `IsReversingSymmetry` and `Prod.swap`
equivariance respectively, whereas the homogeneous quartic `hot (x, y) = (x ^ 4, 0)` breaks both
symmetries on `perturbedVectorField`. -/
theorem cubic_persistence_and_quartic_symmetry_breaking (α lam : ℝ) {c : ℝ} (hc : c ≠ 0) :
    let hotRev : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1 ^ 3, -c * p.2 ^ 3)
    let hotSwap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1 ^ 3, c * p.2 ^ 3)
    let hotQuart : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 ^ 4, 0)
    (hotRev ≠ 0 ∧ (hotRev =o[𝓝 (0 : ℝ × ℝ)] fun p ↦ ‖p‖ ^ 2) ∧
      ODE.IsReversingSymmetry (perturbedVectorField α (-α) lam 0 0 0 hotRev) antiDiagReflect) ∧
    (hotSwap ≠ 0 ∧ (hotSwap =o[𝓝 (0 : ℝ × ℝ)] fun p ↦ ‖p‖ ^ 2) ∧
      ∀ p : ℝ × ℝ,
        Prod.swap (perturbedVectorField α α lam 0 0 0 hotSwap p) =
          perturbedVectorField α α lam 0 0 0 hotSwap (Prod.swap p)) ∧
    ((hotQuart =o[𝓝 (0 : ℝ × ℝ)] fun p ↦ ‖p‖ ^ 2) ∧
      ¬ ODE.IsReversingSymmetry (perturbedVectorField α (-α) lam 0 0 0 hotQuart) antiDiagReflect ∧
      ¬ ∀ p : ℝ × ℝ,
        Prod.swap (perturbedVectorField α α lam 0 0 0 hotQuart p) =
          perturbedVectorField α α lam 0 0 0 hotQuart (Prod.swap p)) := by
  intro hotRev hotSwap hotQuart
  refine ⟨⟨fun h0 ↦ hc (by simpa [hotRev] using congrArg Prod.fst (congrFun h0 (1, 0))),
      isLittleO_monomial_pair (by omega) c (-c),
      antiDiagReflect_involutive, fun ⟨x, y⟩ ↦ by ext <;> simp [hotRev] <;> ring⟩,
    ⟨fun h0 ↦ hc (by simpa [hotSwap] using congrArg Prod.fst (congrFun h0 (1, 0))),
      isLittleO_monomial_pair (by omega) c c,
      fun ⟨x, y⟩ ↦ by simp [hotSwap]⟩,
    ⟨by simpa only [one_mul, zero_mul] using isLittleO_monomial_pair (n := 4) (by omega) 1 0,
      fun hR ↦ by have h10 := congrArg Prod.snd (hR.2 (1, 0)); norm_num [hotQuart] at h10,
      fun hsw ↦ by have h10 := congrArg Prod.snd (hsw (1, 0)); norm_num [hotQuart] at h10⟩⟩

end SwapSymmetryAndQuarticBreaking

end Papers.arxiv_2605_03557

end
