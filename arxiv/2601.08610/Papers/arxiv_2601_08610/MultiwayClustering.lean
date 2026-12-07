module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.MissingTest
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Multi-Way Clustered Permutation Inference, Irregular Designs, and Variance Scaling

This module formalizes the multi-way clustered extensions of the invariant permutation test
(three-way random-effects exchangeability, panel models with arbitrary deterministic time trends,
two-way layouts with variable cell sizes, and subsampled irregular designs via threshold
missingness masks), together with the random-feature intracluster correlation calibration and
dyad-level versus node-level effective variance scaling from Guo, Toulis, and Wang (2026),
*Finite-sample Valid Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `threeWayIdxEquiv`, `threeWayStackVec`, `threeWayStackMatrix`, `threeWayIndexPerm`,
  `IsThreeWayExchangeable`, `ThreeWayRandomEffectsSpace`, `threeWayRandomEffectsMeasure`,
  `threeWayRandomEffectsError`, `isThreeWayExchangeable_threeWayRandomEffectsError`,
  `threeWayAlgPerm`, `threeWayIptPValue_valid`, `threeWayIptConfidenceRegion_coverage`: Three-way
  stacked regression, three-way exchangeability, and unconditional validity and coverage.
* `IsPanelExchangeable`, `IsThreeWayExchangeable.isPanelExchangeable`, `PanelRandomEffectsSpace`,
  `panelRandomEffectsMeasure`, `panelRandomEffectsError`,
  `isPanelExchangeable_panelRandomEffectsError`, `panelAlgPerm`, `panelIptPValue_valid`,
  `panelIptConfidenceRegion_coverage`: Panel exchangeability with arbitrary time trends and
  unconditional validity and coverage.
* `twoWayLayoutSize`, `TwoWayLayoutIdx`, `twoWayLayoutIdxEquiv`, `twoWayLayoutStackVec`,
  `IsWithinCellExchangeable`, `twoWayLayoutCellError`,
  `isWithinCellExchangeable_twoWayLayoutCellError`, `not_isWithinCellExchangeable_sharedIndexError`,
  `withinCellIptPValue_sharedIndex_typeI_violation`, `withinCellIndexPerm`, `withinCellAlgPerm`,
  `withinCellIptPValue_valid`, `withinCellIptConfidenceRegion_coverage`: Variable-cell-size two-way
  layouts, within-cell exchangeability, shared-index counterexamples, and validity/coverage.
* `irregularThresholdMask`, `irregularBlockStackVec`, `irregularDesignPerm`,
  `irregularDesignIptPValue_valid`, `irregularDesignIptConfidenceRegion_coverage`,
  `fig2CellCounts`, `irregularThresholdMask_fig2CellCounts`, `fig2_active_block_spec`,
  `fig2RetainedCounts`, `sum_fig2CellCounts_and_retainedCounts`, `fig2ActiveBlock`,
  `isDisjointBlockFamily_fig2ActiveBlock`, `irregularDesignIptPValue_valid_fig2`: Irregular
  rectangular $m \times n$ two-way designs, threshold-mask subsampling validity, and the
  $2 \times 3$ active-block example.
* `simuClusterVar₁`, `simuClusterVar₂`, `simuClusterVar_total`, `simuClusterVar₁_corr_ratio`,
  `simuClusterVar₂_corr_ratio`, `simuClusterVar_simulation_regimes`, `simuRandomFeature`,
  `isDoublyExchangeable_simuRandomFeature`, `effectiveVariance`, `effectiveVariance_ratio`,
  `inv_effectiveVariance_anti`: Random-feature cluster correlations and effective variance scaling.

## Source correspondence

* Section 5 and Section 5.1 (Scenario A): Section 1 below.
* Section 5.2 (Scenario B panel models): Section 2 below.
* Section 5.3 (Scenario C two-way layouts with variable cell sizes $\ell_{ij}$): Section 3 below.
* Section 5.4 (Scenario D irregular designs, Figure 1): Section 4 below.
* Section 6.1 and Appendix E:
  Section 5 below.

## Formalization Notes

* Section 5.3 (line 531) states that $\varepsilon_{ijl} = \eta_{ij} + \zeta_l + u_{ijl}$
  satisfies within-cell exchangeability whenever $\eta_{ij}$ are arbitrary and $\zeta_l$ are
  i.i.d. When $\zeta_l$ is non-degenerate, sharing $\zeta_l$ across cells couples replicates with
  the same index $l$ and violates `IsWithinCellExchangeable`
  (`not_isWithinCellExchangeable_sharedIndexError`) as well as finite-sample Type I error control
  (`withinCellIptPValue_sharedIndex_typeI_violation`).
  `twoWayLayoutCellError` models $\varepsilon_{ijl} = \eta_{ij} + u_{ijl}$ ($\zeta_l = 0$).
-/

public section

namespace Papers.arxiv_2601_08610

open MeasureTheory Matrix ProbabilityTheory
open scoped Finset Matrix ProbabilityTheory

/-! ### 1. Three-Way Regression, Random Effects, and Three-Way Exchangeability -/

/-- Lexicographic equivalence `Fin m × Fin n × Fin ℓ ≃ Fin (m * n * ℓ)` for three-way cells. -/
def threeWayIdxEquiv (m n ℓ : ℕ) : Fin m × Fin n × Fin ℓ ≃ Fin (m * n * ℓ) :=
  (Equiv.prodAssoc (Fin m) (Fin n) (Fin ℓ)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin ℓ))).trans finProdFinEquiv)
/-- Stack an $m \times n \times \ell$ three-way scalar array into a vector of length $m n \ell$. -/
def threeWayStackVec {m n ℓ : ℕ} (y : Fin m → Fin n → Fin ℓ → ℝ) : Fin (m * n * ℓ) → ℝ :=
  fun r ↦ let c := (threeWayIdxEquiv m n ℓ).symm r; y c.1 c.2.1 c.2.2
@[simp, grind =] theorem threeWayStackVec_apply {m n ℓ : ℕ} (y : Fin m → Fin n → Fin ℓ → ℝ)
    (r : Fin (m * n * ℓ)) : threeWayStackVec y r = y ((threeWayIdxEquiv m n ℓ).symm r).1
      ((threeWayIdxEquiv m n ℓ).symm r).2.1 ((threeWayIdxEquiv m n ℓ).symm r).2.2 := by rfl
/-- Evaluating `threeWayStackVec y` at `threeWayIdxEquiv m n ℓ (i, j, l)` recovers `y i j l`. -/
@[grind =] theorem threeWayStackVec_threeWayIdxEquiv {m n ℓ : ℕ}
    (y : Fin m → Fin n → Fin ℓ → ℝ) (i : Fin m) (j : Fin n) (l : Fin ℓ) :
    threeWayStackVec y (threeWayIdxEquiv m n ℓ (i, j, l)) = y i j l := by simp [threeWayStackVec]
/-- Measurability of `threeWayStackVec`. -/
theorem measurable_threeWayStackVec (m n ℓ : ℕ) :
    Measurable (threeWayStackVec (m := m) (n := n) (ℓ := ℓ)) := Measurable.of_eval fun r ↦
    (measurable_pi_apply ((threeWayIdxEquiv m n ℓ).symm r).2.2).comp
      ((measurable_pi_apply ((threeWayIdxEquiv m n ℓ).symm r).2.1).comp
        (measurable_pi_apply ((threeWayIdxEquiv m n ℓ).symm r).1))

/-- Stack a three-way covariate array into an $(m n \ell) \times p$ design matrix. -/
def threeWayStackMatrix {m n ℓ p : ℕ} (x : Fin m → Fin n → Fin ℓ → Fin p → ℝ) :
    Matrix (Fin (m * n * ℓ)) (Fin p) ℝ :=
  Matrix.of fun r k ↦ let c := (threeWayIdxEquiv m n ℓ).symm r; x c.1 c.2.1 c.2.2 k
@[simp, grind =] theorem threeWayStackMatrix_apply {m n ℓ p : ℕ}
    (x : Fin m → Fin n → Fin ℓ → Fin p → ℝ) (r : Fin (m * n * ℓ)) (k : Fin p) :
    threeWayStackMatrix x r k = x ((threeWayIdxEquiv m n ℓ).symm r).1
      ((threeWayIdxEquiv m n ℓ).symm r).2.1 ((threeWayIdxEquiv m n ℓ).symm r).2.2 k := by rfl
/-- Stacking $y_{ijl} = x_{ijl}^\top \gamma + d_{ijl}^\top \beta + \varepsilon_{ijl}$ yields
$\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}\beta + \boldsymbol{\varepsilon}$. -/
theorem threeWayStackVec_cellModel_eq_linearOutcomeVec {m n ℓ p d : ℕ}
    (x : Fin m → Fin n → Fin ℓ → Fin p → ℝ) (dCov : Fin m → Fin n → Fin ℓ → Fin d → ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin m → Fin n → Fin ℓ → ℝ) :
    threeWayStackVec (fun i j l ↦ (∑ k : Fin p, x i j l k * γ k) +
        (∑ s : Fin d, dCov i j l s * β s) + ε i j l) =
      linearOutcomeVec (threeWayStackMatrix x) (threeWayStackMatrix dCov) γ β
        (threeWayStackVec ε) := by
  ext r; simp [linearOutcomeVec_apply, Matrix.mulVec, dotProduct]

/-- Permutation on `Fin (m * n * ℓ)` induced by $(\pi, \sigma, \psi) \in S_m \times S_n \times
S_\ell$. -/
def threeWayIndexPerm {m n ℓ : ℕ}
    (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ)) :
    Equiv.Perm (Fin (m * n * ℓ)) := (threeWayIdxEquiv m n ℓ).symm.trans
    ((Equiv.prodCongr π (Equiv.prodCongr σ ψ)).trans (threeWayIdxEquiv m n ℓ))
@[simp, grind =] theorem threeWayIdxEquiv_symm_threeWayIndexPerm {m n ℓ : ℕ}
    (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ))
    (r : Fin (m * n * ℓ)) : (threeWayIdxEquiv m n ℓ).symm (threeWayIndexPerm π σ ψ r) =
      (π ((threeWayIdxEquiv m n ℓ).symm r).1, σ ((threeWayIdxEquiv m n ℓ).symm r).2.1,
       ψ ((threeWayIdxEquiv m n ℓ).symm r).2.2) := by
  simp only [threeWayIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem threeWayIndexPerm_threeWayIdxEquiv {m n ℓ : ℕ}
    (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ))
    (i : Fin m) (j : Fin n) (l : Fin ℓ) :
    threeWayIndexPerm π σ ψ (threeWayIdxEquiv m n ℓ (i, j, l)) =
      threeWayIdxEquiv m n ℓ (π i, σ j, ψ l) := by simp [threeWayIndexPerm]
@[simp, grind =] theorem threeWayIndexPerm_one {m n ℓ : ℕ} :
    threeWayIndexPerm (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n))
      (1 : Equiv.Perm (Fin ℓ)) = 1 := Equiv.ext fun r ↦ by simp [threeWayIndexPerm]
/-- Componentwise composition law for `threeWayIndexPerm`. -/
theorem threeWayIndexPerm_trans {m n ℓ : ℕ}
    (π₁ π₂ : Equiv.Perm (Fin m)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (ψ₁ ψ₂ : Equiv.Perm (Fin ℓ)) :
    (threeWayIndexPerm π₁ σ₁ ψ₁).trans (threeWayIndexPerm π₂ σ₂ ψ₂) =
      threeWayIndexPerm (π₁.trans π₂) (σ₁.trans σ₂) (ψ₁.trans ψ₂) := by
  refine Equiv.ext fun r ↦ ?_
  simp only [threeWayIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem permVec_threeWayIndexPerm_threeWayStackVec {m n ℓ : ℕ}
    (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ))
    (y : Fin m → Fin n → Fin ℓ → ℝ) : permVec (threeWayIndexPerm π σ ψ) (threeWayStackVec y) =
      threeWayStackVec (fun i j l ↦ y (π i) (σ j) (ψ l)) := by ext r; simp

/-- Three-way exchangeability: $(\varepsilon_{ijl})$ has law invariant under all
$(\pi, \sigma, \psi) \in S_m \times S_n \times S_\ell$. -/
def IsThreeWayExchangeable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n ℓ : ℕ}
    (ε : Ω → Fin m → Fin n → Fin ℓ → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ)),
    Measure.map (fun ω i j l ↦ ε ω (π i) (σ j) (ψ l)) μ = Measure.map ε μ
@[grind =] theorem isThreeWayExchangeable_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m n ℓ : ℕ} (ε : Ω → Fin m → Fin n → Fin ℓ → ℝ) : IsThreeWayExchangeable μ ε ↔
      ∀ (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ)),
        Measure.map (fun ω i j l ↦ ε ω (π i) (σ j) (ψ l)) μ = Measure.map ε μ := by rfl

/-- Sample space for $\varepsilon_{ijl} = \eta_i + \xi_j + \zeta_l + u_{ijl}$. -/
abbrev ThreeWayRandomEffectsSpace (m n ℓ : ℕ) : Type :=
  (Fin m → ℝ) × (Fin n → ℝ) × (Fin ℓ → ℝ) × (Fin m × Fin n × Fin ℓ → ℝ)
/-- Product law for independent i.i.d. random effects $\eta_i, \xi_j, \zeta_l, u_{ijl}$. -/
noncomputable def threeWayRandomEffectsMeasure {m n ℓ : ℕ} (μ_η μ_ξ μ_ζ μ_u : Measure ℝ) :
    Measure (ThreeWayRandomEffectsSpace m n ℓ) := (Measure.pi fun _ : Fin m ↦ μ_η).prod
    ((Measure.pi fun _ : Fin n ↦ μ_ξ).prod ((Measure.pi fun _ : Fin ℓ ↦ μ_ζ).prod
      (Measure.pi fun _ : Fin m × Fin n × Fin ℓ ↦ μ_u)))
/-- Product probability measure instance for `threeWayRandomEffectsMeasure`. -/
instance instIsProbabilityMeasureThreeWayRandomEffectsMeasure {m n ℓ : ℕ}
    (μ_η μ_ξ μ_ζ μ_u : Measure ℝ) [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ]
    [IsProbabilityMeasure μ_ζ] [IsProbabilityMeasure μ_u] :
    IsProbabilityMeasure (threeWayRandomEffectsMeasure (m := m) (n := n) (ℓ := ℓ)
      μ_η μ_ξ μ_ζ μ_u) := by unfold threeWayRandomEffectsMeasure; infer_instance

/-- Three-way random-effects error array $\varepsilon_{ijl}(\omega) = \eta_i + \xi_j + \zeta_l +
u_{ijl}$. -/
def threeWayRandomEffectsError (m n ℓ : ℕ) (ω : ThreeWayRandomEffectsSpace m n ℓ)
    (i : Fin m) (j : Fin n) (l : Fin ℓ) : ℝ := ω.1 i + ω.2.1 j + ω.2.2.1 l + ω.2.2.2 (i, j, l)
@[simp, grind =] theorem threeWayRandomEffectsError_apply (m n ℓ : ℕ)
    (ω : ThreeWayRandomEffectsSpace m n ℓ) (i : Fin m) (j : Fin n) (l : Fin ℓ) :
    threeWayRandomEffectsError m n ℓ ω i j l =
      ω.1 i + ω.2.1 j + ω.2.2.1 l + ω.2.2.2 (i, j, l) := by rfl
/-- Measurability of `threeWayRandomEffectsError`. -/
theorem measurable_threeWayRandomEffectsError (m n ℓ : ℕ) :
    Measurable (threeWayRandomEffectsError m n ℓ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
    ((((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).add
      ((measurable_pi_apply l).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
      ((measurable_pi_apply (i, j, l)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- The three-way random-effects model with i.i.d. components satisfies `IsThreeWayExchangeable`. -/
theorem isThreeWayExchangeable_threeWayRandomEffectsError {m n ℓ : ℕ} (μ_η μ_ξ μ_ζ μ_u : Measure ℝ)
    [SigmaFinite μ_η] [SigmaFinite μ_ξ] [SigmaFinite μ_ζ] [SigmaFinite μ_u] :
    IsThreeWayExchangeable
      (threeWayRandomEffectsMeasure (m := m) (n := n) (ℓ := ℓ) μ_η μ_ξ μ_ζ μ_u)
      (threeWayRandomEffectsError m n ℓ) := by
  rw [isThreeWayExchangeable_iff]; intro π σ ψ
  have hprod := (measurePreserving_pi_comp_perm μ_η π).prod
    ((measurePreserving_pi_comp_perm μ_ξ σ).prod ((measurePreserving_pi_comp_perm μ_ζ ψ).prod
      (measurePreserving_pi_comp_perm μ_u (Equiv.prodCongr π (Equiv.prodCongr σ ψ)))))
  have hcomp : (fun ω : ThreeWayRandomEffectsSpace m n ℓ ↦
        fun i j l ↦ threeWayRandomEffectsError m n ℓ ω (π i) (σ j) (ψ l)) =
      threeWayRandomEffectsError m n ℓ ∘ Prod.map (fun (g : Fin m → ℝ) (i : Fin m) ↦ g (π i))
        (Prod.map (fun (g : Fin n → ℝ) (j : Fin n) ↦ g (σ j))
          (Prod.map (fun (g : Fin ℓ → ℝ) (l : Fin ℓ) ↦ g (ψ l))
            (fun (g : Fin m × Fin n × Fin ℓ → ℝ) (p : Fin m × Fin n × Fin ℓ) ↦
              g (Equiv.prodCongr π (Equiv.prodCongr σ ψ) p)))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_threeWayRandomEffectsError m n ℓ) hprod.measurable]
  exact congrArg (Measure.map (threeWayRandomEffectsError m n ℓ)) hprod.map_eq

/-- Three-way cyclic block permutation subgroup $\{(\pi_k, \sigma_k, \psi_k)\}_{k=0}^K$ on
`Fin (m * n * ℓ)`. -/
def threeWayAlgPerm {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    (k : Fin (K + 1)) : Equiv.Perm (Fin (m * n * ℓ)) :=
  threeWayIndexPerm (algConstructPerm K π₀ k) (algConstructPerm K σ₀ k) (algConstructPerm K ψ₀ k)
@[simp, grind =] theorem threeWayAlgPerm_zero {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ)) :
    threeWayAlgPerm K π₀ σ₀ ψ₀ 0 = 1 := by simp [threeWayAlgPerm]
/-- Exact cyclic composition law for `threeWayAlgPerm`. -/
theorem threeWayAlgPerm_trans {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    (r s : Fin (K + 1)) : (threeWayAlgPerm K π₀ σ₀ ψ₀ s).trans (threeWayAlgPerm K π₀ σ₀ ψ₀ r) =
      threeWayAlgPerm K π₀ σ₀ ψ₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [threeWayAlgPerm, threeWayIndexPerm_trans, algConstructPerm_trans]
/-- Compatibility of `threeWayAlgPerm K π₀ σ₀ ψ₀` with `cyclicIndexShiftPerm K`. -/
theorem threeWayAlgPerm_cyclicIndexShiftPerm {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    (r s : Fin (K + 1)) : threeWayAlgPerm K π₀ σ₀ ψ₀ (cyclicIndexShiftPerm K r s) =
      (threeWayAlgPerm K π₀ σ₀ ψ₀ s).trans (threeWayAlgPerm K π₀ σ₀ ψ₀ r) := by
  simp only [threeWayAlgPerm, threeWayIndexPerm_trans, algConstructPerm_cyclicIndexShiftPerm]
/-- Existential group-closure form for `threeWayAlgPerm` over `Fin (K + 1)`. -/
theorem threeWayAlgPerm_comp {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    (r s : Fin (K + 1)) : ∃ k : Fin (K + 1), threeWayAlgPerm K π₀ σ₀ ψ₀ k =
      (threeWayAlgPerm K π₀ σ₀ ψ₀ s).trans (threeWayAlgPerm K π₀ σ₀ ψ₀ r) :=
  ⟨cyclicIndexShiftPerm K r s, threeWayAlgPerm_cyclicIndexShiftPerm K π₀ σ₀ ψ₀ r s⟩
/-- When $K + 1 \le m$, $0 < n$, and $0 < \ell$, `threeWayAlgPerm K π₀ σ₀ ψ₀` is injective. -/
theorem injective_threeWayAlgPerm {m n ℓ K : ℕ} (hKm : K + 1 ≤ m) (hn : 0 < n) (hℓ : 0 < ℓ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ)) :
    Function.Injective (threeWayAlgPerm K π₀ σ₀ ψ₀) := fun _ _ hk ↦
  injective_algConstructPerm hKm π₀ (Equiv.ext fun i ↦ by
    have h1 := Equiv.congr_fun hk (threeWayIdxEquiv m n ℓ (i, ⟨0, hn⟩, ⟨0, hℓ⟩))
    simp only [threeWayAlgPerm, threeWayIndexPerm_threeWayIdxEquiv,
      (threeWayIdxEquiv m n ℓ).injective.eq_iff, Prod.mk.injEq] at h1
    exact h1.1)

/-- Distributional invariance of `threeWayStackVec (ε ω)` under `threeWayIndexPerm π σ ψ` whenever
$\varepsilon$ satisfies `IsThreeWayExchangeable`. -/
theorem map_permVec_threeWayIndexPerm_threeWayStackVec_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n ℓ : ℕ}
    {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsThreeWayExchangeable μ ε)
    (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) (ψ : Equiv.Perm (Fin ℓ)) :
    Measure.map (fun ω ↦ permVec (threeWayIndexPerm π σ ψ) (threeWayStackVec (ε ω))) μ =
      Measure.map (fun ω ↦ threeWayStackVec (ε ω)) μ := by
  have hfun : (fun ω ↦ permVec (threeWayIndexPerm π σ ψ) (threeWayStackVec (ε ω))) =
      threeWayStackVec ∘ fun ω i j l ↦ ε ω (π i) (σ j) (ψ l) := by ext ω r; simp
  have hperm_meas : Measurable (fun ω i j l ↦ ε ω (π i) (σ j) (ψ l)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
      (measurable_pi_apply (ψ l)).comp
        ((measurable_pi_apply (σ j)).comp ((measurable_pi_apply (π i)).comp hε_meas))
  rw [hfun, ← Measure.map_map (measurable_threeWayStackVec m n ℓ) hperm_meas,
    (isThreeWayExchangeable_iff μ ε).mp hε_ex π σ ψ,
    Measure.map_map (measurable_threeWayStackVec m n ℓ) hε_meas]; rfl

/-- Finite-sample validity of the three-way permutation test under `IsThreeWayExchangeable` and
$\beta = 0$, for arbitrary dimensions $m, n, \ell, p, d, r, K$. -/
theorem threeWayIptPValue_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n ℓ p d r K : ℕ} [NeZero K]
    (X : Matrix (Fin (m * n * ℓ)) (Fin p) ℝ) (D : Matrix (Fin (m * n * ℓ)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsThreeWayExchangeable μ ε)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    {V : Fin K → Matrix (Fin (m * n * ℓ)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (threeWayAlgPerm K π₀ σ₀ ψ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (threeWayAlgPerm K π₀ σ₀ ψ₀ k.succ))
      (linearOutcomeVec X D γ 0 (threeWayStackVec (ε ω))) ≤ α} ≤ α :=
  iptPValue_valid_of_cyclicPerm μ X D γ ((measurable_threeWayStackVec m n ℓ).comp hε_meas)
    (threeWayAlgPerm_zero K π₀ σ₀ ψ₀) (threeWayAlgPerm_cyclicIndexShiftPerm K π₀ σ₀ ψ₀)
    (fun _ ↦ map_permVec_threeWayIndexPerm_threeWayStackVec_eq hε_meas hε_ex _ _ _) hV hα

/-- Finite-sample $(1 - \alpha)$ confidence region coverage for three-way clustered regression under
`IsThreeWayExchangeable`, for arbitrary dimensions $m, n, \ell, p, d, r, K$. -/
theorem threeWayIptConfidenceRegion_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n ℓ p d r K : ℕ} [NeZero K]
    (X : Matrix (Fin (m * n * ℓ)) (Fin p) ℝ) (D : Matrix (Fin (m * n * ℓ)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsThreeWayExchangeable μ ε)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (ψ₀ : Equiv.Perm (Fin ℓ))
    {V : Fin K → Matrix (Fin (m * n * ℓ)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (threeWayAlgPerm K π₀ σ₀ ψ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ permMat (threeWayAlgPerm K π₀ σ₀ ψ₀ k.succ))
      (linearOutcomeVec X D γ β (threeWayStackVec (ε ω))) α} :=
  iptConfidenceRegion_coverage_of_cyclicPerm μ X D γ β
    ((measurable_threeWayStackVec m n ℓ).comp hε_meas)
    (threeWayAlgPerm_zero K π₀ σ₀ ψ₀) (threeWayAlgPerm_cyclicIndexShiftPerm K π₀ σ₀ ψ₀)
    (fun _ ↦ map_permVec_threeWayIndexPerm_threeWayStackVec_eq hε_meas hε_ex _ _ _) hV hα

/-! ### 2. Panel Models with Arbitrary Time Trends and Panel Exchangeability -/

/-- Panel exchangeability: $(\varepsilon_{ijt})$ has law invariant under all
$(\pi, \sigma) \in S_m \times S_n$ while keeping $t \in \mathrm{Fin}\,\ell$ fixed. -/
def IsPanelExchangeable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n ℓ : ℕ}
    (ε : Ω → Fin m → Fin n → Fin ℓ → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)),
    Measure.map (fun ω i j t ↦ ε ω (π i) (σ j) t) μ = Measure.map ε μ
@[grind =] theorem isPanelExchangeable_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n ℓ : ℕ} (ε : Ω → Fin m → Fin n → Fin ℓ → ℝ) : IsPanelExchangeable μ ε ↔
      ∀ (π : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)),
        Measure.map (fun ω i j t ↦ ε ω (π i) (σ j) t) μ = Measure.map ε μ := by rfl
/-- Full three-way exchangeability implies panel exchangeability. -/
theorem IsThreeWayExchangeable.isPanelExchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n ℓ : ℕ}
    {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (h : IsThreeWayExchangeable μ ε) :
    IsPanelExchangeable μ ε := fun π σ ↦ h π σ 1

/-- Sample space for $\varepsilon_{ijt} = \eta_i + \xi_j + \zeta_t + u_{ijt}$. -/
abbrev PanelRandomEffectsSpace (m n ℓ : ℕ) : Type :=
  (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n × Fin ℓ → ℝ)
/-- Product law for independent i.i.d. row effects $\eta_i$, column effects $\xi_j$, and panel
disturbances $u_{ijt}$. -/
noncomputable def panelRandomEffectsMeasure {m n ℓ : ℕ} (μ_η μ_ξ μ_u : Measure ℝ) :
    Measure (PanelRandomEffectsSpace m n ℓ) := (Measure.pi fun _ : Fin m ↦ μ_η).prod
    ((Measure.pi fun _ : Fin n ↦ μ_ξ).prod (Measure.pi fun _ : Fin m × Fin n × Fin ℓ ↦ μ_u))
/-- Product probability measure instance for `panelRandomEffectsMeasure`. -/
instance instIsProbabilityMeasurePanelRandomEffectsMeasure {m n ℓ : ℕ} (μ_η μ_ξ μ_u : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_u] :
    IsProbabilityMeasure (panelRandomEffectsMeasure (m := m) (n := n) (ℓ := ℓ) μ_η μ_ξ μ_u) := by
  unfold panelRandomEffectsMeasure; infer_instance

/-- Panel error array $\varepsilon_{ijt}(\omega) = \eta_i + \xi_j + \zeta_t + u_{ijt}$ with
arbitrary deterministic time trend $\zeta : \mathrm{Fin}\,\ell \to \mathbb{R}$. -/
def panelRandomEffectsError (m n ℓ : ℕ) (ζ : Fin ℓ → ℝ)
    (ω : PanelRandomEffectsSpace m n ℓ) (i : Fin m) (j : Fin n) (t : Fin ℓ) : ℝ :=
  ω.1 i + ω.2.1 j + ζ t + ω.2.2 (i, j, t)
@[simp, grind =] theorem panelRandomEffectsError_apply (m n ℓ : ℕ) (ζ : Fin ℓ → ℝ)
    (ω : PanelRandomEffectsSpace m n ℓ) (i : Fin m) (j : Fin n) (t : Fin ℓ) :
    panelRandomEffectsError m n ℓ ζ ω i j t = ω.1 i + ω.2.1 j + ζ t + ω.2.2 (i, j, t) := by rfl
/-- Measurability of `panelRandomEffectsError`. -/
theorem measurable_panelRandomEffectsError (m n ℓ : ℕ) (ζ : Fin ℓ → ℝ) :
    Measurable (panelRandomEffectsError m n ℓ ζ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
    ((((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).add measurable_const).add
      ((measurable_pi_apply (i, j, t)).comp (measurable_snd.comp measurable_snd))

/-- For any deterministic time trend $\zeta$, the panel error model with i.i.d. random effects and
disturbances satisfies `IsPanelExchangeable`. -/
theorem isPanelExchangeable_panelRandomEffectsError {m n ℓ : ℕ}
    (μ_η μ_ξ μ_u : Measure ℝ) [SigmaFinite μ_η] [SigmaFinite μ_ξ] [SigmaFinite μ_u]
    (ζ : Fin ℓ → ℝ) : IsPanelExchangeable
      (panelRandomEffectsMeasure (m := m) (n := n) (ℓ := ℓ) μ_η μ_ξ μ_u)
      (panelRandomEffectsError m n ℓ ζ) := by
  rw [isPanelExchangeable_iff]; intro π σ
  have hprod := (measurePreserving_pi_comp_perm μ_η π).prod
    ((measurePreserving_pi_comp_perm μ_ξ σ).prod (measurePreserving_pi_comp_perm μ_u
      (Equiv.prodCongr π (Equiv.prodCongr σ (1 : Equiv.Perm (Fin ℓ))))))
  have hcomp : (fun ω : PanelRandomEffectsSpace m n ℓ ↦
        fun i j t ↦ panelRandomEffectsError m n ℓ ζ ω (π i) (σ j) t) =
      panelRandomEffectsError m n ℓ ζ ∘ Prod.map (fun (g : Fin m → ℝ) (i : Fin m) ↦ g (π i))
        (Prod.map (fun (g : Fin n → ℝ) (j : Fin n) ↦ g (σ j))
          (fun (g : Fin m × Fin n × Fin ℓ → ℝ) (p : Fin m × Fin n × Fin ℓ) ↦
            g (Equiv.prodCongr π (Equiv.prodCongr σ (1 : Equiv.Perm (Fin ℓ))) p))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_panelRandomEffectsError m n ℓ ζ) hprod.measurable]
  exact congrArg (Measure.map (panelRandomEffectsError m n ℓ ζ)) hprod.map_eq

/-- Panel cyclic block permutation subgroup $\{(\pi_k, \sigma_k, 1)\}_{k=0}^K$ on `Fin (m * n * ℓ)`
leaving the time index fixed. -/
def panelAlgPerm {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (k : Fin (K + 1)) :
    Equiv.Perm (Fin (m * n * ℓ)) :=
  threeWayIndexPerm (algConstructPerm K π₀ k) (algConstructPerm K σ₀ k) 1
@[simp, grind =] theorem panelAlgPerm_zero {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) :
    panelAlgPerm (ℓ := ℓ) K π₀ σ₀ 0 = 1 := by simp [panelAlgPerm]
/-- Exact cyclic composition law for `panelAlgPerm`. -/
theorem panelAlgPerm_trans {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (r s : Fin (K + 1)) :
    (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ s).trans (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ r) =
      panelAlgPerm (ℓ := ℓ) K π₀ σ₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [panelAlgPerm, threeWayIndexPerm_trans, algConstructPerm_trans]; rfl
/-- Compatibility of `panelAlgPerm K π₀ σ₀` with `cyclicIndexShiftPerm K`. -/
theorem panelAlgPerm_cyclicIndexShiftPerm {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (r s : Fin (K + 1)) :
    panelAlgPerm (ℓ := ℓ) K π₀ σ₀ (cyclicIndexShiftPerm K r s) =
      (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ s).trans (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ r) := by
  simp only [panelAlgPerm, threeWayIndexPerm_trans, algConstructPerm_cyclicIndexShiftPerm]; rfl
/-- Existential group-closure form for `panelAlgPerm` over `Fin (K + 1)`. -/
theorem panelAlgPerm_comp {m n ℓ : ℕ} (K : ℕ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (r s : Fin (K + 1)) :
    ∃ k : Fin (K + 1), panelAlgPerm (ℓ := ℓ) K π₀ σ₀ k =
      (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ s).trans (panelAlgPerm (ℓ := ℓ) K π₀ σ₀ r) :=
  ⟨cyclicIndexShiftPerm K r s, panelAlgPerm_cyclicIndexShiftPerm K π₀ σ₀ r s⟩
/-- When $K + 1 \le m$, $0 < n$, and $0 < \ell$, `panelAlgPerm K π₀ σ₀` is injective. -/
theorem injective_panelAlgPerm {m n ℓ K : ℕ} (hKm : K + 1 ≤ m) (hn : 0 < n) (hℓ : 0 < ℓ)
    (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) :
    Function.Injective (panelAlgPerm (ℓ := ℓ) K π₀ σ₀) := fun _ _ hk ↦
  injective_algConstructPerm hKm π₀ (Equiv.ext fun i ↦ by
    have h1 := Equiv.congr_fun hk (threeWayIdxEquiv m n ℓ (i, ⟨0, hn⟩, ⟨0, hℓ⟩))
    simp only [panelAlgPerm, threeWayIndexPerm_threeWayIdxEquiv,
      (threeWayIdxEquiv m n ℓ).injective.eq_iff, Prod.mk.injEq] at h1
    exact h1.1)

/-- Distributional invariance of `threeWayStackVec (ε ω)` under `panelAlgPerm K π₀ σ₀ k` whenever
$\varepsilon$ satisfies `IsPanelExchangeable`. -/
theorem map_permVec_panelAlgPerm_threeWayStackVec_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n ℓ : ℕ}
    {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε) (hε_ex : IsPanelExchangeable μ ε)
    (K : ℕ) (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n)) (k : Fin (K + 1)) :
    Measure.map (fun ω ↦ permVec (panelAlgPerm K π₀ σ₀ k) (threeWayStackVec (ε ω))) μ =
      Measure.map (fun ω ↦ threeWayStackVec (ε ω)) μ := by
  have hfun : (fun ω ↦ permVec (panelAlgPerm K π₀ σ₀ k) (threeWayStackVec (ε ω))) =
      threeWayStackVec ∘
        fun ω i j t ↦ ε ω (algConstructPerm K π₀ k i) (algConstructPerm K σ₀ k j) t := by
    ext ω r; simp [panelAlgPerm]
  have hperm_meas : Measurable (fun ω i j t ↦
        ε ω (algConstructPerm K π₀ k i) (algConstructPerm K σ₀ k j) t) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply t).comp ((measurable_pi_apply (algConstructPerm K σ₀ k j)).comp
        ((measurable_pi_apply (algConstructPerm K π₀ k i)).comp hε_meas))
  rw [hfun, ← Measure.map_map (measurable_threeWayStackVec m n ℓ) hperm_meas,
    (isPanelExchangeable_iff μ ε).mp hε_ex (algConstructPerm K π₀ k) (algConstructPerm K σ₀ k),
    Measure.map_map (measurable_threeWayStackVec m n ℓ) hε_meas]; rfl

/-- Finite-sample validity of the panel permutation test under `IsPanelExchangeable` and
$\beta = 0$, for arbitrary dimensions $m, n, \ell, p, d, r, K$. -/
theorem panelIptPValue_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n ℓ p d r K : ℕ} [NeZero K]
    (X : Matrix (Fin (m * n * ℓ)) (Fin p) ℝ) (D : Matrix (Fin (m * n * ℓ)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsPanelExchangeable μ ε) (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n))
    {V : Fin K → Matrix (Fin (m * n * ℓ)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (panelAlgPerm K π₀ σ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (panelAlgPerm K π₀ σ₀ k.succ))
      (linearOutcomeVec X D γ 0 (threeWayStackVec (ε ω))) ≤ α} ≤ α :=
  iptPValue_valid_of_cyclicPerm μ X D γ ((measurable_threeWayStackVec m n ℓ).comp hε_meas)
    (panelAlgPerm_zero K π₀ σ₀) (panelAlgPerm_cyclicIndexShiftPerm K π₀ σ₀)
    (map_permVec_panelAlgPerm_threeWayStackVec_eq hε_meas hε_ex K π₀ σ₀) hV hα

/-- Finite-sample $(1 - \alpha)$ confidence region coverage for panel regression under
`IsPanelExchangeable`, for arbitrary dimensions $m, n, \ell, p, d, r, K$. -/
theorem panelIptConfidenceRegion_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n ℓ p d r K : ℕ} [NeZero K]
    (X : Matrix (Fin (m * n * ℓ)) (Fin p) ℝ) (D : Matrix (Fin (m * n * ℓ)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin m → Fin n → Fin ℓ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsPanelExchangeable μ ε) (π₀ : Equiv.Perm (Fin m)) (σ₀ : Equiv.Perm (Fin n))
    {V : Fin K → Matrix (Fin (m * n * ℓ)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (panelAlgPerm K π₀ σ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ permMat (panelAlgPerm K π₀ σ₀ k.succ))
      (linearOutcomeVec X D γ β (threeWayStackVec (ε ω))) α} :=
  iptConfidenceRegion_coverage_of_cyclicPerm μ X D γ β
    ((measurable_threeWayStackVec m n ℓ).comp hε_meas)
    (panelAlgPerm_zero K π₀ σ₀) (panelAlgPerm_cyclicIndexShiftPerm K π₀ σ₀)
    (map_permVec_panelAlgPerm_threeWayStackVec_eq hε_meas hε_ex K π₀ σ₀) hV hα

/-! ### 3. Two-Way Layouts with Variable Cell Sizes $\ell_{ij}$ -/

/-- Total observation count $N = \sum_{i,j} \ell_{ij}$ in a variable-cell-size two-way layout. -/
def twoWayLayoutSize {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) : ℕ :=
  ∑ p : Fin m × Fin n, ℓCell p.1 p.2
/-- Sigma type $\Sigma_{(i,j)} \mathrm{Fin}(\ell_{ij})$ indexing individual layout observations. -/
abbrev TwoWayLayoutIdx {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) : Type :=
  Σ p : Fin m × Fin n, Fin (ℓCell p.1 p.2)
/-- Cardinality of `TwoWayLayoutIdx ℓCell` equals `twoWayLayoutSize ℓCell`. -/
theorem card_twoWayLayoutIdx {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) :
    Fintype.card (TwoWayLayoutIdx ℓCell) = twoWayLayoutSize ℓCell := by
  simp [TwoWayLayoutIdx, twoWayLayoutSize]
/-- Equivalence between `TwoWayLayoutIdx ℓCell` and `Fin (twoWayLayoutSize ℓCell)`. -/
noncomputable def twoWayLayoutIdxEquiv {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) :
    TwoWayLayoutIdx ℓCell ≃ Fin (twoWayLayoutSize ℓCell) :=
  (Fintype.equivFin (TwoWayLayoutIdx ℓCell)).trans (finCongr (card_twoWayLayoutIdx ℓCell))

/-- Stack a variable-cell-size two-way layout observation family into `Fin (twoWayLayoutSize
ℓCell) → ℝ`. -/
noncomputable def twoWayLayoutStackVec {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (y : ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ) : Fin (twoWayLayoutSize ℓCell) → ℝ :=
  fun r ↦ let c := (twoWayLayoutIdxEquiv ℓCell).symm r; y c.1.1 c.1.2 c.2
@[simp, grind =] theorem twoWayLayoutStackVec_twoWayLayoutIdxEquiv {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (y : ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ)
    (i : Fin m) (j : Fin n) (l : Fin (ℓCell i j)) :
    twoWayLayoutStackVec ℓCell y (twoWayLayoutIdxEquiv ℓCell ⟨(i, j), l⟩) = y i j l := by
  unfold twoWayLayoutStackVec; dsimp only; rw [Equiv.symm_apply_apply]
/-- Measurability of `twoWayLayoutStackVec ℓCell`. -/
theorem measurable_twoWayLayoutStackVec {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) :
    Measurable (twoWayLayoutStackVec ℓCell) := Measurable.of_eval fun r ↦
    (measurable_pi_apply ((twoWayLayoutIdxEquiv ℓCell).symm r).2).comp
      ((measurable_pi_apply ((twoWayLayoutIdxEquiv ℓCell).symm r).1.2).comp
        (measurable_pi_apply ((twoWayLayoutIdxEquiv ℓCell).symm r).1.1))

/-- Within-cell exchangeability: $(\varepsilon_{ijl})$ has law invariant under independent
within-cell permutations $\psi_{ij} \in \mathrm{Perm}(\mathrm{Fin}(\ell_{ij}))$. -/
def IsWithinCellExchangeable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ)
    (ε : Ω → ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ) : Prop :=
  ∀ (ψ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))),
    Measure.map (fun ω i j l ↦ ε ω i j (ψ i j l)) μ = Measure.map ε μ
@[grind =] theorem isWithinCellExchangeable_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (ε : Ω → ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ) : IsWithinCellExchangeable μ ℓCell ε ↔
      ∀ (ψ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))),
        Measure.map (fun ω i j l ↦ ε ω i j (ψ i j l)) μ = Measure.map ε μ := by rfl

/-- Two-way layout error $\varepsilon_{ijl}(\omega) = \eta_{ij} + u_{ijl}$ with arbitrary cell
effects $\eta_{ij}$ and within-cell disturbances $u_{ijl}$. -/
def twoWayLayoutCellError {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (η : Fin m → Fin n → ℝ) (ω : TwoWayLayoutIdx ℓCell → ℝ)
    (i : Fin m) (j : Fin n) (l : Fin (ℓCell i j)) : ℝ := η i j + ω ⟨(i, j), l⟩
/-- Measurability of `twoWayLayoutCellError ℓCell η`. -/
theorem measurable_twoWayLayoutCellError {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (η : Fin m → Fin n → ℝ) : Measurable (twoWayLayoutCellError ℓCell η) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
    measurable_const.add (measurable_pi_apply (⟨(i, j), l⟩ : TwoWayLayoutIdx ℓCell))
/-- For any cell effects $\eta$, $\varepsilon_{ijl} = \eta_{ij} + u_{ijl}$ with i.i.d.
$u_{ijl} \sim \mu_u$ satisfies `IsWithinCellExchangeable`. -/
theorem isWithinCellExchangeable_twoWayLayoutCellError {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (η : Fin m → Fin n → ℝ) (μ_u : Measure ℝ) [SigmaFinite μ_u] :
    IsWithinCellExchangeable (Measure.pi fun _ : TwoWayLayoutIdx ℓCell ↦ μ_u) ℓCell
      (twoWayLayoutCellError ℓCell η) := by
  rw [isWithinCellExchangeable_iff]; intro ψ
  let e : Equiv.Perm (TwoWayLayoutIdx ℓCell) :=
    Equiv.sigmaCongrRight fun (p : Fin m × Fin n) ↦ ψ p.1 p.2
  have hmp := measurePreserving_pi_comp_perm μ_u e
  have hcomp : (fun (ω : TwoWayLayoutIdx ℓCell → ℝ) (i : Fin m) (j : Fin n) (l : Fin (ℓCell i j)) ↦
        twoWayLayoutCellError ℓCell η ω i j (ψ i j l)) =
      twoWayLayoutCellError ℓCell η ∘ fun ω c ↦ ω (e c) := rfl
  rw [hcomp, ← Measure.map_map (measurable_twoWayLayoutCellError ℓCell η) hmp.measurable,
    hmp.map_eq]

/-- Induced permutation on `Fin (twoWayLayoutSize ℓCell)` from cell permutations $\psi_{ij}$. -/
noncomputable def withinCellIndexPerm {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (ψ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) :
    Equiv.Perm (Fin (twoWayLayoutSize ℓCell)) := (twoWayLayoutIdxEquiv ℓCell).symm.trans
    ((Equiv.sigmaCongrRight fun (p : Fin m × Fin n) ↦ ψ p.1 p.2).trans (twoWayLayoutIdxEquiv ℓCell))
@[simp, grind =] theorem withinCellIndexPerm_twoWayLayoutIdxEquiv {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (ψ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    (i : Fin m) (j : Fin n) (l : Fin (ℓCell i j)) :
    withinCellIndexPerm ℓCell ψ (twoWayLayoutIdxEquiv ℓCell ⟨(i, j), l⟩) =
      twoWayLayoutIdxEquiv ℓCell ⟨(i, j), ψ i j l⟩ := by simp [withinCellIndexPerm]
@[simp, grind =] theorem withinCellIndexPerm_one {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) :
    withinCellIndexPerm ℓCell (fun _ _ ↦ 1) = 1 := Equiv.ext fun r ↦ by simp [withinCellIndexPerm]
/-- Cellwise composition law for `withinCellIndexPerm`. -/
theorem withinCellIndexPerm_trans {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (ψ₁ ψ₂ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) :
    (withinCellIndexPerm ℓCell ψ₁).trans (withinCellIndexPerm ℓCell ψ₂) =
      withinCellIndexPerm ℓCell (fun i j ↦ (ψ₁ i j).trans (ψ₂ i j)) := by
  refine Equiv.ext fun r ↦ ?_
  simp only [withinCellIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem permVec_withinCellIndexPerm_twoWayLayoutStackVec {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (ψ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    (y : ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ) :
    permVec (withinCellIndexPerm ℓCell ψ) (twoWayLayoutStackVec ℓCell y) =
      twoWayLayoutStackVec ℓCell (fun i j l ↦ y i j (ψ i j l)) := by
  ext r; obtain ⟨⟨⟨i, j⟩, l⟩, rfl⟩ := (twoWayLayoutIdxEquiv ℓCell).surjective r; simp

/-- Concatenated within-cell cyclic block permutation family $\{(\pi_k^{ij})\}_{k=0}^K$ acting on
`Fin (twoWayLayoutSize ℓCell)`. -/
noncomputable def withinCellAlgPerm {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    (k : Fin (K + 1)) : Equiv.Perm (Fin (twoWayLayoutSize ℓCell)) :=
  withinCellIndexPerm ℓCell (fun i j ↦ algConstructPerm K (ψ₀ i j) k)
@[simp, grind =] theorem withinCellAlgPerm_zero {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) :
    withinCellAlgPerm ℓCell K ψ₀ 0 = 1 := by simp [withinCellAlgPerm]
/-- Exact cyclic composition law for `withinCellAlgPerm`. -/
theorem withinCellAlgPerm_trans {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) (r s : Fin (K + 1)) :
    (withinCellAlgPerm ℓCell K ψ₀ s).trans (withinCellAlgPerm ℓCell K ψ₀ r) =
      withinCellAlgPerm ℓCell K ψ₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [withinCellAlgPerm, withinCellIndexPerm_trans, algConstructPerm_trans]
/-- Compatibility of `withinCellAlgPerm ℓCell K ψ₀` with `cyclicIndexShiftPerm K`. -/
theorem withinCellAlgPerm_cyclicIndexShiftPerm {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) (r s : Fin (K + 1)) :
    withinCellAlgPerm ℓCell K ψ₀ (cyclicIndexShiftPerm K r s) =
      (withinCellAlgPerm ℓCell K ψ₀ s).trans (withinCellAlgPerm ℓCell K ψ₀ r) := by
  simp only [withinCellAlgPerm, withinCellIndexPerm_trans, algConstructPerm_cyclicIndexShiftPerm]
/-- Existential group-closure form for `withinCellAlgPerm` over `Fin (K + 1)`. -/
theorem withinCellAlgPerm_comp {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) (r s : Fin (K + 1)) :
    ∃ k : Fin (K + 1), withinCellAlgPerm ℓCell K ψ₀ k =
      (withinCellAlgPerm ℓCell K ψ₀ s).trans (withinCellAlgPerm ℓCell K ψ₀ r) :=
  ⟨cyclicIndexShiftPerm K r s, withinCellAlgPerm_cyclicIndexShiftPerm ℓCell K ψ₀ r s⟩
/-- When some cell $(i, j)$ satisfies $K + 1 \le \ell_{ij}$, `withinCellAlgPerm ℓCell K ψ₀` is
injective. -/
theorem injective_withinCellAlgPerm {m n K : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    (hcell : ∃ (i : Fin m) (j : Fin n), K + 1 ≤ ℓCell i j) :
    Function.Injective (withinCellAlgPerm ℓCell K ψ₀) := by
  rcases hcell with ⟨i, j, hKij⟩; intro k₁ k₂ hk
  refine injective_algConstructPerm hKij (ψ₀ i j) (Equiv.ext fun l ↦ ?_)
  have h1 := Equiv.congr_fun hk (twoWayLayoutIdxEquiv ℓCell ⟨(i, j), l⟩)
  simp only [withinCellAlgPerm, withinCellIndexPerm_twoWayLayoutIdxEquiv,
    (twoWayLayoutIdxEquiv ℓCell).injective.eq_iff] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

/-- Distributional invariance of `twoWayLayoutStackVec ℓCell (ε ω)` under
`withinCellAlgPerm ℓCell K ψ₀ k` whenever $\varepsilon$ satisfies `IsWithinCellExchangeable`. -/
theorem map_permVec_withinCellAlgPerm_twoWayLayoutStackVec_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    {ε : Ω → ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsWithinCellExchangeable μ ℓCell ε) (K : ℕ)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j))) (k : Fin (K + 1)) :
    Measure.map (fun ω ↦ permVec (withinCellAlgPerm ℓCell K ψ₀ k)
      (twoWayLayoutStackVec ℓCell (ε ω))) μ =
      Measure.map (fun ω ↦ twoWayLayoutStackVec ℓCell (ε ω)) μ := by
  have hfun : (fun ω ↦ permVec (withinCellAlgPerm ℓCell K ψ₀ k)
      (twoWayLayoutStackVec ℓCell (ε ω))) = twoWayLayoutStackVec ℓCell ∘
        fun ω i j l ↦ ε ω i j (algConstructPerm K (ψ₀ i j) k l) :=
    funext fun ω ↦ permVec_withinCellIndexPerm_twoWayLayoutStackVec ℓCell
      (fun i j ↦ algConstructPerm K (ψ₀ i j) k) (ε ω)
  have hperm_meas : Measurable (fun ω i j l ↦ ε ω i j (algConstructPerm K (ψ₀ i j) k l)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
      (measurable_pi_apply (algConstructPerm K (ψ₀ i j) k l)).comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hε_meas))
  rw [hfun, ← Measure.map_map (measurable_twoWayLayoutStackVec ℓCell) hperm_meas,
    (isWithinCellExchangeable_iff μ ℓCell ε).mp hε_ex (fun i j ↦ algConstructPerm K (ψ₀ i j) k),
    Measure.map_map (measurable_twoWayLayoutStackVec ℓCell) hε_meas]; rfl

/-- Finite-sample validity of the within-cell permutation test for two-way layouts with arbitrary
cell sizes $\ell_{ij}$ under `IsWithinCellExchangeable` and $\beta = 0$. -/
theorem withinCellIptPValue_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n p d r K : ℕ} [NeZero K] (ℓCell : Fin m → Fin n → ℕ)
    (X : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin p) ℝ)
    (D : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin d) ℝ) (γ : Fin p → ℝ)
    {ε : Ω → ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsWithinCellExchangeable μ ℓCell ε)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    {V : Fin K → Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (withinCellAlgPerm ℓCell K ψ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (withinCellAlgPerm ℓCell K ψ₀ k.succ))
      (linearOutcomeVec X D γ 0 (twoWayLayoutStackVec ℓCell (ε ω))) ≤ α} ≤ α :=
  iptPValue_valid_of_cyclicPerm μ X D γ ((measurable_twoWayLayoutStackVec ℓCell).comp hε_meas)
    (withinCellAlgPerm_zero ℓCell K ψ₀) (withinCellAlgPerm_cyclicIndexShiftPerm ℓCell K ψ₀)
    (map_permVec_withinCellAlgPerm_twoWayLayoutStackVec_eq ℓCell hε_meas hε_ex K ψ₀) hV hα

/-- Finite-sample $(1 - \alpha)$ confidence region coverage for within-cell permutation inference
in two-way layouts with arbitrary cell sizes $\ell_{ij}$. -/
theorem withinCellIptConfidenceRegion_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n p d r K : ℕ} [NeZero K] (ℓCell : Fin m → Fin n → ℕ)
    (X : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin p) ℝ)
    (D : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ)
    {ε : Ω → ∀ (i : Fin m) (j : Fin n), Fin (ℓCell i j) → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsWithinCellExchangeable μ ℓCell ε)
    (ψ₀ : ∀ (i : Fin m) (j : Fin n), Equiv.Perm (Fin (ℓCell i j)))
    {V : Fin K → Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X (permMatrix (withinCellAlgPerm ℓCell K ψ₀ k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ permMat (withinCellAlgPerm ℓCell K ψ₀ k.succ))
      (linearOutcomeVec X D γ β (twoWayLayoutStackVec ℓCell (ε ω))) α} :=
  iptConfidenceRegion_coverage_of_cyclicPerm μ X D γ β
    ((measurable_twoWayLayoutStackVec ℓCell).comp hε_meas)
    (withinCellAlgPerm_zero ℓCell K ψ₀) (withinCellAlgPerm_cyclicIndexShiftPerm ℓCell K ψ₀)
    (map_permVec_withinCellAlgPerm_twoWayLayoutStackVec_eq ℓCell hε_meas hε_ex K ψ₀) hV hα

private lemma rademacherMeasure_singleton_one :
    TauCeti.Probability.rademacherMeasure ({(1 : ℝ)} : Set ℝ) = 1 / 2 := by
  simp [TauCeti.Probability.rademacherMeasure_singleton]

private lemma rademacherMeasure_singleton_neg_one :
    TauCeti.Probability.rademacherMeasure ({(-1 : ℝ)} : Set ℝ) = 1 / 2 := by
  simp [TauCeti.Probability.rademacherMeasure_singleton]

private lemma rademacherMeasure_pair_eq_one :
    TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ) = 1 := by
  have hunion : ({(-1 : ℝ), 1} : Set ℝ) = {-1} ∪ {1} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  have hdisj : Disjoint ({-1} : Set ℝ) {1} := Set.disjoint_singleton.mpr (by norm_num)
  rw [hunion, measure_union hdisj (measurableSet_singleton 1),
    rademacherMeasure_singleton_neg_one, rademacherMeasure_singleton_one]
  exact ENNReal.add_halves 1

private def radSupportRect (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ ({(-1 : ℝ), 1} : Set ℝ)

private lemma measurableSet_radSupportRect (ι : Type*) [Countable ι] :
    MeasurableSet (radSupportRect ι) :=
  MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton (1 : ℝ)).insert (-1)

private lemma measure_pi_radSupportRect (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) (radSupportRect ι) = 1 := by
  rw [radSupportRect, Measure.pi_pi]
  simp [rademacherMeasure_pair_eq_one]

private lemma measure_pi_radSupportRect_compl (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) (radSupportRect ι)ᶜ = 0 := by
  rw [measure_compl (measurableSet_radSupportRect ι) (measure_ne_top _ _),
    measure_pi_radSupportRect, measure_univ, tsub_self]

/-- Counterexample to Section 5.3 (line 531): for $\ell_{ij} \equiv 2$ ($m = 1, n = 2$) and
arbitrary cell effects $\eta_{ij}$, adding a non-degenerate i.i.d. shared index shock
$\zeta_l \sim \mathrm{Rademacher}$ to i.i.d. within-cell disturbances
$u_{ijl} \sim \mathrm{Rademacher}$ in $\varepsilon_{ijl} = \eta_{ij} + \zeta_l + u_{ijl}$
violates `IsWithinCellExchangeable`. -/
theorem not_isWithinCellExchangeable_sharedIndexError (η : Fin 1 → Fin 2 → ℝ) :
    let ℓCell : Fin 1 → Fin 2 → ℕ := fun _ _ ↦ 2
    let μζ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let μu : Measure (TwoWayLayoutIdx ℓCell → ℝ) :=
      Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let ε : (Fin 2 → ℝ) × (TwoWayLayoutIdx ℓCell → ℝ) →
        ∀ (i : Fin 1) (j : Fin 2), Fin (ℓCell i j) → ℝ :=
      fun ω i j l ↦ η i j + ω.1 l + ω.2 ⟨(i, j), l⟩
    ¬ IsWithinCellExchangeable (μζ.prod μu) ℓCell ε := by
  intro ℓCell μζ μu ε hEx
  let S_prod : Set ((Fin 2 → ℝ) × (TwoWayLayoutIdx ℓCell → ℝ)) :=
    radSupportRect (Fin 2) ×ˢ radSupportRect (TwoWayLayoutIdx ℓCell)
  have hS_meas : MeasurableSet S_prod :=
    (measurableSet_radSupportRect (Fin 2)).prod (measurableSet_radSupportRect _)
  have hS_one : (μζ.prod μu) S_prod = 1 := by
    rw [Measure.prod_prod, measure_pi_radSupportRect, measure_pi_radSupportRect, mul_one]
  have hS_compl : (μζ.prod μu) S_prodᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top _ _), hS_one, measure_univ, tsub_self]
  let Y := ∀ (i : Fin 1) (j : Fin 2), Fin (ℓCell i j) → ℝ
  let E : Set Y := {f | f 0 0 0 - η 0 0 = 2 ∧ f 0 1 0 - η 0 1 = 2}
  have hE_eq : E = {f : Y | f 0 0 0 - η 0 0 = 2} ∩ {f : Y | f 0 1 0 - η 0 1 = 2} := rfl
  have hE_meas : MeasurableSet E := by
    have h0 : Measurable (fun f : Y ↦ f 0) := measurable_pi_apply (0 : Fin 1)
    have h00 : Measurable (fun f : Y ↦ f 0 0 0) :=
      (measurable_pi_apply (0 : Fin (ℓCell 0 0))).comp ((measurable_pi_apply (0 : Fin 2)).comp h0)
    have h01 : Measurable (fun f : Y ↦ f 0 1 0) :=
      (measurable_pi_apply (0 : Fin (ℓCell 0 1))).comp ((measurable_pi_apply (1 : Fin 2)).comp h0)
    rw [hE_eq]
    exact (measurableSet_eq_fun (h00.sub measurable_const) measurable_const).inter
      (measurableSet_eq_fun (h01.sub measurable_const) measurable_const)
  have hε_meas : Measurable ε :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
      (measurable_const.add ((measurable_pi_apply l).comp measurable_fst)).add
        ((measurable_pi_apply (⟨(i, j), l⟩ : TwoWayLayoutIdx ℓCell)).comp measurable_snd)
  let ψ : ∀ (i : Fin 1) (j : Fin 2), Equiv.Perm (Fin (ℓCell i j)) :=
    fun _ j ↦ if j = 0 then Equiv.swap 0 1 else 1
  let ε' : (Fin 2 → ℝ) × (TwoWayLayoutIdx ℓCell → ℝ) → Y := fun ω i j l ↦ ε ω i j (ψ i j l)
  have hε'_meas : Measurable ε' :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦
      (measurable_const.add ((measurable_pi_apply (ψ i j l)).comp measurable_fst)).add
        ((measurable_pi_apply (⟨(i, j), ψ i j l⟩ : TwoWayLayoutIdx ℓCell)).comp measurable_snd)
  have hmap_eq : (μζ.prod μu) (ε' ⁻¹' E) = (μζ.prod μu) (ε ⁻¹' E) := by
    have hm := congrFun (congrArg (fun m : Measure Y ↦ (m : Set Y → ENNReal))
      ((isWithinCellExchangeable_iff (μζ.prod μu) ℓCell ε).mp hEx ψ)) E
    change Measure.map ε' (μζ.prod μu) E = Measure.map ε (μζ.prod μu) E at hm
    rwa [Measure.map_apply hε'_meas hE_meas, Measure.map_apply hε_meas hE_meas] at hm
  have hrad_val : ∀ x : ℝ, x ∈ ({(-1 : ℝ), 1} : Set ℝ) →
      x ≤ 1 ∧ (x = 1 ↔ x ∈ ({(1 : ℝ)} : Set ℝ)) := by
    intro x hx; rcases hx with rfl | rfl <;> norm_num
  let Rζ₁ : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun l : Fin 2 ↦ if l = 0 then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1}
  let Ru₁ : Set (TwoWayLayoutIdx ℓCell → ℝ) :=
    Set.univ.pi fun c : TwoWayLayoutIdx ℓCell ↦
      if c = ⟨(0, 0), 0⟩ ∨ c = ⟨(0, 1), 0⟩ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1}
  have hinter₁ : (ε ⁻¹' E) ∩ S_prod = Rζ₁ ×ˢ Ru₁ := by
    ext ⟨ζ, u⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, ε,
      S_prod, radSupportRect, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Rζ₁, Ru₁]
    constructor
    · rintro ⟨⟨h00, h01⟩, hζ, hu⟩
      have hζ0 : ζ 0 = 1 := by
        linarith [(hrad_val (ζ 0) (hζ 0)).1, (hrad_val (u ⟨(0, 0), 0⟩) (hu ⟨(0, 0), 0⟩)).1]
      have hu00 : u ⟨(0, 0), 0⟩ = 1 := by linarith
      have hu01 : u ⟨(0, 1), 0⟩ = 1 := by linarith
      refine ⟨fun l ↦ ?_, fun c ↦ ?_⟩
      · split_ifs with hl
        · subst hl; exact (hrad_val (ζ 0) (hζ 0)).2.mp hζ0
        · exact hζ l
      · split_ifs with hc
        · rcases hc with rfl | rfl
          · exact (hrad_val _ (hu _)).2.mp hu00
          · exact (hrad_val _ (hu _)).2.mp hu01
        · exact hu c
    · rintro ⟨hζ, hu⟩
      have hζ0 : ζ 0 = 1 := Set.mem_singleton_iff.mp (by simpa using hζ 0)
      have hu00 : u ⟨(0, 0), 0⟩ = 1 := Set.mem_singleton_iff.mp (by simpa using hu ⟨(0, 0), 0⟩)
      have hu01 : u ⟨(0, 1), 0⟩ = 1 := Set.mem_singleton_iff.mp (by simpa using hu ⟨(0, 1), 0⟩)
      refine ⟨⟨by linarith, by linarith⟩, fun l ↦ ?_, fun c ↦ ?_⟩
      · by_cases hl : l = 0
        · subst hl; simp [hζ0]
        · simpa [hl] using hζ l
      · by_cases hc : c = ⟨(0, 0), 0⟩ ∨ c = ⟨(0, 1), 0⟩
        · rcases hc with rfl | rfl <;> simp [hu00, hu01]
        · simpa [hc] using hu c
  let Rζ₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ ({(1 : ℝ)} : Set ℝ)
  let Ru₂ : Set (TwoWayLayoutIdx ℓCell → ℝ) :=
    Set.univ.pi fun c : TwoWayLayoutIdx ℓCell ↦
      if c = ⟨(0, 0), 1⟩ ∨ c = ⟨(0, 1), 0⟩ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1}
  have hinter₂ : (ε' ⁻¹' E) ∩ S_prod = Rζ₂ ×ˢ Ru₂ := by
    ext ⟨ζ, u⟩
    have hψ0 : ψ 0 0 0 = 1 := by decide
    have hψ1 : ψ 0 1 0 = 0 := by decide
    simp only [Set.mem_inter_iff, Set.mem_preimage, E, ε', ε, hψ0, hψ1, Set.mem_ofPred_eq,
      S_prod, radSupportRect, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, Rζ₂, Ru₂]
    constructor
    · rintro ⟨⟨h00, h01⟩, hζ, hu⟩
      have hζ1 : ζ 1 = 1 := by
        linarith [(hrad_val (ζ 1) (hζ 1)).1, (hrad_val (u ⟨(0, 0), 1⟩) (hu ⟨(0, 0), 1⟩)).1]
      have hζ0 : ζ 0 = 1 := by
        linarith [(hrad_val (ζ 0) (hζ 0)).1, (hrad_val (u ⟨(0, 1), 0⟩) (hu ⟨(0, 1), 0⟩)).1]
      have hu00 : u ⟨(0, 0), 1⟩ = 1 := by linarith
      have hu01 : u ⟨(0, 1), 0⟩ = 1 := by linarith
      refine ⟨fun l ↦ ?_, fun c ↦ ?_⟩
      · fin_cases l
        · exact (hrad_val (ζ 0) (hζ 0)).2.mp hζ0
        · exact (hrad_val (ζ 1) (hζ 1)).2.mp hζ1
      · split_ifs with hc
        · rcases hc with rfl | rfl
          · exact (hrad_val _ (hu _)).2.mp hu00
          · exact (hrad_val _ (hu _)).2.mp hu01
        · exact hu c
    · rintro ⟨hζ, hu⟩
      have hζ0 : ζ 0 = 1 := Set.mem_singleton_iff.mp (hζ 0)
      have hζ1 : ζ 1 = 1 := Set.mem_singleton_iff.mp (hζ 1)
      have hu00 : u ⟨(0, 0), 1⟩ = 1 := Set.mem_singleton_iff.mp (by simpa using hu ⟨(0, 0), 1⟩)
      have hu01 : u ⟨(0, 1), 0⟩ = 1 := Set.mem_singleton_iff.mp (by simpa using hu ⟨(0, 1), 0⟩)
      refine ⟨⟨by linarith, by linarith⟩, fun l ↦ ?_, fun c ↦ ?_⟩
      · simp [Set.mem_singleton_iff.mp (hζ l)]
      · by_cases hc : c = ⟨(0, 0), 1⟩ ∨ c = ⟨(0, 1), 0⟩
        · rcases hc with rfl | rfl <;> simp [hu00, hu01]
        · simpa [hc] using hu c
  have hμ_inter : ∀ A : Set ((Fin 2 → ℝ) × (TwoWayLayoutIdx ℓCell → ℝ)),
      (μζ.prod μu) A = (μζ.prod μu) (A ∩ S_prod) := fun A ↦ by
    have hdiff : (μζ.prod μu) (A \ S_prod) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hS_compl
    rw [← measure_inter_add_sdiff A hS_meas, hdiff, add_zero]
  have hμζ₁ : μζ Rζ₁ = 1 / 2 := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp [rademacherMeasure_pair_eq_one]
  have hμζ₂ : μζ Rζ₂ = 1 / 4 := by
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [rademacherMeasure_singleton_one]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  have hRu_eq : ∀ (c₁ c₂ : TwoWayLayoutIdx ℓCell), c₁ ≠ c₂ →
      μu (Set.univ.pi fun c : TwoWayLayoutIdx ℓCell ↦
        if c = c₁ ∨ c = c₂ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1}) = 1 / 4 := by
    intro c₁ c₂ hcne
    rw [Measure.pi_pi]
    have hsplit : (∏ c : TwoWayLayoutIdx ℓCell,
        TauCeti.Probability.rademacherMeasure
          (if c = c₁ ∨ c = c₂ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1})) =
        (∏ c ∈ ({c₁, c₂} : Finset (TwoWayLayoutIdx ℓCell)),
          TauCeti.Probability.rademacherMeasure
            (if c = c₁ ∨ c = c₂ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1})) *
        (∏ c ∈ Finset.univ \ ({c₁, c₂} : Finset (TwoWayLayoutIdx ℓCell)),
          TauCeti.Probability.rademacherMeasure
            (if c = c₁ ∨ c = c₂ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1})) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff),
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit, Finset.prod_pair hcne]
    simp only [true_or, or_true, ↓reduceIte, rademacherMeasure_singleton_one]
    have hrest : (∏ c ∈ Finset.univ \ ({c₁, c₂} : Finset (TwoWayLayoutIdx ℓCell)),
        TauCeti.Probability.rademacherMeasure
          (if c = c₁ ∨ c = c₂ then ({(1 : ℝ)} : Set ℝ) else {(-1 : ℝ), 1})) = 1 := by
      refine Finset.prod_eq_one fun c hc ↦ ?_
      have hnot : ¬ (c = c₁ ∨ c = c₂) := by
        simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hc
      rw [ite_eq_right hnot, rademacherMeasure_pair_eq_one]
    rw [hrest, mul_one]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  have hne12 : (⟨(0, 0), 0⟩ : TwoWayLayoutIdx ℓCell) ≠ ⟨(0, 1), 0⟩ := by decide
  have hne22 : (⟨(0, 0), 1⟩ : TwoWayLayoutIdx ℓCell) ≠ ⟨(0, 1), 0⟩ := by decide
  have h1 : (μζ.prod μu) (ε ⁻¹' E) = 1 / 8 := by
    rw [hμ_inter (ε ⁻¹' E), hinter₁, Measure.prod_prod, hμζ₁, hRu_eq _ _ hne12]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  have h2 : (μζ.prod μu) (ε' ⁻¹' E) = 1 / 16 := by
    rw [hμ_inter (ε' ⁻¹' E), hinter₂, Measure.prod_prod, hμζ₂, hRu_eq _ _ hne22]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  rw [h1, h2] at hmap_eq
  norm_num at hmap_eq

/-- Counterexample to Section 5.3 (line 531): when cell sizes differ ($\ell_{0,0} = 3,
\ell_{0,1} = 1$, $m = 1, n = 2$) and $\varepsilon_{ijl} = \zeta_l$ with i.i.d.
$\zeta_l \sim \mathrm{Rademacher}$, the within-cell permutation test with $K = 2$ rejects under
$\beta = 0$ at level $\alpha = 2 / 3$ with probability at least $3 / 4 > 2 / 3$. -/
theorem withinCellIptPValue_sharedIndex_typeI_violation :
    let ℓCell : Fin 1 → Fin 2 → ℕ := fun _ j ↦ match j with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1
    let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let ε : (Fin 3 → ℝ) → ∀ (i : Fin 1) (j : Fin 2), Fin (ℓCell i j) → ℝ :=
      fun ζ i j l ↦ ζ ⟨l.val, by
        have hlt := l.isLt; fin_cases i; fin_cases j <;> dsimp [ℓCell] at hlt <;> omega⟩
    let X : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin 0) ℝ := 0
    let D : Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦
        if r = twoWayLayoutIdxEquiv ℓCell ⟨(0, 0), (0 : Fin (ℓCell 0 0))⟩ then 1
        else if r = twoWayLayoutIdxEquiv ℓCell ⟨(0, 1), (0 : Fin (ℓCell 0 1))⟩ then 2 else 0
    let V : Fin 2 → Matrix (Fin (twoWayLayoutSize ℓCell)) (Fin (twoWayLayoutSize ℓCell)) ℝ :=
      fun _ ↦ 1
    let ψ₀ : ∀ (i : Fin 1) (j : Fin 2), Equiv.Perm (Fin (ℓCell i j)) := fun _ _ ↦ 1
    (2 / 3 : ℝ) < μ.real {ζ | iptPValue D V
      (fun k ↦ permMat (withinCellAlgPerm ℓCell 2 ψ₀ k.succ))
      (linearOutcomeVec X D (fun _ ↦ 0) 0 (twoWayLayoutStackVec ℓCell (ε ζ))) ≤ 2 / 3} := by
  intro ℓCell μ ε X D V ψ₀
  let r₀ := twoWayLayoutIdxEquiv ℓCell ⟨(0, 0), (0 : Fin (ℓCell 0 0))⟩
  let r₃ := twoWayLayoutIdxEquiv ℓCell ⟨(0, 1), (0 : Fin (ℓCell 0 1))⟩
  have hr₀₃ : r₀ ≠ r₃ := fun h ↦ by
    have hinj := (twoWayLayoutIdxEquiv ℓCell).injective h
    exact absurd (Sigma.mk.inj_iff.mp hinj).1 (by decide)
  have hdot : ∀ y : Fin (twoWayLayoutSize ℓCell) → ℝ,
      dotProduct (fun r ↦ D r 0) y = y r₀ + 2 * y r₃ := fun y ↦ by
    simp only [dotProduct, D, Matrix.of_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr₀₃.symm, Finset.mem_univ r₃⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase r₀).erase r₃,
        (if r = r₀ then (1 : ℝ) else if r = r₃ then 2 else 0) * y r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr3 : r ≠ r₃ := (Finset.mem_erase.mp hr).1
        have hr0 : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hr0, hr3]
    rw [hrest, add_zero]
    simp [r₀, r₃, hr₀₃.symm]
  have hy_eval : ∀ (ζ : Fin 3 → ℝ),
      linearOutcomeVec X D (fun _ ↦ 0) 0 (twoWayLayoutStackVec ℓCell (ε ζ)) =
        twoWayLayoutStackVec ℓCell (ε ζ) := fun ζ ↦ by
    ext r; simp [linearOutcomeVec_apply, X]
  have hperm_r₀ : ∀ k : Fin 2,
      withinCellAlgPerm ℓCell 2 ψ₀ k.succ r₀ =
        twoWayLayoutIdxEquiv ℓCell
          ⟨(0, 0), (⟨k.val + 1, by have := k.isLt; simp [ℓCell]; omega⟩ : Fin (ℓCell 0 0))⟩ :=
    fun k ↦ by
      dsimp only [r₀, withinCellAlgPerm]
      rw [withinCellIndexPerm_twoWayLayoutIdxEquiv]
      congr 2; ext
      rw [algConstructPerm_apply]
      have hℓ0 : ℓCell 0 0 = 3 := rfl
      change (cyclicBlockPerm (ℓCell 0 0) 2 k.succ.val 0 : ℕ) = k.val + 1
      simp only [coe_cyclicBlockPerm, cyclicBlockIdx_def, Fin.val_zero, hℓ0]
      fin_cases k <;> decide
  have hperm_r₃ : ∀ k : Fin 2,
      withinCellAlgPerm ℓCell 2 ψ₀ k.succ r₃ = r₃ := fun k ↦ by
    dsimp only [r₃, withinCellAlgPerm]
    rw [withinCellIndexPerm_twoWayLayoutIdxEquiv]
    congr 2; ext
    have hlt : (algConstructPerm 2 (ψ₀ 0 1) k.succ (0 : Fin (ℓCell 0 1))).val < 1 :=
      (algConstructPerm 2 (ψ₀ 0 1) k.succ (0 : Fin (ℓCell 0 1))).isLt
    simp only [Fin.val_zero]
    omega
  have hmin_eq : ∀ ζ : Fin 3 → ℝ,
      minorizedStat D V (twoWayLayoutStackVec ℓCell (ε ζ)) = |3 * ζ 0| := fun ζ ↦ by
    have h1 : ∀ j : Fin 2,
        partiallingStat D (V j) (twoWayLayoutStackVec ℓCell (ε ζ)) = |3 * ζ 0| := by
      intro j
      rw [partiallingStat_fin_one]
      have hV1 : (V j)ᵀ = 1 := by simp [V]
      rw [hV1, Matrix.one_mulVec, Matrix.one_mulVec, hdot]
      simp only [r₀, r₃, twoWayLayoutStackVec_twoWayLayoutIdxEquiv, ε, Fin.val_zero]
      change |ζ 0 + 2 * ζ 0| = |3 * ζ 0|
      congr 1; ring
    simp [minorizedStat_def, h1]
  have hstat_eq : ∀ (ζ : Fin 3 → ℝ) (k : Fin 2),
      partiallingStat D (V k) ((permMat (withinCellAlgPerm ℓCell 2 ψ₀ k.succ)).mulVec
        (twoWayLayoutStackVec ℓCell (ε ζ))) = |ζ ⟨k.val + 1, by omega⟩ + 2 * ζ 0| := fun ζ k ↦ by
    rw [partiallingStat_fin_one]
    have hV1 : (V k)ᵀ = 1 := by simp [V]
    rw [hV1, Matrix.one_mulVec, Matrix.one_mulVec, permMat_mulVec, hdot,
      permVec_apply, permVec_apply, hperm_r₀ k, hperm_r₃ k]
    simp only [r₃, twoWayLayoutStackVec_twoWayLayoutIdxEquiv, ε, Fin.val_zero]
    change |ζ ⟨k.val + 1, by omega⟩ + 2 * ζ 0| = _
    rfl
  let E_pos : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ ({(1 : ℝ)} : Set ℝ)
  let E_neg : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ ({(-1 : ℝ)} : Set ℝ)
  let S₀ : Set (Fin 3 → ℝ) := radSupportRect (Fin 3) \ (E_pos ∪ E_neg)
  have hE_pos_meas : MeasurableSet E_pos :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1
  have hE_neg_meas : MeasurableSet E_neg :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton (-1)
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_radSupportRect (Fin 3)).diff (hE_pos_meas.union hE_neg_meas)
  have hsub : S₀ ⊆ {ζ | iptPValue D V
      (fun k ↦ permMat (withinCellAlgPerm ℓCell 2 ψ₀ k.succ))
      (linearOutcomeVec X D (fun _ ↦ 0) 0 (twoWayLayoutStackVec ℓCell (ε ζ))) ≤ 2 / 3} := by
    intro ζ hζ
    simp only [Set.mem_ofPred_eq, hy_eval, iptPValue_def, hmin_eq, hstat_eq]
    rcases hζ with ⟨hsup, hnot⟩
    have hz : ∀ l : Fin 3, ζ l = -1 ∨ ζ l = 1 := fun l ↦ by
      simpa [radSupportRect] using hsup l (Set.mem_univ l)
    have hdiff : ¬ (ζ 0 = ζ 1 ∧ ζ 0 = ζ 2) := by
      rintro ⟨h01, h02⟩
      apply hnot
      rcases hz 0 with h0 | h0
      · right; intro l _; fin_cases l <;> simp [← h01, ← h02, h0]
      · left; intro l _; fin_cases l <;> simp [← h01, ← h02, h0]
    have hcard : (Finset.univ.filter fun k : Fin 2 ↦
        |3 * ζ 0| ≤ |ζ ⟨k.val + 1, by omega⟩ + 2 * ζ 0|).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        dsimp only at ha hb
        change |3 * ζ 0| ≤ |ζ 1 + 2 * ζ 0| at ha
        change |3 * ζ 0| ≤ |ζ 2 + 2 * ζ 0| at hb
        rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> rcases hz 2 with h2 | h2
        all_goals
          simp only [h0, h1, h2] at ha hb hdiff
          first
          | (norm_num at ha; done)
          | (norm_num at hb; done)
          | exact hdiff (And.intro trivial trivial)
      · exfalso
        dsimp only at ha hb
        change |3 * ζ 0| ≤ |ζ 2 + 2 * ζ 0| at ha
        change |3 * ζ 0| ≤ |ζ 1 + 2 * ζ 0| at hb
        rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1 <;> rcases hz 2 with h2 | h2
        all_goals
          simp only [h0, h1, h2] at ha hb hdiff
          first
          | (norm_num at ha; done)
          | (norm_num at hb; done)
          | exact hdiff (And.intro trivial trivial)
      · rfl
    have hcard_real : ((Finset.univ.filter fun k : Fin 2 ↦
        |3 * ζ 0| ≤ |ζ ⟨k.val + 1, by omega⟩ + 2 * ζ 0|).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    have hdiv : (1 + ((Finset.univ.filter fun k : Fin 2 ↦
        |3 * ζ 0| ≤ |ζ ⟨k.val + 1, by omega⟩ + 2 * ζ 0|).card : ℝ)) / 3 ≤ (1 + 1) / 3 := by
      gcongr
    linarith
  have hμ_pos : μ E_pos = 1 / 8 := by
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [rademacherMeasure_singleton_one]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  have hμ_neg : μ E_neg = 1 / 8 := by
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [rademacherMeasure_singleton_neg_one]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by simp; norm_num)
  have hdisj : Disjoint E_pos E_neg := Set.disjoint_left.mpr fun ζ h1 h2 ↦ by
    have hp := h1 0 (Set.mem_univ 0)
    have hn := h2 0 (Set.mem_univ 0)
    simp only [Set.mem_singleton_iff] at hp hn
    linarith
  have hunion_sub : E_pos ∪ E_neg ⊆ radSupportRect (Fin 3) := by
    rintro ζ (h1 | h2) l _
    · simp [Set.mem_singleton_iff.mp (h1 l (Set.mem_univ l))]
    · simp [Set.mem_singleton_iff.mp (h2 l (Set.mem_univ l))]
  have hμ_S₀ : μ S₀ = 3 / 4 := by
    have hle : (1 / 8 + 1 / 8 : ENNReal) ≤ 1 :=
      (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        (by rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; simp; norm_num)
    rw [measure_sdiff hunion_sub (hE_pos_meas.union hE_neg_meas).nullMeasurableSet
      (measure_ne_top _ _), measure_union hdisj hE_neg_meas,
      measure_pi_radSupportRect, hμ_pos, hμ_neg]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      (by rw [ENNReal.toReal_sub_of_le hle (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]; simp; norm_num)
  have hreal_S₀ : μ.real S₀ = 3 / 4 := by
    simp [measureReal_def, hμ_S₀]
  calc (2 / 3 : ℝ) < 3 / 4 := by norm_num
    _ = μ.real S₀ := hreal_S₀.symm
    _ ≤ μ.real _ := measureReal_mono hsub

/-! ### 4. Irregular Two-Way Designs and Threshold Active-Block Subsampling -/

/-- Threshold missingness mask $M_{ij} = \mathbf{1}\{\ell_{ij} \ge L_0\}$ for cell counts
$\ell_{ij}$ and threshold $L_0$. -/
@[expose] def irregularThresholdMask {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ) (L₀ : ℕ)
    (i : Fin m) (j : Fin n) : Bool := decide (L₀ ≤ ℓCell i j)
@[simp, grind =] theorem irregularThresholdMask_eq_true_iff {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (L₀ : ℕ) (i : Fin m) (j : Fin n) :
    irregularThresholdMask ℓCell L₀ i j = true ↔ L₀ ≤ ℓCell i j := decide_eq_true_iff
@[simp, grind =] theorem irregularThresholdMask_eq_false_iff {m n : ℕ}
    (ℓCell : Fin m → Fin n → ℕ) (L₀ : ℕ) (i : Fin m) (j : Fin n) :
    irregularThresholdMask ℓCell L₀ i j = false ↔ ℓCell i j < L₀ := by
  simp [irregularThresholdMask]
/-- Choosing a smaller threshold $L_1 \le L_2$ retains at least as many active cells. -/
theorem irregularThresholdMask_mono {m n : ℕ} (ℓCell : Fin m → Fin n → ℕ)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {i : Fin m} {j : Fin n}
    (h : irregularThresholdMask ℓCell L₂ i j = true) : irregularThresholdMask ℓCell L₁ i j = true :=
  (irregularThresholdMask_eq_true_iff ℓCell L₁ i j).mpr
    (hL.trans ((irregularThresholdMask_eq_true_iff ℓCell L₂ i j).mp h))
/-- Every cell $(i, j)$ in a fully observed block under `irregularThresholdMask ℓCell L₀` satisfies
$L_0 \le \ell_{ij}$. -/
theorem le_ℓCell_of_isFullyObservedBlock_irregularThresholdMask {m n : ℕ}
    {ℓCell : Fin m → Fin n → ℕ} {L₀ : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (h : IsFullyObservedBlock (irregularThresholdMask ℓCell L₀) I J)
    {i : Fin m} {j : Fin n} (hi : i ∈ I) (hj : j ∈ J) : L₀ ≤ ℓCell i j :=
  (irregularThresholdMask_eq_true_iff ℓCell L₀ i j).mp
    ((isFullyObservedBlock_def (irregularThresholdMask ℓCell L₀) I J).mp h i hi j hj)

/-- Stacked subsampled vector of length `blockFamilySize F * L₀` retaining $L_0$ observations per
cell in $F$. -/
noncomputable def irregularBlockStackVec {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (y : Fin m → Fin n → Fin L₀ → ℝ) :
    Fin (blockFamilySize F * L₀) → ℝ := fun r ↦ let p := finProdFinEquiv.symm r
    let c := (blockFamilyIdxEquiv F).symm p.1; y c.2.1.val c.2.2.val p.2
@[simp, grind =] theorem irregularBlockStackVec_finProdFinEquiv {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (y : Fin m → Fin n → Fin L₀ → ℝ)
    (q : Fin Q) (i : ↥(F q).1) (j : ↥(F q).2) (t : Fin L₀) :
    irregularBlockStackVec F y (finProdFinEquiv (blockFamilyIdxEquiv F ⟨q, (i, j)⟩, t)) =
      y i.val j.val t := by
  unfold irregularBlockStackVec; dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
/-- Measurability of `irregularBlockStackVec F`. -/
theorem measurable_irregularBlockStackVec {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    Measurable (irregularBlockStackVec (L₀ := L₀) F) := Measurable.of_eval fun r ↦
    let p := finProdFinEquiv.symm r; let c := (blockFamilyIdxEquiv F).symm p.1
    (measurable_pi_apply p.2).comp
      ((measurable_pi_apply c.2.2.val).comp (measurable_pi_apply c.2.1.val))

/-- Combined block-panel permutation family for irregular designs permuting blocks via
`ciptBlockPerm` while fixing $t \in \mathrm{Fin}\,L_0$. -/
noncomputable def irregularDesignPerm {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) :
    Equiv.Perm (Fin (blockFamilySize F * L₀)) := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (ciptBlockPerm F K π₀ σ₀ k) (1 : Equiv.Perm (Fin L₀))).trans finProdFinEquiv)
@[simp, grind =] theorem irregularDesignPerm_zero {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (K : ℕ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) :
    irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ 0 = 1 := Equiv.ext fun idx ↦ by
  obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective idx; simp [irregularDesignPerm]
/-- Exact cyclic composition law for `irregularDesignPerm`. -/
theorem irregularDesignPerm_trans {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (r s : Fin (K + 1)) :
    (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ s).trans
        (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ r) = irregularDesignPerm (L₀ := L₀) F K π₀ σ₀
        ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := Equiv.ext fun idx ↦ by
  obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp [irregularDesignPerm, ← ciptBlockPerm_trans]
/-- Compatibility of `irregularDesignPerm F K π₀ σ₀` with `cyclicIndexShiftPerm K`. -/
theorem irregularDesignPerm_cyclicIndexShiftPerm {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (K : ℕ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    (r s : Fin (K + 1)) : irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ (cyclicIndexShiftPerm K r s) =
      (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ s).trans
        (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ r) := Equiv.ext fun idx ↦ by
  obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp [irregularDesignPerm, ciptBlockPerm_cyclicIndexShiftPerm]
/-- Existential group-closure form for `irregularDesignPerm` over `Fin (K + 1)`. -/
theorem irregularDesignPerm_comp {m n Q L₀ : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (r s : Fin (K + 1)) : ∃ k : Fin (K + 1),
      irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ k =
        (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ s).trans
          (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀ r) :=
  ⟨cyclicIndexShiftPerm K r s, irregularDesignPerm_cyclicIndexShiftPerm F K π₀ σ₀ r s⟩
/-- When $0 < L_0$ and some block $q$ has $K + 1 \le |I_q|$ and $J_q \ne \emptyset$,
`irregularDesignPerm F K π₀ σ₀` is injective. -/
theorem injective_irregularDesignPerm {m n Q L₀ K : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    (hL₀ : 0 < L₀) (hq : ∃ q : Fin Q, K + 1 ≤ #(F q).1 ∧ (F q).2.Nonempty) :
    Function.Injective (irregularDesignPerm (L₀ := L₀) F K π₀ σ₀) := fun _ _ hk ↦
  injective_ciptBlockPerm F π₀ σ₀ hq (Equiv.ext fun b ↦ by
    have h1 := Equiv.congr_fun hk (finProdFinEquiv (b, ⟨0, hL₀⟩))
    simp only [irregularDesignPerm, Equiv.trans_apply, Equiv.symm_apply_apply,
      finProdFinEquiv.injective.eq_iff, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq] at h1
    exact h1.1)

/-- Permuting `irregularBlockStackVec F y` by `irregularDesignPerm F K π₀ σ₀ k` agrees with
stacking $(i, j, t) \mapsto y_{\pi_k(i), \sigma_k(j), t}$. -/
theorem permVec_irregularDesignPerm_irregularBlockStackVec {m n Q L₀ : ℕ}
    {M : Fin m → Fin n → Bool} {F : Fin Q → Finset (Fin m) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily M F) (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1))
    (y : Fin m → Fin n → Fin L₀ → ℝ) :
    permVec (irregularDesignPerm F K π₀ σ₀ k) (irregularBlockStackVec F y) =
      irregularBlockStackVec F
        (fun i j t ↦ y (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j) t) := by
  ext r; obtain ⟨⟨b, t⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨q, i, j⟩, rfl⟩ := (blockFamilyIdxEquiv F).surjective b
  simp [irregularDesignPerm,
    ciptRowPerm_apply_of_mem hF K π₀ k i.2, ciptColPerm_apply_of_mem hF K σ₀ k j.2]

private lemma map_permVec_irregularDesignPerm_irregularBlockStackVec_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n Q L₀ : ℕ}
    {M : Fin m → Fin n → Bool} {F : Fin Q → Finset (Fin m) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily M F) {ε : Ω → Fin m → Fin n → Fin L₀ → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsPanelExchangeable μ ε) (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) :
    Measure.map (fun ω ↦ permVec (irregularDesignPerm F K π₀ σ₀ k)
      (irregularBlockStackVec F (ε ω))) μ =
      Measure.map (fun ω ↦ irregularBlockStackVec F (ε ω)) μ := by
  have hfun : (fun ω ↦ permVec (irregularDesignPerm F K π₀ σ₀ k)
      (irregularBlockStackVec F (ε ω))) = irregularBlockStackVec F ∘
        fun ω i j t ↦ ε ω (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j) t :=
    funext fun ω ↦ permVec_irregularDesignPerm_irregularBlockStackVec hF K π₀ σ₀ k (ε ω)
  have hperm_meas : Measurable (fun ω i j t ↦
        ε ω (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j) t) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
      (measurable_pi_apply t).comp ((measurable_pi_apply (ciptColPerm hF K σ₀ k j)).comp
        ((measurable_pi_apply (ciptRowPerm hF K π₀ k i)).comp hε_meas))
  rw [hfun, ← Measure.map_map (measurable_irregularBlockStackVec F) hperm_meas,
    (isPanelExchangeable_iff μ ε).mp hε_ex (ciptRowPerm hF K π₀ k) (ciptColPerm hF K σ₀ k),
    Measure.map_map (measurable_irregularBlockStackVec F) hε_meas]; rfl

/-- Finite-sample validity of the subsampled irregular-design permutation test on any disjoint
family of fully observed blocks under `irregularThresholdMask ℓCell L₀` and `IsPanelExchangeable`,
for general rectangular $m \times n$ designs without positivity or block-size restrictions. -/
theorem irregularDesignIptPValue_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n Q L₀ p d r K : ℕ} [NeZero K] {ℓCell : Fin m → Fin n → ℕ}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily (irregularThresholdMask ℓCell L₀) F)
    (X_sub : Matrix (Fin (blockFamilySize F * L₀)) (Fin p) ℝ)
    (D_sub : Matrix (Fin (blockFamilySize F * L₀)) (Fin d) ℝ) (γ : Fin p → ℝ)
    {ε : Ω → Fin m → Fin n → Fin L₀ → ℝ} (hε_meas : Measurable ε) (hε_ex : IsPanelExchangeable μ ε)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F * L₀)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_sub (permMatrix (irregularDesignPerm F K π₀ σ₀ k.succ) X_sub) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D_sub V (fun k ↦ permMat (irregularDesignPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_sub D_sub γ 0 (irregularBlockStackVec F (ε ω))) ≤ α} ≤ α :=
  iptPValue_valid_of_cyclicPerm μ X_sub D_sub γ
    ((measurable_irregularBlockStackVec F).comp hε_meas) (irregularDesignPerm_zero F K π₀ σ₀)
    (irregularDesignPerm_cyclicIndexShiftPerm F K π₀ σ₀)
    (map_permVec_irregularDesignPerm_irregularBlockStackVec_eq hF hε_meas hε_ex K π₀ σ₀) hV hα

/-- Finite-sample $(1 - \alpha)$ confidence region coverage for the subsampled irregular-design
permutation test under `IsPanelExchangeable` on general rectangular $m \times n$ designs. -/
theorem irregularDesignIptConfidenceRegion_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n Q L₀ p d r K : ℕ} [NeZero K] {ℓCell : Fin m → Fin n → ℕ}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily (irregularThresholdMask ℓCell L₀) F)
    (X_sub : Matrix (Fin (blockFamilySize F * L₀)) (Fin p) ℝ)
    (D_sub : Matrix (Fin (blockFamilySize F * L₀)) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ)
    {ε : Ω → Fin m → Fin n → Fin L₀ → ℝ} (hε_meas : Measurable ε) (hε_ex : IsPanelExchangeable μ ε)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F * L₀)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_sub (permMatrix (irregularDesignPerm F K π₀ σ₀ k.succ) X_sub) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D_sub V
      (fun k ↦ permMat (irregularDesignPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_sub D_sub γ β (irregularBlockStackVec F (ε ω))) α} :=
  iptConfidenceRegion_coverage_of_cyclicPerm μ X_sub D_sub γ β
    ((measurable_irregularBlockStackVec F).comp hε_meas) (irregularDesignPerm_zero F K π₀ σ₀)
    (irregularDesignPerm_cyclicIndexShiftPerm F K π₀ σ₀)
    (map_permVec_irregularDesignPerm_irregularBlockStackVec_eq hF hε_meas hε_ex K π₀ σ₀) hV hα

/-- The $2 \times 3$ cell observation count matrix $\ell_{ij}$ for the irregular-design benchmark
with threshold $L_0 = 5$. -/
@[expose] def fig2CellCounts : Fin 2 → Fin 3 → ℕ := ![![5, 15, 0], ![10, 5, 1]]
/-- Applying `irregularThresholdMask` with $L_0 = 5$ to `fig2CellCounts` selects $\{0, 1\} \times
\{0, 1\}$ and masks out column $2$. -/
@[simp, grind =] theorem irregularThresholdMask_fig2CellCounts :
    irregularThresholdMask fig2CellCounts 5 = ![![true, true, false], ![true, true, false]] := by
  decide
/-- Active-block specification for `fig2CellCounts` at threshold $L_0 = 5$. -/
theorem fig2_active_block_spec :
    (∀ (i : Fin 2), ∀ j ∈ ({0, 1} : Finset (Fin 3)),
      irregularThresholdMask fig2CellCounts 5 i j = true ∧ 5 ≤ fig2CellCounts i j) ∧
    (∀ i : Fin 2, irregularThresholdMask fig2CellCounts 5 i 2 = false) := by decide
/-- Retained observation counts after subsampling $L_0 = 5$ per active cell of `fig2CellCounts`. -/
@[expose] def fig2RetainedCounts : Fin 2 → Fin 3 → ℕ :=
  fun i j ↦ if irregularThresholdMask fig2CellCounts 5 i j then 5 else 0
/-- Explicit matrix form of `fig2RetainedCounts`. -/
theorem fig2RetainedCounts_eq : fig2RetainedCounts = ![![5, 5, 0], ![5, 5, 0]] := by decide
/-- Initial observation count ($36$) versus retained count ($20$) across `fig2CellCounts`. -/
theorem sum_fig2CellCounts_and_retainedCounts :
    (∑ i : Fin 2, ∑ j : Fin 3, fig2CellCounts i j) = 36 ∧
      (∑ i : Fin 2, ∑ j : Fin 3, fig2RetainedCounts i j) = 20 := by decide
/-- Active $2 \times 2$ block $\{0, 1\} \times \{0, 1\}$ in the $2 \times 3$ Figure 1 design
(`fig2CellCounts`) at threshold $L_0 = 5$. -/
@[expose] def fig2ActiveBlock : Fin 1 → Finset (Fin 2) × Finset (Fin 3) := ![({0, 1}, {0, 1})]
/-- `fig2ActiveBlock` is a certified `IsDisjointBlockFamily` under
`irregularThresholdMask fig2CellCounts 5`. -/
theorem isDisjointBlockFamily_fig2ActiveBlock :
    IsDisjointBlockFamily (irregularThresholdMask fig2CellCounts 5) fig2ActiveBlock := by
  rw [isDisjointBlockFamily_def]
  refine ⟨fun q ↦ ?_, fun q q' hqq' ↦ absurd (Subsingleton.elim q q') hqq'⟩
  fin_cases q; decide
/-- Finite-sample validity of `irregularDesignIptPValue_valid` instantiated on the rectangular
$2 \times 3$ Figure 1 benchmark (`fig2CellCounts`, $L_0 = 5$, `fig2ActiveBlock`). -/
theorem irregularDesignIptPValue_valid_fig2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p d r K : ℕ} [NeZero K]
    (X_sub : Matrix (Fin (blockFamilySize fig2ActiveBlock * 5)) (Fin p) ℝ)
    (D_sub : Matrix (Fin (blockFamilySize fig2ActiveBlock * 5)) (Fin d) ℝ) (γ : Fin p → ℝ)
    {ε : Ω → Fin 2 → Fin 3 → Fin 5 → ℝ} (hε_meas : Measurable ε) (hε_ex : IsPanelExchangeable μ ε)
    (π₀ : ∀ q : Fin 1, Equiv.Perm (Fin #(fig2ActiveBlock q).1))
    (σ₀ : ∀ q : Fin 1, Equiv.Perm (Fin #(fig2ActiveBlock q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize fig2ActiveBlock * 5)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_sub
        (permMatrix (irregularDesignPerm fig2ActiveBlock K π₀ σ₀ k.succ) X_sub) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D_sub V
      (fun k ↦ permMat (irregularDesignPerm fig2ActiveBlock K π₀ σ₀ k.succ))
      (linearOutcomeVec X_sub D_sub γ 0 (irregularBlockStackVec fig2ActiveBlock (ε ω))) ≤ α} ≤
      α :=
  irregularDesignIptPValue_valid μ isDisjointBlockFamily_fig2ActiveBlock X_sub D_sub γ hε_meas
    hε_ex π₀ σ₀ hV hα

/-! ### 5. Random-Feature Cluster-Correlation Calibration and Effective Variance Scaling -/

/-- Row variance parameter $\sigma_1^2(\phi_1, \phi_2) = \phi_1 / (1 - \phi_1 - \phi_2)$. -/
noncomputable def simuClusterVar₁ (φ₁ φ₂ : ℝ) : ℝ := φ₁ / (1 - φ₁ - φ₂)
/-- Column variance parameter $\sigma_2^2(\phi_1, \phi_2) = \phi_2 / (1 - \phi_1 - \phi_2)$. -/
noncomputable def simuClusterVar₂ (φ₁ φ₂ : ℝ) : ℝ := φ₂ / (1 - φ₁ - φ₂)
/-- Strict positivity of `simuClusterVar₁ φ₁ φ₂` when $0 < \phi_1$ and $\phi_1 + \phi_2 < 1$. -/
theorem simuClusterVar₁_pos {φ₁ φ₂ : ℝ} (h₁ : 0 < φ₁) (hsum : φ₁ + φ₂ < 1) :
    0 < simuClusterVar₁ φ₁ φ₂ := div_pos h₁ (by linarith)
/-- Strict positivity of `simuClusterVar₂ φ₁ φ₂` when $0 < \phi_2$ and $\phi_1 + \phi_2 < 1$. -/
theorem simuClusterVar₂_pos {φ₁ φ₂ : ℝ} (h₂ : 0 < φ₂) (hsum : φ₁ + φ₂ < 1) :
    0 < simuClusterVar₂ φ₁ φ₂ := div_pos h₂ (by linarith)
/-- Total variance $\sigma_1^2 + \sigma_2^2 + 1 = (1 - \phi_1 - \phi_2)^{-1}$. -/
theorem simuClusterVar_total {φ₁ φ₂ : ℝ} (h : 1 - φ₁ - φ₂ ≠ 0) :
    simuClusterVar₁ φ₁ φ₂ + simuClusterVar₂ φ₁ φ₂ + 1 = 1 / (1 - φ₁ - φ₂) := by
  unfold simuClusterVar₁ simuClusterVar₂; field_simp [h]; ring
/-- Row intracluster correlation ratio $\sigma_1^2 / (\sigma_1^2 + \sigma_2^2 + 1) = \phi_1$. -/
@[simp, grind =] theorem simuClusterVar₁_corr_ratio {φ₁ φ₂ : ℝ} (h : 1 - φ₁ - φ₂ ≠ 0) :
    simuClusterVar₁ φ₁ φ₂ / (simuClusterVar₁ φ₁ φ₂ + simuClusterVar₂ φ₁ φ₂ + 1) = φ₁ := by
  rw [simuClusterVar_total h, simuClusterVar₁, div_div_div_cancel_right₀ h, div_one]
/-- Column intracluster correlation ratio $\sigma_2^2 / (\sigma_1^2 + \sigma_2^2 + 1) = \phi_2$. -/
@[simp, grind =] theorem simuClusterVar₂_corr_ratio {φ₁ φ₂ : ℝ} (h : 1 - φ₁ - φ₂ ≠ 0) :
    simuClusterVar₂ φ₁ φ₂ / (simuClusterVar₁ φ₁ φ₂ + simuClusterVar₂ φ₁ φ₂ + 1) = φ₂ := by
  rw [simuClusterVar_total h, simuClusterVar₂, div_div_div_cancel_right₀ h, div_one]
/-- Variance parameters for $(\phi_1, \phi_2) \in \{(0.4, 0.4), (0.05, 0.15), (0.05, 0.9)\}$. -/
theorem simuClusterVar_simulation_regimes :
    (simuClusterVar₁ (2 / 5) (2 / 5) = 2 ∧ simuClusterVar₂ (2 / 5) (2 / 5) = 2) ∧
    (simuClusterVar₁ (1 / 20) (3 / 20) = 1 / 16 ∧ simuClusterVar₂ (1 / 20) (3 / 20) = 3 / 16) ∧
    (simuClusterVar₁ (1 / 20) (9 / 10) = 1 ∧ simuClusterVar₂ (1 / 20) (9 / 10) = 18) := by
  unfold simuClusterVar₁ simuClusterVar₂; norm_num

/-- Random-feature dyadic variable $w_{ij} = \sigma_1 v_{1,i} + \sigma_2 v_{2,j} + v_{3,ij}$. -/
def simuRandomFeature (n : ℕ) (σ₁ σ₂ : ℝ) (ω : RandomEffectsSpace n) (i j : Fin n) : ℝ :=
  σ₁ * ω.1 i + σ₂ * ω.2.1 j + ω.2.2 (i, j)
/-- Measurability of `simuRandomFeature n σ₁ σ₂`. -/
theorem measurable_simuRandomFeature (n : ℕ) (σ₁ σ₂ : ℝ) : Measurable (simuRandomFeature n σ₁ σ₂) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add (measurable_const.mul
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))).add
      ((measurable_pi_apply (i, j)).comp (measurable_snd.comp measurable_snd))
/-- The random-feature dyadic model with i.i.d. components satisfies `IsDoublyExchangeable`. -/
theorem isDoublyExchangeable_simuRandomFeature {n : ℕ} (σ₁ σ₂ : ℝ)
    (μ₁ μ₂ μ₃ : Measure ℝ) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] :
    IsDoublyExchangeable (randomEffectsMeasure (n := n) μ₁ μ₂ μ₃) (simuRandomFeature n σ₁ σ₂) := by
  rw [isDoublyExchangeable_iff, randomEffectsMeasure_def]; intro π σ
  have hprod := (measurePreserving_pi_comp_perm μ₁ π).prod
    ((measurePreserving_pi_comp_perm μ₂ σ).prod
      (measurePreserving_pi_comp_perm μ₃ (Equiv.prodCongr π σ)))
  have hcomp : (fun ω : RandomEffectsSpace n ↦ fun i j : Fin n ↦
        simuRandomFeature n σ₁ σ₂ ω (π i) (σ j)) = simuRandomFeature n σ₁ σ₂ ∘
        Prod.map (fun (g : Fin n → ℝ) (i : Fin n) ↦ g (π i))
          (Prod.map (fun (g : Fin n → ℝ) (j : Fin n) ↦ g (σ j))
            (fun (g : Fin n × Fin n → ℝ) (p : Fin n × Fin n) ↦ g (Equiv.prodCongr π σ p))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_simuRandomFeature n σ₁ σ₂) hprod.measurable]
  exact congrArg (Measure.map (simuRandomFeature n σ₁ σ₂)) hprod.map_eq

/-- Effective variance scaling sample variance by $n^2$ for dyad-level covariates (`true`) and by
$n$ for node-level covariates (`false`). -/
def effectiveVariance (n : ℕ) (isDyadLevel : Bool) (sampleVar : ℝ) : ℝ :=
  if isDyadLevel then (n : ℝ) ^ 2 * sampleVar else (n : ℝ) * sampleVar
@[simp, grind =] theorem effectiveVariance_dyadLevel (n : ℕ) (sampleVar : ℝ) :
    effectiveVariance n true sampleVar = (n : ℝ) ^ 2 * sampleVar := by rfl
@[simp, grind =] theorem effectiveVariance_nodeLevel (n : ℕ) (sampleVar : ℝ) :
    effectiveVariance n false sampleVar = (n : ℝ) * sampleVar := by rfl
/-- A dyad-level covariate has $n$ times the effective variance of a node-level covariate. -/
theorem effectiveVariance_dyad_eq_mul_node (n : ℕ) (sampleVar : ℝ) :
    effectiveVariance n true sampleVar = (n : ℝ) * effectiveVariance n false sampleVar := by
  simp only [effectiveVariance_dyadLevel, effectiveVariance_nodeLevel]; ring
/-- Ratio of dyad-level to node-level effective variance equals $n$ for nonzero $n$ and variance. -/
theorem effectiveVariance_ratio {n : ℕ} {sampleVar : ℝ} (hn : n ≠ 0) (hs : sampleVar ≠ 0) :
    effectiveVariance n true sampleVar / effectiveVariance n false sampleVar = (n : ℝ) := by
  rw [effectiveVariance_dyad_eq_mul_node, mul_div_cancel_right₀]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hs
/-- Inverse effective variance is antitone in the covariate sample variance on $(0, \infty)$. -/
theorem inv_effectiveVariance_anti {n : ℕ} (hn : 0 < n) (isDyadLevel : Bool)
    {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hle : v₁ ≤ v₂) :
    (effectiveVariance n isDyadLevel v₂)⁻¹ ≤ (effectiveVariance n isDyadLevel v₁)⁻¹ := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  cases isDyadLevel
  · simp only [effectiveVariance_nodeLevel]
    exact inv_anti₀ (mul_pos hn_real hv₁) (mul_le_mul_of_nonneg_left hle hn_real.le)
  · simp only [effectiveVariance_dyadLevel]
    have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_real
    exact inv_anti₀ (mul_pos hn_sq hv₁) (mul_le_mul_of_nonneg_left hle hn_sq.le)

end Papers.arxiv_2601_08610
