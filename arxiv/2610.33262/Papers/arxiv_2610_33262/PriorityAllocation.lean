module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.AuditProcess

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Priority-Aware Sampling, Neyman Allocation, and Stratum Refinement

This module formalizes Priority-Aware Sampling (PAS) and optimal variance-minimizing stratum
allocation (`sec:pas`, `prop:neyman`, `eq:pas-allocation`, `app:linear-proofs`, and `alg:pas`)
from `arXiv:2610.33262v2`:

- **Exact-prediction conditional variance (`sec:pas`)**: reduction of `ipwObs_condVar_eq` when
  `predStratumError = 0` to `exactPredCondVar N γ π = N⁻² ∑_g γ_g² / π_g` with
  `γ_g = M_{g,t} σ_{g,t}`.
- **Floorless and floored Neyman allocation (`prop:neyman`)**: Cauchy–Schwarz lower bound
  `(∑_g γ_g)² ≤ ∑_g γ_g² / π_g` with equality at `π_g ∝ γ_g`, global KKT optimality of
  `flooredAlloc ℓ γ ν g = max (ℓ g) (γ g / ν)` subject to `π ≥ ℓ`, and existence and uniqueness
  of the normalizing water-filling level `ν > 0` via the intermediate value theorem.
- **Stratum refinement inequality (`app:linear-proofs`)**: law of total variance across a
  coarsening map `parent : G_fine → G_coarse`, fiberwise Cauchy–Schwarz `∑_{h ∈ fiber g} M_h σ_h
  ≤ M_g σ_g`, and monotonicity of the floorless Neyman variance under refinement.
- **PAS mixture allocation and `alg:pas`**: predicted stratum variance `predStratumVar`, Bernoulli
  standard deviation `predBinaryStd`, the SRS-mixed allocation `pasAllocation`, uniform
  inverse-probability bounds, predictability, `L²` integrability, and `alg:pas` step preservation.

## Main declarations

- `Papers.arxiv_2610_33262.remStd`, `Papers.arxiv_2610_33262.neymanWeight`,
  `Papers.arxiv_2610_33262.exactPredCondVar`,
  `Papers.arxiv_2610_33262.ipwObs_condVar_eq_exact`
- `Papers.arxiv_2610_33262.neyman_floorless_le`,
  `Papers.arxiv_2610_33262.neyman_floorless_eq`,
  `Papers.arxiv_2610_33262.flooredAlloc`,
  `Papers.arxiv_2610_33262.neyman_floored_optimal`,
  `Papers.arxiv_2610_33262.exists_waterfillLevel`,
  `Papers.arxiv_2610_33262.existsUnique_waterfillLevel`
- `Papers.arxiv_2610_33262.stratumFiber`,
  `Papers.arxiv_2610_33262.remSize_coarsening`,
  `Papers.arxiv_2610_33262.remSize_mul_remVar_coarsening`,
  `Papers.arxiv_2610_33262.sum_neymanWeight_fiber_le`,
  `Papers.arxiv_2610_33262.neymanVar_coarsening_le`
- `Papers.arxiv_2610_33262.predStratumVar`, `Papers.arxiv_2610_33262.predStratumStd`,
  `Papers.arxiv_2610_33262.predBinaryStd`,
  `Papers.arxiv_2610_33262.predStratumStd_mislabel_eq`,
  `Papers.arxiv_2610_33262.pasAllocation`,
  `Papers.arxiv_2610_33262.remSize_div_pasAllocation_le`,
  `Papers.arxiv_2610_33262.ipwObs_memLp_two_of_pasAllocation`,
  `Papers.arxiv_2610_33262.isAdaptiveAudit_of_pas`,
  `Papers.arxiv_2610_33262.pasStep_preservation`

## Source correspondence

- `sections/priority_aware_sampling.tex`: `exactPredCondVar`, `ipwObs_condVar_eq_exact`,
  `neyman_floorless_le`, `neyman_floorless_eq`, `flooredAlloc`, `neyman_floored_optimal`,
  `exists_waterfillLevel`, `predBinaryStd`, `predStratumStd_mislabel_eq`, `pasAllocation`.
- `appendices/confidence_sequences_appendices.tex`:
  `remSize_mul_remVar_coarsening`, `sum_neymanWeight_fiber_le`, `neymanVar_coarsening_le`.
- `appendices/algos_experiments.tex`: `predStratumVar`, `predStratumStd`,
  `pasPolicy`, `isAdaptiveAudit_of_pas`, `pasStep_preservation`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_33262

/-! ### Exact-prediction conditional variance and floorless Neyman allocation -/

section ExactVarBase

variable {G : Type*} [Fintype G]

/-- Exact-prediction conditional variance `(1 / N^2) * ∑ g, γ g ^ 2 / π g` (`sec:pas`). -/
noncomputable def exactPredCondVar (N : ℝ) (γ π : G → ℝ) : ℝ :=
  (1 / N ^ 2) * ∑ g : G, γ g ^ 2 / π g

lemma exactPredCondVar_def (N : ℝ) (γ π : G → ℝ) :
    exactPredCondVar N γ π = (1 / N ^ 2) * ∑ g : G, γ g ^ 2 / π g := by rfl

lemma exactPredCondVar_nonneg (N : ℝ) (γ : G → ℝ) {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g) :
    0 ≤ exactPredCondVar N γ π := by
  rw [exactPredCondVar_def]
  exact mul_nonneg (one_div_nonneg.mpr (sq_nonneg N))
    (Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _) (hπ g))

/-- **Floorless Neyman lower bound (`prop:neyman`, `app:linear-proofs`)**: for any probability
distribution `π` supported on `{g | γ g ≠ 0}`, `(∑ g, γ g)^2 ≤ ∑ g, γ g ^ 2 / π g`. -/
theorem neyman_floorless_le {γ π : G → ℝ} (hπ_nonneg : ∀ g, 0 ≤ π g)
    (hπ_pos : ∀ g, γ g ≠ 0 → 0 < π g) (hπ_sum : ∑ g : G, π g = 1) :
    (∑ g : G, γ g) ^ 2 ≤ ∑ g : G, γ g ^ 2 / π g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun g ↦ Real.sqrt (π g)) (fun g ↦ γ g / Real.sqrt (π g))
  have hprod : ∑ g : G, Real.sqrt (π g) * (γ g / Real.sqrt (π g)) = ∑ g : G, γ g := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hγ : γ g = 0
    · simp [hγ]
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos g hγ)).ne'
  have hsq1 : ∑ g : G, Real.sqrt (π g) ^ 2 = 1 := by
    calc ∑ g : G, Real.sqrt (π g) ^ 2
        = ∑ g : G, π g := Finset.sum_congr rfl fun g _ ↦ Real.sq_sqrt (hπ_nonneg g)
      _ = 1 := hπ_sum
  have hsq2 : ∑ g : G, (γ g / Real.sqrt (π g)) ^ 2 = ∑ g : G, γ g ^ 2 / π g := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hπ_nonneg g)]
  rwa [hprod, hsq1, hsq2, one_mul] at hcs

/-- Floorless Neyman lower bound in terms of `exactPredCondVar`. -/
theorem exactPredCondVar_ge_neyman (N : ℝ) {γ π : G → ℝ} (hπ_nonneg : ∀ g, 0 ≤ π g)
    (hπ_pos : ∀ g, γ g ≠ 0 → 0 < π g) (hπ_sum : ∑ g : G, π g = 1) :
    (1 / N ^ 2) * (∑ g : G, γ g) ^ 2 ≤ exactPredCondVar N γ π := by
  rw [exactPredCondVar_def]
  exact mul_le_mul_of_nonneg_left (neyman_floorless_le hπ_nonneg hπ_pos hπ_sum)
    (one_div_nonneg.mpr (sq_nonneg N))

/-- Algebraic Neyman equality when `π g = γ g / ∑ k, γ k` and `∑ k, γ k ≠ 0`. -/
lemma sum_sq_div_neymanProp_eq {γ : G → ℝ} (hsum : ∑ k : G, γ k ≠ 0) :
    ∑ g : G, γ g ^ 2 / (γ g / ∑ k : G, γ k) = (∑ g : G, γ g) ^ 2 := by
  calc ∑ g : G, γ g ^ 2 / (γ g / ∑ k : G, γ k)
      = ∑ g : G, γ g * ∑ k : G, γ k := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hγ : γ g = 0
        · simp [hγ]
        · field_simp [hγ, hsum]
    _ = (∑ g : G, γ g) * ∑ k : G, γ k := (Finset.sum_mul _ _ _).symm
    _ = (∑ g : G, γ g) ^ 2 := (sq _).symm

/-- **Floorless Neyman optimality (`prop:neyman`, `app:linear-proofs`)**: when `0 ≤ γ g` and
`0 < ∑ g, γ g`, the proportional allocation `π g = γ g / ∑ k, γ k` is a valid probability
distribution supported on `{γ g ≠ 0}` and achieves equality `(∑ g, γ g)^2`. -/
theorem neyman_floorless_eq {γ : G → ℝ} (hγ : ∀ g, 0 ≤ γ g) (hsum : 0 < ∑ g : G, γ g) :
    let π : G → ℝ := fun g ↦ γ g / ∑ k : G, γ k
    (∀ g, 0 ≤ π g) ∧ (∀ g, γ g ≠ 0 → 0 < π g) ∧ (∑ g : G, π g = 1) ∧
      ∑ g : G, γ g ^ 2 / π g = (∑ g : G, γ g) ^ 2 := by
  refine ⟨fun g ↦ div_nonneg (hγ g) hsum.le, ?_, ?_, sum_sq_div_neymanProp_eq hsum.ne'⟩
  · intro g hg
    exact div_pos (lt_of_le_of_ne (hγ g) (Ne.symm hg)) hsum
  · rw [← Finset.sum_div, div_self hsum.ne']

/-- Exact-prediction conditional variance equals the Neyman variance at `π g = γ g / ∑ k, γ k`. -/
theorem exactPredCondVar_neyman_eq (N : ℝ) {γ : G → ℝ} (hsum : ∑ k : G, γ k ≠ 0) :
    exactPredCondVar N γ (fun g ↦ γ g / ∑ k : G, γ k) = (1 / N ^ 2) * (∑ g : G, γ g) ^ 2 := by
  rw [exactPredCondVar_def, sum_sq_div_neymanProp_eq hsum]

end ExactVarBase

section ExactVarPop

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Remaining stratum standard deviation `σ_{g,t} = √(σ²_{g,t})`. -/
noncomputable def remStd (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) : ℝ :=
  Real.sqrt (remVar pop D v A g)

lemma remStd_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    remStd pop D v A g = Real.sqrt (remVar pop D v A g) := by rfl

lemma remStd_nonneg (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    0 ≤ remStd pop D v A g :=
  Real.sqrt_nonneg _

@[simp]
lemma remStd_sq (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    remStd pop D v A g ^ 2 = remVar pop D v A g := by
  rw [remStd_def, Real.sq_sqrt (remVar_nonneg pop D v A g)]

/-- Neyman priority weight `γ_g = M_{g,t} σ_{g,t}` in stratum `g`. -/
noncomputable def neymanWeight (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) : ℝ :=
  (remSize pop A g : ℝ) * remStd pop D v A g

lemma neymanWeight_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    neymanWeight pop D v A g = (remSize pop A g : ℝ) * remStd pop D v A g := by rfl

lemma neymanWeight_nonneg (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    0 ≤ neymanWeight pop D v A g :=
  mul_nonneg (Nat.cast_nonneg _) (remStd_nonneg pop D v A g)

@[simp]
lemma neymanWeight_sq (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (A : Finset I) (g : G) :
    neymanWeight pop D v A g ^ 2 = (remSize pop A g : ℝ) ^ 2 * remVar pop D v A g := by
  rw [neymanWeight_def, mul_pow, remStd_sq]

@[simp]
lemma neymanWeight_univ (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L)
    (g : G) :
    neymanWeight pop D v Finset.univ g = 0 := by
  simp [neymanWeight_def]

lemma exactPredCondVar_neymanWeight (N : ℝ) (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) (A : Finset I) (π : G → ℝ) :
    exactPredCondVar N (neymanWeight pop D v A) π =
      (1 / N ^ 2) * ∑ g : G, ((remSize pop A g : ℝ) ^ 2 / π g) * remVar pop D v A g := by
  rw [exactPredCondVar_def]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [neymanWeight_sq, mul_div_right_comm]

/-- **Exact-prediction conditional variance (`sec:pas`, `prop:neyman`)**: when stratum prediction
errors vanish (`b_{g,t} = 0` for all `g`), `ipwObs_condVar_eq` reduces to
`exactPredCondVar N (neymanWeight pop D v (audited n ω)) (pi n ω)`. -/
theorem ipwObs_condVar_eq_exact {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    (hZ2 : MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P)
    (hexact : ∀ᵐ ω ∂P, ∀ g, predStratumError pop D v (audited n ω) (q ω) g = 0) :
    Var[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)); P | ℱ n] =ᵐ[P]
      fun ω ↦ exactPredCondVar (Fintype.card I : ℝ)
        (neymanWeight pop D v (audited n ω)) (pi n ω) := by
  filter_upwards [ipwObs_condVar_eq hAudit n D v hq_m hq_bdd hZ2, hexact] with ω hvar hb
  rw [hvar, exactPredCondVar_neymanWeight]
  have hzero : (∑ g : G, (remSize pop (audited n ω) g : ℝ) *
      predStratumError pop D v (audited n ω) (q ω) g) = 0 :=
    Finset.sum_eq_zero fun g _ ↦ by simp [hb g]
  have hsum : (∑ g : G, ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
      (remVar pop D v (audited n ω) g +
        predStratumError pop D v (audited n ω) (q ω) g ^ 2)) =
      ∑ g : G, ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
        remVar pop D v (audited n ω) g := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [hb g]
  rw [hzero, hsum]
  ring

/-- Expanded-variance form of `ipwObs_condVar_eq_exact` matching
`N⁻² ∑_g (M_{g,t}² / π_{g,t}) σ²_{g,t}` (`sec:pas`). -/
theorem ipwObs_condVar_eq_exact_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {pop : LabeledPopulation I L G}
    {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I} {pi : ℕ → Ω → G → ℝ}
    (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (D : L → L → ℝ) (v : I → L)
    {q : Ω → G → L → ℝ} (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    (hZ2 : MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P)
    (hexact : ∀ᵐ ω ∂P, ∀ g, predStratumError pop D v (audited n ω) (q ω) g = 0) :
    Var[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)); P | ℱ n] =ᵐ[P]
      fun ω ↦ (1 / (Fintype.card I : ℝ) ^ 2) *
        ∑ g : G, ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
          remVar pop D v (audited n ω) g := by
  filter_upwards [ipwObs_condVar_eq_exact hAudit n D v hq_m hq_bdd hZ2 hexact] with ω hω
  rwa [exactPredCondVar_neymanWeight] at hω

/-- Conditional variance under exact predictions and any adaptive audit is bounded below by the
floorless Neyman variance (`prop:neyman`). -/
theorem ipwObs_condVar_ge_neyman_of_exact {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C)
    (hZ2 : MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P)
    (hexact : ∀ᵐ ω ∂P, ∀ g, predStratumError pop D v (audited n ω) (q ω) g = 0) :
    (fun ω ↦ (1 / (Fintype.card I : ℝ) ^ 2) *
        (∑ g : G, neymanWeight pop D v (audited n ω) g) ^ 2) ≤ᵐ[P]
      Var[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)); P | ℱ n] := by
  have hpi_nn := ae_all_iff.mpr (hAudit.pi_nonneg n)
  have hpi_pos := ae_all_iff.mpr (hAudit.pi_pos_of_rem_pos n)
  filter_upwards [ipwObs_condVar_eq_exact hAudit n D v hq_m hq_bdd hZ2 hexact,
    hpi_nn, hpi_pos, hAudit.pi_sum_eq_one n] with ω hvar hnn hpos hsum
  rw [hvar]
  by_cases huniv : audited n ω = Finset.univ
  · have hzero : ∀ g : G, neymanWeight pop D v (audited n ω) g = 0 := fun g ↦ by
      rw [huniv, neymanWeight_univ]
    simp [hzero, exactPredCondVar_def]
  · refine exactPredCondVar_ge_neyman (Fintype.card I : ℝ) hnn (fun g hne ↦ ?_) (hsum huniv)
    have hrem : remSize pop (audited n ω) g ≠ 0 := fun hz ↦ by
      apply hne
      simp [neymanWeight_def, hz]
    exact hpos g (Nat.pos_of_ne_zero hrem)

end ExactVarPop

/-! ### Floored Neyman allocation via KKT optimality (`prop:neyman`) -/

section FlooredNeyman

variable {G : Type*}

/-- Floored Neyman allocation `π*_g = max (ℓ g) (γ g / ν)` (`prop:neyman`). -/
noncomputable def flooredAlloc (ℓ γ : G → ℝ) (ν : ℝ) (g : G) : ℝ :=
  max (ℓ g) (γ g / ν)

lemma flooredAlloc_def (ℓ γ : G → ℝ) (ν : ℝ) (g : G) :
    flooredAlloc ℓ γ ν g = max (ℓ g) (γ g / ν) := by rfl

lemma le_flooredAlloc (ℓ γ : G → ℝ) (ν : ℝ) (g : G) : ℓ g ≤ flooredAlloc ℓ γ ν g :=
  le_max_left _ _

lemma div_le_flooredAlloc (ℓ γ : G → ℝ) (ν : ℝ) (g : G) : γ g / ν ≤ flooredAlloc ℓ γ ν g :=
  le_max_right _ _

lemma flooredAlloc_pos {ℓ γ : G → ℝ} {ν : ℝ} {g : G} (hℓ : 0 < ℓ g) :
    0 < flooredAlloc ℓ γ ν g :=
  lt_of_lt_of_le hℓ (le_flooredAlloc ℓ γ ν g)

private lemma flooredAlloc_kkt_pointwise {γ ℓ ν π : ℝ} (hγ : 0 ≤ γ) (hℓ : 0 < ℓ)
    (hν : 0 < ν) (hπ : ℓ ≤ π) :
    - ν ^ 2 * (π - max ℓ (γ / ν)) ≤ γ ^ 2 / π - γ ^ 2 / max ℓ (γ / ν) := by
  set p := max ℓ (γ / ν)
  have hp_pos : 0 < p := lt_of_lt_of_le hℓ (le_max_left _ _)
  have hπ_pos : 0 < π := lt_of_lt_of_le hℓ hπ
  have hid : γ ^ 2 / π - γ ^ 2 / p + (γ / p) ^ 2 * (π - p) =
      γ ^ 2 * (π - p) ^ 2 / (π * p ^ 2) := by
    field_simp [hπ_pos.ne', hp_pos.ne']
    ring
  have hconv : -(γ / p) ^ 2 * (π - p) ≤ γ ^ 2 / π - γ ^ 2 / p := by
    have hnn : 0 ≤ γ ^ 2 * (π - p) ^ 2 / (π * p ^ 2) := by positivity
    linarith
  have hkkt : - ν ^ 2 * (π - p) ≤ -(γ / p) ^ 2 * (π - p) := by
    by_cases hbranch : γ / ν ≤ ℓ
    · have hp_eq : p = ℓ := max_eq_left hbranch
      have hdiff : 0 ≤ π - p := sub_nonneg.mpr (hp_eq ▸ hπ)
      have hratio_le : γ / p ≤ ν := by
        rw [hp_eq, div_le_iff₀ hℓ]
        have h1 := (div_le_iff₀ hν).mp hbranch
        linarith
      have hratio_nn : 0 ≤ γ / p := div_nonneg hγ hp_pos.le
      have hsq : (γ / p) ^ 2 ≤ ν ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsq hdiff]
    · push Not at hbranch
      have hp_eq : p = γ / ν := max_eq_right hbranch.le
      have hγ_pos : 0 < γ := (div_pos_iff_of_pos_right hν).mp (hℓ.trans hbranch)
      have hratio_eq : γ / p = ν := by
        rw [hp_eq]
        field_simp [hγ_pos.ne', hν.ne']
      rw [hratio_eq]
  exact hkkt.trans hconv

variable [Fintype G]

/-- **Floored Neyman optimality (`prop:neyman`, `app:linear-proofs`)**: if `0 ≤ γ g`, `0 < ℓ g`,
`0 < ν`, and `∑ g, flooredAlloc ℓ γ ν g = 1`, then `flooredAlloc ℓ γ ν` minimizes
`∑ g, γ g ^ 2 / π g` over all `π` satisfying `∀ g, ℓ g ≤ π g` and `∑ g, π g = 1`. -/
theorem neyman_floored_optimal {ℓ γ π : G → ℝ} {ν : ℝ} (hγ : ∀ g, 0 ≤ γ g)
    (hℓ : ∀ g, 0 < ℓ g) (hν : 0 < ν) (hopt : ∑ g : G, flooredAlloc ℓ γ ν g = 1)
    (hπ_ge : ∀ g, ℓ g ≤ π g) (hπ_sum : ∑ g : G, π g = 1) :
    ∑ g : G, γ g ^ 2 / flooredAlloc ℓ γ ν g ≤ ∑ g : G, γ g ^ 2 / π g := by
  have hpt : ∀ g : G, - ν ^ 2 * (π g - flooredAlloc ℓ γ ν g) ≤
      γ g ^ 2 / π g - γ g ^ 2 / flooredAlloc ℓ γ ν g := fun g ↦ by
    rw [flooredAlloc_def]
    exact flooredAlloc_kkt_pointwise (hγ g) (hℓ g) hν (hπ_ge g)
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) ↦ hpt g
  have hlhs : ∑ g : G, - ν ^ 2 * (π g - flooredAlloc ℓ γ ν g) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hπ_sum, hopt, sub_self, mul_zero]
  rw [hlhs, Finset.sum_sub_distrib, sub_nonneg] at hsum
  exact hsum

/-- Exact-prediction conditional variance optimality of `flooredAlloc` (`prop:neyman`). -/
theorem exactPredCondVar_floored_optimal (N : ℝ) {ℓ γ π : G → ℝ} {ν : ℝ}
    (hγ : ∀ g, 0 ≤ γ g) (hℓ : ∀ g, 0 < ℓ g) (hν : 0 < ν)
    (hopt : ∑ g : G, flooredAlloc ℓ γ ν g = 1)
    (hπ_ge : ∀ g, ℓ g ≤ π g) (hπ_sum : ∑ g : G, π g = 1) :
    exactPredCondVar N γ (flooredAlloc ℓ γ ν) ≤ exactPredCondVar N γ π := by
  simp only [exactPredCondVar_def]
  exact mul_le_mul_of_nonneg_left (neyman_floored_optimal hγ hℓ hν hopt hπ_ge hπ_sum)
    (one_div_nonneg.mpr (sq_nonneg N))

/-- Existence of the normalizing water-filling level `ν > 0` whenever `∀ g, 0 < ℓ g`,
`∑ g, ℓ g ≤ 1`, and `∃ g, 0 < γ g` (`prop:neyman`). -/
theorem exists_waterfillLevel_of_sum_le {ℓ γ : G → ℝ} (hℓ_pos : ∀ g, 0 < ℓ g)
    (hℓ_sum : ∑ g : G, ℓ g ≤ 1) (hγ_pos : ∃ g, 0 < γ g) :
    ∃ ν > 0, ∑ g : G, flooredAlloc ℓ γ ν g = 1 := by
  obtain ⟨g₀, hg₀⟩ := hγ_pos
  let F : ℝ → ℝ := fun ν ↦ ∑ g : G, flooredAlloc ℓ γ ν g
  let a : ℝ := γ g₀ / 2
  have ha_pos : 0 < a := by positivity
  let b : ℝ := max a (1 + ∑ g : G, max (γ g / ℓ g) (0 : ℝ))
  have hab : a ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hFa : 1 ≤ F a := by
    have hnn : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ flooredAlloc ℓ γ a g := fun g _ ↦
      (flooredAlloc_pos (hℓ_pos g)).le
    have hterm : (2 : ℝ) ≤ flooredAlloc ℓ γ a g₀ := by
      have hdiv : γ g₀ / a = 2 := by
        dsimp only [a]
        field_simp [hg₀.ne']
      exact hdiv.symm.le.trans (div_le_flooredAlloc ℓ γ a g₀)
    have hle := Finset.single_le_sum hnn (Finset.mem_univ g₀)
    dsimp only [F]
    linarith
  have hFb : F b ≤ 1 := by
    have hflat : ∀ g : G, flooredAlloc ℓ γ b g = ℓ g := fun g ↦ by
      rw [flooredAlloc_def, max_eq_left_iff]
      have hsum_le : max (γ g / ℓ g) (0 : ℝ) ≤ ∑ k : G, max (γ k / ℓ k) (0 : ℝ) :=
        Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset G)) ↦
          le_max_right (γ k / ℓ k) (0 : ℝ)) (Finset.mem_univ g)
      have hlt_b : γ g / ℓ g < b := calc
        γ g / ℓ g ≤ max (γ g / ℓ g) 0 := le_max_left _ _
        _ ≤ ∑ k : G, max (γ k / ℓ k) (0 : ℝ) := hsum_le
        _ < 1 + ∑ k : G, max (γ k / ℓ k) (0 : ℝ) := by linarith
        _ ≤ b := le_max_right _ _
      rw [div_le_iff₀ hb_pos]
      have h1 : γ g < b * ℓ g := by
        calc γ g = (γ g / ℓ g) * ℓ g := (div_mul_cancel₀ _ (hℓ_pos g).ne').symm
          _ < b * ℓ g := mul_lt_mul_of_pos_right hlt_b (hℓ_pos g)
      linarith
    calc F b = ∑ g : G, ℓ g := Finset.sum_congr rfl fun g _ ↦ hflat g
      _ ≤ 1 := hℓ_sum
  have hcont : ContinuousOn F (Set.Icc a b) := by
    classical
    have hcont_s : ∀ s : Finset G,
        ContinuousOn (fun ν ↦ ∑ g ∈ s, flooredAlloc ℓ γ ν g) (Set.Icc a b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert g s hg ih =>
        have hstep : (fun ν ↦ ∑ k ∈ insert g s, flooredAlloc ℓ γ ν k) =
            fun ν ↦ flooredAlloc ℓ γ ν g + ∑ k ∈ s, flooredAlloc ℓ γ ν k :=
          funext fun ν ↦ Finset.sum_insert hg
        rw [hstep]
        refine ContinuousOn.add ?_ ih
        simp only [flooredAlloc_def]
        exact ContinuousOn.sup continuousOn_const
          (continuousOn_const.div continuousOn_id fun ν hν ↦ (ha_pos.trans_le hν.1).ne')
    exact hcont_s Finset.univ
  obtain ⟨ν, hν_mem, hν_eq⟩ := intermediate_value_Icc' hab hcont ⟨hFb, hFa⟩
  exact ⟨ν, lt_of_lt_of_le ha_pos hν_mem.1, hν_eq⟩

/-- **Existence of normalizing water-filling level `ν > 0` (`prop:neyman`)**: if `∀ g, 0 < ℓ g`,
`∑ g, ℓ g < 1`, and `∃ g, 0 < γ g`, then there exists `ν > 0` normalizing
`∑ g, flooredAlloc ℓ γ ν g = 1`. -/
theorem exists_waterfillLevel {ℓ γ : G → ℝ} (hℓ_pos : ∀ g, 0 < ℓ g)
    (hℓ_sum : ∑ g : G, ℓ g < 1) (hγ_pos : ∃ g, 0 < γ g) :
    ∃ ν > 0, ∑ g : G, flooredAlloc ℓ γ ν g = 1 :=
  exists_waterfillLevel_of_sum_le hℓ_pos hℓ_sum.le hγ_pos

private lemma sum_flooredAlloc_strictAnti_of_lt {ℓ γ : G → ℝ} (hℓ_pos : ∀ g, 0 < ℓ g)
    (hℓ_sum : ∑ g : G, ℓ g < 1) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν_lt : ν₁ < ν₂)
    (h1 : ∑ g : G, flooredAlloc ℓ γ ν₁ g = 1) :
    ∑ g : G, flooredAlloc ℓ γ ν₂ g < ∑ g : G, flooredAlloc ℓ γ ν₁ g := by
  have hν₂ : 0 < ν₂ := hν₁.trans hν_lt
  have hex : ∃ g₀ : G, ℓ g₀ < flooredAlloc ℓ γ ν₁ g₀ := by
    by_contra hno
    push Not at hno
    have hle : ∑ g : G, flooredAlloc ℓ γ ν₁ g ≤ ∑ g : G, ℓ g :=
      Finset.sum_le_sum fun g _ ↦ hno g
    linarith
  obtain ⟨g₀, hg₀⟩ := hex
  have hle_all : ∀ g : G, flooredAlloc ℓ γ ν₂ g ≤ flooredAlloc ℓ γ ν₁ g := fun g ↦ by
    simp only [flooredAlloc_def, max_le_iff]
    refine ⟨le_max_left _ _, ?_⟩
    by_cases hγg : 0 ≤ γ g
    · exact (div_le_div_of_nonneg_left hγg hν₁ hν_lt.le).trans (le_max_right _ _)
    · push Not at hγg
      exact ((div_neg_of_neg_of_pos hγg hν₂).le.trans (hℓ_pos g).le).trans (le_max_left _ _)
  have hlt_g₀ : flooredAlloc ℓ γ ν₂ g₀ < flooredAlloc ℓ γ ν₁ g₀ := by
    have hbranch : ℓ g₀ < γ g₀ / ν₁ := by
      by_contra hcon
      push Not at hcon
      rw [flooredAlloc_def, max_eq_left hcon] at hg₀
      exact (lt_irrefl _) hg₀
    have hmax1 : flooredAlloc ℓ γ ν₁ g₀ = γ g₀ / ν₁ := by
      rw [flooredAlloc_def, max_eq_right hbranch.le]
    have hγ₀_pos : 0 < γ g₀ := (div_pos_iff_of_pos_right hν₁).mp ((hℓ_pos g₀).trans hbranch)
    have hdiv_lt : γ g₀ / ν₂ < γ g₀ / ν₁ := div_lt_div_of_pos_left hγ₀_pos hν₁ hν_lt
    rw [hmax1, flooredAlloc_def, max_lt_iff]
    exact ⟨hbranch, hdiv_lt⟩
  exact Finset.sum_lt_sum (fun g _ ↦ hle_all g) ⟨g₀, Finset.mem_univ g₀, hlt_g₀⟩

/-- Uniqueness of the normalizing water-filling level `ν > 0` when `∑ g, ℓ g < 1`. -/
theorem waterfillLevel_unique {ℓ γ : G → ℝ} (hℓ_pos : ∀ g, 0 < ℓ g)
    (hℓ_sum : ∑ g : G, ℓ g < 1) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (h1 : ∑ g : G, flooredAlloc ℓ γ ν₁ g = 1) (h2 : ∑ g : G, flooredAlloc ℓ γ ν₂ g = 1) :
    ν₁ = ν₂ := by
  rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
  · have hstrict := sum_flooredAlloc_strictAnti_of_lt hℓ_pos hℓ_sum hν₁ hlt h1
    linarith
  · rfl
  · have hstrict := sum_flooredAlloc_strictAnti_of_lt hℓ_pos hℓ_sum hν₂ hgt h2
    linarith

/-- Existence and uniqueness of the normalizing water-filling level `ν > 0` (`prop:neyman`). -/
theorem existsUnique_waterfillLevel {ℓ γ : G → ℝ} (hℓ_pos : ∀ g, 0 < ℓ g)
    (hℓ_sum : ∑ g : G, ℓ g < 1) (hγ_pos : ∃ g, 0 < γ g) :
    ∃! ν : ℝ, 0 < ν ∧ ∑ g : G, flooredAlloc ℓ γ ν g = 1 := by
  obtain ⟨ν, hν, hsum⟩ := exists_waterfillLevel hℓ_pos hℓ_sum hγ_pos
  exact ⟨ν, ⟨hν, hsum⟩, fun ν' ⟨hν', hsum'⟩ ↦
    waterfillLevel_unique hℓ_pos hℓ_sum hν' hν hsum' hsum⟩

end FlooredNeyman

/-! ### Stratum refinement inequality (`app:linear-proofs`) -/

section StratumFiberDef

/-- Fine strata mapping to a coarse stratum `g` under a coarsening map `parent`. -/
def stratumFiber {G_fine G_coarse : Type*} [Fintype G_fine] [DecidableEq G_coarse]
    (parent : G_fine → G_coarse) (g : G_coarse) : Finset G_fine :=
  Finset.univ.filter fun h ↦ parent h = g

lemma stratumFiber_def {G_fine G_coarse : Type*} [Fintype G_fine] [DecidableEq G_coarse]
    (parent : G_fine → G_coarse) (g : G_coarse) :
    stratumFiber parent g = Finset.univ.filter fun h ↦ parent h = g := by rfl

@[simp]
lemma mem_stratumFiber_iff {G_fine G_coarse : Type*} [Fintype G_fine] [DecidableEq G_coarse]
    (parent : G_fine → G_coarse) (g : G_coarse) (h : G_fine) :
    h ∈ stratumFiber parent g ↔ parent h = g := by
  simp [stratumFiber_def]

private lemma submitted_eq_of_coarsening {I L G_fine G_coarse : Type*} [Fintype I] [Fintype L]
    [Fintype G_fine] [Fintype G_coarse] (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i) (i : I) :
    pop_fine.submitted i = pop_coarse.submitted i := by
  rw [pop_fine.submitted_eq_stratumRow, hrow, hstrat, ← pop_coarse.submitted_eq_stratumRow]

end StratumFiberDef

section StratumRefinement

variable {I L G_fine G_coarse : Type*} [Fintype I] [Fintype L] [Fintype G_fine]
  [Fintype G_coarse] [DecidableEq I] [DecidableEq G_fine] [DecidableEq G_coarse]

/-- Remaining records in coarse stratum `g` are the disjoint union of remaining records in the
fine strata `h ∈ stratumFiber parent g`. -/
theorem remRecords_coarsening (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (A : Finset I) (g : G_coarse) :
    remRecords pop_coarse A g = (stratumFiber parent g).biUnion (remRecords pop_fine A) := by
  ext i
  simp only [mem_remRecords_iff, Finset.mem_biUnion, mem_stratumFiber_iff]
  constructor
  · rintro ⟨hg, hiA⟩
    exact ⟨pop_fine.stratum i, hstrat i ▸ hg, rfl, hiA⟩
  · rintro ⟨h, hh, hstr, hiA⟩
    exact ⟨hstrat i ▸ hstr.symm ▸ hh, hiA⟩

/-- Coarsened remaining stratum count equals the sum of remaining counts across its fine fiber. -/
theorem remSize_coarsening (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (A : Finset I) (g : G_coarse) :
    remSize pop_coarse A g = ∑ h ∈ stratumFiber parent g, remSize pop_fine A h := by
  simp only [remSize_def, remRecords_coarsening pop_fine pop_coarse parent hstrat A g]
  refine Finset.card_biUnion fun h₁ _ h₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  simp only [mem_remRecords_iff] at hi₁ hi₂
  exact hne (hi₁.1.symm.trans hi₂.1)

/-- **Law of total variance under stratum refinement (`app:linear-proofs`)**:
`M_g σ²_g = ∑_{h ∈ fiber g} (M_h σ²_h + M_h (μ_h - μ_g)²)` for every coarse stratum `g`. -/
theorem remSize_mul_remVar_coarsening (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G_coarse) :
    (remSize pop_coarse A g : ℝ) * remVar pop_coarse D v A g =
      ∑ h ∈ stratumFiber parent g,
        ((remSize pop_fine A h : ℝ) * remVar pop_fine D v A h +
          (remSize pop_fine A h : ℝ) *
            (remMean pop_fine D v A h - remMean pop_coarse D v A g) ^ 2) := by
  have hsub := submitted_eq_of_coarsening pop_fine pop_coarse parent hrow hstrat
  have hlhs : (remSize pop_coarse A g : ℝ) * remVar pop_coarse D v A g =
      ∑ i ∈ remRecords pop_coarse A g,
        (D (pop_coarse.submitted i) (v i) - remMean pop_coarse D v A g) ^ 2 := by
    have h := sum_remRecords_sq_sub pop_coarse D v A g (remMean pop_coarse D v A g)
    simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      using h.symm
  rw [hlhs, remRecords_coarsening pop_fine pop_coarse parent hstrat A g, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hcongr : ∑ i ∈ remRecords pop_fine A h,
        (D (pop_coarse.submitted i) (v i) - remMean pop_coarse D v A g) ^ 2 =
        ∑ i ∈ remRecords pop_fine A h,
          (D (pop_fine.submitted i) (v i) - remMean pop_coarse D v A g) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]
    rw [hcongr, sum_remRecords_sq_sub, mul_add]
  · intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [mem_remRecords_iff] at hi₁ hi₂
    exact hne (hi₁.1.symm.trans hi₂.1)

/-- Monotonicity of size-weighted variance under coarsening:
`∑_{h ∈ fiber g} M_h σ²_h ≤ M_g σ²_g` (`app:linear-proofs`). -/
theorem sum_remSize_mul_remVar_coarsening_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G_coarse) :
    ∑ h ∈ stratumFiber parent g, (remSize pop_fine A h : ℝ) * remVar pop_fine D v A h ≤
      (remSize pop_coarse A g : ℝ) * remVar pop_coarse D v A g := by
  rw [remSize_mul_remVar_coarsening pop_fine pop_coarse parent hrow hstrat D v A g]
  exact Finset.sum_le_sum fun h _ ↦ le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Share-weighted variance inequality `∑_{h ∈ fiber g} (M_h / M_g) σ²_h ≤ σ²_g` when
`M_g > 0` (`app:linear-proofs`). -/
theorem remVar_coarsening_ge (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) {g : G_coarse}
    (hg : 0 < remSize pop_coarse A g) :
    ∑ h ∈ stratumFiber parent g,
        ((remSize pop_fine A h : ℝ) / (remSize pop_coarse A g : ℝ)) * remVar pop_fine D v A h ≤
      remVar pop_coarse D v A g := by
  have hpos : (0 : ℝ) < remSize pop_coarse A g := Nat.cast_pos.mpr hg
  have hle := sum_remSize_mul_remVar_coarsening_le pop_fine pop_coarse parent hrow hstrat D v A g
  have hdiv := div_le_div_of_nonneg_right hle hpos.le
  rw [mul_div_cancel_left₀ _ hpos.ne', Finset.sum_div] at hdiv
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hdiv
  ring

/-- Fiberwise Cauchy–Schwarz bound `(∑_{h ∈ fiber g} M_h σ_h)² ≤ M_g ∑_{h ∈ fiber g} M_h σ²_h`
(`app:linear-proofs`). -/
theorem sum_neymanWeight_fiber_sq_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G_coarse) :
    (∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h) ^ 2 ≤
      (remSize pop_coarse A g : ℝ) *
        ∑ h ∈ stratumFiber parent g, (remSize pop_fine A h : ℝ) * remVar pop_fine D v A h := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (stratumFiber parent g)
    (fun h ↦ Real.sqrt (remSize pop_fine A h : ℝ))
    (fun h ↦ Real.sqrt (remSize pop_fine A h : ℝ) * remStd pop_fine D v A h)
  have hprod : ∑ h ∈ stratumFiber parent g,
      Real.sqrt (remSize pop_fine A h : ℝ) *
        (Real.sqrt (remSize pop_fine A h : ℝ) * remStd pop_fine D v A h) =
      ∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [neymanWeight_def, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsq1 : ∑ h ∈ stratumFiber parent g, Real.sqrt (remSize pop_fine A h : ℝ) ^ 2 =
      (remSize pop_coarse A g : ℝ) := by
    calc ∑ h ∈ stratumFiber parent g, Real.sqrt (remSize pop_fine A h : ℝ) ^ 2
        = ∑ h ∈ stratumFiber parent g, (remSize pop_fine A h : ℝ) :=
          Finset.sum_congr rfl fun h _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      _ = ((∑ h ∈ stratumFiber parent g, remSize pop_fine A h : ℕ) : ℝ) := by
          simp only [Nat.cast_sum]
      _ = (remSize pop_coarse A g : ℝ) := by
          rw [remSize_coarsening pop_fine pop_coarse parent hstrat A g]
  have hsq2 : ∑ h ∈ stratumFiber parent g,
      (Real.sqrt (remSize pop_fine A h : ℝ) * remStd pop_fine D v A h) ^ 2 =
      ∑ h ∈ stratumFiber parent g, (remSize pop_fine A h : ℝ) * remVar pop_fine D v A h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), remStd_sq]
  rwa [hprod, hsq1, hsq2] at hcs

/-- **Fiberwise stratum refinement inequality (`app:linear-proofs`)**:
`∑_{h ∈ fiber g} M_h σ_h ≤ M_g σ_g`. -/
theorem sum_neymanWeight_fiber_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) (g : G_coarse) :
    ∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h ≤
      neymanWeight pop_coarse D v A g := by
  have hsq : (∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h) ^ 2 ≤
      neymanWeight pop_coarse D v A g ^ 2 := by
    calc (∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h) ^ 2
        ≤ (remSize pop_coarse A g : ℝ) *
            ∑ h ∈ stratumFiber parent g,
              (remSize pop_fine A h : ℝ) * remVar pop_fine D v A h :=
          sum_neymanWeight_fiber_sq_le pop_fine pop_coarse parent hstrat D v A g
      _ ≤ (remSize pop_coarse A g : ℝ) *
            ((remSize pop_coarse A g : ℝ) * remVar pop_coarse D v A g) :=
          mul_le_mul_of_nonneg_left
            (sum_remSize_mul_remVar_coarsening_le pop_fine pop_coarse parent hrow hstrat D v A g)
            (Nat.cast_nonneg _)
      _ = neymanWeight pop_coarse D v A g ^ 2 := by
          rw [neymanWeight_sq, sq, mul_assoc]
  have hsum_nn : 0 ≤ ∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h :=
    Finset.sum_nonneg fun h _ ↦ neymanWeight_nonneg pop_fine D v A h
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hsum_nn, Real.sqrt_sq (neymanWeight_nonneg pop_coarse D v A g)] at hrt

/-- Total Neyman weight decreases under stratum refinement (`app:linear-proofs`):
`∑ h, M_h σ_h ≤ ∑ g, M_g σ_g`. -/
theorem sum_neymanWeight_coarsening_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) :
    ∑ h : G_fine, neymanWeight pop_fine D v A h ≤
      ∑ g : G_coarse, neymanWeight pop_coarse D v A g := by
  have hpart : ∑ h : G_fine, neymanWeight pop_fine D v A h =
      ∑ g : G_coarse, ∑ h ∈ stratumFiber parent g, neymanWeight pop_fine D v A h := by
    simp only [stratumFiber_def]
    exact (Finset.sum_fiberwise (Finset.univ : Finset G_fine) parent
      (neymanWeight pop_fine D v A)).symm
  rw [hpart]
  exact Finset.sum_le_sum fun g _ ↦
    sum_neymanWeight_fiber_le pop_fine pop_coarse parent hrow hstrat D v A g

/-- **Stratum refinement inequality for Neyman variance (`app:linear-proofs`)**:
finer strata yield smaller or equal floorless Neyman variance
`N⁻² (∑ h, M_h σ_h)² ≤ N⁻² (∑ g, M_g σ_g)²`. -/
theorem neymanVar_coarsening_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I) :
    (1 / (Fintype.card I : ℝ) ^ 2) * (∑ h : G_fine, neymanWeight pop_fine D v A h) ^ 2 ≤
      (1 / (Fintype.card I : ℝ) ^ 2) * (∑ g : G_coarse, neymanWeight pop_coarse D v A g) ^ 2 := by
  have hle := sum_neymanWeight_coarsening_le pop_fine pop_coarse parent hrow hstrat D v A
  have hnn : 0 ≤ ∑ h : G_fine, neymanWeight pop_fine D v A h :=
    Finset.sum_nonneg fun h _ ↦ neymanWeight_nonneg pop_fine D v A h
  have hsq : (∑ h : G_fine, neymanWeight pop_fine D v A h) ^ 2 ≤
      (∑ g : G_coarse, neymanWeight pop_coarse D v A g) ^ 2 :=
    pow_le_pow_left₀ hnn hle 2
  exact mul_le_mul_of_nonneg_left hsq (one_div_nonneg.mpr (sq_nonneg _))

/-- Exact-prediction Neyman variance under optimal proportional allocations satisfies
`exactPredCondVar N γ_fine π*_fine ≤ exactPredCondVar N γ_coarse π*_coarse`. -/
theorem exactPredCondVar_neyman_coarsening_le (pop_fine : LabeledPopulation I L G_fine)
    (pop_coarse : LabeledPopulation I L G_coarse) (parent : G_fine → G_coarse)
    (hrow : ∀ h, pop_fine.stratumRow h = pop_coarse.stratumRow (parent h))
    (hstrat : ∀ i, parent (pop_fine.stratum i) = pop_coarse.stratum i)
    (D : L → L → ℝ) (v : I → L) (A : Finset I)
    (hfine_pos : 0 < ∑ h : G_fine, neymanWeight pop_fine D v A h) :
    exactPredCondVar (Fintype.card I : ℝ) (neymanWeight pop_fine D v A)
        (fun h ↦ neymanWeight pop_fine D v A h /
          ∑ k : G_fine, neymanWeight pop_fine D v A k) ≤
      exactPredCondVar (Fintype.card I : ℝ) (neymanWeight pop_coarse D v A)
        (fun g ↦ neymanWeight pop_coarse D v A g /
          ∑ k : G_coarse, neymanWeight pop_coarse D v A k) := by
  have hle := sum_neymanWeight_coarsening_le pop_fine pop_coarse parent hrow hstrat D v A
  have hcoarse_pos : 0 < ∑ g : G_coarse, neymanWeight pop_coarse D v A g := hfine_pos.trans_le hle
  rw [exactPredCondVar_neyman_eq _ hfine_pos.ne', exactPredCondVar_neyman_eq _ hcoarse_pos.ne']
  exact neymanVar_coarsening_le pop_fine pop_coarse parent hrow hstrat D v A

end StratumRefinement

/-! ### Predicted stratum variance, binary standard deviation, and PAS mixture -/

section PasPrediction

/-- Predicted Bernoulli standard deviation `√(e (1 - e))` for mislabel-rate auditing
(`sec:pas`). -/
noncomputable def predBinaryStd (e : ℝ) : ℝ := Real.sqrt (e * (1 - e))

lemma predBinaryStd_def (e : ℝ) : predBinaryStd e = Real.sqrt (e * (1 - e)) := by rfl

lemma predBinaryStd_nonneg (e : ℝ) : 0 ≤ predBinaryStd e := Real.sqrt_nonneg _

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

/-- Predicted stratum score variance `σ̂²_{g,t} = ∑_s q_{g,t}(s) (D_{r(g),s} - μ̂_{g,t})²`
(`alg:pas`). -/
noncomputable def predStratumVar (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (q : G → L → ℝ) (g : G) : ℝ :=
  ∑ s : L, q g s * (D (pop.stratumRow g) s - predStratumMean pop D q g) ^ 2

lemma predStratumVar_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (q : G → L → ℝ)
    (g : G) :
    predStratumVar pop D q g =
      ∑ s : L, q g s * (D (pop.stratumRow g) s - predStratumMean pop D q g) ^ 2 := by rfl

lemma predStratumVar_nonneg (pop : LabeledPopulation I L G) (D : L → L → ℝ) {q : G → L → ℝ}
    {g : G} (hq : ∀ s, 0 ≤ q g s) :
    0 ≤ predStratumVar pop D q g := by
  rw [predStratumVar_def]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hq s) (sq_nonneg _)

/-- Predicted stratum standard deviation `σ̂_{g,t} = √(σ̂²_{g,t})` (`alg:pas`). -/
noncomputable def predStratumStd (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (q : G → L → ℝ) (g : G) : ℝ :=
  Real.sqrt (predStratumVar pop D q g)

lemma predStratumStd_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (q : G → L → ℝ)
    (g : G) :
    predStratumStd pop D q g = Real.sqrt (predStratumVar pop D q g) := by rfl

lemma predStratumStd_nonneg (pop : LabeledPopulation I L G) (D : L → L → ℝ) (q : G → L → ℝ)
    (g : G) :
    0 ≤ predStratumStd pop D q g :=
  Real.sqrt_nonneg _

@[simp]
lemma predStratumStd_sq (pop : LabeledPopulation I L G) (D : L → L → ℝ) {q : G → L → ℝ}
    {g : G} (hq : ∀ s, 0 ≤ q g s) :
    predStratumStd pop D q g ^ 2 = predStratumVar pop D q g := by
  rw [predStratumStd_def, Real.sq_sqrt (predStratumVar_nonneg pop D hq)]

/-- For the binary mislabel matrix, predicted stratum mean equals `1 - q_{g,t}(r(g))` when
`∑_s q_{g,t}(s) = 1`. -/
theorem predStratumMean_mislabel_eq [DecidableEq L] (pop : LabeledPopulation I L G)
    {q : G → L → ℝ} {g : G} (hq_sum : ∑ s : L, q g s = 1) :
    predStratumMean pop (mislabelMatrix L) q g = 1 - q g (pop.stratumRow g) := by
  rw [predStratumMean_def]
  have h1 : ∀ s : L, mislabelMatrix L (pop.stratumRow g) s * q g s =
      q g s - if s = pop.stratumRow g then q g s else 0 := fun s ↦ by
    rw [mislabelMatrix_apply]
    by_cases hs : pop.stratumRow g = s
    · simp [hs]
    · have hs' : s ≠ pop.stratumRow g := Ne.symm hs
      simp [hs, hs']
  simp_rw [h1, Finset.sum_sub_distrib, hq_sum, Finset.sum_ite_eq']
  simp

/-- For the binary mislabel matrix and a probability vector `q g`, the predicted mislabel rate
lies in `[0, 1]`. -/
theorem predStratumMean_mislabel_mem_Icc [DecidableEq L] (pop : LabeledPopulation I L G)
    {q : G → L → ℝ} {g : G} (hq_nn : ∀ s, 0 ≤ q g s) (hq_sum : ∑ s : L, q g s = 1) :
    predStratumMean pop (mislabelMatrix L) q g ∈ Set.Icc (0 : ℝ) 1 := by
  rw [predStratumMean_mislabel_eq pop hq_sum]
  have hle : q g (pop.stratumRow g) ≤ 1 := hq_sum ▸
    Finset.single_le_sum (fun s _ ↦ hq_nn s) (Finset.mem_univ (pop.stratumRow g))
  exact ⟨sub_nonneg.mpr hle, sub_le_self 1 (hq_nn (pop.stratumRow g))⟩

/-- Equivalence of `predStratumVar` for `mislabelMatrix L` with `e * (1 - e)` when
`∑_s q_{g,t}(s) = 1` (`sec:pas`, `alg:pas`). -/
theorem predStratumVar_mislabel_eq [DecidableEq L] (pop : LabeledPopulation I L G)
    {q : G → L → ℝ} {g : G} (hq_sum : ∑ s : L, q g s = 1) :
    predStratumVar pop (mislabelMatrix L) q g =
      predStratumMean pop (mislabelMatrix L) q g *
        (1 - predStratumMean pop (mislabelMatrix L) q g) := by
  let e : ℝ := predStratumMean pop (mislabelMatrix L) q g
  have hsq : ∀ s : L, mislabelMatrix L (pop.stratumRow g) s ^ 2 =
      mislabelMatrix L (pop.stratumRow g) s := fun s ↦ by
    rw [mislabelMatrix_apply]
    by_cases hs : pop.stratumRow g = s <;> simp [hs]
  have hexp : ∀ s : L, q g s * (mislabelMatrix L (pop.stratumRow g) s - e) ^ 2 =
      mislabelMatrix L (pop.stratumRow g) s * q g s -
        2 * e * (mislabelMatrix L (pop.stratumRow g) s * q g s) + e ^ 2 * q g s := fun s ↦ by
    have hs := hsq s
    calc q g s * (mislabelMatrix L (pop.stratumRow g) s - e) ^ 2
        = q g s * (mislabelMatrix L (pop.stratumRow g) s ^ 2 -
            2 * e * mislabelMatrix L (pop.stratumRow g) s + e ^ 2) := by ring
      _ = q g s * (mislabelMatrix L (pop.stratumRow g) s -
            2 * e * mislabelMatrix L (pop.stratumRow g) s + e ^ 2) := by rw [hs]
      _ = mislabelMatrix L (pop.stratumRow g) s * q g s -
            2 * e * (mislabelMatrix L (pop.stratumRow g) s * q g s) + e ^ 2 * q g s := by ring
  rw [predStratumVar_def]
  calc ∑ s : L, q g s * (mislabelMatrix L (pop.stratumRow g) s - e) ^ 2
      = ∑ s : L, (mislabelMatrix L (pop.stratumRow g) s * q g s -
          2 * e * (mislabelMatrix L (pop.stratumRow g) s * q g s) + e ^ 2 * q g s) :=
        Finset.sum_congr rfl fun s _ ↦ hexp s
    _ = predStratumMean pop (mislabelMatrix L) q g -
          2 * e * predStratumMean pop (mislabelMatrix L) q g + e ^ 2 * (∑ s : L, q g s) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← predStratumMean_def]
    _ = e * (1 - e) := by rw [hq_sum]; dsimp only [e]; ring

/-- Equivalence of `predStratumStd` for `mislabelMatrix L` with `predBinaryStd` (`sec:pas`). -/
theorem predStratumStd_mislabel_eq [DecidableEq L] (pop : LabeledPopulation I L G)
    {q : G → L → ℝ} {g : G} (hq_sum : ∑ s : L, q g s = 1) :
    predStratumStd pop (mislabelMatrix L) q g =
      predBinaryStd (predStratumMean pop (mislabelMatrix L) q g) := by
  rw [predStratumStd_def, predBinaryStd_def, predStratumVar_mislabel_eq pop hq_sum]

end PasPrediction

section PasAllocation

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- **Priority-Aware Sampling (PAS) mixture allocation (`eq:pas-allocation`)**:
mixes proportional SRS (`M_{g,t} / ∑_k M_{k,t}`) with predicted Neyman allocation
(`M_{g,t} σ̂_{g,t} / ∑_k M_{k,t} σ̂_{k,t}`), falling back to proportional SRS when
`∑_k M_{k,t} σ̂_{k,t} = 0` and returning `0` when all records are audited. -/
noncomputable def pasAllocation (pop : LabeledPopulation I L G) (A : Finset I) (ε : ℝ)
    (σHat : G → ℝ) (g : G) : ℝ :=
  let totalRem : ℝ := ∑ k : G, (remSize pop A k : ℝ)
  let totalWeight : ℝ := ∑ k : G, (remSize pop A k : ℝ) * σHat k
  if totalRem = 0 then 0
  else if totalWeight = 0 then (remSize pop A g : ℝ) / totalRem
  else ε * ((remSize pop A g : ℝ) / totalRem) +
    (1 - ε) * (((remSize pop A g : ℝ) * σHat g) / totalWeight)

lemma pasAllocation_def (pop : LabeledPopulation I L G) (A : Finset I) (ε : ℝ) (σHat : G → ℝ)
    (g : G) :
    pasAllocation pop A ε σHat g =
      let totalRem : ℝ := ∑ k : G, (remSize pop A k : ℝ)
      let totalWeight : ℝ := ∑ k : G, (remSize pop A k : ℝ) * σHat k
      if totalRem = 0 then 0
      else if totalWeight = 0 then (remSize pop A g : ℝ) / totalRem
      else ε * ((remSize pop A g : ℝ) / totalRem) +
        (1 - ε) * (((remSize pop A g : ℝ) * σHat g) / totalWeight) := by rfl

private lemma sum_remSize_cast_pos_of_ne_univ (pop : LabeledPopulation I L G) {A : Finset I}
    (hA : A ≠ Finset.univ) :
    0 < ∑ k : G, (remSize pop A k : ℝ) := by
  obtain ⟨g₀, hg₀⟩ := (exists_remSize_pos_iff pop A).mpr hA
  exact lt_of_lt_of_le (Nat.cast_pos.mpr hg₀)
    (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) (Finset.mem_univ g₀))

private lemma sum_remSize_cast_le_card (pop : LabeledPopulation I L G) (A : Finset I) :
    ∑ k : G, (remSize pop A k : ℝ) ≤ (Fintype.card I : ℝ) := by
  rw [sum_remSize_cast]
  exact sub_le_self _ (Nat.cast_nonneg _)

@[simp]
lemma pasAllocation_univ (pop : LabeledPopulation I L G) (ε : ℝ) (σHat : G → ℝ) (g : G) :
    pasAllocation pop Finset.univ ε σHat g = 0 := by
  simp [pasAllocation_def]

/-- Nonnegativity of `pasAllocation` for any `ε ∈ [0, 1]` and `σHat ≥ 0`. -/
theorem pasAllocation_nonneg (pop : LabeledPopulation I L G) (A : Finset I) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {σHat : G → ℝ} (hσ : ∀ k, 0 ≤ σHat k) (g : G) :
    0 ≤ pasAllocation pop A ε σHat g := by
  rw [pasAllocation_def]
  dsimp only
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have htot_nn : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hw_nn : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * σHat k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hσ k)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) htot_nn
  · refine add_nonneg (mul_nonneg hε0 (div_nonneg (Nat.cast_nonneg _) htot_nn)) ?_
    exact mul_nonneg h1mε (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hσ g)) hw_nn)

/-- Normalization `∑_g pasAllocation pop A ε σHat g = 1` whenever `A ≠ Finset.univ`. -/
theorem sum_pasAllocation_eq_one (pop : LabeledPopulation I L G) {A : Finset I}
    (hA : A ≠ Finset.univ) (ε : ℝ) (σHat : G → ℝ) :
    ∑ g : G, pasAllocation pop A ε σHat g = 1 := by
  have htot_pos : 0 < ∑ k : G, (remSize pop A k : ℝ) :=
    sum_remSize_cast_pos_of_ne_univ pop hA
  simp only [pasAllocation_def, htot_pos.ne', ↓reduceIte]
  by_cases hw : (∑ k : G, (remSize pop A k : ℝ) * σHat k) = 0
  · simp only [hw, ↓reduceIte, ← Finset.sum_div, div_self htot_pos.ne']
  · simp only [hw, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [div_self htot_pos.ne', div_self hw]
    ring

/-- Exploration floor inequality: `ε * (M_{g,t} / ∑_k M_{k,t}) ≤ pasAllocation ... g`. -/
theorem srs_floor_le_pasAllocation (pop : LabeledPopulation I L G) (A : Finset I) {ε : ℝ}
    (hε1 : ε ≤ 1) {σHat : G → ℝ} (hσ : ∀ k, 0 ≤ σHat k) (g : G) :
    ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) ≤
      pasAllocation pop A ε σHat g := by
  rw [pasAllocation_def]
  dsimp only
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have htot_nn : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hw_nn : 0 ≤ ∑ k : G, (remSize pop A k : ℝ) * σHat k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hσ k)
  by_cases htot : (∑ k : G, (remSize pop A k : ℝ)) = 0
  · simp [htot]
  · simp only [htot, ↓reduceIte]
    by_cases hw : (∑ k : G, (remSize pop A k : ℝ) * σHat k) = 0
    · simp only [hw, ↓reduceIte]
      have hsrs_nn : 0 ≤ (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) htot_nn
      calc ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ))
          ≤ 1 * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) :=
            mul_le_mul_of_nonneg_right hε1 hsrs_nn
        _ = (remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ) := one_mul _
    · simp only [hw, ↓reduceIte]
      refine le_add_of_nonneg_right ?_
      exact mul_nonneg h1mε (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hσ g)) hw_nn)

/-- Every stratum with `M_{g,t} > 0` receives strictly positive PAS probability when `0 < ε ≤ 1`
and `σHat ≥ 0`. -/
theorem pasAllocation_pos_of_rem_pos (pop : LabeledPopulation I L G) (A : Finset I) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {σHat : G → ℝ} (hσ : ∀ k, 0 ≤ σHat k) {g : G}
    (hg : 0 < remSize pop A g) :
    0 < pasAllocation pop A ε σHat g := by
  have hA : A ≠ Finset.univ := (exists_remSize_pos_iff pop A).mp ⟨g, hg⟩
  have htot_pos : 0 < ∑ k : G, (remSize pop A k : ℝ) :=
    sum_remSize_cast_pos_of_ne_univ pop hA
  have hfloor : 0 < ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) :=
    mul_pos hε0 (div_pos (Nat.cast_pos.mpr hg) htot_pos)
  exact lt_of_lt_of_le hfloor (srs_floor_le_pasAllocation pop A hε1 hσ g)

/-- Uniform inverse-probability bound for PAS (`M_{g,t} / π_{g,t} ≤ N / ε` whenever
`M_{g,t} > 0`), feeding directly into `ipwObs_memLp_two_of_inv_pi_bdd`. -/
theorem remSize_div_pasAllocation_le (pop : LabeledPopulation I L G) (A : Finset I) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {σHat : G → ℝ} (hσ : ∀ k, 0 ≤ σHat k) {g : G}
    (hg : 0 < remSize pop A g) :
    (remSize pop A g : ℝ) / pasAllocation pop A ε σHat g ≤ (Fintype.card I : ℝ) / ε := by
  have hA : A ≠ Finset.univ := (exists_remSize_pos_iff pop A).mp ⟨g, hg⟩
  have htot_pos : 0 < ∑ k : G, (remSize pop A k : ℝ) :=
    sum_remSize_cast_pos_of_ne_univ pop hA
  have hmg_pos : (0 : ℝ) < remSize pop A g := Nat.cast_pos.mpr hg
  have hfloor := srs_floor_le_pasAllocation pop A hε1 hσ g
  have hfloor_pos : 0 < ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ)) :=
    mul_pos hε0 (div_pos hmg_pos htot_pos)
  have h1 : (remSize pop A g : ℝ) / pasAllocation pop A ε σHat g ≤
      (remSize pop A g : ℝ) /
        (ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ))) :=
    div_le_div_of_nonneg_left hmg_pos.le hfloor_pos hfloor
  have h2 : (remSize pop A g : ℝ) /
        (ε * ((remSize pop A g : ℝ) / ∑ k : G, (remSize pop A k : ℝ))) =
      (∑ k : G, (remSize pop A k : ℝ)) / ε := by
    field_simp [hmg_pos.ne', hε0.ne', htot_pos.ne']
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right (sum_remSize_cast_le_card pop A) hε0.le)

end PasAllocation

/-! ### PAS predictability, `L²` integrability, and `alg:pas` step preservation -/

section PasPredictableMoments

variable {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ}

/-- Predictability of `predStratumVar` when `q` is `ℱ n`-measurable (`alg:pas`). -/
theorem stronglyMeasurable_predStratumVar (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (n : ℕ) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ predStratumVar pop D (q ω) g) := by
  have hmean : StronglyMeasurable[ℱ n] (fun ω ↦ predStratumMean pop D (q ω) g) := by
    simp_rw [predStratumMean_def]
    exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
      stronglyMeasurable_const.fun_mul (hq_m g s)
  simp_rw [predStratumVar_def]
  exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
    (hq_m g s).fun_mul ((stronglyMeasurable_const.fun_sub hmean).fun_pow 2)

/-- Predictability of `predStratumStd` when `q` is `ℱ n`-measurable (`alg:pas`). -/
theorem stronglyMeasurable_predStratumStd (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (n : ℕ) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ predStratumStd pop D (q ω) g) := by
  simp_rw [predStratumStd_def]
  exact Real.continuous_sqrt.comp_stronglyMeasurable
    (stronglyMeasurable_predStratumVar pop D n hq_m g)

end PasPredictableMoments

section PasProcess

private lemma sm_div_pas {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω / g ω) := by
  simpa only [div_eq_mul_inv] using hf.fun_mul hg.fun_inv₀

variable {I L G Ω : Type*} [Fintype I] [Fintype L] [Fintype G] [DecidableEq I] [DecidableEq G]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

private lemma stronglyMeasurable_remSize_of_rec (ℱ : Filtration ℕ mΩ)
    (pop : LabeledPopulation I L G) (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I)
    (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i})
    (n : ℕ) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) := by
  have hmem : ∀ m (i : I), MeasurableSet[ℱ m] {ω | i ∈ audited m ω} := by
    intro m i
    induction m with
    | zero =>
      have heq : {ω | i ∈ audited 0 ω} = ∅ := by ext ω; simp [ha0]
      rw [heq]
      exact @MeasurableSet.empty _ (ℱ 0)
    | succ m ih =>
      have heq : {ω | i ∈ audited (m + 1) ω} =
          {ω | rec m ω = i} ∪ {ω | i ∈ audited m ω} := by
        ext ω; simp [has, Finset.mem_insert, eq_comm]
      rw [heq]
      exact (hrec m i).union (ℱ.mono m.le_succ _ ih)
  have heq : (fun ω ↦ (remSize pop (audited n ω) g : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i : I ↦ pop.stratum i = g),
        {ω | i ∈ audited n ω}ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [remSize_def, remRecords_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : pop.stratum i = g <;> by_cases hm : i ∈ audited n ω <;> simp [hs, hm]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    stronglyMeasurable_const.indicator (hmem n i).compl

/-- Predictability of `pasAllocation` from `ℱ n`-measurability of `remSize` and `σHat`. -/
theorem stronglyMeasurable_pasAllocation_of_remSize (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (n : ℕ)
    (hrem_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ)))
    (ε : ℝ) {σHat : Ω → G → ℝ} (hσ_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ σHat ω g))
    (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ pasAllocation pop (audited n ω) ε (σHat ω) g) := by
  let S₁ : Ω → ℝ := fun ω ↦ ∑ k : G, (remSize pop (audited n ω) k : ℝ)
  let S₂ : Ω → ℝ := fun ω ↦ ∑ k : G, (remSize pop (audited n ω) k : ℝ) * σHat ω k
  have hS₁_m : StronglyMeasurable[ℱ n] S₁ :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hrem_m k
  have hS₂_m : StronglyMeasurable[ℱ n] S₂ :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hrem_m k).fun_mul (hσ_m k)
  have hf₁_m : StronglyMeasurable[ℱ n] (fun ω ↦ (remSize pop (audited n ω) g : ℝ) / S₁ ω) :=
    sm_div_pas (hrem_m g) hS₁_m
  have hf₂_m : StronglyMeasurable[ℱ n] (fun ω ↦
      ε * ((remSize pop (audited n ω) g : ℝ) / S₁ ω) +
        (1 - ε) * (((remSize pop (audited n ω) g : ℝ) * σHat ω g) / S₂ ω)) :=
    (stronglyMeasurable_const.fun_mul hf₁_m).fun_add
      (stronglyMeasurable_const.fun_mul
        (sm_div_pas ((hrem_m g).fun_mul (hσ_m g)) hS₂_m))
  have hset₁ : MeasurableSet[ℱ n] {ω | S₁ ω = 0} :=
    @measurableSet_eq_fun _ _ (ℱ n) _ _ _ _ hS₁_m.measurable measurable_const
  have hset₂ : MeasurableSet[ℱ n] {ω | S₂ ω = 0} :=
    @measurableSet_eq_fun _ _ (ℱ n) _ _ _ _ hS₂_m.measurable measurable_const
  simp_rw [pasAllocation_def]
  exact stronglyMeasurable_const.ite hset₁ (hf₁_m.ite hset₂ hf₂_m)

/-- Predictability of `pasAllocation` under an existing `IsAdaptiveAudit` (`alg:pas`). -/
theorem IsAdaptiveAudit.stronglyMeasurable_pasAllocation {P : Measure Ω}
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ) (ε : ℝ)
    {σHat : Ω → G → ℝ} (hσ_m : ∀ g, StronglyMeasurable[ℱ n] (fun ω ↦ σHat ω g)) (g : G) :
    StronglyMeasurable[ℱ n] (fun ω ↦ pasAllocation pop (audited n ω) ε (σHat ω) g) :=
  stronglyMeasurable_pasAllocation_of_remSize pop audited n
    (hAudit.stronglyMeasurable_remSize n) ε hσ_m g

/-- `L²(P)` integrability of the IPW observation `Z_t` under `pasAllocation` (`sec:pas`,
`alg:pas`), via `ipwObs_memLp_two_of_inv_pi_bdd`. -/
theorem ipwObs_memLp_two_of_pasAllocation {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {σHat : Ω → G → ℝ} (hσ_nn : ∀ᵐ ω ∂P, ∀ g, 0 ≤ σHat ω g)
    (hpi_eq : ∀ᵐ ω ∂P, ∀ g, pi n ω g = pasAllocation pop (audited n ω) ε (σHat ω) g) :
    MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P := by
  refine ipwObs_memLp_two_of_inv_pi_bdd hAudit n D v hq_m hq_bdd
    (M := (Fintype.card I : ℝ) / ε) ?_
  filter_upwards [hσ_nn, hpi_eq] with ω hσω hpiω g hg
  rw [hpiω g]
  exact remSize_div_pasAllocation_le pop (audited n ω) hε0 hε1 hσω hg

/-- PAS sampling policy (`alg:pas`) computing `pasAllocation` from `predStratumStd`. -/
noncomputable def pasPolicy (pop : LabeledPopulation I L G) (D : L → L → ℝ) (ε : ℝ)
    (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) : ℕ → Ω → G → ℝ :=
  fun n ω g ↦ pasAllocation pop (audited n ω) ε (predStratumStd pop D (q n ω)) g

@[simp]
lemma pasPolicy_apply (pop : LabeledPopulation I L G) (D : L → L → ℝ) (ε : ℝ)
    (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I) (n : ℕ) (ω : Ω) (g : G) :
    pasPolicy pop D ε q audited n ω g =
      pasAllocation pop (audited n ω) ε (predStratumStd pop D (q n ω)) g := by rfl

/-- Constructing a valid `IsAdaptiveAudit` from record-draw regularity and any predictable
nonnegative priority estimate `σHat` via `pasAllocation` (`alg:pas`). -/
theorem isAdaptiveAudit_of_pas {P : Measure Ω} (pop : LabeledPopulation I L G)
    (audited : ℕ → Ω → Finset I) (rec : ℕ → Ω → I) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σHat : ℕ → Ω → G → ℝ) (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec_m : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i})
    (hrec_new : ∀ n, ∀ᵐ ω ∂P, audited n ω ≠ Finset.univ → rec n ω ∉ audited n ω)
    (hσ_m : ∀ n g, StronglyMeasurable[ℱ n] (fun ω ↦ σHat n ω g))
    (hσ_nn : ∀ n, ∀ᵐ ω ∂P, ∀ g, 0 ≤ σHat n ω g)
    (hce : ∀ n (i : I),
      P[(fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
        fun ω ↦ if i ∉ audited n ω then
          pasAllocation pop (audited n ω) ε (σHat n ω) (pop.stratum i) /
            (remSize pop (audited n ω) (pop.stratum i) : ℝ)
        else 0) :
    IsAdaptiveAudit ℱ P pop audited rec
      (fun n ω g ↦ pasAllocation pop (audited n ω) ε (σHat n ω) g) where
  audited_zero := ha0
  audited_succ := has
  rec_measurable := hrec_m
  pi_measurable := fun n g ↦ stronglyMeasurable_pasAllocation_of_remSize pop audited n
    (stronglyMeasurable_remSize_of_rec ℱ pop audited rec ha0 has hrec_m n) ε (hσ_m n) g
  pi_nonneg := fun n g ↦ by
    filter_upwards [hσ_nn n] with ω hσ
    exact pasAllocation_nonneg pop (audited n ω) hε0.le hε1 hσ g
  pi_sum_eq_one := fun n ↦ Eventually.of_forall fun ω hne ↦
    sum_pasAllocation_eq_one pop hne ε (σHat n ω)
  pi_pos_of_rem_pos := fun n g ↦ by
    filter_upwards [hσ_nn n] with ω hσ hg
    exact pasAllocation_pos_of_rem_pos pop (audited n ω) hε0 hε1 hσ hg
  rec_notMem_audited := hrec_new
  condExp_indicator_rec_eq := hce

/-- `alg:pas` specialization of `isAdaptiveAudit_of_pas` to `pasPolicy`, showing that any
predictable label-distribution model `q` yields a valid adaptive audit process. -/
theorem pasPolicy_isAdaptiveAudit {P : Measure Ω} (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (q : ℕ → Ω → G → L → ℝ) (audited : ℕ → Ω → Finset I)
    (rec : ℕ → Ω → I) (ha0 : ∀ ω, audited 0 ω = ∅)
    (has : ∀ n ω, audited (n + 1) ω = insert (rec n ω) (audited n ω))
    (hrec_m : ∀ n (i : I), MeasurableSet[ℱ (n + 1)] {ω | rec n ω = i})
    (hrec_new : ∀ n, ∀ᵐ ω ∂P, audited n ω ≠ Finset.univ → rec n ω ∉ audited n ω)
    (hq_m : ∀ n g s, StronglyMeasurable[ℱ n] (fun ω ↦ q n ω g s))
    (hce : ∀ n (i : I),
      P[(fun ω ↦ if audited n ω ≠ Finset.univ ∧ rec n ω = i then (1 : ℝ) else 0) | ℱ n] =ᵐ[P]
        fun ω ↦ if i ∉ audited n ω then
          pasPolicy pop D ε q audited n ω (pop.stratum i) /
            (remSize pop (audited n ω) (pop.stratum i) : ℝ)
        else 0) :
    IsAdaptiveAudit ℱ P pop audited rec (pasPolicy pop D ε q audited) :=
  isAdaptiveAudit_of_pas pop audited rec hε0 hε1
    (fun n ω ↦ predStratumStd pop D (q n ω)) ha0 has hrec_m hrec_new
    (fun n g ↦ stronglyMeasurable_predStratumStd pop D n (hq_m n) g)
    (fun n ↦ Eventually.of_forall fun ω g ↦ predStratumStd_nonneg pop D (q n ω) g) hce

private lemma condExp_betFactor_eq_one {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {Z lam : Ω → ℝ} {θstar : ℝ} (hZ2 : MemLp Z 2 P)
    (hZ_ce : P[Z | ℱ n] =ᵐ[P] fun _ ↦ θstar) (hlam_m : StronglyMeasurable[ℱ n] lam)
    (hlam_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lam ω| ≤ B) :
    MemLp (fun ω ↦ 1 + lam ω * (Z ω - θstar)) 2 P ∧
      P[(fun ω ↦ 1 + lam ω * (Z ω - θstar)) | ℱ n] =ᵐ[P] fun _ ↦ 1 := by
  obtain ⟨B, hB⟩ := hlam_bdd
  have hdiff2 : MemLp (fun ω ↦ Z ω - θstar) 2 P := hZ2.sub (memLp_const θstar)
  have hprod_m : AEStronglyMeasurable (fun ω ↦ lam ω * (Z ω - θstar)) P :=
    (hlam_m.mono (ℱ.le n)).aestronglyMeasurable.mul hdiff2.aestronglyMeasurable
  have hprod2 : MemLp (fun ω ↦ lam ω * (Z ω - θstar)) 2 P := by
    refine (hdiff2.norm.const_mul (max B 0)).mono hprod_m ?_
    filter_upwards [hB] with ω hBω
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right B 0), abs_abs]
    exact mul_le_mul_of_nonneg_right (hBω.trans (le_max_left B 0)) (abs_nonneg _)
  have hfac2 : MemLp (fun ω ↦ 1 + lam ω * (Z ω - θstar)) 2 P := (memLp_const 1).add hprod2
  have hdiff_int : Integrable (fun ω ↦ Z ω - θstar) P := hdiff2.integrable one_le_two
  have hprod_int : Integrable (fun ω ↦ lam ω * (Z ω - θstar)) P := hprod2.integrable one_le_two
  have hdiff_ce : P[(fun ω ↦ Z ω - θstar) | ℱ n] =ᵐ[P] fun _ ↦ 0 := by
    have hc := condExp_sub (hZ2.integrable one_le_two) (integrable_const θstar) (ℱ n)
    have hconst := condExp_const (μ := P) (m := ℱ n) (ℱ.le n) θstar
    filter_upwards [hc, hZ_ce] with ω hcω hzω
    change P[(Z - fun _ ↦ θstar) | ℱ n] ω = 0
    rw [hcω, Pi.sub_apply, hzω, hconst, sub_self]
  have hprod_ce : P[(fun ω ↦ lam ω * (Z ω - θstar)) | ℱ n] =ᵐ[P] fun _ ↦ 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hlam_m hprod_int hdiff_int).trans ?_
    filter_upwards [hdiff_ce] with ω hω
    simp [hω]
  have hadd_ce := condExp_add (integrable_const (1 : ℝ)) hprod_int (ℱ n)
  have h1_ce : P[(fun _ : Ω ↦ (1 : ℝ)) | ℱ n] = fun _ ↦ 1 :=
    condExp_const (μ := P) (m := ℱ n) (ℱ.le n) (1 : ℝ)
  refine ⟨hfac2, ?_⟩
  filter_upwards [hadd_ce, hprod_ce] with ω haddω hprodω
  change P[((fun _ ↦ (1 : ℝ)) + fun ω ↦ lam ω * (Z ω - θstar)) | ℱ n] ω = 1
  rw [haddω, Pi.add_apply, h1_ce, hprodω, add_zero]

private lemma condExp_eprocess_step_of_betFactor {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) {Eprev F : Ω → ℝ} (hE_m : StronglyMeasurable[ℱ n] Eprev) (hE2 : MemLp Eprev 2 P)
    (hF2 : MemLp F 2 P) (hF_ce : P[F | ℱ n] =ᵐ[P] fun _ ↦ 1) :
    Integrable (fun ω ↦ Eprev ω * F ω) P ∧
      P[(fun ω ↦ Eprev ω * F ω) | ℱ n] =ᵐ[P] Eprev := by
  have hmul_int : Integrable (fun ω ↦ Eprev ω * F ω) P := hE2.integrable_mul hF2
  refine ⟨hmul_int, ?_⟩
  refine (condExp_mul_of_stronglyMeasurable_left hE_m hmul_int
    (hF2.integrable one_le_two)).trans ?_
  filter_upwards [hF_ce] with ω hω
  simp [hω]

/-- **`alg:pas` step preservation theorem**: at audit step `n`, if `pi n` equals `pasAllocation`
with `0 < ε ≤ 1` and `σHat = predStratumStd pop D (q ω)` for any predictable bounded `q`, then:
1. `Z_t` is `ℱ (n + 1)`-measurable and belongs to `L²(P)`;
2. `E[Z_t | ℱ n] =ᵐ θ⋆` (unbiasedness regardless of prediction quality);
3. `Var(Z_t | ℱ n)` equals the `eq:varZ` conditional variance formula;
4. for any `ℱ n`-measurable bounded betting stakes `λPlus`, `λMinus` and any `ℱ n`-measurable
   `L²(P)` prior e-values `EPlus`, `EMinus`, the updated e-processes
   `EPlus * (1 + λPlus * (Z_t - θ⋆))` and `EMinus * (1 - λMinus * (Z_t - θ⋆))` are integrable and
   preserve conditional expectation `P[E_t | ℱ n] =ᵐ E_{t-1}`. -/
theorem pasStep_preservation {P : Measure Ω} [IsProbabilityMeasure P]
    {pop : LabeledPopulation I L G} {audited : ℕ → Ω → Finset I} {rec : ℕ → Ω → I}
    {pi : ℕ → Ω → G → ℝ} (hAudit : IsAdaptiveAudit ℱ P pop audited rec pi) (n : ℕ)
    (D : L → L → ℝ) (v : I → L) {q : Ω → G → L → ℝ}
    (hq_m : ∀ g s, StronglyMeasurable[ℱ n] (fun ω ↦ q ω g s))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q ω g s| ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpi_eq : ∀ᵐ ω ∂P, ∀ g,
      pi n ω g = pasAllocation pop (audited n ω) ε (predStratumStd pop D (q ω)) g)
    {lamPlus lamMinus EPlus EMinus : Ω → ℝ} (hlp_m : StronglyMeasurable[ℱ n] lamPlus)
    (hlp_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lamPlus ω| ≤ B) (hlm_m : StronglyMeasurable[ℱ n] lamMinus)
    (hlm_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |lamMinus ω| ≤ B) (hEp_m : StronglyMeasurable[ℱ n] EPlus)
    (hEp2 : MemLp EPlus 2 P) (hEm_m : StronglyMeasurable[ℱ n] EMinus) (hEm2 : MemLp EMinus 2 P) :
    let Z : Ω → ℝ := fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)
    let θstar : ℝ := linearScore pop D v
    StronglyMeasurable[ℱ (n + 1)] Z ∧
      MemLp Z 2 P ∧
      P[Z | ℱ n] =ᵐ[P] (fun _ ↦ θstar) ∧
      Var[Z; P | ℱ n] =ᵐ[P] (fun ω ↦
        (1 / (Fintype.card I : ℝ) ^ 2) *
          (∑ g : G,
            ((remSize pop (audited n ω) g : ℝ) ^ 2 / pi n ω g) *
              (remVar pop D v (audited n ω) g +
                predStratumError pop D v (audited n ω) (q ω) g ^ 2) -
            (∑ g : G,
              (remSize pop (audited n ω) g : ℝ) *
                predStratumError pop D v (audited n ω) (q ω) g) ^ 2)) ∧
      Integrable (fun ω ↦ EPlus ω * (1 + lamPlus ω * (Z ω - θstar))) P ∧
      P[(fun ω ↦ EPlus ω * (1 + lamPlus ω * (Z ω - θstar))) | ℱ n] =ᵐ[P] EPlus ∧
      Integrable (fun ω ↦ EMinus ω * (1 - lamMinus ω * (Z ω - θstar))) P ∧
      P[(fun ω ↦ EMinus ω * (1 - lamMinus ω * (Z ω - θstar))) | ℱ n] =ᵐ[P] EMinus := by
  have hZ_m : StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) := by
    simp_rw [ipwObsAt_eq_generalIpwObsAt]
    refine hAudit.stronglyMeasurable_generalIpwObs n (D := fun _ r s ↦ D r s)
      (fun _ _ ↦ stronglyMeasurable_const) v (fun g ↦ ?_)
    simp_rw [predStratumMean_def]
    exact Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
      stronglyMeasurable_const.fun_mul (hq_m g s)
  have hZ2 : MemLp (fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) 2 P :=
    ipwObs_memLp_two_of_pasAllocation hAudit n D v hq_m hq_bdd hε0 hε1
      (Eventually.of_forall fun ω g ↦ predStratumStd_nonneg pop D (q ω) g) hpi_eq
  have hZ_ce : P[(fun ω ↦ ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω)) | ℱ n] =ᵐ[P]
      fun _ ↦ linearScore pop D v := ipwObs_condExp_eq hAudit n D v hq_m hq_bdd
  have hZ_var := ipwObs_condVar_eq hAudit n D v hq_m hq_bdd hZ2
  obtain ⟨hfp2, hfp_ce⟩ := condExp_betFactor_eq_one n hZ2 hZ_ce hlp_m hlp_bdd
  have hneg_m : StronglyMeasurable[ℱ n] (fun ω ↦ -lamMinus ω) := hlm_m.neg
  have hneg_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, |-lamMinus ω| ≤ B := by
    obtain ⟨B, hB⟩ := hlm_bdd
    exact ⟨B, by filter_upwards [hB] with ω hω; simpa [abs_neg] using hω⟩
  obtain ⟨hfm2, hfm_ce⟩ := condExp_betFactor_eq_one n hZ2 hZ_ce hneg_m hneg_bdd
  have hfm2' : MemLp (fun ω ↦ 1 - lamMinus ω *
      (ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) - linearScore pop D v)) 2 P := by
    simpa [sub_eq_add_neg, neg_mul] using hfm2
  have hfm_ce' : P[(fun ω ↦ 1 - lamMinus ω *
      (ipwObsAt pop D v (audited n ω) (q ω) (pi n ω) (rec n ω) -
        linearScore pop D v)) | ℱ n] =ᵐ[P] fun _ ↦ 1 := by
    simpa [sub_eq_add_neg, neg_mul] using hfm_ce
  obtain ⟨hEp_int, hEp_ce⟩ := condExp_eprocess_step_of_betFactor n hEp_m hEp2 hfp2 hfp_ce
  obtain ⟨hEm_int, hEm_ce⟩ := condExp_eprocess_step_of_betFactor n hEm_m hEm2 hfm2' hfm_ce'
  exact ⟨hZ_m, hZ2, hZ_ce, hZ_var, hEp_int, hEp_ce, hEm_int, hEm_ce⟩

end PasProcess

/-! ### Non-vacuity witness on a non-degenerate stratified binary dataset -/

section NonVacuity

private def twoStrataPop : LabeledPopulation (Fin 4) Bool Bool where
  nonemptyRecords := ⟨0⟩
  nonemptyLabels := ⟨false⟩
  submitted := fun i ↦ decide (2 ≤ i.1)
  stratum := fun i ↦ decide (2 ≤ i.1)
  stratumRow := id
  submitted_eq_stratumRow := fun _ ↦ rfl

/-- Joint non-vacuity witness for floored Neyman water-filling and PAS allocation on a
non-degenerate 4-record binary population (`I = Fin 4`, `L = G = Bool`, `ε = 1 / 2`). -/
theorem priorityAllocation_nonvacuous :
    ∃ (pop : LabeledPopulation (Fin 4) Bool Bool) (ℓ γ : Bool → ℝ) (ν : ℝ) (ε : ℝ),
      (∀ g, 0 < ℓ g) ∧ (∑ g : Bool, ℓ g < 1) ∧ (∃ g, 0 < γ g) ∧
      0 < ν ∧ ∑ g : Bool, flooredAlloc ℓ γ ν g = 1 ∧
      0 < ε ∧ ε ≤ 1 ∧
      (∀ g, 0 < pasAllocation pop ∅ ε γ g) ∧
      ∑ g : Bool, pasAllocation pop ∅ ε γ g = 1 := by
  let ℓ : Bool → ℝ := fun _ ↦ 1 / 4
  let γ : Bool → ℝ := fun g ↦ if g then 1 else 1 / 2
  have hℓ_pos : ∀ g : Bool, 0 < ℓ g := fun _ ↦ by norm_num
  have hℓ_sum : ∑ g : Bool, ℓ g < 1 := by simp [ℓ]; norm_num
  have hγ_pos : ∃ g : Bool, 0 < γ g := ⟨true, by simp [γ]⟩
  have hγ_nn : ∀ g : Bool, 0 ≤ γ g := fun g ↦ by cases g <;> simp [γ]
  obtain ⟨ν, hν, hnorm⟩ := exists_waterfillLevel hℓ_pos hℓ_sum hγ_pos
  have hrem_pos : ∀ g : Bool, 0 < remSize twoStrataPop ∅ g := fun g ↦ by
    cases g
    · exact (remSize_pos_iff twoStrataPop ∅ false).mpr ⟨0, rfl, Finset.notMem_empty _⟩
    · exact (remSize_pos_iff twoStrataPop ∅ true).mpr ⟨2, rfl, Finset.notMem_empty _⟩
  have hne : (∅ : Finset (Fin 4)) ≠ Finset.univ := by
    intro h
    have : (0 : Fin 4) ∈ (∅ : Finset (Fin 4)) := h ▸ Finset.mem_univ 0
    simp at this
  refine ⟨twoStrataPop, ℓ, γ, ν, 1 / 2, hℓ_pos, hℓ_sum, hγ_pos, hν, hnorm,
    by norm_num, by norm_num, ?_, sum_pasAllocation_eq_one twoStrataPop hne (1 / 2) γ⟩
  intro g
  exact pasAllocation_pos_of_rem_pos twoStrataPop ∅ (by norm_num) (by norm_num) hγ_nn
    (hrem_pos g)

end NonVacuity

end Papers.arxiv_2610_33262
