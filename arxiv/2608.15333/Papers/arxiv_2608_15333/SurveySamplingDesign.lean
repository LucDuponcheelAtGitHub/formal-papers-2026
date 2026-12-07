module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Papers.arxiv_2608_15333.BernoulliDesign
public import Papers.arxiv_2608_15333.ControlVariateAsymptotics

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.UniformOn

/-!
# Finite-Population Survey Sampling Designs and Plug-in Control Variate Estimators

Survey sampling setup, canonical randomized designs (Bernoulli, simple random sampling without
replacement, equal-size stratified, and equal-size clustered), Horvitz–Thompson and linear-basis
control variate estimators, closed-form variance minimization, plug-in Horvitz–Thompson
coefficient estimation, and consistency, variance equivalence, and Studentized asymptotic
normality from Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal
Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- Setup & designs: `surveyMean`, `surveyPi`, `surveyPiMatrix`, `surveyCovMatrix`,
  `IsSurveySamplingDesign`, `srsworSampling`, `not_isSurveySamplingDesign_srswor_of_small_sample`,
  `not_isSurveySamplingDesign_srswor_of_small_neighborhood`, `stratifiedDesignMeasure`,
  `stratifiedSampling`, `stratumNeighborhood_subset_of_hasDependencyNeighborhoods`,
  `not_isSurveySamplingDesign_stratified_of_large_stratum_positivity`,
  `not_isSurveySamplingDesign_stratified_of_large_stratum_dep`, `clusteredDesignMeasure`,
  `clusteredSampling`, `clusterNeighborhood`,
  `clusterNeighborhood_subset_of_hasDependencyNeighborhoods`,
  `not_isSurveySamplingDesign_clustered_of_large_cluster`.
- Control variates & plug-in asymptotics: `surveyHT`, `surveyBasisCV`, `surveyCV`,
  `surveyOptGamma`, `variance_surveyCV_opt_le`, `variance_surveyCV_opt_eq`, `surveyYHat`,
  `surveyGammaHat`, `surveyPlugInCV`, `IsSurveyRegularBasis`, `abs_surveyOptGamma_le`,
  `tendsto_surveyPlugInCV_consistency`, `tendsto_surveyPlugInCV_variance_sub`,
  `tendstoInDistribution_surveyPlugInCV_studentized`, `exists_surveyPlugInCV_asymptotics_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 2.1 (`main.tex:289–403`) and Section EC.3
  (`main.tex:2170–2194`): Eq. (1), Assumption 1, Examples 1–3, and Example EC.5.
- Section 2.2 (`main.tex:407–468`) and Section EC.5.1 (`main.tex:2246–2297`):
  Eq. (2), and Lemma 1.
- Section 2.3 (`main.tex:471–539`) and Section EC.5.2 (`main.tex:2301–2646`):
  Eq. (4), Assumption 2, Lemma EC.5, and Theorem 1.

## Formalization notes

- Definition 1 (`main.tex:310`) and Assumption 1-(ii) state
  singleton complement independence `W_i ⊥ {W_j}_{j ∉ N_i}` alone, whereas Lemma EC.2
  (`main.tex:2201`) and Claim 3 of Theorem 1 (`main.tex:526`) also require reflexive symmetric
  neighborhoods and pairwise complement independence `(W_i, W_j) ⊥ {W_k}_{k ∉ N_i ∪ N_j}`,
  encoded in `HasDependencyNeighborhoods`; see `Papers/arxiv_2608_15333/README.md`
  (`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_15333

/-! ### 1. Finite-Population Mean, Sampling Probabilities, Covariance Matrix, and Assumption 1 -/

section Setup

/-- Finite-population mean $\mu_n = \frac{1}{n} \sum_{i=1}^n Y_i$ of outcomes `Y : Fin n → ℝ`. -/
noncomputable def surveyMean {n : ℕ} (Y : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, Y i
theorem surveyMean_def {n : ℕ} (Y : Fin n → ℝ) :
    surveyMean Y = (1 / (n : ℝ)) * ∑ i : Fin n, Y i := by rfl
@[simp, grind =] theorem surveyMean_zero {n : ℕ} : surveyMean (0 : Fin n → ℝ) = 0 := by
  simp [surveyMean_def]

private lemma hasDependencyNeighborhoods_boolIndicator {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {W : ι → Ω → Bool} {N : ι → Finset ι}
    (h : HasDependencyNeighborhoods P W N) :
    HasDependencyNeighborhoods P (boolIndicator W) N := by
  have heq : (fun i ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) (W i ω)) = boolIndicator W := by
    ext i ω; simp [boolIndicator_apply]
  exact heq ▸ h.comp fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)

section MeasurableSetup
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

section ExplicitPW
variable (P : Measure Ω) (W : Fin n → Ω → Bool)

/-- Marginal sampling probability $\pi_i = \mathbb{P}(W_i = \mathrm{true})$ of `i : Fin n`. -/
noncomputable def surveyPi (i : Fin n) : ℝ := P.real {ω | W i ω = true}
theorem surveyPi_def (i : Fin n) : surveyPi P W i = P.real {ω | W i ω = true} := by rfl

/-- Diagonal matrix $\Pi = \mathrm{diag}(\pi_1, \dots, \pi_n)$ of marginal probabilities. -/
noncomputable def surveyPiMatrix : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (surveyPi P W)
theorem surveyPiMatrix_def : surveyPiMatrix P W = Matrix.diagonal (surveyPi P W) := by rfl
@[simp, grind =] theorem surveyPiMatrix_apply (i j : Fin n) :
    surveyPiMatrix P W i j = if i = j then surveyPi P W i else 0 := by
  rw [surveyPiMatrix_def, Matrix.diagonal_apply]

theorem isSymm_surveyPiMatrix_inv : ((surveyPiMatrix P W)⁻¹).IsSymm := by
  rw [surveyPiMatrix_def, Matrix.inv_diagonal]; exact Matrix.isSymm_diagonal _

/-- Pairwise covariance matrix $\Sigma = \mathrm{Var}_{\mathcal{W}}(W)$ of `boolIndicator W`. -/
noncomputable def surveyCovMatrix : Matrix (Fin n) (Fin n) ℝ := covMatrixOfRV P (boolIndicator W)
theorem surveyCovMatrix_def : surveyCovMatrix P W = covMatrixOfRV P (boolIndicator W) := by rfl
@[simp, grind =] theorem surveyCovMatrix_apply (i j : Fin n) :
    surveyCovMatrix P W i j = covariance (boolIndicator W i) (boolIndicator W j) P := by
  rw [surveyCovMatrix_def, covMatrixOfRV_apply]
theorem isSymm_surveyCovMatrix : (surveyCovMatrix P W).IsSymm := by
  rw [surveyCovMatrix_def]; exact isSymm_covMatrixOfRV P (boolIndicator W)

/-- Positivity and dependency-neighborhood design conditions on `(P, W)` with neighborhoods `N`:
$\pi_i \ge \underline{\pi} n^{-\beta}$ (`0 < π_lo`, `0 ≤ β < 1`) and `W` admits dependency
neighborhoods `N i` of cardinality at most `d_bar * n ^ α` (`0 < d_bar`, `0 ≤ α < 1`). -/
structure IsSurveySamplingDesign (N : Fin n → Finset (Fin n)) (π_lo d_bar α β : ℝ) : Prop where
  /-- Strict positivity of `π_lo`. -/
  π_lo_pos : 0 < π_lo
  /-- Nonnegativity of `β`. -/
  β_nonneg : 0 ≤ β
  /-- Sublinear marginal decay `β < 1`. -/
  β_lt_one : β < 1
  /-- Positivity bound $\pi_i \ge \underline{\pi} n^{-\beta}$ for every `i`. -/
  positivity : ∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤ surveyPi P W i
  /-- Strict positivity of `d_bar`. -/
  d_bar_pos : 0 < d_bar
  /-- Nonnegativity of `α`. -/
  α_nonneg : 0 ≤ α
  /-- Sublinear neighborhood growth `α < 1`. -/
  α_lt_one : α < 1
  /-- Dependency-neighborhood independence structure for `W`. -/
  dep : HasDependencyNeighborhoods P W N
  /-- Neighborhood cardinality bound $|N_i| \le \overline{d} n^\alpha$. -/
  card_le : ∀ i : Fin n, ((N i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α

end ExplicitPW

section ImplicitPW
variable {P : Measure Ω} {W : Fin n → Ω → Bool}

theorem integral_boolIndicator_eq_surveyPi (hW : ∀ i, Measurable (W i)) (i : Fin n) :
    ∫ ω, boolIndicator W i ω ∂P = surveyPi P W i := integral_boolIndicator_eq_measureReal hW i

theorem surveyPiMatrix_inv (hπ : ∀ i, 0 < surveyPi P W i) :
    (surveyPiMatrix P W)⁻¹ = Matrix.diagonal (fun i ↦ (surveyPi P W i)⁻¹) := by
  obtain ⟨u, hu⟩ := Pi.isUnit_iff.mpr fun i ↦ (hπ i).ne'.isUnit
  rw [surveyPiMatrix_def, Matrix.inv_diagonal]; congr 1; ext i
  rw [← hu, Ring.inverse_unit]; exact congrFun (Units.val_inv_eq_inv_val u) i

theorem mulVec_surveyPiMatrix_inv (hπ : ∀ i, 0 < surveyPi P W i) (v : Fin n → ℝ) :
    (surveyPiMatrix P W)⁻¹.mulVec v = fun i ↦ v i / surveyPi P W i := by
  ext i; rw [surveyPiMatrix_inv hπ, Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- On a probability space with measurable `W`, `surveyCovMatrix P W` is positive semidefinite. -/
theorem posSemidef_surveyCovMatrix [IsProbabilityMeasure P] (hW : ∀ i, Measurable (W i)) :
    (surveyCovMatrix P W).PosSemidef := posSemidef_covMatrixOfRV (memLp_two_boolIndicator hW)

section DesignAccessors
variable {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ}

theorem IsSurveySamplingDesign.measurable (h : IsSurveySamplingDesign P W N π_lo d_bar α β)
    (i : Fin n) : Measurable (W i) := h.dep.measurable i

theorem IsSurveySamplingDesign.surveyPi_pos (h : IsSurveySamplingDesign P W N π_lo d_bar α β)
    (i : Fin n) : 0 < surveyPi P W i :=
  (mul_pos h.π_lo_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr i.pos) (-β))).trans_le
    (h.positivity i)

theorem IsSurveySamplingDesign.dep_boolIndicator
    (h : IsSurveySamplingDesign P W N π_lo d_bar α β) :
    HasDependencyNeighborhoods P (boolIndicator W) N :=
  hasDependencyNeighborhoods_boolIndicator h.dep

end DesignAccessors
end ImplicitPW
end MeasurableSetup
end Setup

/-! ### 2. Canonical Sampling Design Examples (Examples 1, 2, 3, and EC.1) -/

section SamplingExamples

private lemma hasDependencyNeighborhoods_of_iIndepFun_block {Ω ι κ α β : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {coord : κ → Ω → α} (hindep : iIndepFun coord P)
    (hmeas : ∀ k, Measurable (coord k)) (block : ι → κ) {g : ι → α → β}
    (hg : ∀ i, Measurable (g i)) :
    HasDependencyNeighborhoods P (fun i ω ↦ g i (coord (block i) ω))
      (fun i ↦ Finset.univ.filter (fun j ↦ block j = block i)) where
  measurable i := (hg i).comp (hmeas (block i))
  self_mem _ := by simp
  symm _ _ := by simp [eq_comm]
  indep_compl i := by
    let S₁ : Set κ := {block i}; let S₂ : Set κ := {k : κ | k ≠ block i}
    let F₁ : (S₁ → α) → β := fun f ↦ g i (f ⟨block i, rfl⟩)
    let F₂ : (S₂ → α) → ({j : ι // j ∉ Finset.univ.filter (fun x ↦ block x = block i)} → β) :=
      fun f j ↦ g j.1 (f ⟨block j.1, by simpa [S₂] using j.2⟩)
    exact (hindep.indepFun_set S₁ S₂ (Set.disjoint_left.mpr fun _ hx hnx ↦ hnx hx) hmeas).comp
      (((hg i).comp (measurable_pi_apply _) : Measurable F₁))
      (measurable_pi_iff.mpr fun j ↦ (hg j.1).comp (measurable_pi_apply _) : Measurable F₂)
  indep_pair_compl i j := by
    let S₁ : Set κ := {block i, block j}; let S₂ : Set κ := {k : κ | k ≠ block i ∧ k ≠ block j}
    let F₁ : (S₁ → α) → β × β :=
      fun f ↦ (g i (f ⟨block i, Or.inl rfl⟩), g j (f ⟨block j, Or.inr rfl⟩))
    let F₂ : (S₂ → α) → ({l : ι // l ∉ Finset.univ.filter (fun x ↦ block x = block i) ∪
        Finset.univ.filter (fun x ↦ block x = block j)} → β) :=
      fun f l ↦ g l.1 (f ⟨block l.1, by simpa [S₂, Finset.mem_union] using l.2⟩)
    exact (hindep.indepFun_set S₁ S₂
        (Set.disjoint_left.mpr fun _ hk hnk ↦ hk.elim (fun h ↦ hnk.1 h) (fun h ↦ hnk.2 h))
        hmeas).comp
      (((hg i).comp (measurable_pi_apply _)).prodMk ((hg j).comp (measurable_pi_apply _)) :
        Measurable F₁)
      (measurable_pi_iff.mpr fun l ↦ (hg l.1).comp (measurable_pi_apply _) : Measurable F₂)

@[simp] theorem surveyPi_bernoulliDesignMeasure {n : ℕ} (π : Fin n → unitInterval) (i : Fin n) :
    surveyPi (bernoulliDesignMeasure π) bernoulliCoord i = (π i : ℝ) := by
  simp [surveyPi_def, bernoulliDesignMeasure_real_coord_true]

/-- Covariance matrix under independent Bernoulli sampling equals
`Matrix.diagonal (fun i ↦ π_i * (1 - π_i))`. -/
theorem surveyCovMatrix_bernoulliDesignMeasure {n : ℕ} (π : Fin n → unitInterval) :
    surveyCovMatrix (bernoulliDesignMeasure π) bernoulliCoord =
      Matrix.diagonal (fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))) :=
  covMatrixOfRV_bernoulliDesignMeasure π

/-- Independent Bernoulli sampling with `π_lo ≤ π_i` (`0 < π_lo`) satisfies
`IsSurveySamplingDesign` with singleton neighborhoods `N i = {i}` and `d_bar = 1`. -/
theorem isSurveySamplingDesign_bernoulliDesignMeasure {n : ℕ} {π : Fin n → unitInterval}
    {π_lo α β : ℝ} (hπ_pos : 0 < π_lo) (hπ_ge : ∀ i, π_lo ≤ (π i : ℝ)) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsSurveySamplingDesign (bernoulliDesignMeasure π) bernoulliCoord (fun i ↦ {i}) π_lo 1 α β :=
  ⟨hπ_pos, hβ0, hβ1, fun i ↦ by
      rw [surveyPi_bernoulliDesignMeasure]
      exact (mul_le_of_le_one_right hπ_pos.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast i.pos) (neg_nonpos.mpr hβ0))).trans (hπ_ge i),
    zero_lt_one, hα0, hα1, hasDependencyNeighborhoods_bernoulliCoord π,
    fun i ↦ by simpa using Real.one_le_rpow (by exact_mod_cast i.pos : (1 : ℝ) ≤ n) hα0⟩

/-- Sampling indicator `𝕀{i ∈ S}` for simple random sampling without replacement on
`Finset (Fin n)`. -/
def srsworSampling (n : ℕ) (i : Fin n) (S : Finset (Fin n)) : Bool := decide (i ∈ S)
theorem srsworSampling_def (n : ℕ) (i : Fin n) :
    srsworSampling n i = fun S ↦ decide (i ∈ S) := by rfl
@[simp, grind =] theorem srsworSampling_apply (n : ℕ) (i : Fin n) (S : Finset (Fin n)) :
    srsworSampling n i S = decide (i ∈ S) := by rfl
theorem measurable_srsworSampling (n : ℕ) (i : Fin n) : Measurable (srsworSampling n i) :=
  Measurable.of_discrete

/-- Under simple random sampling without replacement (`n₁ ≤ n`), every unit `i : Fin n` has
marginal inclusion probability `n₁ / n`. -/
theorem surveyPi_srsworSampling {n n₁ : ℕ} (hle : n₁ ≤ n) (i : Fin n) :
    surveyPi (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n) i = (n₁ : ℝ) / (n : ℝ) := by
  rcases eq_zero_or_pos n₁ with rfl | hn₁
  · rw [surveyPi_def, uniformSubsetMeasure_def, Measure.real,
      show {S : Finset (Fin n) | srsworSampling n i S = true} =
        ((Finset.univ.filter (i ∈ ·) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) by
        ext S; simp,
      uniformOn_apply_finset, show ((Finset.univ : Finset (Fin n)).powersetCard 0) ∩
        Finset.univ.filter (i ∈ ·) = ∅ by ext S; simp]; simp
  · have hset : {S : Finset (Fin n) | srsworSampling n i S = true} = {S | i ∈ id S} := by
      ext S; simp
    simpa [surveyPi_def, inclusionProb_def, hset] using
      inclusionProb_uniformSubsetMeasure (U := Fin n) hn₁ (by simpa using hle) i

private lemma srswor_joint_prob_eq {n n₁ : ℕ} (hn2 : 2 ≤ n) (hle : n₁ ≤ n) {i j : Fin n}
    (hij : i ≠ j) : (uniformSubsetMeasure (Fin n) n₁).real
      {S : Finset (Fin n) | srsworSampling n i S = true ∧ srsworSampling n j S = true} =
      ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hp : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
  rw [uniformSubsetMeasure_def, Measure.real,
    show {S : Finset (Fin n) | srsworSampling n i S = true ∧ srsworSampling n j S = true} =
      ((Finset.univ.filter ({i, j} ⊆ ·) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) by
      ext S; simp [Finset.insert_subset_iff],
    uniformOn_apply_finset, show ((Finset.univ : Finset (Fin n)).powersetCard n₁) ∩
      Finset.univ.filter ({i, j} ⊆ ·) =
      ((Finset.univ : Finset (Fin n)).powersetCard n₁).filter ({i, j} ⊆ ·) by ext S; simp,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  by_cases hn₁2 : 2 ≤ n₁
  · rw [Finset.card_filter_powersetCard_subset {i, j} Finset.univ n₁ (Finset.subset_univ _)
      (by simpa [hp] using hn₁2), hp, Finset.card_univ, Fintype.card_fin]
    have hch1 := Nat.add_one_mul_choose_eq (n - 1) (n₁ - 1)
    have hch2 := Nat.add_one_mul_choose_eq (n - 2) (n₁ - 2)
    rw [show n - 1 + 1 = n by omega, show n₁ - 1 + 1 = n₁ by omega] at hch1
    rw [show n - 2 + 1 = n - 1 by omega, show n₁ - 2 + 1 = n₁ - 1 by omega] at hch2
    have hR := congrArg (Nat.cast (R := ℝ)) (show n * (n - 1) * Nat.choose (n - 2) (n₁ - 2) =
        n₁ * (n₁ - 1) * Nat.choose n n₁ by nlinarith)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n₁)] at hR
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne',
      Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hn1_ne]; linarith
  · rw [show ((Finset.univ : Finset (Fin n)).powersetCard n₁).filter ({i, j} ⊆ ·) = ∅ by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
        iff_false, not_and]; intro _ hsub; have := hp ▸ Finset.card_le_card hsub; omega]
    rcases (by omega : n₁ = 0 ∨ n₁ = 1) with rfl | rfl <;> simp

/-- Exact covariance matrix of simple random sampling without replacement (`2 ≤ n`, `n₁ ≤ n`):
`n₁ * (n - n₁) / n ^ 2` on the diagonal and `-(n₁ * (n - n₁)) / (n ^ 2 * (n - 1))`
off-diagonal. -/
theorem surveyCovMatrix_srsworSampling_apply {n n₁ : ℕ} (hn2 : 2 ≤ n) (hle : n₁ ≤ n)
    (i j : Fin n) : surveyCovMatrix (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n) i j =
      if i = j then ((n₁ : ℝ) * ((n : ℝ) - (n₁ : ℝ))) / (n : ℝ) ^ 2
      else -(((n₁ : ℝ) * ((n : ℝ) - (n₁ : ℝ))) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure (Fin n) n₁) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hle)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, surveyCovMatrix_apply,
      covariance_self (measurable_boolIndicator (measurable_srsworSampling n) i).aemeasurable,
      variance_boolIndicator_eq (measurable_srsworSampling n) i, ← surveyPi_def,
      surveyPi_srsworSampling hle i]; field_simp [hn_ne]
  · simp only [hij, ↓reduceIte, surveyCovMatrix_apply,
      covariance_boolIndicator_eq (measurable_srsworSampling n) i j,
      srswor_joint_prob_eq hn2 hle hij, ← surveyPi_def,
      surveyPi_srsworSampling hle i, surveyPi_srsworSampling hle j]
    field_simp [hn_ne, hn1_ne]; ring

theorem positivity_srsworSampling_iff {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n) (π_lo β : ℝ) :
    (∀ i : Fin n, π_lo * (n : ℝ) ^ (-β) ≤
      surveyPi (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n) i) ↔
      π_lo * (n : ℝ) ^ (1 - β) ≤ (n₁ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : π_lo * (n : ℝ) ^ (-β) * (n : ℝ) = π_lo * (n : ℝ) ^ (1 - β) := by
    rw [mul_assoc]; nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 2; ring
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ⟨0, by omega⟩
    rwa [surveyPi_srsworSampling hle, le_div_iff₀ hn_pos, hrpow] at hi
  · rwa [surveyPi_srsworSampling hle, le_div_iff₀ hn_pos, hrpow]

/-- When `1 ≤ n₁ < n`, every dependency neighborhood map `N` for simple random sampling without
replacement satisfies `N i = Finset.univ` (`(N i).card = n`). -/
theorem eq_univ_of_hasDependencyNeighborhoods_srsworSampling {n n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hlt : n₁ < n) {N : Fin n → Finset (Fin n)}
    (hN : HasDependencyNeighborhoods (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n) N)
    (i : Fin n) : N i = Finset.univ ∧ (N i).card = n := by
  have _ : IsProbabilityMeasure (uniformSubsetMeasure (Fin n) n₁) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hlt.le)
  have huniv : N i = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true]
    by_cases hij : i = j; · exact hij ▸ hN.self_mem i
    by_contra hj
    have h0 : surveyCovMatrix (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n) i j = 0 := by
      rw [surveyCovMatrix_def]
      exact covMatrixOfRV_eq_zero_of_not_mem
        (hasDependencyNeighborhoods_boolIndicator hN) (boolIndicator_mem_Icc _) hj
    rw [surveyCovMatrix_srsworSampling_apply (by omega) hlt.le i j] at h0
    simp only [hij, ↓reduceIte] at h0
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
    exact neg_ne_zero.mpr (div_pos (mul_pos (Nat.cast_pos.mpr hn₁)
      (sub_pos.mpr (Nat.cast_lt.mpr hlt)))
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) hn1_pos)).ne' h0
  exact ⟨huniv, by simp [huniv]⟩

/-- Simple random sampling without replacement fails Assumption 1-(i) for every neighborhood map
`N` whenever `n₁ < π_lo * n ^ (1 - β)`. -/
theorem not_isSurveySamplingDesign_srswor_of_small_sample {n n₁ : ℕ} (hn : 0 < n) (hle : n₁ ≤ n)
    {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ}
    (hsmall : (n₁ : ℝ) < π_lo * (n : ℝ) ^ (1 - β)) :
    ¬ IsSurveySamplingDesign (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n)
      N π_lo d_bar α β := by
  intro hdes
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi := hdes.positivity ⟨0, hn⟩
  rw [surveyPi_srsworSampling hle, le_div_iff₀ hn_pos, mul_assoc] at hi
  nth_rw 2 [← Real.rpow_one (n : ℝ)] at hi
  rw [← Real.rpow_add hn_pos, show -β + 1 = 1 - β by ring] at hi
  linarith

/-- Simple random sampling without replacement fails Assumption 1-(ii) for every neighborhood map
`N` whenever `1 ≤ n₁ < n` and `d_bar * n ^ α < n`. -/
theorem not_isSurveySamplingDesign_srswor_of_small_neighborhood {n n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hlt : n₁ < n) {N : Fin n → Finset (Fin n)} {π_lo d_bar α β : ℝ}
    (hsmall : d_bar * (n : ℝ) ^ α < (n : ℝ)) :
    ¬ IsSurveySamplingDesign (uniformSubsetMeasure (Fin n) n₁) (srsworSampling n)
      N π_lo d_bar α β := by
  intro hdes
  have i0 : Fin n := ⟨0, by omega⟩
  have hcard := (eq_univ_of_hasDependencyNeighborhoods_srsworSampling hn₁ hlt hdes.dep i0).2
  have hle := hdes.card_le i0
  rw [hcard] at hle
  linarith

/-- Equal-size stratified sampling measure on `Fin m → Fin s`. -/
noncomputable def stratifiedDesignMeasure (m s : ℕ) : Measure (Fin m → Fin s) :=
  Measure.pi fun _ ↦ uniformOn (Set.univ : Set (Fin s))
theorem stratifiedDesignMeasure_def (m s : ℕ) :
    stratifiedDesignMeasure m s = Measure.pi fun _ ↦ uniformOn (Set.univ : Set (Fin s)) := by rfl
theorem isProbabilityMeasure_stratifiedDesignMeasure (m : ℕ) {s : ℕ} (hs : 0 < s) :
    IsProbabilityMeasure (stratifiedDesignMeasure m s) := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin s))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hs⟩, Set.mem_univ _⟩
  rw [stratifiedDesignMeasure_def]; infer_instance

/-- Typeclass instance for `IsProbabilityMeasure (stratifiedDesignMeasure m s)` when `[NeZero s]`.
-/
instance instIsProbabilityMeasureStratifiedDesignMeasure (m s : ℕ) [NeZero s] :
    IsProbabilityMeasure (stratifiedDesignMeasure m s) :=
  isProbabilityMeasure_stratifiedDesignMeasure m (NeZero.pos s)

/-- Equal-size clustered sampling design measure on `Fin m → Bool` (`π = 1 / 2` per cluster). -/
noncomputable def clusteredDesignMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  bernoulliDesignMeasure (fun _ : Fin m ↦ (⟨1 / 2, by norm_num⟩ : unitInterval))
theorem clusteredDesignMeasure_def (m : ℕ) :
    clusteredDesignMeasure m =
      bernoulliDesignMeasure (fun _ : Fin m ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)) := by rfl

/-- `clusteredDesignMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureClusteredDesignMeasure (m : ℕ) :
    IsProbabilityMeasure (clusteredDesignMeasure m) := by
  rw [clusteredDesignMeasure_def]; infer_instance

section BlockDesigns
variable {m s : ℕ}

/-- Stratum index `⌊i / s⌋ : Fin m` of unit `i : Fin (m * s)` for stratum size `s > 0`. -/
def stratumOf (hs : 0 < s) (i : Fin (m * s)) : Fin m :=
  ⟨i.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr i.2⟩

/-- Within-stratum position `i mod s : Fin s` of unit `i : Fin (m * s)`. -/
def unitInStratum (hs : 0 < s) (i : Fin (m * s)) : Fin s := ⟨i.1 % s, Nat.mod_lt i.1 hs⟩

/-- Equal-size stratified sampling indicator on `Fin (m * s)`. -/
def stratifiedSampling (hs : 0 < s) (i : Fin (m * s)) (ω : Fin m → Fin s) : Bool :=
  decide (ω (stratumOf hs i) = unitInStratum hs i)
theorem stratifiedSampling_def (hs : 0 < s) (i : Fin (m * s)) :
    stratifiedSampling hs i = fun ω ↦ decide (ω (stratumOf hs i) = unitInStratum hs i) := by
  rfl
@[simp, grind =] theorem stratifiedSampling_apply (hs : 0 < s) (i : Fin (m * s))
    (ω : Fin m → Fin s) :
    stratifiedSampling hs i ω = decide (ω (stratumOf hs i) = unitInStratum hs i) := by rfl
theorem measurable_stratifiedSampling (hs : 0 < s) (i : Fin (m * s)) :
    Measurable (stratifiedSampling hs i) :=
  (Measurable.of_discrete (f := fun u : Fin s ↦ decide (u = unitInStratum hs i))).comp
    (measurable_pi_apply (stratumOf hs i))

/-- Stratum neighborhood `{j : Fin (m * s) | stratumOf hs j = stratumOf hs i}`. -/
def stratumNeighborhood (hs : 0 < s) (i : Fin (m * s)) : Finset (Fin (m * s)) :=
  Finset.univ.filter (fun j ↦ stratumOf hs j = stratumOf hs i)

/-- Every stratum neighborhood `stratumNeighborhood hs i` has exact cardinality `s`. -/
theorem card_stratumNeighborhood (hs : 0 < s) (i : Fin (m * s)) :
    (stratumNeighborhood hs i).card = s := by
  let k := stratumOf hs i
  have himg : stratumNeighborhood hs i = Finset.univ.image (fun u : Fin s ↦ (⟨k.1 * s + u.1, by
      calc k.1 * s + u.1 < (k.1 + 1) * s := by have := u.2; nlinarith
        _ ≤ m * s := Nat.mul_le_mul_right s k.2⟩ : Fin (m * s))) := by
    ext j; simp only [stratumNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine ⟨fun hj ↦ ⟨unitInStratum hs j, Fin.ext ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · dsimp only [unitInStratum]
      have hdiv : j.1 / s = k.1 := congrArg Fin.val hj
      have h := Nat.div_add_mod j.1 s; rw [hdiv, mul_comm] at h; exact h
    · subst hu; ext; simp only [stratumOf, k]
      rw [mul_comm (i.1 / s) s, Nat.mul_add_div hs, Nat.div_eq_of_lt u.2, add_zero]
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ ?_]; · simp
  ext; have := congrArg Fin.val h; dsimp only at this; omega

/-- Under equal-size stratified sampling (`0 < s`), every unit has probability `1 / s`. -/
theorem surveyPi_stratifiedSampling (hs : 0 < s) (i : Fin (m * s)) :
    surveyPi (stratifiedDesignMeasure m s) (stratifiedSampling hs) i = 1 / (s : ℝ) := by
  let μs : Measure (Fin s) := uniformOn (Set.univ : Set (Fin s))
  have _ : IsProbabilityMeasure μs :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hs⟩, Set.mem_univ _⟩
  have hmp : MeasurePreserving (Function.eval (stratumOf hs i))
      (stratifiedDesignMeasure m s) μs :=
    measurePreserving_eval (μ := fun _ : Fin m ↦ μs) (stratumOf hs i)
  rw [surveyPi_def, show {ω : Fin m → Fin s | stratifiedSampling hs i ω = true} =
      (Function.eval (stratumOf hs i)) ⁻¹' ({unitInStratum hs i} : Set (Fin s)) by
      ext ω; simp [Function.eval],
    Measure.real, hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
  dsimp only [μs]
  rw [show (Set.univ : Set (Fin s)) = ((Finset.univ : Finset (Fin s)) : Set (Fin s)) by simp,
    show ({unitInStratum hs i} : Set (Fin s)) =
      (({unitInStratum hs i} : Finset (Fin s)) : Set (Fin s)) by simp,
    uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp

theorem hasDependencyNeighborhoods_stratifiedSampling (hs : 0 < s) :
    HasDependencyNeighborhoods (stratifiedDesignMeasure m s) (stratifiedSampling hs)
      (stratumNeighborhood hs) := by
  let μs : Measure (Fin s) := uniformOn (Set.univ : Set (Fin s))
  have _ : IsProbabilityMeasure μs :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hs⟩, Set.mem_univ _⟩
  exact hasDependencyNeighborhoods_of_iIndepFun_block
    (iIndepFun_pi (μ := fun _ : Fin m ↦ μs) (X := fun _ (u : Fin s) ↦ u)
      (fun _ ↦ measurable_id.aemeasurable))
    measurable_pi_apply (stratumOf hs)
    (fun i ↦ Measurable.of_discrete (f := fun u : Fin s ↦ decide (u = unitInStratum hs i)))

/-- Exact block-diagonal covariance matrix of equal-size stratified sampling (`0 < s`):
`(s - 1) / s ^ 2` on the diagonal, `-1 / s ^ 2` within the same stratum, and `0` across strata. -/
theorem surveyCovMatrix_stratifiedSampling_apply (hs : 0 < s) (i j : Fin (m * s)) :
    surveyCovMatrix (stratifiedDesignMeasure m s) (stratifiedSampling hs) i j =
      if i = j then ((s : ℝ) - 1) / (s : ℝ) ^ 2
      else if stratumOf hs i = stratumOf hs j then -(1 / (s : ℝ) ^ 2) else 0 := by
  have _ : IsProbabilityMeasure (stratifiedDesignMeasure m s) :=
    isProbabilityMeasure_stratifiedDesignMeasure m hs
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hm := measurable_stratifiedSampling (m := m) hs
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, surveyCovMatrix_apply,
      covariance_self (measurable_boolIndicator hm i).aemeasurable,
      variance_boolIndicator_eq hm i, ← surveyPi_def, surveyPi_stratifiedSampling hs i]
    field_simp [hs_ne]
  · simp only [hij, ↓reduceIte]
    by_cases hst : stratumOf hs i = stratumOf hs j
    · simp only [hst, ↓reduceIte, surveyCovMatrix_apply, covariance_boolIndicator_eq hm i j,
        ← surveyPi_def, surveyPi_stratifiedSampling hs i, surveyPi_stratifiedSampling hs j]
      have hne_u : unitInStratum hs i ≠ unitInStratum hs j := fun hu ↦ hij <| Fin.ext <| by
        have hdiv : i.1 / s = j.1 / s := congrArg Fin.val hst
        have hmod : i.1 % s = j.1 % s := congrArg Fin.val hu
        rw [← Nat.div_add_mod i.1 s, ← Nat.div_add_mod j.1 s, hdiv, hmod]
      rw [show {ω : Fin m → Fin s | stratifiedSampling hs i ω = true ∧
          stratifiedSampling hs j ω = true} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, stratifiedSampling_apply, decide_eq_true_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; rw [hst] at h1; exact hne_u (h1.symm.trans h2), measureReal_empty]
      field_simp [hs_ne]; ring
    · simp only [hst, ↓reduceIte]
      rw [surveyCovMatrix_def]
      exact covMatrixOfRV_eq_zero_of_not_mem
        (hasDependencyNeighborhoods_boolIndicator
          (hasDependencyNeighborhoods_stratifiedSampling hs))
        (boolIndicator_mem_Icc _) (by simpa [stratumNeighborhood] using Ne.symm hst)

theorem positivity_stratifiedSampling_iff (hm : 0 < m) (hs : 0 < s) {π_lo : ℝ}
    (hπ_lo : 0 < π_lo) (β : ℝ) :
    (∀ i : Fin (m * s), π_lo * ((m * s : ℕ) : ℝ) ^ (-β) ≤
      surveyPi (stratifiedDesignMeasure m s) (stratifiedSampling hs) i) ↔
      (s : ℝ) ≤ (1 / π_lo) * ((m * s : ℕ) : ℝ) ^ β := by
  have hn_pos : (0 : ℝ) < ((m * s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hs)
  have hiff : π_lo * ((m * s : ℕ) : ℝ) ^ (-β) ≤ 1 / (s : ℝ) ↔
      (s : ℝ) ≤ (1 / π_lo) * ((m * s : ℕ) : ℝ) ^ β := by
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos β) (Nat.cast_pos.mpr hs),
      one_div_mul_eq_div, le_div_iff₀ hπ_lo]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun h ↦ hiff.mp (by
      simpa [surveyPi_stratifiedSampling hs] using h ⟨0, Nat.mul_pos hm hs⟩),
    fun h i ↦ by rw [surveyPi_stratifiedSampling hs]; exact hiff.mpr h⟩

theorem card_stratumNeighborhood_le_iff (hm : 0 < m) (hs : 0 < s) (d_bar α : ℝ) :
    (∀ i : Fin (m * s), ((stratumNeighborhood hs i).card : ℝ) ≤ d_bar * ((m * s : ℕ) : ℝ) ^ α) ↔
      (s : ℝ) ≤ d_bar * ((m * s : ℕ) : ℝ) ^ α :=
  ⟨fun h ↦ by simpa [card_stratumNeighborhood hs] using h ⟨0, Nat.mul_pos hm hs⟩,
   fun h i ↦ by rw [card_stratumNeighborhood hs]; exact h⟩

/-- Equal-size stratified sampling satisfies `IsSurveySamplingDesign` whenever
`s ≤ (1 / π_lo) * (m * s) ^ β` and `s ≤ d_bar * (m * s) ^ α`. -/
theorem isSurveySamplingDesign_stratifiedSampling (hs : 0 < s) {π_lo d_bar α β : ℝ}
    (hπ_lo : 0 < π_lo) (hd : 0 < d_bar) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hs_pos_le : (s : ℝ) ≤ (1 / π_lo) * ((m * s : ℕ) : ℝ) ^ β)
    (hs_deg_le : (s : ℝ) ≤ d_bar * ((m * s : ℕ) : ℝ) ^ α) :
    IsSurveySamplingDesign (stratifiedDesignMeasure m s) (stratifiedSampling hs)
      (stratumNeighborhood hs) π_lo d_bar α β :=
  ⟨hπ_lo, hβ0, hβ1, fun i ↦ (positivity_stratifiedSampling_iff
      (Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact Fin.elim0 (Nat.zero_mul s ▸ i))
      hs hπ_lo β).mpr hs_pos_le i,
    hd, hα0, hα1, hasDependencyNeighborhoods_stratifiedSampling hs,
    fun i ↦ by rw [card_stratumNeighborhood hs]; exact hs_deg_le⟩

/-- Every dependency neighborhood map `N'` for equal-size stratified sampling contains
`stratumNeighborhood hs i` (and hence has cardinality at least `s`), because distinct units in
the same stratum have negative covariance `-1 / s ^ 2 ≠ 0`. -/
theorem stratumNeighborhood_subset_of_hasDependencyNeighborhoods (hs : 0 < s)
    {N' : Fin (m * s) → Finset (Fin (m * s))}
    (hN' : HasDependencyNeighborhoods (stratifiedDesignMeasure m s) (stratifiedSampling hs) N')
    (i : Fin (m * s)) : stratumNeighborhood hs i ⊆ N' i ∧ s ≤ (N' i).card := by
  have _ : IsProbabilityMeasure (stratifiedDesignMeasure m s) :=
    isProbabilityMeasure_stratifiedDesignMeasure m hs
  have hsub : stratumNeighborhood hs i ⊆ N' i := by
    intro j hj
    simp only [stratumNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hij : i = j
    · exact hij ▸ hN'.self_mem i
    · by_contra hj_not
      have h0 :
          surveyCovMatrix (stratifiedDesignMeasure m s) (stratifiedSampling hs) i j = 0 := by
        rw [surveyCovMatrix_def]
        exact covMatrixOfRV_eq_zero_of_not_mem
          (hasDependencyNeighborhoods_boolIndicator hN') (boolIndicator_mem_Icc _) hj_not
      rw [surveyCovMatrix_stratifiedSampling_apply hs i j] at h0
      simp only [hij, ↓reduceIte, hj.symm] at h0
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      exact neg_ne_zero.mpr (div_pos one_pos (sq_pos_of_pos hs_pos)).ne' h0
  exact ⟨hsub, by simpa [card_stratumNeighborhood hs i] using Finset.card_le_card hsub⟩

/-- Equal-size stratified sampling fails Assumption 1-(i) for every neighborhood map `N'`
whenever `π_lo⁻¹ * (m * s) ^ β < s`. -/
theorem not_isSurveySamplingDesign_stratified_of_large_stratum_positivity (hm : 0 < m)
    (hs : 0 < s) {N' : Fin (m * s) → Finset (Fin (m * s))} {π_lo d_bar α β : ℝ}
    (hlarge : π_lo⁻¹ * ((m * s : ℕ) : ℝ) ^ β < (s : ℝ)) :
    ¬ IsSurveySamplingDesign (stratifiedDesignMeasure m s) (stratifiedSampling hs)
      N' π_lo d_bar α β := by
  intro hdes
  have hle := (positivity_stratifiedSampling_iff hm hs hdes.π_lo_pos β).mp hdes.positivity
  rw [one_div] at hle; linarith

/-- Equal-size stratified sampling fails Assumption 1-(ii) for every neighborhood map `N'`
whenever `2 ≤ s` (in fact for any `0 < s`) and `d_bar * (m * s) ^ α < s`. -/
theorem not_isSurveySamplingDesign_stratified_of_large_stratum_dep (hm : 0 < m) (hs : 0 < s)
    {N' : Fin (m * s) → Finset (Fin (m * s))} {π_lo d_bar α β : ℝ}
    (hlarge : d_bar * ((m * s : ℕ) : ℝ) ^ α < (s : ℝ)) :
    ¬ IsSurveySamplingDesign (stratifiedDesignMeasure m s) (stratifiedSampling hs)
      N' π_lo d_bar α β := by
  intro hdes
  have i0 : Fin (m * s) := ⟨0, Nat.mul_pos hm hs⟩
  have hcard := (stratumNeighborhood_subset_of_hasDependencyNeighborhoods hs hdes.dep i0).2
  have hle := hdes.card_le i0
  linarith [show (s : ℝ) ≤ ((N' i0).card : ℝ) from Nat.cast_le.mpr hcard]

/-- Equal-size clustered sampling indicator on `Fin (m * s)`. -/
def clusteredSampling (hs : 0 < s) (i : Fin (m * s)) (ω : Fin m → Bool) : Bool :=
  ω (stratumOf hs i)
theorem clusteredSampling_def (hs : 0 < s) (i : Fin (m * s)) :
    clusteredSampling hs i = fun ω ↦ ω (stratumOf hs i) := by rfl
@[simp, grind =] theorem clusteredSampling_apply (hs : 0 < s) (i : Fin (m * s))
    (ω : Fin m → Bool) : clusteredSampling hs i ω = ω (stratumOf hs i) := by rfl
theorem measurable_clusteredSampling (hs : 0 < s) (i : Fin (m * s)) :
    Measurable (clusteredSampling hs i) := measurable_pi_apply (stratumOf hs i)
@[simp] theorem surveyPi_clusteredSampling (hs : 0 < s) (i : Fin (m * s)) :
    surveyPi (clusteredDesignMeasure m) (clusteredSampling hs) i = 1 / 2 := by
  simp [surveyPi_def, clusteredDesignMeasure_def, bernoulliDesignMeasure_real_coord_true]

theorem hasDependencyNeighborhoods_clusteredSampling (hs : 0 < s) :
    HasDependencyNeighborhoods (clusteredDesignMeasure m) (clusteredSampling hs)
      (stratumNeighborhood hs) := by
  rw [clusteredDesignMeasure_def]
  have heq : (fun i ω ↦ id (bernoulliCoord (stratumOf hs i) ω)) =
      clusteredSampling (m := m) hs := by
    ext i ω; simp [bernoulliCoord_apply, clusteredSampling_apply]
  exact heq ▸ hasDependencyNeighborhoods_of_iIndepFun_block
    (iIndepFun_bernoulliCoord (fun _ : Fin m ↦ (⟨1 / 2, by norm_num⟩ : unitInterval)))
    measurable_bernoulliCoord (stratumOf hs) (fun _ ↦ measurable_id)

/-- Exact block-diagonal covariance matrix of equal-size clustered sampling: `1 / 4` within the
same cluster and `0` across distinct clusters. -/
theorem surveyCovMatrix_clusteredSampling_apply (hs : 0 < s) (i j : Fin (m * s)) :
    surveyCovMatrix (clusteredDesignMeasure m) (clusteredSampling hs) i j =
      if stratumOf hs i = stratumOf hs j then 1 / 4 else 0 := by
  by_cases hst : stratumOf hs i = stratumOf hs j
  · simp only [hst, ↓reduceIte, surveyCovMatrix_apply]
    rw [show boolIndicator (clusteredSampling hs) j = boolIndicator (clusteredSampling hs) i by
        ext ω; rw [boolIndicator_apply, boolIndicator_apply, clusteredSampling_apply,
          clusteredSampling_apply, hst],
      covariance_self (measurable_boolIndicator (measurable_clusteredSampling hs) i).aemeasurable,
      variance_boolIndicator_eq (measurable_clusteredSampling hs) i, ← surveyPi_def,
      surveyPi_clusteredSampling hs i]; norm_num
  · simp only [hst, ↓reduceIte]
    rw [surveyCovMatrix_def]
    exact covMatrixOfRV_eq_zero_of_not_mem
      (hasDependencyNeighborhoods_boolIndicator (hasDependencyNeighborhoods_clusteredSampling hs))
      (boolIndicator_mem_Icc _) (by simpa [stratumNeighborhood] using Ne.symm hst)

/-- Equal-size clustered sampling satisfies `IsSurveySamplingDesign` whenever `0 < π_lo ≤ 1 / 2`
and `s ≤ d_bar * (m * s) ^ α`. -/
theorem isSurveySamplingDesign_clusteredSampling (hs : 0 < s) {π_lo d_bar α β : ℝ}
    (hπ_lo : 0 < π_lo) (hπ_le : π_lo ≤ 1 / 2) (hd : 0 < d_bar) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs_deg_le : (s : ℝ) ≤ d_bar * ((m * s : ℕ) : ℝ) ^ α) :
    IsSurveySamplingDesign (clusteredDesignMeasure m) (clusteredSampling hs)
      (stratumNeighborhood hs) π_lo d_bar α β :=
  ⟨hπ_lo, hβ0, hβ1, fun i ↦ by
      rw [surveyPi_clusteredSampling hs]
      exact (mul_le_of_le_one_right hπ_lo.le (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast i.pos) (neg_nonpos.mpr hβ0))).trans hπ_le,
    hd, hα0, hα1, hasDependencyNeighborhoods_clusteredSampling hs,
    fun i ↦ by rw [card_stratumNeighborhood hs]; exact hs_deg_le⟩

/-- Cluster neighborhood `{j : Fin (m * s) | stratumOf hs j = stratumOf hs i}` for equal-size
clustered sampling. -/
abbrev clusterNeighborhood (hs : 0 < s) (i : Fin (m * s)) : Finset (Fin (m * s)) :=
  stratumNeighborhood hs i

/-- Every dependency neighborhood map `N'` for equal-size clustered sampling contains
`clusterNeighborhood hs i` (and hence has cardinality at least `s`), because units in the same
cluster have covariance `1 / 4 ≠ 0`. -/
theorem clusterNeighborhood_subset_of_hasDependencyNeighborhoods (hs : 0 < s)
    {N' : Fin (m * s) → Finset (Fin (m * s))}
    (hN' : HasDependencyNeighborhoods (clusteredDesignMeasure m) (clusteredSampling hs) N')
    (i : Fin (m * s)) : clusterNeighborhood hs i ⊆ N' i ∧ s ≤ (N' i).card := by
  have hsub : clusterNeighborhood hs i ⊆ N' i := by
    intro j hj
    simp only [stratumNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hj_not
    have h0 : surveyCovMatrix (clusteredDesignMeasure m) (clusteredSampling hs) i j = 0 := by
      rw [surveyCovMatrix_def]
      exact covMatrixOfRV_eq_zero_of_not_mem
        (hasDependencyNeighborhoods_boolIndicator hN') (boolIndicator_mem_Icc _) hj_not
    rw [surveyCovMatrix_clusteredSampling_apply hs i j,
      ite_eq_left_iff.mpr fun h ↦ absurd hj.symm h] at h0
    norm_num at h0
  exact ⟨hsub, by simpa [card_stratumNeighborhood hs i] using Finset.card_le_card hsub⟩

/-- Equal-size clustered sampling fails Assumption 1-(ii) for every neighborhood map `N'` whenever
`d_bar * (m * s) ^ α < s`. -/
theorem not_isSurveySamplingDesign_clustered_of_large_cluster (hm : 0 < m) (hs : 0 < s)
    {N' : Fin (m * s) → Finset (Fin (m * s))} {π_lo d_bar α β : ℝ}
    (hlarge : d_bar * ((m * s : ℕ) : ℝ) ^ α < (s : ℝ)) :
    ¬ IsSurveySamplingDesign (clusteredDesignMeasure m) (clusteredSampling hs)
      N' π_lo d_bar α β := by
  intro hdes
  have i0 : Fin (m * s) := ⟨0, Nat.mul_pos hm hs⟩
  have hcard := (clusterNeighborhood_subset_of_hasDependencyNeighborhoods hs hdes.dep i0).2
  have hle := hdes.card_le i0
  linarith [show (s : ℝ) ≤ ((N' i0).card : ℝ) from Nat.cast_le.mpr hcard]

end BlockDesigns
end SamplingExamples

/-! ### 3. Horvitz–Thompson and Control Variate Estimators, and Lemma 1 -/

section ControlVariateEstimators

/-- Linear-basis indicator control variate
$\widehat{X}(\omega) = \frac{1}{n} \sum_{i=1}^n a_i \mathbb{I}\{W_i(\omega) = \mathrm{true}\}$. -/
noncomputable def surveyBasisCV {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool) (a : Fin n → ℝ)
    (ω : Ω) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, a i * boolIndicator W i ω
theorem surveyBasisCV_def {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool) (a : Fin n → ℝ) :
    surveyBasisCV W a = fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, a i * boolIndicator W i ω := by
  rfl
@[simp, grind =] theorem surveyBasisCV_apply {Ω : Type*} {n : ℕ} (W : Fin n → Ω → Bool)
    (a : Fin n → ℝ) (ω : Ω) :
    surveyBasisCV W a ω = (1 / (n : ℝ)) * ∑ i : Fin n, a i * boolIndicator W i ω := by rfl

section MeasurableDefs
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

section ExplicitDefs
variable (P : Measure Ω) (W : Fin n → Ω → Bool)

/-- Horvitz–Thompson finite-population mean estimator
$\widehat{\mu}^{\mathrm{HT}}(\omega) = \frac{1}{n} \sum_{i=1}^n
\frac{Y_i \mathbb{I}\{W_i(\omega) = \mathrm{true}\}}{\pi_i}$. -/
noncomputable def surveyHT (Y : Fin n → ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i
theorem surveyHT_def (Y : Fin n → ℝ) :
    surveyHT P W Y =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i := by rfl
@[simp, grind =] theorem surveyHT_apply (Y : Fin n → ℝ) (ω : Ω) :
    surveyHT P W Y ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i := by rfl

/-- Equivalence between `surveyHT` and `(1 / n) * ProbabilityTheory.horvitzThompsonEst`. -/
theorem surveyHT_eq_horvitzThompsonEst (Y : Fin n → ℝ) (ω : Ω) :
    surveyHT P W Y ω = (1 / (n : ℝ)) *
      horvitzThompsonEst P (fun ω' ↦ Finset.univ.filter (fun i ↦ W i ω' = true)) Y ω := by
  rw [surveyHT_apply, horvitzThompsonEst_def, Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show inclusionProb P (fun ω' ↦ Finset.univ.filter (fun j ↦ W j ω' = true)) i =
    surveyPi P W i by simp [inclusionProb_def, surveyPi_def]]
  by_cases hi : W i ω = true <;> simp [hi, div_eq_inv_mul, mul_comm]

/-- Survey sampling control variate estimator
$\widehat{\mu}^{\mathrm{CV}}(\gamma)(\omega) = \widehat{\mu}^{\mathrm{HT}}(\omega) -
\gamma (\widehat{X}(\omega) - \frac{1}{n} \sum_{i=1}^n a_i \pi_i)$. -/
noncomputable def surveyCV (Y a : Fin n → ℝ) (γ : ℝ) (ω : Ω) : ℝ :=
  surveyHT P W Y ω - γ * (surveyBasisCV W a ω - (1 / (n : ℝ)) * ∑ i : Fin n, a i * surveyPi P W i)
theorem surveyCV_def (Y a : Fin n → ℝ) (γ : ℝ) : surveyCV P W Y a γ = fun ω ↦ surveyHT P W Y ω -
    γ * (surveyBasisCV W a ω - (1 / (n : ℝ)) * ∑ i : Fin n, a i * surveyPi P W i) := by rfl
@[simp, grind =] theorem surveyCV_apply (Y a : Fin n → ℝ) (γ : ℝ) (ω : Ω) :
    surveyCV P W Y a γ ω = surveyHT P W Y ω -
      γ * (surveyBasisCV W a ω - (1 / (n : ℝ)) * ∑ i : Fin n, a i * surveyPi P W i) := by rfl

/-- Variance-minimizing control variate coefficient
$\gamma^* = \frac{Y^\top \Pi^{-1} \Sigma a}{a^\top \Sigma a}$. -/
noncomputable def surveyOptGamma (Y a : Fin n → ℝ) : ℝ :=
  dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
    dotProduct a ((surveyCovMatrix P W).mulVec a)
theorem surveyOptGamma_def (Y a : Fin n → ℝ) : surveyOptGamma P W Y a =
    dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
      dotProduct a ((surveyCovMatrix P W).mulVec a) := by rfl

end ExplicitDefs

theorem measurable_surveyHT {P : Measure Ω} {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (Y : Fin n → ℝ) : Measurable (surveyHT P W Y) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_boolIndicator hW i).const_mul (Y i)).div_const (surveyPi P W i)).const_mul _

theorem measurable_surveyBasisCV {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (a : Fin n → ℝ) : Measurable (surveyBasisCV W a) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_boolIndicator hW i).const_mul (a i)).const_mul _

theorem measurable_surveyCV {P : Measure Ω} {W : Fin n → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (Y a : Fin n → ℝ) (γ : ℝ) : Measurable (surveyCV P W Y a γ) :=
  (measurable_surveyHT hW Y).sub
    (((measurable_surveyBasisCV hW a).sub measurable_const).const_mul γ)

end MeasurableDefs

section ProbMoments
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin n → Ω → Bool}

theorem memLp_two_surveyHT (hW : ∀ i, Measurable (W i)) (Y : Fin n → ℝ) :
    MemLp (surveyHT P W Y) 2 P := by
  rw [show surveyHT P W Y =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i, (Y i / surveyPi P W i) * boolIndicator W i ω
    by ext ω; simp only [surveyHT_apply, mul_div_right_comm]]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_boolIndicator hW i).const_mul _).const_mul _

theorem memLp_two_surveyBasisCV (hW : ∀ i, Measurable (W i)) (a : Fin n → ℝ) :
    MemLp (surveyBasisCV W a) 2 P :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_boolIndicator hW i).const_mul (a i)).const_mul _

theorem memLp_two_surveyCV (hW : ∀ i, Measurable (W i)) (Y a : Fin n → ℝ) (γ : ℝ) :
    MemLp (surveyCV P W Y a γ) 2 P :=
  (memLp_two_surveyHT hW Y).sub (((memLp_two_surveyBasisCV hW a).sub (memLp_const _)).const_mul γ)

/-- Unbiasedness of `surveyHT`: when every `surveyPi P W i > 0`, `E[surveyHT] = surveyMean Y`. -/
theorem integral_surveyHT (hW : ∀ i, Measurable (W i)) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y : Fin n → ℝ) : ∫ ω, surveyHT P W Y ω ∂P = surveyMean Y := by
  rw [show surveyHT P W Y =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i, (Y i / surveyPi P W i) * boolIndicator W i ω
    by ext ω; simp only [surveyHT_apply, mul_div_right_comm], integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      ((memLp_two_boolIndicator hW i).integrable one_le_two).const_mul _, surveyMean_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, integral_boolIndicator_eq_surveyPi hW i, div_mul_cancel₀ _ (hπ i).ne']

/-- Variance of `surveyHT` in weighted-vector quadratic form. -/
theorem variance_surveyHT_eq_div (hW : ∀ i, Measurable (W i)) (Y : Fin n → ℝ) :
    variance (surveyHT P W Y) P = (1 / (n : ℝ) ^ 2) *
      dotProduct (fun i ↦ Y i / surveyPi P W i)
        ((surveyCovMatrix P W).mulVec (fun i ↦ Y i / surveyPi P W i)) := by
  rw [show surveyHT P W Y =
      (1 / (n : ℝ)) • fun ω ↦ ∑ i, (Y i / surveyPi P W i) * boolIndicator W i ω by
    ext ω; simp only [surveyHT_apply, Pi.smul_apply, smul_eq_mul, mul_div_right_comm],
    variance_smul, variance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW),
    ← surveyCovMatrix_def]; ring

/-- Matrix quadratic-form variance `Var(surveyHT) = (1 / n ^ 2) * Y ⬝ᵥ ((Π⁻¹ * Σ * Π⁻¹) *ᵥ Y)`. -/
theorem variance_surveyHT_eq (hW : ∀ i, Measurable (W i)) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y : Fin n → ℝ) : variance (surveyHT P W Y) P = (1 / (n : ℝ) ^ 2) *
      dotProduct Y
        (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W * (surveyPiMatrix P W)⁻¹).mulVec Y) := by
  rw [variance_surveyHT_eq_div hW Y, ← mulVec_surveyPiMatrix_inv hπ Y, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec Y,
    ← Matrix.mulVec_transpose, (isSymm_surveyPiMatrix_inv P W).eq]

/-- Known expectation formula `E[surveyBasisCV W a] = (1 / n) * ∑ i, a i * surveyPi P W i`. -/
theorem integral_surveyBasisCV (hW : ∀ i, Measurable (W i)) (a : Fin n → ℝ) :
    ∫ ω, surveyBasisCV W a ω ∂P = (1 / (n : ℝ)) * ∑ i : Fin n, a i * surveyPi P W i := by
  rw [surveyBasisCV_def, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_boolIndicator hW i).integrable one_le_two).const_mul (a i)]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, integral_boolIndicator_eq_surveyPi hW i]

/-- Variance of `surveyBasisCV W a` equals `(1 / n ^ 2) * (a ⬝ᵥ (Σ *ᵥ a))`. -/
theorem variance_surveyBasisCV_eq (hW : ∀ i, Measurable (W i)) (a : Fin n → ℝ) :
    variance (surveyBasisCV W a) P =
      (1 / (n : ℝ) ^ 2) * dotProduct a ((surveyCovMatrix P W).mulVec a) := by
  rw [show surveyBasisCV W a = (1 / (n : ℝ)) • fun ω ↦ ∑ i, a i * boolIndicator W i ω by
    ext ω; simp [surveyBasisCV_apply], variance_smul,
    variance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW),
    ← surveyCovMatrix_def]; ring

/-- Matrix bilinear-form covariance `Cov(surveyHT, surveyBasisCV) = (1 / n ^ 2) * Yᵀ Π⁻¹ Σ a`. -/
theorem covariance_surveyHT_surveyBasisCV_eq (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) :
    covariance (surveyHT P W Y) (surveyBasisCV W a) P =
      (1 / (n : ℝ) ^ 2) *
        dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) := by
  rw [show surveyHT P W Y =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i, (Y i / surveyPi P W i) * boolIndicator W i ω
    by ext ω; simp only [surveyHT_apply, mul_div_right_comm], surveyBasisCV_def,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_sum_mul_eq_dotProduct_covMatrixOfRV (memLp_two_boolIndicator hW),
    ← surveyCovMatrix_def, ← mulVec_surveyPiMatrix_inv hπ Y, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec Y, ← Matrix.mulVec_transpose,
    (isSymm_surveyPiMatrix_inv P W).eq]; ring

theorem surveyCV_eq_controlVariate (hW : ∀ i, Measurable (W i)) (Y a : Fin n → ℝ) (γ : ℝ)
    (ω : Ω) : surveyCV P W Y a γ ω =
      controlVariate P (surveyHT P W Y) (fun _ : Fin 1 ↦ surveyBasisCV W a) (fun _ ↦ γ) ω := by
  rw [surveyCV_apply, controlVariate_apply, Fin.sum_univ_one, integral_surveyBasisCV hW a]

/-- Unbiasedness of `surveyCV` for any constant coefficient `γ : ℝ` when `surveyPi P W i > 0`. -/
theorem integral_surveyCV (hW : ∀ i, Measurable (W i)) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y a : Fin n → ℝ) (γ : ℝ) : ∫ ω, surveyCV P W Y a γ ω ∂P = surveyMean Y := by
  simp_rw [surveyCV_eq_controlVariate hW Y a γ]
  rw [integral_controlVariate ((memLp_two_surveyHT hW Y).integrable one_le_two)
    (fun _ ↦ (memLp_two_surveyBasisCV hW a).integrable one_le_two) (fun _ ↦ γ),
    integral_surveyHT hW hπ Y]

/-- Quadratic expansion of `variance (surveyCV P W Y a γ) P` in `γ`. -/
theorem variance_surveyCV_eq (hW : ∀ i, Measurable (W i)) (Y a : Fin n → ℝ) (γ : ℝ) :
    variance (surveyCV P W Y a γ) P =
      variance (surveyHT P W Y) P - 2 * γ * covariance (surveyHT P W Y) (surveyBasisCV W a) P +
        γ ^ 2 * variance (surveyBasisCV W a) P := by
  rw [funext (surveyCV_eq_controlVariate hW Y a γ),
    variance_controlVariate_eq (memLp_two_surveyHT hW Y) (fun _ ↦ memLp_two_surveyBasisCV hW a)
      (fun _ ↦ γ)]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, covMatrixOfRV_apply,
    covariance_self (measurable_surveyBasisCV hW a).aemeasurable]; ring

/-- Ratio representation `surveyOptGamma = Cov(surveyHT, surveyBasisCV) / Var(surveyBasisCV)`. -/
theorem surveyOptGamma_eq_covariance_div_variance (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) :
    surveyOptGamma P W Y a =
      covariance (surveyHT P W Y) (surveyBasisCV W a) P / variance (surveyBasisCV W a) P := by
  rw [covariance_surveyHT_surveyBasisCV_eq hW hπ Y a, variance_surveyBasisCV_eq hW a,
    mul_div_mul_left _ _ (one_div_ne_zero (sq_pos_of_pos (Nat.cast_pos.mpr hn)).ne'),
    surveyOptGamma_def]

/-- Exact quadratic variance regret identity `Var(surveyCV γ) - Var(surveyCV γ*)`, valid
unconditionally even when `a ⬝ᵥ (Σ *ᵥ a) = 0`. -/
theorem variance_surveyCV_sub_opt (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) (γ : ℝ) :
    variance (surveyCV P W Y a γ) P -
        variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P =
      (γ - surveyOptGamma P W Y a) ^ 2 * variance (surveyBasisCV W a) P := by
  rw [variance_surveyCV_eq hW Y a γ, variance_surveyCV_eq hW Y a (surveyOptGamma P W Y a)]
  by_cases hvar : variance (surveyBasisCV W a) P = 0
  · have hcov : covariance (surveyHT P W Y) (surveyBasisCV W a) P = 0 := by
      rw [covariance]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_integral_of_variance_eq_zero (memLp_two_surveyBasisCV hW a) hvar]
        with ω hω; rw [Pi.zero_apply, hω, sub_self, mul_zero]
    rw [hvar, hcov]; ring
  · rw [show covariance (surveyHT P W Y) (surveyBasisCV W a) P =
      surveyOptGamma P W Y a * variance (surveyBasisCV W a) P by
      rw [surveyOptGamma_eq_covariance_div_variance hn hW hπ Y a, div_mul_cancel₀ _ hvar]]; ring

/-- Global variance optimality of `surveyOptGamma`: `Var(surveyCV γ*) ≤ Var(surveyCV γ)` for all
`γ : ℝ`, even when `a ⬝ᵥ (Σ *ᵥ a) = 0`. -/
theorem variance_surveyCV_opt_le (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) (γ : ℝ) :
    variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P ≤ variance (surveyCV P W Y a γ) P :=
  sub_nonneg.mp <| variance_surveyCV_sub_opt hn hW hπ Y a γ ▸
    mul_nonneg (sq_nonneg _) (variance_nonneg _ P)

/-- Uniqueness of the variance-minimizing coefficient when `0 < a ⬝ᵥ (Σ *ᵥ a)`. -/
theorem variance_surveyCV_eq_opt_iff (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) {a : Fin n → ℝ}
    (ha : 0 < dotProduct a ((surveyCovMatrix P W).mulVec a)) (Y : Fin n → ℝ) (γ : ℝ) :
    variance (surveyCV P W Y a γ) P =
      variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P ↔ γ = surveyOptGamma P W Y a := by
  have hv_pos : 0 < variance (surveyBasisCV W a) P := by
    rw [variance_surveyBasisCV_eq hW a]
    exact mul_pos (one_div_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hn))) ha
  rw [← sub_eq_zero, variance_surveyCV_sub_opt hn hW hπ Y a γ, mul_eq_zero,
    or_iff_left hv_pos.ne', sq_eq_zero_iff, sub_eq_zero]

/-- Closed-form optimal variance of `surveyCV` at `surveyOptGamma`:
`Var(surveyCV γ*) = (1 / n ^ 2) * (Yᵀ Π⁻¹ Σ Π⁻¹ Y - (Yᵀ Π⁻¹ Σ a) ^ 2 / (aᵀ Σ a))`. -/
theorem variance_surveyCV_opt_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) :
    variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P =
      (1 / (n : ℝ) ^ 2) *
        (dotProduct Y
            (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W * (surveyPiMatrix P W)⁻¹).mulVec Y) -
          (dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
            dotProduct a ((surveyCovMatrix P W).mulVec a)) := by
  have hreg := variance_surveyCV_sub_opt hn hW hπ Y a 0
  rw [show variance (surveyCV P W Y a 0) P = variance (surveyHT P W Y) P by
      rw [show surveyCV P W Y a 0 = surveyHT P W Y by ext ω; simp],
    zero_sub, neg_sq, variance_surveyHT_eq hW hπ Y, variance_surveyBasisCV_eq hW a,
    surveyOptGamma_def] at hreg
  rw [surveyOptGamma_def]
  by_cases hden : dotProduct a ((surveyCovMatrix P W).mulVec a) = 0
  · simp only [hden, div_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hreg ⊢
    linarith
  · rw [show (dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
        dotProduct a ((surveyCovMatrix P W).mulVec a)) ^ 2 *
        (1 / (n : ℝ) ^ 2 * dotProduct a ((surveyCovMatrix P W).mulVec a)) =
      (1 / (n : ℝ) ^ 2) *
        ((dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
          dotProduct a ((surveyCovMatrix P W).mulVec a)) by field_simp [hden]] at hreg
    linarith

/-- Closed-form variance reduction `Var(surveyHT) - Var(surveyCV γ*)`. -/
theorem variance_surveyHT_sub_variance_surveyCV_opt_eq (hn : 0 < n) (hW : ∀ i, Measurable (W i))
    (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) :
    variance (surveyHT P W Y) P - variance (surveyCV P W Y a (surveyOptGamma P W Y a)) P =
      (1 / (n : ℝ) ^ 2) *
        ((dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
          dotProduct a ((surveyCovMatrix P W).mulVec a)) := by
  rw [variance_surveyHT_eq hW hπ Y, variance_surveyCV_opt_eq hn hW hπ Y a]; ring

end ProbMoments
end ControlVariateEstimators

/-! ### 4. Plug-in Coefficient Estimation, Assumption 2, Lemma EC.4, and Theorem 1 -/

section PlugInAsymptotics

section PlugInDefs
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]

section ExplicitPlugIn
variable (P : Measure Ω) (W : Fin n → Ω → Bool)

/-- Inverse-probability-weighted individual outcome estimate
$\widehat{Y}_i(\omega) = Y_i \frac{\mathbb{I}\{W_i(\omega) = \mathrm{true}\}}{\pi_i}$. -/
noncomputable def surveyYHat (Y : Fin n → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  Y i * boolIndicator W i ω / surveyPi P W i
theorem surveyYHat_def (Y : Fin n → ℝ) (i : Fin n) :
    surveyYHat P W Y i = fun ω ↦ Y i * boolIndicator W i ω / surveyPi P W i := by rfl
@[simp, grind =] theorem surveyYHat_apply (Y : Fin n → ℝ) (i : Fin n) (ω : Ω) :
    surveyYHat P W Y i ω = Y i * boolIndicator W i ω / surveyPi P W i := by rfl

/-- Plug-in Horvitz–Thompson coefficient estimator
$\widehat{\gamma}^{\mathrm{HT}}(\omega) = \frac{\widehat{Y}(\omega)^\top \Pi^{-1} \Sigma a}
{a^\top \Sigma a}$. -/
noncomputable def surveyGammaHat (Y a : Fin n → ℝ) (ω : Ω) : ℝ :=
  dotProduct (fun i ↦ surveyYHat P W Y i ω)
    (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
    dotProduct a ((surveyCovMatrix P W).mulVec a)
theorem surveyGammaHat_def (Y a : Fin n → ℝ) : surveyGammaHat P W Y a = fun ω ↦
    dotProduct (fun i ↦ surveyYHat P W Y i ω)
      (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
      dotProduct a ((surveyCovMatrix P W).mulVec a) := by rfl
@[simp, grind =] theorem surveyGammaHat_apply (Y a : Fin n → ℝ) (ω : Ω) :
    surveyGammaHat P W Y a ω =
      dotProduct (fun i ↦ surveyYHat P W Y i ω)
        (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a) /
        dotProduct a ((surveyCovMatrix P W).mulVec a) := by rfl

/-- Plug-in survey control variate estimator
$\widehat{\mu}^{\mathrm{CV}}(\widehat{\gamma}^{\mathrm{HT}})(\omega)$. -/
noncomputable def surveyPlugInCV (Y a : Fin n → ℝ) (ω : Ω) : ℝ :=
  surveyCV P W Y a (surveyGammaHat P W Y a ω) ω
theorem surveyPlugInCV_def (Y a : Fin n → ℝ) :
    surveyPlugInCV P W Y a = fun ω ↦ surveyCV P W Y a (surveyGammaHat P W Y a ω) ω := by rfl
@[simp, grind =] theorem surveyPlugInCV_apply (Y a : Fin n → ℝ) (ω : Ω) :
    surveyPlugInCV P W Y a ω = surveyCV P W Y a (surveyGammaHat P W Y a ω) ω := by rfl

/-- Plug-in minus oracle decomposition of `surveyPlugInCV`. -/
theorem surveyPlugInCV_eq_surveyCV_opt_sub (Y a : Fin n → ℝ) (ω : Ω) :
    surveyPlugInCV P W Y a ω =
      surveyCV P W Y a (surveyOptGamma P W Y a) ω -
        (surveyGammaHat P W Y a ω - surveyOptGamma P W Y a) *
          (surveyBasisCV W a ω - (1 / (n : ℝ)) * ∑ i : Fin n, a i * surveyPi P W i) := by
  simp only [surveyPlugInCV_apply, surveyCV_apply]; ring

/-- Regularity conditions on a survey control variate basis `a : Fin n → ℝ`: coordinatewise
boundedness `|a i| ≤ a_bar` (`0 ≤ a_bar`) and quadratic non-degeneracy
`c_Sigma * n ≤ a ⬝ᵥ (Σ *ᵥ a)` (`0 < c_Sigma`). -/
structure IsSurveyRegularBasis (a : Fin n → ℝ) (a_bar c_Sigma : ℝ) : Prop where
  /-- Nonnegativity of `a_bar`. -/
  a_bar_nonneg : 0 ≤ a_bar
  /-- Strict positivity of `c_Sigma`. -/
  c_Sigma_pos : 0 < c_Sigma
  /-- Uniform coordinatewise bound `|a i| ≤ a_bar`. -/
  bdd : ∀ i : Fin n, |a i| ≤ a_bar
  /-- Quadratic non-degeneracy `c_Sigma * n ≤ a ⬝ᵥ (surveyCovMatrix P W *ᵥ a)`. -/
  quad_ge : c_Sigma * (n : ℝ) ≤ dotProduct a ((surveyCovMatrix P W).mulVec a)

end ExplicitPlugIn

section ImplicitPlugIn
variable {P : Measure Ω} {W : Fin n → Ω → Bool}

theorem measurable_surveyYHat (hW : ∀ j, Measurable (W j)) (Y : Fin n → ℝ) (i : Fin n) :
    Measurable (surveyYHat P W Y i) :=
  ((measurable_boolIndicator hW i).const_mul (Y i)).div_const (surveyPi P W i)

theorem measurable_surveyGammaHat (hW : ∀ i, Measurable (W i)) (Y a : Fin n → ℝ) :
    Measurable (surveyGammaHat P W Y a) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_surveyYHat hW Y i).mul_const _).div_const _

theorem measurable_surveyPlugInCV (hW : ∀ i, Measurable (W i)) (Y a : Fin n → ℝ) :
    Measurable (surveyPlugInCV P W Y a) :=
  (measurable_surveyHT hW Y).sub ((measurable_surveyGammaHat hW Y a).mul
    ((measurable_surveyBasisCV hW a).sub measurable_const))

/-- Centered linear expansion of `surveyGammaHat - surveyOptGamma`. -/
theorem surveyGammaHat_sub_surveyOptGamma (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ)
    (ω : Ω) : surveyGammaHat P W Y a ω - surveyOptGamma P W Y a =
      ∑ i : Fin n,
        ((Y i / (surveyPi P W i) ^ 2 * ((surveyCovMatrix P W).mulVec a) i) /
            dotProduct a ((surveyCovMatrix P W).mulVec a)) *
          (boolIndicator W i ω - surveyPi P W i) := by
  rw [surveyGammaHat_apply, surveyOptGamma_def, ← sub_div, ← Matrix.mulVec_mulVec,
    mulVec_surveyPiMatrix_inv hπ ((surveyCovMatrix P W).mulVec a), dotProduct, dotProduct,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [surveyYHat_apply]
  by_cases hden : dotProduct a ((surveyCovMatrix P W).mulVec a) = 0
  · simp [hden]
  · field_simp [(hπ i).ne', hden]

/-- Unbiasedness of `surveyYHat`: when `0 < surveyPi P W i`, `E[surveyYHat P W Y i] = Y i`. -/
theorem integral_surveyYHat (hW : ∀ j, Measurable (W j)) {i : Fin n}
    (hπ : 0 < surveyPi P W i) (Y : Fin n → ℝ) : ∫ ω, surveyYHat P W Y i ω ∂P = Y i := by
  rw [show surveyYHat P W Y i = fun ω ↦ (Y i / surveyPi P W i) * boolIndicator W i ω by
    ext ω; rw [surveyYHat_apply, mul_div_right_comm], integral_const_mul,
    integral_boolIndicator_eq_surveyPi hW i, div_mul_cancel₀ _ hπ.ne']

end ImplicitPlugIn
end PlugInDefs

section PlugInProb
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin n → Ω → Bool}

/-- Unbiasedness of `surveyGammaHat`: when `surveyPi P W i > 0`,
`E[surveyGammaHat P W Y a] = surveyOptGamma P W Y a`. -/
theorem integral_surveyGammaHat (hW : ∀ i, Measurable (W i)) (hπ : ∀ i, 0 < surveyPi P W i)
    (Y a : Fin n → ℝ) : ∫ ω, surveyGammaHat P W Y a ω ∂P = surveyOptGamma P W Y a := by
  have hint_yhat (i : Fin n) : Integrable (surveyYHat P W Y i) P := by
    rw [show surveyYHat P W Y i = fun ω ↦ (Y i / surveyPi P W i) * boolIndicator W i ω by
      ext ω; rw [surveyYHat_apply, mul_div_right_comm]]
    exact ((memLp_two_boolIndicator hW i).integrable one_le_two).const_mul _
  simp only [surveyGammaHat_def, surveyOptGamma_def, dotProduct]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ (hint_yhat i).mul_const _]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_mul_const, integral_surveyYHat hW (hπ i) Y]

/-- Under `IsSurveyRegularBasis` (`0 < n`), `variance (surveyBasisCV W a) P ≥ c_Sigma / n`. -/
theorem IsSurveyRegularBasis.variance_ge {a : Fin n → ℝ} {a_bar c_Sigma : ℝ}
    (h : IsSurveyRegularBasis P W a a_bar c_Sigma) (hn : 0 < n) (hW : ∀ i, Measurable (W i)) :
    c_Sigma / (n : ℝ) ≤ variance (surveyBasisCV W a) P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [variance_surveyBasisCV_eq hW a, one_div_mul_eq_div,
    div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
  calc c_Sigma * (n : ℝ) ^ 2 = (c_Sigma * (n : ℝ)) * (n : ℝ) := by ring
    _ ≤ dotProduct a ((surveyCovMatrix P W).mulVec a) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h.quad_ge hn_pos.le

end PlugInProb

/-- Under independent Bernoulli sampling with `c_Sigma ≤ π_i * (1 - π_i)` (`0 < c_Sigma`), the
all-ones basis `fun _ ↦ 1` satisfies `IsSurveyRegularBasis` with `a_bar = 1`. -/
theorem isSurveyRegularBasis_bernoulli_ones {n : ℕ} {π : Fin n → unitInterval} {c_Sigma : ℝ}
    (hc : 0 < c_Sigma) (hπ : ∀ i, c_Sigma ≤ (π i : ℝ) * (1 - (π i : ℝ))) :
    IsSurveyRegularBasis (bernoulliDesignMeasure π) bernoulliCoord (fun _ ↦ 1) 1 c_Sigma :=
  ⟨zero_le_one, hc, fun _ ↦ by simp, by
    rw [surveyCovMatrix_bernoulliDesignMeasure]
    simp only [dotProduct, Matrix.mulVec_diagonal, one_mul, mul_one]
    exact (by simp [mul_comm] : c_Sigma * (n : ℝ) = ∑ _i : Fin n, c_Sigma).trans_le
      (Finset.sum_le_sum fun i _ ↦ hπ i)⟩

section Bounds
variable {Ω : Type*} {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {W : Fin n → Ω → Bool}
  {N : Fin n → Finset (Fin n)} {Y a : Fin n → ℝ} {π_lo d_bar α β a_bar c_Sigma y_bar : ℝ}

private noncomputable def surveyXi (P : Measure Ω) (W : Fin n → Ω → Bool) (i : Fin n) (ω : Ω) :
    ℝ := boolIndicator W i ω - surveyPi P W i

private noncomputable def surveyWZ (P : Measure Ω) (W : Fin n → Ω → Bool) (Y a : Fin n → ℝ)
    (_ : Fin 1) (i : Fin n) : ℝ :=
  (Y i / (surveyPi P W i) ^ 2 * ((surveyCovMatrix P W).mulVec a) i) /
    dotProduct a ((surveyCovMatrix P W).mulVec a)

private lemma abs_div_surveyPi_le (hdes : IsSurveySamplingDesign P W N π_lo d_bar α β)
    (hy : ∀ i, |Y i| ≤ y_bar) (i : Fin n) :
    |Y i / surveyPi P W i| ≤ (max 0 y_bar / π_lo) * (n : ℝ) ^ β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hlo_pos : 0 < π_lo * (n : ℝ) ^ (-β) :=
    mul_pos hdes.π_lo_pos (Real.rpow_pos_of_pos hn_pos _)
  rw [abs_div, abs_of_pos (hlo_pos.trans_le (hdes.positivity i))]
  exact (div_le_div₀ (le_max_left 0 y_bar) ((hy i).trans (le_max_right 0 y_bar)) hlo_pos
    (hdes.positivity i)).trans_eq (by rw [Real.rpow_neg hn_pos.le, div_mul_eq_div_div,
      div_inv_eq_mul])

private lemma survey_oracle_centered_eq (hπ : ∀ i, 0 < surveyPi P W i) (Y a : Fin n → ℝ) (γ : ℝ)
    (ω : Ω) : surveyCV P W Y a γ ω - surveyMean Y =
      (1 / (n : ℝ)) * ∑ i : Fin n, (Y i / surveyPi P W i - ∑ _r : Fin 1, γ * a i) *
        surveyXi P W i ω := by
  dsimp only [surveyXi]
  simp only [surveyCV_apply, surveyHT_apply, surveyBasisCV_apply, surveyMean_def,
    Fin.sum_univ_one]
  rw [show ∑ i : Fin n, (Y i / surveyPi P W i - γ * a i) *
        (boolIndicator W i ω - surveyPi P W i) =
      (∑ i : Fin n, Y i * boolIndicator W i ω / surveyPi P W i - ∑ i : Fin n, Y i) -
        γ * (∑ i : Fin n, a i * boolIndicator W i ω - ∑ i : Fin n, a i * surveyPi P W i) by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by have hne := (hπ i).ne'; field_simp [hne]]; ring

section ProbBounds
variable [IsProbabilityMeasure P]

/-- Growth bound on the optimal control variate coefficient `surveyOptGamma`: under
`IsSurveySamplingDesign`, `IsSurveyRegularBasis`, `0 < n`, and `∀ i, |Y i| ≤ y_bar`,
`|surveyOptGamma P W Y a| ≤ (y_bar * √d_bar / (π_lo * √c_Sigma)) * n ^ (α / 2 + β)`. -/
theorem abs_surveyOptGamma_le (hdes : IsSurveySamplingDesign P W N π_lo d_bar α β)
    (hreg : IsSurveyRegularBasis P W a a_bar c_Sigma) (hn : 0 < n)
    (hy : ∀ i : Fin n, |Y i| ≤ y_bar) :
    |surveyOptGamma P W Y a| ≤
      (y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt c_Sigma)) * (n : ℝ) ^ (α / 2 + β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_nn : 0 ≤ y_bar := (abs_nonneg (Y ⟨0, hn⟩)).trans (hy ⟨0, hn⟩)
  have hd_pos := hdes.d_bar_pos; have hπ_pos := hdes.π_lo_pos; have hc_pos := hreg.c_Sigma_pos
  have hden_pos : 0 < dotProduct a ((surveyCovMatrix P W).mulVec a) :=
    (mul_pos hc_pos hn_pos).trans_le hreg.quad_ge
  have hcs : (dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
        dotProduct a ((surveyCovMatrix P W).mulVec a) ≤
      dotProduct Y
        (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W * (surveyPiMatrix P W)⁻¹).mulVec Y) := by
    have hv := variance_nonneg (surveyCV P W Y a (surveyOptGamma P W Y a)) P
    rw [variance_surveyCV_opt_eq (P := P) hn hdes.measurable hdes.surveyPi_pos Y a] at hv
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hv (one_div_pos.mpr (sq_pos_of_pos hn_pos)))
  have hnum_le : dotProduct Y
        (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W * (surveyPiMatrix P W)⁻¹).mulVec Y) ≤
      (n : ℝ) * (d_bar * (n : ℝ) ^ α) * ((y_bar / π_lo) * (n : ℝ) ^ β) ^ 2 := by
    rw [mul_left_cancel₀ (one_div_ne_zero (sq_pos_of_pos hn_pos).ne')
      ((variance_surveyHT_eq (P := P) hdes.measurable hdes.surveyPi_pos Y).symm.trans
        (variance_surveyHT_eq_div (P := P) hdes.measurable Y)), surveyCovMatrix_def]
    simpa [Fintype.card_fin] using dotProduct_covMatrixOfRV_mulVec_le hdes.dep_boolIndicator
      (boolIndicator_mem_Icc W) hdes.card_le (by positivity) fun i ↦ by
        simpa [max_eq_right hy_nn] using abs_div_surveyPi_le hdes hy i
  let B := (y_bar * Real.sqrt d_bar / (π_lo * Real.sqrt c_Sigma)) * (n : ℝ) ^ (α / 2 + β)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hsq_le : (surveyOptGamma P W Y a) ^ 2 ≤ B ^ 2 := by
    rw [surveyOptGamma_def, div_pow,
      show (dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
        (dotProduct a ((surveyCovMatrix P W).mulVec a)) ^ 2 =
        ((dotProduct Y (((surveyPiMatrix P W)⁻¹ * surveyCovMatrix P W).mulVec a)) ^ 2 /
          dotProduct a ((surveyCovMatrix P W).mulVec a)) /
          dotProduct a ((surveyCovMatrix P W).mulVec a) by field_simp [hden_pos.ne']]
    refine ((div_le_div_of_nonneg_right (hcs.trans hnum_le) hden_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hn_pos)
        hreg.quad_ge)).trans_eq ?_
    have hrpow : (n : ℝ) ^ α * ((n : ℝ) ^ β) ^ 2 = ((n : ℝ) ^ (α / 2 + β)) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_natCast ((n : ℝ) ^ (α / 2 + β)) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    calc (n : ℝ) * (d_bar * (n : ℝ) ^ α) * (y_bar / π_lo * (n : ℝ) ^ β) ^ 2 /
          (c_Sigma * (n : ℝ))
      _ = (y_bar ^ 2 * d_bar / (π_lo ^ 2 * c_Sigma)) * ((n : ℝ) ^ α * ((n : ℝ) ^ β) ^ 2) := by
          field_simp [hn_pos.ne', hπ_pos.ne', hc_pos.ne']
      _ = B ^ 2 := by
          dsimp [B]; rw [hrpow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le,
            Real.sq_sqrt hc_pos.le]
  have habs := sq_le_sq.mp hsq_le; rwa [abs_of_nonneg hB_nn] at habs

private lemma abs_surveyWZ_le (hdes : IsSurveySamplingDesign P W N π_lo d_bar α β)
    (hreg : IsSurveyRegularBasis P W a a_bar c_Sigma) (hy : ∀ i : Fin n, |Y i| ≤ y_bar)
    (r : Fin 1) (i : Fin n) :
    |surveyWZ P W Y a r i| ≤
      (max 0 y_bar * a_bar * d_bar / (π_lo ^ 2 * c_Sigma)) * (n : ℝ) ^ (α + 2 * β - 1) := by
  dsimp only [surveyWZ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hd_pos := hdes.d_bar_pos; have hπ_pos := hdes.π_lo_pos
  have hc_pos := hreg.c_Sigma_pos; have ha_nn := hreg.a_bar_nonneg
  have hlo_pos : 0 < π_lo * (n : ℝ) ^ (-β) := mul_pos hπ_pos (Real.rpow_pos_of_pos hn_pos _)
  have hden_pos : 0 < dotProduct a ((surveyCovMatrix P W).mulVec a) :=
    (mul_pos hc_pos hn_pos).trans_le hreg.quad_ge
  have hy_div : |Y i / (surveyPi P W i) ^ 2| ≤ (max 0 y_bar / π_lo ^ 2) * (n : ℝ) ^ (2 * β) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos (hlo_pos.trans_le (hdes.positivity i)))]
    exact (div_le_div₀ (le_max_left 0 y_bar) ((hy i).trans (le_max_right 0 y_bar))
      (sq_pos_of_pos hlo_pos) (pow_le_pow_left₀ hlo_pos.le (hdes.positivity i) 2)).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le,
        show -β * (2 : ℕ) = -(2 * β) by push_cast; ring, Real.rpow_neg hn_pos.le,
        div_mul_eq_div_div, div_inv_eq_mul])
  have hZ : |Y i / (surveyPi P W i) ^ 2 * ((surveyCovMatrix P W).mulVec a) i| ≤
      (max 0 y_bar * a_bar * d_bar / π_lo ^ 2) * (n : ℝ) ^ (α + 2 * β) := by
    rw [abs_mul]
    refine (mul_le_mul hy_div (abs_mulVec_covMatrixOfRV_le hdes.dep_boolIndicator
      (boolIndicator_mem_Icc W) hdes.card_le ha_nn hreg.bdd i) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    calc max 0 y_bar / π_lo ^ 2 * (n : ℝ) ^ (2 * β) * (d_bar * (n : ℝ) ^ α * a_bar)
      _ = (max 0 y_bar * a_bar * d_bar / π_lo ^ 2) * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ α) := by ring
      _ = (max 0 y_bar * a_bar * d_bar / π_lo ^ 2) * (n : ℝ) ^ (α + 2 * β) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring
  rw [abs_div, abs_of_pos hden_pos]
  refine ((div_le_div_of_nonneg_right hZ hden_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hn_pos)
      hreg.quad_ge)).trans_eq ?_
  calc max 0 y_bar * a_bar * d_bar / π_lo ^ 2 * (n : ℝ) ^ (α + 2 * β) / (c_Sigma * (n : ℝ))
    _ = (max 0 y_bar * a_bar * d_bar / (π_lo ^ 2 * c_Sigma)) *
          ((n : ℝ) ^ (α + 2 * β) / (n : ℝ)) := by field_simp [hπ_pos.ne', hc_pos.ne', hn_pos.ne']
    _ = (max 0 y_bar * a_bar * d_bar / (π_lo ^ 2 * c_Sigma)) * (n : ℝ) ^ (α + 2 * β - 1) := by
        rw [← Real.rpow_sub_one hn_pos.ne' (α + 2 * β)]

private lemma surveyXi_props (hd : IsSurveySamplingDesign P W N π_lo d_bar α β) :
    HasDependencyNeighborhoods P (surveyXi P W) N ∧
      (∀ i, ∫ ω, surveyXi P W i ω ∂P = 0) ∧ (∀ i ω, |surveyXi P W i ω| ≤ 1) := by
  refine ⟨hd.dep_boolIndicator.comp fun _ ↦ measurable_id.sub_const _, fun i ↦ ?_, fun i ω ↦ ?_⟩
  · dsimp only [surveyXi]
    rw [integral_sub ((memLp_two_boolIndicator hd.measurable i).integrable one_le_two)
      (integrable_const _), integral_boolIndicator_eq_surveyPi hd.measurable i, integral_const,
      probReal_univ, one_smul, sub_self]
  · dsimp only [surveyXi]; rw [← integral_boolIndicator_eq_surveyPi hd.measurable i]
    exact abs_sub_integral_le_one_of_mem_Icc (measurable_boolIndicator hd.measurable i)
      (boolIndicator_mem_Icc W i) ω

end ProbBounds
end Bounds

section AsymptoticTheorems
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {W : (n : ℕ) → Fin n → Ω n → Bool} {N : (n : ℕ) → Fin n → Finset (Fin n)}
  {Y a : (n : ℕ) → Fin n → ℝ} {π_lo d_bar α β a_bar c_Sigma y_bar : ℝ}

private lemma surveyPlugInCV_asymptotics
    (hdes : ∀ᶠ n : ℕ in atTop, IsSurveySamplingDesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n : ℕ in atTop, IsSurveyRegularBasis (P n) (W n) (a n) a_bar c_Sigma)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y n i| ≤ y_bar) :
    (3 * α + 4 * β < 1 → ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n : ℕ ↦ (P n).real
        {ω | ε ≤ |surveyPlugInCV (P n) (W n) (Y n) (a n) ω - surveyMean (Y n)|}) atTop (𝓝 0)) ∧
      (4 * α + 4 * β < 1 → Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (variance (surveyPlugInCV (P n) (W n) (Y n) (a n)) (P n) -
          variance (surveyCV (P n) (W n) (Y n) (a n)
            (surveyOptGamma (P n) (W n) (Y n) (a n))) (P n))) atTop (𝓝 0)) ∧
      (∀ {c_lo : ℝ}, (∀ n i, Measurable (W n i)) → 7 * α + 6 * β < 1 → 0 < c_lo →
        (∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) * variance (surveyCV (P n) (W n) (Y n) (a n)
          (surveyOptGamma (P n) (W n) (Y n) (a n))) (P n)) →
        TendstoInDistribution (fun n ω ↦
          (surveyPlugInCV (P n) (W n) (Y n) (a n) ω - surveyMean (Y n)) /
            Real.sqrt (variance (surveyPlugInCV (P n) (W n) (Y n) (a n)) (P n)))
          atTop (id : ℝ → ℝ) P (gaussianReal 0 1)) := by
  obtain ⟨_, hdes₀⟩ := hdes.exists
  have hcard : ∀ᶠ n : ℕ in atTop, (Fintype.card (Fin n) : ℝ) ≤ ((1 : ℕ) : ℝ) * (n : ℝ) :=
    Eventually.of_forall fun _ ↦ by simp
  have hdep := hdes.mono fun _ hd ↦ (surveyXi_props hd).1
  have hmean := hdes.mono fun _ hd ↦ (surveyXi_props hd).2.1
  have hbdd := hdes.mono fun _ hd ↦ (surveyXi_props hd).2.2
  have hcard_N := hdes.mono fun _ hd ↦ hd.card_le
  have hwθ := (hdes.and hy).mono fun _ ⟨hd, hyn⟩ ↦ abs_div_surveyPi_le hd hyn
  have hwX := hreg.mono fun _ hr (_ : Fin 1) ↦ hr.bdd
  have hγOpt := (eventually_gt_atTop 0).mp ((hdes.and (hreg.and hy)).mono fun _ ⟨hd, hr, hyn⟩ hn
    (_ : Fin 1) ↦ abs_surveyOptGamma_le hd hr hn fun i ↦ (hyn i).trans (le_max_right 0 y_bar))
  have hwZ := (hdes.and (hreg.and hy)).mono fun _ ⟨hd, hr, hyn⟩ ↦ abs_surveyWZ_le hd hr hyn
  have horacle := hdes.mono fun n hd ω ↦
    survey_oracle_centered_eq hd.surveyPi_pos (Y n) (a n)
      (surveyOptGamma (P n) (W n) (Y n) (a n)) ω
  have hX : ∀ᶠ n : ℕ in atTop, ∀ (_ : Fin 1) ω,
      surveyBasisCV (W n) (a n) ω - (1 / (n : ℝ)) * ∑ i : Fin n, a n i * surveyPi (P n) (W n) i =
        (1 / (n : ℝ)) * ∑ i : Fin n, a n i * surveyXi (P n) (W n) i ω :=
    Eventually.of_forall fun _ _ _ ↦ by
      rw [surveyBasisCV_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [surveyXi]; ring
  have hγ : ∀ᶠ n : ℕ in atTop, ∀ (r : Fin 1) ω,
      surveyGammaHat (P n) (W n) (Y n) (a n) ω - surveyOptGamma (P n) (W n) (Y n) (a n) =
        ∑ i : Fin n, surveyWZ (P n) (W n) (Y n) (a n) r i * surveyXi (P n) (W n) i ω :=
    hdes.mono fun n hd _ ω ↦ surveyGammaHat_sub_surveyOptGamma hd.surveyPi_pos (Y n) (a n) ω
  have hplugIn : ∀ᶠ n : ℕ in atTop, ∀ ω, surveyPlugInCV (P n) (W n) (Y n) (a n) ω =
      surveyCV (P n) (W n) (Y n) (a n) (surveyOptGamma (P n) (W n) (Y n) (a n)) ω -
        ∑ _r : Fin 1, (surveyGammaHat (P n) (W n) (Y n) (a n) ω -
          surveyOptGamma (P n) (W n) (Y n) (a n)) *
          (surveyBasisCV (W n) (a n) ω -
            (1 / (n : ℝ)) * ∑ i : Fin n, a n i * surveyPi (P n) (W n) i) :=
    Eventually.of_forall fun n ω ↦ by
      simpa using surveyPlugInCV_eq_surveyCV_opt_sub (P n) (W n) (Y n) (a n) ω
  exact ⟨fun h34 _ hε ↦ tendsto_plugInControlVariate_consistency hdes₀.α_nonneg hdes₀.β_nonneg
      h34 hcard hdep hmean hbdd hcard_N hwθ hwX hγOpt hwZ horacle hX hγ hplugIn hε,
    fun h44 ↦ tendsto_plugInControlVariate_variance_sub hdes₀.α_nonneg hdes₀.β_nonneg
      h44 hcard hdep hmean hbdd hcard_N hwθ hwX hγOpt hwZ horacle hX hγ hplugIn,
    fun hm h76 hc hv ↦ tendstoInDistribution_plugInControlVariate_studentized hdes₀.α_nonneg
      hdes₀.β_nonneg h76 (fun n ↦ measurable_surveyPlugInCV (hm n) (Y n) (a n)) hcard hdep hmean
      hbdd hcard_N hwθ hwX hγOpt hwZ horacle hX hγ hplugIn hc hv⟩

/-- **Consistency of the plug-in survey control variate estimator**: under
`IsSurveySamplingDesign` (`3 * α + 4 * β < 1`), `IsSurveyRegularBasis`, and bounded outcomes
`|Y n i| ≤ y_bar` eventually as `n → ∞`, `surveyPlugInCV (P n) (W n) (Y n) (a n)` converges in
probability to `surveyMean (Y n)`. -/
theorem tendsto_surveyPlugInCV_consistency
    (hdes : ∀ᶠ n : ℕ in atTop, IsSurveySamplingDesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n : ℕ in atTop, IsSurveyRegularBasis (P n) (W n) (a n) a_bar c_Sigma)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y n i| ≤ y_bar)
    (h34 : 3 * α + 4 * β < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |surveyPlugInCV (P n) (W n) (Y n) (a n) ω - surveyMean (Y n)|}) atTop (𝓝 0) :=
  (surveyPlugInCV_asymptotics hdes hreg hy).1 h34 hε

/-- **First-order asymptotic variance equivalence**: under `IsSurveySamplingDesign`
(`4 * α + 4 * β < 1`), `IsSurveyRegularBasis`, and bounded outcomes `|Y n i| ≤ y_bar` eventually
as `n → ∞`, `n * (Var(surveyPlugInCV) - Var(surveyCV γ*)) → 0`. -/
theorem tendsto_surveyPlugInCV_variance_sub
    (hdes : ∀ᶠ n : ℕ in atTop, IsSurveySamplingDesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n : ℕ in atTop, IsSurveyRegularBasis (P n) (W n) (a n) a_bar c_Sigma)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y n i| ≤ y_bar) (h44 : 4 * α + 4 * β < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (variance (surveyPlugInCV (P n) (W n) (Y n) (a n)) (P n) -
        variance (surveyCV (P n) (W n) (Y n) (a n)
          (surveyOptGamma (P n) (W n) (Y n) (a n))) (P n))) atTop (𝓝 0) :=
  (surveyPlugInCV_asymptotics hdes hreg hy).2.1 h44

/-- **Studentized asymptotic normality of the plug-in survey control variate estimator**: under
`IsSurveySamplingDesign` (`7 * α + 6 * β < 1`), `IsSurveyRegularBasis`, bounded outcomes
`|Y n i| ≤ y_bar`, and variance non-degeneracy `c_lo ≤ n * Var(surveyCV γ*)` (`0 < c_lo`)
eventually as `n → ∞` (with measurable indicators `W n i` for all `n`), the Studentized statistic
`(surveyPlugInCV - surveyMean) / √Var(surveyPlugInCV)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_surveyPlugInCV_studentized {c_lo : ℝ}
    (hmeas : ∀ n i, Measurable (W n i))
    (hdes : ∀ᶠ n : ℕ in atTop, IsSurveySamplingDesign (P n) (W n) (N n) π_lo d_bar α β)
    (hreg : ∀ᶠ n : ℕ in atTop, IsSurveyRegularBasis (P n) (W n) (a n) a_bar c_Sigma)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y n i| ≤ y_bar)
    (h76 : 7 * α + 6 * β < 1) (hc_lo : 0 < c_lo)
    (hvar_lo : ∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) *
      variance (surveyCV (P n) (W n) (Y n) (a n)
        (surveyOptGamma (P n) (W n) (Y n) (a n))) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ (surveyPlugInCV (P n) (W n) (Y n) (a n) ω - surveyMean (Y n)) /
        Real.sqrt (variance (surveyPlugInCV (P n) (W n) (Y n) (a n)) (P n)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  (surveyPlugInCV_asymptotics hdes hreg hy).2.2 hmeas h76 hc_lo hvar_lo

/-- Joint non-vacuity witness for Theorem 1: simultaneously inhabits all hypotheses of
`tendsto_surveyPlugInCV_consistency`, `tendsto_surveyPlugInCV_variance_sub`, and
`tendstoInDistribution_surveyPlugInCV_studentized` (`IsSurveySamplingDesign`,
`IsSurveyRegularBasis`, bounded outcomes `|Y n i| ≤ y_bar`, `7 * α + 6 * β < 1`,
`∀ n i, Measurable (W n i)`, and `∀ᶠ n in atTop, c_lo ≤ n * Var(surveyCV γ*)` with `0 < c_lo`) via
i.i.d. `Bernoulli(1/2)` sampling, all-ones basis `a_i = 1`, and alternating outcomes
`Y_i = (-1)^i`. -/
theorem exists_surveyPlugInCV_asymptotics_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (W : (n : ℕ) → Fin n → Ω n → Bool) (N : (n : ℕ) → Fin n → Finset (Fin n))
      (Y a : (n : ℕ) → Fin n → ℝ) (π_lo d_bar α β a_bar c_Sigma y_bar c_lo : ℝ),
      3 * α + 4 * β < 1 ∧ 4 * α + 4 * β < 1 ∧ 7 * α + 6 * β < 1 ∧
      (∀ n i, Measurable (W n i)) ∧
      (∀ᶠ n : ℕ in atTop, IsSurveySamplingDesign (P n) (W n) (N n) π_lo d_bar α β) ∧
      (∀ᶠ n : ℕ in atTop, IsSurveyRegularBasis (P n) (W n) (a n) a_bar c_Sigma) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i : Fin n, |Y n i| ≤ y_bar) ∧
      0 < c_lo ∧
      (∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) *
        variance (surveyCV (P n) (W n) (Y n) (a n)
          (surveyOptGamma (P n) (W n) (Y n) (a n))) (P n)) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : (n : ℕ) → Measure (Fin n → Bool) :=
    fun n ↦ bernoulliDesignMeasure (fun _ : Fin n ↦ pHalf)
  let W : (n : ℕ) → Fin n → (Fin n → Bool) → Bool := fun _ ↦ bernoulliCoord
  let N : (n : ℕ) → Fin n → Finset (Fin n) := fun _ i ↦ {i}
  let Y : (n : ℕ) → Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then 1 else -1
  let a : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 1
  have hsum_alt (n : ℕ) : ∑ i : Fin n, Y n i = if n % 2 = 0 then (0 : ℝ) else 1 := by
    induction n with
    | zero => simp [Y]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin k, Y k i) + Y (k + 1) ⟨k, Nat.lt_succ_self k⟩ = _
      rw [ih]; dsimp only [Y]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    W, N, Y, a, 1 / 2, 1, 0, 0, 1, 1 / 4, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, fun _ i ↦ measurable_bernoulliCoord i,
    Eventually.of_forall fun _ ↦ isSurveySamplingDesign_bernoulliDesignMeasure
      (by norm_num) (fun _ ↦ le_rfl) le_rfl zero_lt_one le_rfl zero_lt_one,
    Eventually.of_forall fun _ ↦ isSurveyRegularBasis_bernoulli_ones (by norm_num)
      (fun _ ↦ by simp [pHalf]; norm_num),
    Eventually.of_forall fun _ i ↦ by dsimp only [Y]; split_ifs <;> norm_num,
    by norm_num, (eventually_ge_atTop 2).mono fun n hn2 ↦ ?_⟩
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [P, W]
  have hπ_pos : ∀ i : Fin n, 0 < surveyPi (bernoulliDesignMeasure fun _ ↦ pHalf)
      bernoulliCoord i := fun i ↦ by simp [pHalf]
  rw [variance_surveyCV_opt_eq hn (fun i ↦ measurable_bernoulliCoord i) hπ_pos (Y n) (a n)]
  have hcov : surveyCovMatrix (bernoulliDesignMeasure fun _ : Fin n ↦ pHalf) bernoulliCoord =
      Matrix.diagonal (fun _ : Fin n ↦ (1 / 4 : ℝ)) := by
    rw [surveyCovMatrix_bernoulliDesignMeasure]
    ext i j; by_cases hij : i = j <;> simp [hij, pHalf]; norm_num
  have hpi_inv : (surveyPiMatrix (bernoulliDesignMeasure fun _ : Fin n ↦ pHalf)
      bernoulliCoord)⁻¹ = Matrix.diagonal (fun _ : Fin n ↦ (2 : ℝ)) := by
    rw [surveyPiMatrix_inv hπ_pos]; ext i j; by_cases hij : i = j <;> simp [hij, pHalf]
  rw [hpi_inv, hcov, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, a, mul_one]
  rw [show ∑ i : Fin n, Y n i * ((2 : ℝ) * (1 / 4) * 2 * Y n i) = (n : ℝ) by
      simp_rw [show ∀ i : Fin n, Y n i * ((2 : ℝ) * (1 / 4) * 2 * Y n i) = 1 from
        fun i ↦ by dsimp only [Y]; split_ifs <;> norm_num]
      simp,
    show ∑ i : Fin n, Y n i * ((2 : ℝ) * (1 / 4)) = (1 / 2 : ℝ) * ∑ i : Fin n, Y n i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ _i : Fin n, (1 : ℝ) * (1 / 4) = (n : ℝ) / 4 by simp; ring]
  have hS_sq : (∑ i : Fin n, Y n i) ^ 2 ≤ 1 := by rw [hsum_alt n]; split_ifs <;> norm_num
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rw [show (n : ℝ) * ((1 / (n : ℝ) ^ 2) *
      ((n : ℝ) - ((1 / 2 : ℝ) * ∑ i : Fin n, Y n i) ^ 2 / ((n : ℝ) / 4))) =
      1 - (∑ i : Fin n, Y n i) ^ 2 / (n : ℝ) ^ 2 by field_simp [hn_pos.ne']; ring]
  have hdiv_le : (∑ i : Fin n, Y n i) ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by norm_num : (0 : ℝ) < 4)]; nlinarith
  linarith

end AsymptoticTheorems
end PlugInAsymptotics

end Papers.arxiv_2608_15333
