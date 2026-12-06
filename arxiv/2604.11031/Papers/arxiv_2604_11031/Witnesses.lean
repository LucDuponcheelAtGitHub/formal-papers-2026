module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkScalarISS
public import Papers.arxiv_2604_11031.AbstractInfiniteWitness

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Infinite-Coupling Network Witnesses (`J = ℕ`) for Joint Non-Vacuity

This module constructs an explicit, non-degenerate, countably infinite (`J = ℕ`) kinetic
transport network witness satisfying every standing assumption and small-gain bound in Section 5 of
`arXiv:2604.11031v1`, complementing the infinite half-line PDE witness in
`AbstractInfiniteWitness.lean` and verifying joint satisfiability under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete infinite (`J = ℕ`) kinetic network parameters**:
   - velocity window $v_{\min} = 1$, $v_{\max} = 2$ (so $L^1(1, 2)$ is infinite-dimensional);
   - distinct edge lengths $l_j = 1 + (j + 2)^{-1}$ (`1 ≤ lInf l`, `lSup l ≤ 3 / 2`);
   - distinct delays $r_j = \frac{1}{4}(1 + (j + 2)^{-1})$ (`rSup r ≤ 3 / 8 < 1 / 2 = vmin / vmax`);
   - spatially/velocity-varying absorption $q_j(x, v) = (j + 2)^{-1}$ (`0 ≤ q_j ≤ 1 / 2`) and
     mass-conserving uniform velocity scattering kernel $\beta_j(v, v') = 1$ (`betaSup = 1`,
     `∫ v, β_j(v, v') = 1`);
   - strictly positive all-to-all infinite routing matrix
     $M_{ij} = \frac{1}{16} (1/2)^{i + j + 2}$ with exact `colNormSup M = 1 / 32`.
2. **Joint inhabitation of Section 5 main results**:
   - Well-posedness (`network_wellPosedness`), Theorem 5.1 spectral characterization
     (`network_isExpLpISS_iff`), and Corollary 5.1 (`IsExpLpISS`, proved jointly in
     `witness_network_iss_of_mass_conservation`), Example 5.1 Dirac delay small-gain ISS
     (`witness_example51_isExpLpISS`), and Example 5.2 exponential delay small-gain ISS and
     explicit ISS estimates (`witness_example52_isExpLpISS`, `witness_example52_iss_estimate`).
3. **Combined abstract & concrete joint witness**:
   - `abstractAndConcreteWitnesses_summary` jointly witnessing `BoundaryCouplingAssumptions`
     (Theorem 3.1, Theorem 3.2, Remark 3.2) on the infinite half-line PDE network and
     Theorem 5.1 / Corollary 5.1 / Examples 5.1 & 5.2 on the infinite kinetic transport network.

## Main declarations

* `Papers.arxiv_2604_11031.witnessLength`, `Papers.arxiv_2604_11031.witnessDelay`,
  `Papers.arxiv_2604_11031.witnessAbsorption`, `Papers.arxiv_2604_11031.witnessBeta`,
  `Papers.arxiv_2604_11031.witnessMatrix`, `Papers.arxiv_2604_11031.witnessExpRate`
* `Papers.arxiv_2604_11031.witness_kineticCoeffAssumptions`,
  `Papers.arxiv_2604_11031.witness_hasColumnL1Bound`,
  `Papers.arxiv_2604_11031.colNormSup_witnessMatrix`
* `Papers.arxiv_2604_11031.witness_network_iss_of_mass_conservation`,
  `Papers.arxiv_2604_11031.witness_example51_isExpLpISS`,
  `Papers.arxiv_2604_11031.witness_example52_iss_estimate`,
  `Papers.arxiv_2604_11031.abstractAndConcreteWitnesses_summary`

## Source correspondence

* `Yassine_ISS.tex`, Section 3 (Theorem 3.1, Theorem 3.2, Remark 3.2) and
  Section 5 (Theorem 5.1, Corollary 5.1, Examples 5.1 & 5.2).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Concrete `J = ℕ` Kinetic Transport Network Parameters -/

/-- Edge length sequence $l_j := 1 + (j + 2)^{-1}$ on `ℕ`. -/
@[expose] def witnessLength (j : ℕ) : ℝ := 1 + ((j : ℝ) + 2)⁻¹

/-- Definitional unfolding of `witnessLength`. -/
theorem witnessLength_def (j : ℕ) :
    witnessLength j = 1 + ((j : ℝ) + 2)⁻¹ := rfl

/-- Delay sequence $r_j := \frac{1}{4}(1 + (j + 2)^{-1})$ on `ℕ`. -/
@[expose] def witnessDelay (j : ℕ) : ℝ := (1 / 4 : ℝ) * (1 + ((j : ℝ) + 2)⁻¹)

/-- Definitional unfolding of `witnessDelay`. -/
theorem witnessDelay_def (j : ℕ) :
    witnessDelay j = (1 / 4 : ℝ) * (1 + ((j : ℝ) + 2)⁻¹) := rfl

/-- Absorption coefficient $q_j(x, v) := (j + 2)^{-1}$ on `ℕ`. -/
@[expose] def witnessAbsorption (j : ℕ) (_ : ℝ × ℝ) : ℝ := ((j : ℝ) + 2)⁻¹

/-- Definitional unfolding of `witnessAbsorption`. -/
theorem witnessAbsorption_def (j : ℕ) (p : ℝ × ℝ) :
    witnessAbsorption j p = ((j : ℝ) + 2)⁻¹ := rfl

/-- Mass-conserving uniform velocity scattering kernel $\beta_j(v, v') := 1$ on `[1, 2]^2`. -/
@[expose] def witnessBeta (_ : ℕ) (_ : ℝ × ℝ) : ℝ := 1

/-- Definitional unfolding of `witnessBeta`. -/
theorem witnessBeta_def (j : ℕ) (p : ℝ × ℝ) : witnessBeta j p = 1 := rfl

/-- Strictly positive all-to-all infinite routing matrix
$M_{ij} := \frac{1}{16} (1/2)^{i + j + 2}$ on `ℕ × ℕ`. -/
@[expose] def witnessMatrix (i j : ℕ) : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j + 2)

/-- Definitional unfolding of `witnessMatrix`. -/
theorem witnessMatrix_def (i j : ℕ) :
    witnessMatrix i j = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j + 2) := rfl

/-- Exponential delay decay rate sequence $\vartheta_j := 1 + (j + 2)^{-1}$ on `ℕ`. -/
@[expose] def witnessExpRate (j : ℕ) : ℝ := 1 + ((j : ℝ) + 2)⁻¹

/-- Definitional unfolding of `witnessExpRate`. -/
theorem witnessExpRate_def (j : ℕ) : witnessExpRate j = 1 + ((j : ℝ) + 2)⁻¹ := rfl

/-! ### 2. Parameter Bounds & Standing Assumption Verification -/

private lemma witness_inv_pos (j : ℕ) : 0 < ((j : ℝ) + 2)⁻¹ := by positivity

private lemma witness_inv_le_half (j : ℕ) : ((j : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
  have h1 : (2 : ℝ) ≤ (j : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  simpa only [one_div] using inv_anti₀ (by norm_num) h1

/-- Positivity and uniform bounds for `witnessLength`: `1 ≤ lInf witnessLength`,
`lSup witnessLength ≤ 3 / 2`, and `BddAbove (Set.range witnessLength)`. -/
theorem witnessLength_bounds :
    (∀ j : ℕ, 0 < witnessLength j) ∧
      0 < lInf witnessLength ∧
      1 ≤ lInf witnessLength ∧
      BddAbove (Set.range witnessLength) ∧
      lSup witnessLength ≤ (3 / 2 : ℝ) := by
  have hpos : ∀ j : ℕ, 0 < witnessLength j := fun j ↦ by
    rw [witnessLength_def]; linarith [witness_inv_pos j]
  have h1 : ∀ j : ℕ, 1 ≤ witnessLength j := fun j ↦ by
    rw [witnessLength_def]; linarith [witness_inv_pos j]
  have h32 : ∀ j : ℕ, witnessLength j ≤ (3 / 2 : ℝ) := fun j ↦ by
    rw [witnessLength_def]; linarith [witness_inv_le_half j]
  have hbdd : BddAbove (Set.range witnessLength) := ⟨3 / 2, by rintro _ ⟨j, rfl⟩; exact h32 j⟩
  have hinf1 : 1 ≤ lInf witnessLength := by
    rw [lInf_def]
    exact le_ciInf h1
  have hsup : lSup witnessLength ≤ (3 / 2 : ℝ) := by
    rw [lSup_def]
    exact ciSup_le h32
  exact ⟨hpos, lt_of_lt_of_le zero_lt_one hinf1, hinf1, hbdd, hsup⟩

/-- Positivity and uniform upper bound for `witnessDelay`:
`rSup witnessDelay ≤ 3 / 8 < 1 / 2`. -/
theorem witnessDelay_bounds :
    (∀ j : ℕ, 0 < witnessDelay j) ∧
      BddAbove (Set.range witnessDelay) ∧
      rSup witnessDelay ≤ (3 / 8 : ℝ) := by
  have hpos : ∀ j : ℕ, 0 < witnessDelay j := fun j ↦ by
    rw [witnessDelay_def]; linarith [witness_inv_pos j]
  have h38 : ∀ j : ℕ, witnessDelay j ≤ (3 / 8 : ℝ) := fun j ↦ by
    rw [witnessDelay_def]; linarith [witness_inv_le_half j]
  have hbdd : BddAbove (Set.range witnessDelay) := ⟨3 / 8, by rintro _ ⟨j, rfl⟩; exact h38 j⟩
  have hsup : rSup witnessDelay ≤ (3 / 8 : ℝ) := by
    rw [rSup_def]
    exact ciSup_le h38
  exact ⟨hpos, hbdd, hsup⟩

/-- Standing `KineticCoeffAssumptions` on `[1, 2]` with `0 ≤ q ≤ 1 / 2` and `betaSup = 1`. -/
theorem witness_kineticCoeffAssumptions :
    KineticCoeffAssumptions witnessLength 1 2 witnessAbsorption witnessBeta ∧
      (∀ j : ℕ, ∀ᵐ p ∂(edgeMeasure (witnessLength j) 1 2),
        (0 : ℝ) ≤ witnessAbsorption j p ∧ witnessAbsorption j p ≤ (1 / 2 : ℝ)) ∧
      BddAbove (Set.range fun j : ℕ ↦
        (eLpNorm (witnessBeta j) ⊤ (velocityPairMeasure 1 2)).toReal) ∧
      betaSup 1 2 witnessBeta ≤ 1 ∧
      (∀ j : ℕ, ∀ᵐ v' ∂(velocityMeasure 1 2),
        (∫ v, witnessBeta j (v, v') ∂(velocityMeasure 1 2)) = 1) := by
  have hq_const : ∀ j : ℕ, 0 ≤ witnessAbsorption j (0, 0) ∧
      witnessAbsorption j (0, 0) ≤ (1 / 2 : ℝ) := fun j ↦ by
    rw [witnessAbsorption_def]; exact ⟨(witness_inv_pos j).le, witness_inv_le_half j⟩
  have hcoeff : KineticCoeffAssumptions witnessLength 1 2 witnessAbsorption witnessBeta :=
    { q_measurable := fun j ↦ by
        change AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ ((j : ℝ) + 2)⁻¹) _
        exact aestronglyMeasurable_const
      q_bounded := ⟨0, 1 / 2, fun j ↦ Eventually.of_forall fun p ↦ hq_const j⟩
      β_measurable := fun _ ↦ by
        change AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) _
        exact aestronglyMeasurable_const
      β_nonneg := fun _ ↦ Eventually.of_forall fun _ ↦ by
        rw [witnessBeta_def]; exact zero_le_one
      β_memLp_top := fun _ ↦ by
        change MemLp (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ⊤ _
        exact memLp_top_const (1 : ℝ) }
  have hβ_le : ∀ j : ℕ, (eLpNorm (witnessBeta j) ⊤ (velocityPairMeasure 1 2)).toReal ≤ 1 :=
    fun j ↦ by
      have h1 : eLpNorm (witnessBeta j) ⊤ (velocityPairMeasure 1 2) ≤ 1 := by
        change eLpNorm (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ⊤ (velocityPairMeasure 1 2) ≤ 1
        rw [eLpNorm_exponent_top aestronglyMeasurable_const, ← ENNReal.ofReal_one]
        exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ (norm_one (α := ℝ)).le)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  have hbdd : BddAbove (Set.range fun j : ℕ ↦
      (eLpNorm (witnessBeta j) ⊤ (velocityPairMeasure 1 2)).toReal) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact hβ_le j⟩
  have hβ_sup : betaSup 1 2 witnessBeta ≤ 1 := by
    rw [betaSup_def]
    exact ciSup_le hβ_le
  have hmass : ∀ j : ℕ, ∀ᵐ v' ∂(velocityMeasure 1 2),
      (∫ v, witnessBeta j (v, v') ∂(velocityMeasure 1 2)) = 1 := fun _ ↦
    Eventually.of_forall fun _ ↦ by
      simp only [witnessBeta_def]
      rw [velocityMeasure_def, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one,
        smul_eq_mul, mul_one]
  exact ⟨hcoeff, fun j ↦ Eventually.of_forall fun _ ↦ hq_const j, hbdd, hβ_sup, hmass⟩

private lemma hasSum_half_succ : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  simpa only [pow_succ', show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
    hasSum_geometric_two.mul_left (1 / 2 : ℝ)

/-- Strict positivity, column-$\ell^1$ boundedness, and exact column norm
`colNormSup witnessMatrix = 1 / 32`. -/
theorem witness_hasColumnL1Bound :
    (∀ i j : ℕ, 0 < witnessMatrix i j) ∧
      HasColumnL1Bound witnessMatrix ∧
      colNormSup witnessMatrix = (1 / 32 : ℝ) := by
  have hpos : ∀ i j : ℕ, 0 < witnessMatrix i j := fun i j ↦ by
    rw [witnessMatrix_def]; positivity
  have hcol : ∀ j : ℕ,
      HasSum (fun i : ℕ ↦ |witnessMatrix i j|) ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    have heq : (fun i : ℕ ↦ |witnessMatrix i j|) =
        fun i : ℕ ↦ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * (1 / 2 : ℝ) ^ (i + 1) := by
      ext i
      rw [witnessMatrix_def, abs_of_pos (by positivity),
        show i + j + 2 = (j + 1) + (i + 1) by omega, pow_add]
      ring
    rw [heq]
    simpa only [mul_one] using hasSum_half_succ.mul_left ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1))
  have hbdd : HasColumnL1Bound witnessMatrix := by
    rw [hasColumnL1Bound_def]
    refine ⟨1 / 32, by norm_num, fun j ↦ ⟨(hcol j).summable, ?_⟩⟩
    rw [(hcol j).tsum_eq]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hsup : colNormSup witnessMatrix = (1 / 32 : ℝ) := by
    rw [colNormSup_def]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun j ↦ ?_
      rw [(hcol j).tsum_eq]
      have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    · have h0 : (∑' i : ℕ, |witnessMatrix i 0|) = (1 / 32 : ℝ) := by
        rw [(hcol 0).tsum_eq]; norm_num
      have hbdd_set : BddAbove (Set.range fun j : ℕ ↦ ∑' i : ℕ, |witnessMatrix i j|) := by
        rw [hasColumnL1Bound_def] at hbdd
        obtain ⟨C, _, hC⟩ := hbdd
        exact ⟨C, by rintro _ ⟨j, rfl⟩; exact (hC j).2⟩
      exact h0.symm.trans_le (le_ciSup hbdd_set 0)
  exact ⟨hpos, hbdd, hsup⟩

/-- Direct alias exposing exact `colNormSup witnessMatrix = 1 / 32`. -/
theorem colNormSup_witnessMatrix : colNormSup witnessMatrix = (1 / 32 : ℝ) :=
  witness_hasColumnL1Bound.2.2

/-- Exact row-sum $\ell^1$ boundedness and norm `rowSumL1Norm witnessMatrix = 1 / 16`
(since $\sum_j M_{ij} = \frac{1}{16} (1/2)^{i+1}$ and $\sum_i \frac{1}{16} (1/2)^{i+1} = 1/16$). -/
theorem witness_hasRowSumL1Bound :
    HasRowSumL1Bound witnessMatrix ∧
      rowSumL1Norm witnessMatrix = (1 / 16 : ℝ) := by
  have hrow : ∀ i : ℕ,
      HasSum (fun j : ℕ ↦ witnessMatrix i j) ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) := by
    intro i
    have heq : (fun j : ℕ ↦ witnessMatrix i j) =
        fun j : ℕ ↦ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) * (1 / 2 : ℝ) ^ (j + 1) := by
      ext j
      rw [witnessMatrix_def, show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]
      ring
    rw [heq]
    simpa only [mul_one] using hasSum_half_succ.mul_left ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1))
  have houter : HasSum (fun i : ℕ ↦ |∑' j : ℕ, witnessMatrix i j|) (1 / 16 : ℝ) := by
    have heq : (fun i : ℕ ↦ |∑' j : ℕ, witnessMatrix i j|) =
        fun i : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by
      ext i
      rw [(hrow i).tsum_eq, abs_of_pos (by positivity)]
    rw [heq]
    simpa only [mul_one] using hasSum_half_succ.mul_left (1 / 16 : ℝ)
  refine ⟨⟨fun i ↦ (hrow i).summable, houter.summable⟩, ?_⟩
  rw [rowSumL1Norm_def, houter.tsum_eq]

/-- Direct alias exposing exact `rowSumL1Norm witnessMatrix = 1 / 16`. -/
theorem rowSumL1Norm_witnessMatrix : rowSumL1Norm witnessMatrix = (1 / 16 : ℝ) :=
  witness_hasRowSumL1Bound.2

/-- Strict separation on the witness matrix itself:
`colNormSup witnessMatrix = 1 / 32 < 1 / 16 = ‖networkScalarInputK 1 2 witnessMatrix ...‖`. -/
theorem colNormSup_witnessMatrix_lt_norm_networkScalarInputK :
    colNormSup witnessMatrix <
      ‖networkScalarInputK 1 2 witnessMatrix witness_hasRowSumL1Bound.1‖ := by
  rw [colNormSup_witnessMatrix,
    norm_networkScalarInputK_eq (by norm_num : (1 : ℝ) < 2) witnessMatrix
      witness_hasRowSumL1Bound.1,
    rowSumL1Norm_witnessMatrix]
  norm_num

/-- Strict positivity of `witnessExpRate`. -/
theorem witnessExpRate_pos (j : ℕ) : 0 < witnessExpRate j := by
  rw [witnessExpRate_def]; positivity

/-! ### 3. Joint Inhabitation of Section 5 Results on `J = ℕ` -/

private lemma witness_exp_bound_lt_one :
    Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
      colNormSup witnessMatrix < 1 := by
  have hl_sup := witnessLength_bounds.2.2.2.2
  have hmax_eq : max |(0 : ℝ)| |(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
  have hexp_le : Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) ≤
      Real.exp (3 / 4 : ℝ) := by
    rw [hmax_eq, div_one]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lt : Real.exp (3 / 4 : ℝ) < 3 := by
    have h1 : Real.exp (3 / 4 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    exact h1.trans (Real.exp_one_lt_d9.trans (by norm_num))
  rw [colNormSup_witnessMatrix]
  have : Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) * (1 / 32 : ℝ) <
      3 * (1 / 32 : ℝ) :=
    mul_lt_mul_of_pos_right (hexp_le.trans_lt hexp_lt) (by norm_num)
  linarith

private lemma witness_dirac_smallGain :
    betaSup 1 2 witnessBeta * 2 * Real.log (2 / 1) *
      Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
      colNormSup witnessMatrix < 1 := by
  have hβ := witness_kineticCoeffAssumptions.2.2.2.1
  have hβ_nn : 0 ≤ betaSup 1 2 witnessBeta := by
    rw [betaSup_def]; exact Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hlog : Real.log (2 / 1 : ℝ) < 1 := by
    rw [div_one]
    exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_le (by norm_num)
  have hlog_nn : 0 ≤ Real.log (2 / 1 : ℝ) := by
    rw [div_one]; exact Real.log_nonneg (by norm_num)
  have hl_sup := witnessLength_bounds.2.2.2.2
  have hmax_eq : max |(0 : ℝ)| |(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
  have hexp_lt : Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) < 3 := by
    rw [hmax_eq, div_one]
    have : lSup witnessLength * (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) := by linarith
    exact (Real.exp_le_exp.mpr this).trans_lt
      ((Real.exp_lt_exp.mpr (by norm_num : (3 / 4 : ℝ) < 1)).trans
        (Real.exp_one_lt_d9.trans (by norm_num)))
  rw [colNormSup_witnessMatrix]
  calc betaSup 1 2 witnessBeta * 2 * Real.log (2 / 1) *
          Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) * (1 / 32 : ℝ)
      ≤ 1 * 2 * 1 * Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
          (1 / 32 : ℝ) := by
        gcongr
    _ < 1 * 2 * 1 * 3 * (1 / 32 : ℝ) := by gcongr
    _ < 1 := by norm_num

private lemma witness_expDelay_smallGain :
    rSup witnessDelay * (2 / 1 : ℝ) *
      Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
      colNormSup witnessMatrix < 1 := by
  have hr_sup := witnessDelay_bounds.2.2
  have hr_nn : 0 ≤ rSup witnessDelay := by
    rw [rSup_def]; exact Real.iSup_nonneg fun j ↦ (witnessDelay_bounds.1 j).le
  have hexp_lt : Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
      colNormSup witnessMatrix < 1 := witness_exp_bound_lt_one
  have hmul : rSup witnessDelay * (2 / 1 : ℝ) ≤ (3 / 4 : ℝ) := by linarith
  calc rSup witnessDelay * (2 / 1 : ℝ) *
          Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
          colNormSup witnessMatrix
      = (rSup witnessDelay * (2 / 1 : ℝ)) *
          (Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
            colNormSup witnessMatrix) := by ring
    _ ≤ (3 / 4 : ℝ) * 1 :=
        mul_le_mul hmul hexp_lt.le (mul_nonneg (Real.exp_nonneg _)
          (colNormSup_nonneg witnessMatrix witness_hasColumnL1Bound.2.1)) (by norm_num)
    _ < 1 := by norm_num

/-- Entrywise nonnegativity of `witnessMatrix`. -/
theorem witness_hasColumnL1Bound_nonneg (i j : ℕ) : 0 ≤ witnessMatrix i j :=
  (witness_hasColumnL1Bound.1 i j).le

private lemma witness_expRate_ne_zero (k : ℕ) : witnessExpRate k ≠ 0 :=
  (witnessExpRate_pos k).ne'

/-- Standing `DelayMeasureAssumptions` for the exponential delay kernel on `witnessDelay`. -/
theorem witnessExpEta :
    DelayMeasureAssumptions witnessDelay 1 2 (expDelayEta 1 2 witnessExpRate) :=
  delayMeasureAssumptions_expDelayEta 1 2 witnessDelay witness_expRate_ne_zero

/-- Positivity of the exponential Stieltjes family on `witnessDelay`. -/
theorem witnessExpEtaPos :
    IsPositiveStieltjesFamily (expDelayEta 1 2 witnessExpRate) witnessDelay :=
  isPositiveStieltjesFamily_expDelayEta 1 2 witnessDelay witness_expRate_ne_zero

/-- Boundedness of the total variations of the exponential Stieltjes family on `witnessDelay`. -/
theorem witnessExpVarBdd :
    BddAbove (Set.range fun j : ℕ ↦
      (eVariationOn (expDelayEta 1 2 witnessExpRate j) (Set.Icc (-(witnessDelay j)) 0)).toReal) :=
  (varSup_expDelayEta_le_rSup 1 2 (fun k ↦ (witnessDelay_bounds.1 k).le)
    witnessDelay_bounds.2.1 witnessExpRate_pos).1

/-- **Joint witness for Example 5.1 (`d\eta_j = \delta_{-r_j}`) on `J = ℕ`**:
both `gelfandRadius Λ < 1` and `IsExpLpISS` across all `p ∈ [1, ∞]` hold simultaneously on our
infinite strictly-coupled kinetic transport network. -/
theorem witness_example51_isExpLpISS :
    let hη := delayMeasureAssumptions_diracDelayEta 1 2 witnessDelay
    let hη_pos := isPositiveStieltjesFamily_diracDelayEta 1 2 witnessDelay
    let hvar := (varSup_diracDelayEta_le_one 1 2 witnessDelay).1
    let hcoeff := witness_kineticCoeffAssumptions.1
    let hβ_bdd := witness_kineticCoeffAssumptions.2.2.1
    let hM := witness_hasColumnL1Bound.2.1
    gelfandRadius
        (transmissionOp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
          witnessLength_bounds.1 witnessLength_bounds.2.2.2.1
          witnessDelay_bounds.1 witnessDelay_bounds.2.1
          hcoeff hβ_bdd hη hvar hM) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            hcoeff hβ_bdd hη hη_pos hvar hM witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            hcoeff hβ_bdd hη hη_pos hvar hM witness_hasColumnL1Bound_nonneg)
          (networkInputK 1 2 witnessMatrix hM) p := by
  intro hη hη_pos hvar hcoeff hβ_bdd hM
  exact example51_isExpLpISS (by norm_num) (by norm_num)
    witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
    witnessDelay_bounds.1 witnessDelay_bounds.2.1
    hcoeff hβ_bdd hM witness_hasColumnL1Bound_nonneg
    witness_kineticCoeffAssumptions.2.1 witness_dirac_smallGain

/-- **Joint witness for Example 5.2 (`d\eta_j = e^{\vartheta_j \theta}`) on `J = ℕ`**:
exponential $L^p$-ISS for all `p ∈ [1, ∞]` via `example52_isExpLpISS`. -/
theorem witness_example52_isExpLpISS :
    gelfandRadius
        (transmissionOp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
          witnessLength_bounds.1 witnessLength_bounds.2.2.2.1
          witnessDelay_bounds.1 witnessDelay_bounds.2.1
          witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
          witnessExpEta witnessExpVarBdd witness_hasColumnL1Bound.2.1) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkInputK 1 2 witnessMatrix witness_hasColumnL1Bound.2.1) p :=
  example52_isExpLpISS (by norm_num) (by norm_num)
    witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
    witnessDelay_bounds.1 witnessDelay_bounds.2.1
    witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
    witnessExpRate_pos witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg
    witness_kineticCoeffAssumptions.2.1 witness_kineticCoeffAssumptions.2.2.2.2
    witness_expDelay_smallGain

/-- Positivity of `witnessLength` across all edges. -/
theorem witnessLength_pos : ∀ j : ℕ, 0 < witnessLength j := witnessLength_bounds.1

/-- Strict positivity of `lInf witnessLength`. -/
theorem witnessLength_lInf_pos : 0 < lInf witnessLength := witnessLength_bounds.2.1

/-- Upper boundedness of `Set.range witnessLength`. -/
theorem witnessLength_bddAbove : BddAbove (Set.range witnessLength) :=
  witnessLength_bounds.2.2.2.1

/-- Positivity of `witnessDelay` across all edges. -/
theorem witnessDelay_pos : ∀ j : ℕ, 0 < witnessDelay j := witnessDelay_bounds.1

/-- Upper boundedness of `Set.range witnessDelay`. -/
theorem witnessDelay_bddAbove : BddAbove (Set.range witnessDelay) := witnessDelay_bounds.2.1

/-- Standing coefficient assumptions for the concrete `J = ℕ` witness. -/
theorem witnessCoeffAssumptions :
    KineticCoeffAssumptions witnessLength 1 2 witnessAbsorption witnessBeta :=
  witness_kineticCoeffAssumptions.1

/-- Uniform $L^\infty$ bound on the witness scattering kernels `witnessBeta`. -/
theorem witnessBeta_bddAbove :
    BddAbove (Set.range fun j : ℕ ↦
      (eLpNorm (witnessBeta j) ⊤ (velocityPairMeasure 1 2)).toReal) :=
  witness_kineticCoeffAssumptions.2.2.1

/-- Column-$\ell^1$ boundedness of `witnessMatrix`. -/
theorem witnessMatrix_hasColumnL1Bound : HasColumnL1Bound witnessMatrix :=
  witness_hasColumnL1Bound.2.1

/-- Row-sum $\ell^1$ boundedness of `witnessMatrix`. -/
theorem witnessMatrix_hasRowSumL1Bound : HasRowSumL1Bound witnessMatrix :=
  witness_hasRowSumL1Bound.1

private lemma witness_colNormSup_lt_exp_neg :
    colNormSup witnessMatrix <
      Real.exp (-(lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1)) := by
  have h1 := witness_exp_bound_lt_one
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

private lemma witness_rSup_lt_half : rSup witnessDelay < (1 / 2 : ℝ) := by
  linarith [witnessDelay_bounds.2.2]

/-- **Joint witness for Example 5.2 explicit Corollary 5.1 ISS estimates on `J = ℕ`**:
satisfies both small-gain inequalities of `example52_iss_estimate` and yields explicit uniform
exponential $L^p$/$L^\infty$ decay and disturbance gain bounds. -/
theorem witness_example52_iss_estimate :
    let C := max ((2 / 1 : ℝ) * varSup (expDelayEta 1 2 witnessExpRate) witnessDelay)
      (Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
        colNormSup witnessMatrix)
    C < 1 ∧
      ∃ N a : ℝ, 0 < N ∧ 0 < a ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace ℕ witnessLength 1 2)
            (φ₀ : HistorySpace ℕ witnessDelay 1 2)
            (u : Lp (JunctionSpace ℕ 1 2) p posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkMildState (by norm_num) (by norm_num)
              witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
              witnessDelay_bounds.1 witnessDelay_bounds.2.1
              witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
              witnessExpEta witnessExpEtaPos witnessExpVarBdd
              witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg
              p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (colNormSup witnessMatrix * (max (2 : ℝ) 1 / (1 - C))) * checkCp N a 1 p * ‖u‖) ∧
        (∀ (f₀ : EdgeSpace ℕ witnessLength 1 2)
            (φ₀ : HistorySpace ℕ witnessDelay 1 2)
            (u : Lp (JunctionSpace ℕ 1 2) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkEdgeSolution (by norm_num) (by norm_num)
              witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
              witnessDelay_bounds.1 witnessDelay_bounds.2.1
              witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
              witnessExpEta witnessExpEtaPos witnessExpVarBdd
              witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg
              ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (N * colNormSup witnessMatrix * max (2 : ℝ) 1 / (a * (1 - C))) * ‖u‖) :=
  example52_iss_estimate (by norm_num) (by norm_num) witnessLength_pos witnessLength_lInf_pos
    witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove witnessCoeffAssumptions
    witnessBeta_bddAbove witnessExpRate_pos witnessMatrix_hasColumnL1Bound
    witness_hasColumnL1Bound_nonneg witness_kineticCoeffAssumptions.2.1
    witness_kineticCoeffAssumptions.2.2.2.2 witness_colNormSup_lt_exp_neg witness_rSup_lt_half

/-- **Joint witness for well-posedness (`network_wellPosedness`), Theorem 5.1
(`network_isExpLpISS_iff`), and Corollary 5.1 (`network_iss_of_mass_conservation`) on `J = ℕ`**. -/
theorem witness_network_iss_of_mass_conservation (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let T := networkCoupledSemigroup (by norm_num) (by norm_num)
      witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
      witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta
      witnessExpEtaPos witnessExpVarBdd witnessMatrix_hasColumnL1Bound
      witness_hasColumnL1Bound_nonneg
    let B := networkBoundaryControlB (by norm_num) (by norm_num)
      witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
      witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta
      witnessExpEtaPos witnessExpVarBdd witnessMatrix_hasColumnL1Bound
      witness_hasColumnL1Bound_nonneg
    let K := networkInputK 1 2 witnessMatrix witnessMatrix_hasColumnL1Bound
    (∀ (f₀ : EdgeSpace ℕ witnessLength 1 2) (φ₀ : HistorySpace ℕ witnessDelay 1 2)
        {u : ℝ → JunctionSpace ℕ 1 2}, MemLpLoc p u →
      ∃ ζ : ℝ → NetworkStateSpace ℕ witnessLength witnessDelay 1 2,
        ContinuousOn ζ (Set.Ici 0) ∧
        ζ 0 = WithLp.toLp 1 (f₀, φ₀) ∧
        (∀ t : ℝ, 0 ≤ t → ExtrapolationSpace.embed T (ζ t) =
          mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t)) ∧
      (IsExpLpISS T B K p ↔
        gelfandRadius (transmissionOp (by norm_num) (by norm_num)
          witnessLength_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
          witnessCoeffAssumptions witnessBeta_bddAbove
          witnessExpEta witnessExpVarBdd witnessMatrix_hasColumnL1Bound) < 1) ∧
      IsExpLpISS T B K p := by
  let hw := network_wellPosedness (by norm_num) (by norm_num) witnessLength_pos
    witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
    witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta witnessExpEtaPos witnessExpVarBdd
    witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg p
  let hiss := network_isExpLpISS_iff (by norm_num) (by norm_num) witnessLength_pos
    witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
    witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta witnessExpEtaPos witnessExpVarBdd
    witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg p
  refine ⟨fun f₀ φ₀ u hu ↦ ?_, hiss, witness_example52_isExpLpISS.2 p⟩
  obtain ⟨ζ, hcont, h0, hemb, -⟩ := hw.1 f₀ φ₀ hu
  exact ⟨ζ, hcont, h0, hemb⟩

/-- **Joint witness for literal `V`-input Example 5.1 (`u ∈ L^p(ℝ₊; V)`) on `J = ℕ`**. -/
theorem witness_scalar_example51_isExpLpISS :
    let hη := delayMeasureAssumptions_diracDelayEta 1 2 witnessDelay
    let hη_pos := isPositiveStieltjesFamily_diracDelayEta 1 2 witnessDelay
    let hvar := (varSup_diracDelayEta_le_one 1 2 witnessDelay).1
    gelfandRadius
        (transmissionOp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
          witnessLength_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
          witnessCoeffAssumptions witnessBeta_bddAbove hη hvar
          witnessMatrix_hasColumnL1Bound) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
            witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
            hη hη_pos hvar witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
            witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
            hη hη_pos hvar witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg)
          (networkScalarInputK 1 2 witnessMatrix witnessMatrix_hasRowSumL1Bound) p := by
  intro hη hη_pos hvar
  exact example51_scalar_isExpLpISS (by norm_num) (by norm_num) witnessLength_pos
    witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
    witnessCoeffAssumptions witnessBeta_bddAbove witnessMatrix_hasColumnL1Bound
    witness_hasColumnL1Bound_nonneg witnessMatrix_hasRowSumL1Bound
    witness_kineticCoeffAssumptions.2.1 witness_dirac_smallGain

/-- **Joint witness for literal `V`-input Example 5.2 (`u ∈ L^p(ℝ₊; V)`) on `J = ℕ`**. -/
theorem witness_scalar_example52_isExpLpISS :
    gelfandRadius
        (transmissionOp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
          witnessLength_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
          witnessCoeffAssumptions witnessBeta_bddAbove
          witnessExpEta witnessExpVarBdd witnessMatrix_hasColumnL1Bound) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
            witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
            witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg)
          (networkScalarInputK 1 2 witnessMatrix witnessMatrix_hasRowSumL1Bound) p :=
  example52_scalar_isExpLpISS (by norm_num) (by norm_num) witnessLength_pos witnessLength_lInf_pos
    witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove witnessCoeffAssumptions
    witnessBeta_bddAbove witnessExpRate_pos witnessMatrix_hasColumnL1Bound
    witness_hasColumnL1Bound_nonneg witnessMatrix_hasRowSumL1Bound
    witness_kineticCoeffAssumptions.2.1 witness_kineticCoeffAssumptions.2.2.2.2
    witness_expDelay_smallGain

/-- **Joint witness for literal `V`-input Example 5.2 explicit ISS estimates on `J = ℕ`**. -/
theorem witness_scalar_example52_iss_estimate :
    let C := max ((2 / 1 : ℝ) * varSup (expDelayEta 1 2 witnessExpRate) witnessDelay)
      (Real.exp (lSup witnessLength * max |(0 : ℝ)| |(1 / 2 : ℝ)| / 1) *
        colNormSup witnessMatrix)
    C < 1 ∧
      ∃ N a : ℝ, 0 < N ∧ 0 < a ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace ℕ witnessLength 1 2)
            (φ₀ : HistorySpace ℕ witnessDelay 1 2)
            (u : Lp (VelocitySpace 1 2) p posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkScalarMildState (by norm_num) (by norm_num)
              witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
              witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
              witnessExpEta witnessExpEtaPos witnessExpVarBdd
              witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg
              witnessMatrix_hasRowSumL1Bound p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (rowSumL1Norm witnessMatrix * (max (2 : ℝ) 1 / (1 - C))) * checkCp N a 1 p *
                ‖u‖) ∧
        (∀ (f₀ : EdgeSpace ℕ witnessLength 1 2)
            (φ₀ : HistorySpace ℕ witnessDelay 1 2)
            (u : Lp (VelocitySpace 1 2) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkScalarEdgeSolution (by norm_num) (by norm_num)
              witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
              witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
              witnessExpEta witnessExpEtaPos witnessExpVarBdd
              witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg
              witnessMatrix_hasRowSumL1Bound ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (N * rowSumL1Norm witnessMatrix * max (2 : ℝ) 1 / (a * (1 - C))) * ‖u‖) :=
  example52_scalar_iss_estimate (by norm_num) (by norm_num) witnessLength_pos witnessLength_lInf_pos
    witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove witnessCoeffAssumptions
    witnessBeta_bddAbove witnessExpRate_pos witnessMatrix_hasColumnL1Bound
    witness_hasColumnL1Bound_nonneg witnessMatrix_hasRowSumL1Bound
    witness_kineticCoeffAssumptions.2.1 witness_kineticCoeffAssumptions.2.2.2.2
    witness_colNormSup_lt_exp_neg witness_rSup_lt_half

/-- **Joint witness for literal `V`-input well-posedness, Theorem 5.1, and Corollary 5.1**
on `J = ℕ`. -/
theorem witness_scalar_network_iss_of_mass_conservation (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let T := networkCoupledSemigroup (by norm_num) (by norm_num)
      witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
      witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
      witnessExpEta witnessExpEtaPos witnessExpVarBdd witnessMatrix_hasColumnL1Bound
      witness_hasColumnL1Bound_nonneg
    let B := networkBoundaryControlB (by norm_num) (by norm_num)
      witnessLength_pos witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos
      witnessDelay_bddAbove witnessCoeffAssumptions witnessBeta_bddAbove
      witnessExpEta witnessExpEtaPos witnessExpVarBdd witnessMatrix_hasColumnL1Bound
      witness_hasColumnL1Bound_nonneg
    let K := networkScalarInputK 1 2 witnessMatrix witnessMatrix_hasRowSumL1Bound
    (∀ (f₀ : EdgeSpace ℕ witnessLength 1 2) (φ₀ : HistorySpace ℕ witnessDelay 1 2)
        {u : ℝ → VelocitySpace 1 2}, MemLpLoc p u →
      ∃ ζ : ℝ → NetworkStateSpace ℕ witnessLength witnessDelay 1 2,
        ContinuousOn ζ (Set.Ici 0) ∧
        ζ 0 = WithLp.toLp 1 (f₀, φ₀) ∧
        (∀ t : ℝ, 0 ≤ t → ExtrapolationSpace.embed T (ζ t) =
          mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t)) ∧
      (IsExpLpISS T B K p ↔
        gelfandRadius (transmissionOp (by norm_num) (by norm_num)
          witnessLength_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
          witnessCoeffAssumptions witnessBeta_bddAbove
          witnessExpEta witnessExpVarBdd witnessMatrix_hasColumnL1Bound) < 1) ∧
      IsExpLpISS T B K p := by
  let hw := networkScalar_wellPosedness (by norm_num) (by norm_num) witnessLength_pos
    witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
    witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta witnessExpEtaPos witnessExpVarBdd
    witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg witnessMatrix_hasRowSumL1Bound p
  let hiss := networkScalar_isExpLpISS_iff (by norm_num) (by norm_num) witnessLength_pos
    witnessLength_lInf_pos witnessLength_bddAbove witnessDelay_pos witnessDelay_bddAbove
    witnessCoeffAssumptions witnessBeta_bddAbove witnessExpEta witnessExpEtaPos witnessExpVarBdd
    witnessMatrix_hasColumnL1Bound witness_hasColumnL1Bound_nonneg witnessMatrix_hasRowSumL1Bound p
  refine ⟨fun f₀ φ₀ u hu ↦ ?_, hiss, witness_scalar_example52_isExpLpISS.2 p⟩
  obtain ⟨ζ, hcont, h0, hemb, -⟩ := hw.1 f₀ φ₀ hu
  exact ⟨ζ, hcont, h0, hemb⟩

/-- Combined sanity summary confirming that both the abstract `BoundaryCouplingAssumptions`
half-line PDE witness (`AbstractInfiniteWitness.lean`) and the infinite kinetic transport network
witness (Theorem 5.1, Corollary 5.1, Examples 5.1 & 5.2, for both `JunctionSpace` and literal
`VelocitySpace` inputs) are simultaneously inhabited on genuinely infinite-dimensional (`J = ℕ`)
spaces under standard Lean axioms. -/
theorem abstractAndConcreteWitnesses_summary :
    ¬ FiniteDimensional ℝ HalfLineNetworkState ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS halfLineBoundaryCouplingAssumptions.coupledSemigroup
          halfLineBoundaryCouplingAssumptions.coupledBoundaryControlOp
          (ContinuousLinearMap.id ℝ HalfLineBoundary) p) ∧
      (∀ i j : ℕ, 0 < witnessMatrix i j) ∧
      colNormSup witnessMatrix = (1 / 32 : ℝ) ∧
      rowSumL1Norm witnessMatrix = (1 / 16 : ℝ) ∧
      colNormSup witnessMatrix <
        ‖networkScalarInputK 1 2 witnessMatrix witness_hasRowSumL1Bound.1‖ ∧
      gelfandRadius
        (transmissionOp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
          witnessLength_bounds.1 witnessLength_bounds.2.2.2.1
          witnessDelay_bounds.1 witnessDelay_bounds.2.1
          witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
          (delayMeasureAssumptions_diracDelayEta 1 2 witnessDelay)
          (varSup_diracDelayEta_le_one 1 2 witnessDelay).1
          witness_hasColumnL1Bound.2.1) < 1 ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkInputK 1 2 witnessMatrix witness_hasColumnL1Bound.2.1) p) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkBoundaryControlB (by norm_num) (by norm_num)
            witnessLength_bounds.1 witnessLength_bounds.2.1 witnessLength_bounds.2.2.2.1
            witnessDelay_bounds.1 witnessDelay_bounds.2.1
            witness_kineticCoeffAssumptions.1 witness_kineticCoeffAssumptions.2.2.1
            witnessExpEta witnessExpEtaPos witnessExpVarBdd
            witness_hasColumnL1Bound.2.1 witness_hasColumnL1Bound_nonneg)
          (networkScalarInputK 1 2 witnessMatrix witness_hasRowSumL1Bound.1) p) := by
  refine ⟨not_finiteDimensional_halfLineNetworkState, fun p _ ↦ halfLine_isExpLpISS p,
    witness_hasColumnL1Bound.1, colNormSup_witnessMatrix, rowSumL1Norm_witnessMatrix,
    colNormSup_witnessMatrix_lt_norm_networkScalarInputK, witness_example51_isExpLpISS.1,
    fun p _ ↦ witness_example52_isExpLpISS.2 p, fun p _ ↦ witness_scalar_example52_isExpLpISS.2 p⟩

end Papers.arxiv_2604_11031

end
