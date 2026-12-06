module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Bennouna, Amine Bennouna, Saurabh
   Amin, Asuman Ozdaglar, "Data Informativeness in Linear Optimization under Uncertainty",
   arXiv:2602.15365v1, https://arxiv.org/abs/2602.15365. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.Complementarity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2602_15365.ReachableSolutions
public import TauCeti.Probability.Distributions.Gaussian.Pi

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algorithms for Computing Task-Relevant Subspaces, Query Selection, and Optimal Decisions

This module formalizes the algorithmic components of Bennouna, Bennouna, Amin, and Ozdaglar
(`arXiv:2602.15365v1`), proved under standard Lean axioms:

1. **Conceptual Algorithm 1 and `\eqref{eq:alg_optimization_pb}`**:
   `orthogonal_starProjection_span_eq_zero_iff`, `norm_orthogonal_starProjection_span_ne_zero_iff`,
   `alg1_while_tfae`, `alg1_step_invariant`, `alg1_termination_sound`,
   `alg1_termination_basis_exists`.
2. **MILP complementary slackness linearization (Section 4.1)**:
   `mem_optimalSet_stdPolyhedron_iff_isPrimalOptimal`,
   `mem_optimalSet_stdPolyhedron_iff_complementary_slackness`, `compSlack_of_binary_linearization`,
   `compSlack_iff_exists_binary_linearization`, `IsMILPOptimal`,
   `mem_optimalSet_stdPolyhedron_of_isMILPOptimal`,
   `mem_optimalSet_stdPolyhedron_iff_exists_isMILPOptimal_of_bound`,
   `exists_pos_eps_optimalSet_iff_exists_isMILPOptimal`.
3. **Gaussian nullity, Theorem 4 & Algorithms 2/7/3 termination**: `stdGaussianPi`,
   `measure_stdGaussianPi_ker_eq_zero`, `measure_stdGaussianPi_inner_eq_zero`,
   `isLeast_and_isGreatest_reachableSols_extremePoints`, `exists_extremePoint_ne_of_optimalSet`,
   `exists_reachableSols_ne_zero_iff_sInf_or_sSup_ne_zero`,
   `exists_reachableSols_ne_zero_iff_milp_min_or_max_ne_zero`, `chooseOptimalStep`,
   `chooseOptimalStep_ne_none_iff_milp_min_or_max_ne_zero`, `runBasisAlg`, `runExtremeAlg`,
   `runBasisAlg_ae_terminates`, `alg2_chooseOptimalStep_ae_terminates`,
   `runExtremeAlg_ae_terminates`, `alg4_chooseOptimalStep_ae_terminates`,
   `alg4_extremePointsQuerySet_ae_isSufficient`.
4. **Algorithm 4 projection matrix & Algorithm 8 decision-making**:
   `projection_matrix_isUnit_and_toEuclideanLin_eq_starProjection`,
   `decisionMaking_minimizer_eq_inner`, `decisionMaking_optimalSet_eq_of_isSufficientTuple`,
   `decisionMaking_starProjection_eq`, `algDecisionMaking`, `algDecisionMaking_mem_optimalSet`.

## Source correspondence (`OR_arxiv-4.tex`)

- Algorithm 1 (`\label{alg:meta_alg_dir}`, `\eqref{eq:alg_optimization_pb}`, Sec. 4.1):
  `alg1_while_tfae`, `alg1_step_invariant`, `alg1_termination_sound`,
  `alg1_termination_basis_exists`.
- MILP linearization (Sec. 4.1): `mem_optimalSet_stdPolyhedron_iff_isPrimalOptimal`,
  `mem_optimalSet_stdPolyhedron_iff_complementary_slackness`, `compSlack_of_binary_linearization`,
  `compSlack_iff_exists_binary_linearization`, `IsMILPOptimal`,
  `exists_pos_eps_optimalSet_iff_exists_isMILPOptimal`.
- Algorithm 2 & Theorem 4 (`\label{alg:LP_case}`, Sec. 4.1, App. C.1): `stdGaussianPi`,
  `measure_stdGaussianPi_ker_eq_zero`, `measure_stdGaussianPi_inner_eq_zero`,
  `chooseOptimalStep_ne_none_iff_milp_min_or_max_ne_zero`, `runBasisAlg`,
  `runBasisAlg_ae_terminates`, `alg2_chooseOptimalStep_ae_terminates`.
- Algorithm 7 (`\label{alg:modified-algorithm}`, App. C.7) & Algorithm 3
  (`\label{alg: sufficient datatset for extreme points}`, Sec. 4.2.1, App. C.8):
  `runExtremeAlg`, `runExtremeAlg_ae_terminates`, `alg4_chooseOptimalStep_ae_terminates`,
  `alg4_extremePointsQuerySet_ae_isSufficient`.
- Algorithm 4 (`\label{algorithm space coverage problem vector space}`, Sec. 4.2.2):
  `projection_matrix_isUnit_and_toEuclideanLin_eq_starProjection`.
- Algorithm 8 (`\label{alg: decision-making}`, Sec. 2, App. G):
  `decisionMaking_minimizer_eq_inner`, `decisionMaking_optimalSet_eq_of_isSufficientTuple`,
  `algDecisionMaking`, `algDecisionMaking_mem_optimalSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15365

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

/-! ### 1. Conceptual Algorithm 1 and projection equivalence -/

section ConceptualAlgorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection onto `(Submodule.span ℝ D)ᗮ` vanishes iff the vector lies in
`Submodule.span ℝ D`. -/
theorem orthogonal_starProjection_span_eq_zero_iff (D : Set E) (v : E) :
    (Submodule.span ℝ D)ᗮ.starProjection v = 0 ↔ v ∈ Submodule.span ℝ D := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- The norm of `(Submodule.span ℝ D)ᗮ.starProjection v` is nonzero iff `v ∉ Submodule.span ℝ D`.
-/
theorem norm_orthogonal_starProjection_span_ne_zero_iff (D : Set E) (v : E) :
    ‖(Submodule.span ℝ D)ᗮ.starProjection v‖ ≠ 0 ↔ v ∉ Submodule.span ℝ D := by
  rw [ne_eq, norm_eq_zero, orthogonal_starProjection_span_eq_zero_iff]

/-- Equivalence between the nonzero-projection condition of `\eqref{eq:alg_optimization_pb}` and
existence of a non-spanned optimal solution difference. -/
theorem exists_optimalSet_norm_proj_ne_zero_iff_notMem_span (X C D : Set E) (x₀ : E) :
    (∃ c ∈ C, ∃ xStar ∈ optimalSet X c,
        ‖(Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀)‖ ≠ 0) ↔
      ∃ c ∈ C, ∃ xStar ∈ optimalSet X c, xStar - x₀ ∉ Submodule.span ℝ D := by
  simp only [norm_orthogonal_starProjection_span_ne_zero_iff]

omit [FiniteDimensional ℝ E] in
/-- Equivalence between the conceptual basis while-loop and
non-containment of `vectorSpan ℝ (reachableSols X C)` in `Submodule.span ℝ D`. -/
theorem exists_optimalSet_notMem_span_iff_not_le {X C : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ reachableSols X C) (D : Set E) :
    (∃ c ∈ C, ∃ xStar ∈ optimalSet X c, xStar - x₀ ∉ Submodule.span ℝ D) ↔
      ¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D := by
  rw [vectorSpan_eq_span_vsub_base hx₀, Submodule.span_le, Set.subset_def]
  push Not
  constructor
  · rintro ⟨c, hc, xStar, hxStar, hnot⟩
    exact ⟨xStar - x₀, ⟨xStar, mem_reachableSols_iff.mpr ⟨c, hc, hxStar⟩, rfl⟩, hnot⟩
  · rintro ⟨_, ⟨xStar, hxStar, rfl⟩, hnot⟩
    obtain ⟨c, hc, hopt⟩ := mem_reachableSols_iff.mp hxStar
    exact ⟨c, hc, xStar, hopt, hnot⟩

/-- Three-way equivalence between `\eqref{eq:alg_optimization_pb}`, the conceptual
while-loop condition, and failure of
`vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D`. -/
theorem alg1_while_tfae {X C : Set E} {x₀ : E} (hx₀ : x₀ ∈ reachableSols X C) (D : Set E) :
    List.TFAE
      [ ∃ c ∈ C, ∃ xStar ∈ optimalSet X c,
          ‖(Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀)‖ ≠ 0,
        ∃ c ∈ C, ∃ xStar ∈ optimalSet X c, xStar - x₀ ∉ Submodule.span ℝ D,
        ¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D ] := by
  tfae_have 1 ↔ 2 := exists_optimalSet_norm_proj_ne_zero_iff_notMem_span X C D x₀
  tfae_have 2 ↔ 3 := exists_optimalSet_notMem_span_iff_not_le hx₀ D
  tfae_finish

/-- Equivalence between `\eqref{eq:alg_optimization_pb}` having nonzero optimal value and
`¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D`. -/
theorem exists_optimalSet_norm_proj_ne_zero_iff_not_le {X C : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ reachableSols X C) (D : Set E) :
    (∃ c ∈ C, ∃ xStar ∈ optimalSet X c,
        ‖(Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀)‖ ≠ 0) ↔
      ¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D :=
  (exists_optimalSet_norm_proj_ne_zero_iff_notMem_span X C D x₀).trans
    (exists_optimalSet_notMem_span_iff_not_le hx₀ D)

/-- Termination criterion: every optimal solution difference
projects to zero iff `vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D`. -/
theorem forall_optimalSet_proj_eq_zero_iff_le {X C : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ reachableSols X C) (D : Set E) :
    (∀ c ∈ C, ∀ xStar ∈ optimalSet X c,
        (Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀) = 0) ↔
      vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ D := by
  have hiff := not_congr (exists_optimalSet_norm_proj_ne_zero_iff_not_le hx₀ D)
  push Not at hiff
  simpa only [norm_eq_zero] using hiff

/-- **Step invariant**: inserting `xStar - x₀ ∉ Submodule.span ℝ D`
preserves linear independence, increases `Module.finrank` of the span by `1`, and preserves
inclusion in `vectorSpan ℝ (reachableSols X C)`. -/
theorem alg1_step_invariant {X C : Set E} {x₀ : E} (hx₀ : x₀ ∈ reachableSols X C)
    {D : Set E} (hli : LinearIndepOn ℝ id D)
    (hsub : Submodule.span ℝ D ≤ vectorSpan ℝ (reachableSols X C))
    {c xStar : E} (hc : c ∈ C) (hxStar : xStar ∈ optimalSet X c)
    (hnot : xStar - x₀ ∉ Submodule.span ℝ D) :
    LinearIndepOn ℝ id (insert (xStar - x₀) D) ∧
      Module.finrank ℝ ↥(Submodule.span ℝ (insert (xStar - x₀) D)) =
        Module.finrank ℝ ↥(Submodule.span ℝ D) + 1 ∧
      Submodule.span ℝ (insert (xStar - x₀) D) ≤ vectorSpan ℝ (reachableSols X C) := by
  let v : E := xStar - x₀
  have hli' : LinearIndepOn ℝ id (insert v D) := hli.insert (by simpa using hnot)
  have hv_ne : v ≠ 0 := fun h0 ↦
    hnot (by simp [v, h0])
  have hinf_bot : Submodule.span ℝ D ⊓ (ℝ ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwD, hwv⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hwv
    by_cases hr : r = 0
    · simp [hr]
    · exact False.elim (hnot (by
        simpa [inv_smul_smul₀ hr] using (Submodule.span ℝ D).smul_mem r⁻¹ hwD))
  have hfin : Module.finrank ℝ ↥(Submodule.span ℝ (insert v D)) =
      Module.finrank ℝ ↥(Submodule.span ℝ D) + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ D) (ℝ ∙ v)
    rw [hinf_bot, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hsup
    rw [Submodule.span_insert, sup_comm]
    exact hsup
  have hsub' : Submodule.span ℝ (insert v D) ≤ vectorSpan ℝ (reachableSols X C) := by
    rw [Submodule.span_le, Set.insert_subset_iff]
    exact ⟨vsub_mem_vectorSpan ℝ (mem_reachableSols_iff.mpr ⟨c, hc, hxStar⟩) hx₀,
      Submodule.span_le.mp hsub⟩
  exact ⟨hli', hfin, hsub'⟩

/-- **Termination soundness**: when the invariants hold and every
optimal solution difference projects to `0` on `(Submodule.span ℝ D)ᗮ`, `D` is linearly
independent and spans `vectorSpan ℝ (reachableSols X C)`. -/
theorem alg1_termination_sound {X C : Set E} {x₀ : E} (hx₀ : x₀ ∈ reachableSols X C)
    {D : Set E} (hli : LinearIndepOn ℝ id D)
    (hsub : Submodule.span ℝ D ≤ vectorSpan ℝ (reachableSols X C))
    (hterm : ∀ c ∈ C, ∀ xStar ∈ optimalSet X c,
      (Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀) = 0) :
    LinearIndepOn ℝ id D ∧ Submodule.span ℝ D = vectorSpan ℝ (reachableSols X C) :=
  ⟨hli, le_antisymm hsub ((forall_optimalSet_proj_eq_zero_iff_le hx₀ D).mp hterm)⟩

/-- Upon termination of the conceptual basis algorithm, `D`
indexes a `Module.Basis` of `vectorSpan ℝ (reachableSols X C)`. -/
theorem alg1_termination_basis_exists {X C : Set E} {x₀ : E} (hx₀ : x₀ ∈ reachableSols X C)
    {D : Set E} (hli : LinearIndepOn ℝ id D)
    (hsub : Submodule.span ℝ D ≤ vectorSpan ℝ (reachableSols X C))
    (hterm : ∀ c ∈ C, ∀ xStar ∈ optimalSet X c,
      (Submodule.span ℝ D)ᗮ.starProjection (xStar - x₀) = 0) :
    ∃ b : Module.Basis D ℝ ↥(vectorSpan ℝ (reachableSols X C)), ∀ v : D, (b v : E) = v.1 := by
  have hspan : Submodule.span ℝ (Set.range (fun v : D ↦ id v.1)) =
      vectorSpan ℝ (reachableSols X C) := by
    simpa [Subtype.range_coe] using (alg1_termination_sound hx₀ hli hsub hterm).2
  let bas := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  refine ⟨bas, fun v ↦ congrArg Subtype.val (Module.Basis.span_apply hli v)⟩

end ConceptualAlgorithm1

/-! ### 2. MILP complementary slackness linearization (Section 4.1) -/

section MILPLinearization

private lemma inner_eq_dotProduct {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    ⟪c, x⟫_ℝ = c.ofLp ⬝ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct, mul_comm]

/-- Bridge between `optimalSet (stdPolyhedron A b) c` and `LinearProgramming.IsPrimalOptimal`. -/
theorem mem_optimalSet_stdPolyhedron_iff_isPrimalOptimal {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin d)} :
    x ∈ optimalSet (stdPolyhedron A b) c ↔
      LinearProgramming.IsPrimalOptimal A b c.ofLp x.ofLp := by
  rw [mem_optimalSet_iff, LinearProgramming.isPrimalOptimal_iff,
    mem_stdPolyhedron_iff_isPrimalFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa only [inner_eq_dotProduct] using
      h (WithLp.toLp 2 x') (mem_stdPolyhedron_iff_isPrimalFeasible.mpr hx')
  · simpa only [inner_eq_dotProduct] using h y.ofLp (mem_stdPolyhedron_iff_isPrimalFeasible.mp hy)

/-- Complementary slackness characterization of `optimalSet (stdPolyhedron A b) c` using strong LP
duality. -/
theorem mem_optimalSet_stdPolyhedron_iff_complementary_slackness {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {c x : EuclideanSpace ℝ (Fin d)} :
    x ∈ optimalSet (stdPolyhedron A b) c ↔
      LinearProgramming.IsPrimalFeasible A b x.ofLp ∧
        ∃ (lam : Fin m → ℝ) (s : Fin d → ℝ),
          (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧ ∀ i, x i * s i = 0 := by
  rw [mem_optimalSet_stdPolyhedron_iff_isPrimalOptimal]
  constructor
  · intro hopt
    have hx := hopt.isPrimalFeasible
    obtain ⟨lam, hlam, hgap⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hopt
    let s : Fin d → ℝ := LinearProgramming.dualSlack A c.ofLp lam
    have hcs := (LinearProgramming.complementary_slackness_iff hx hlam).mp hgap.symm
    exact ⟨hx, lam, s, fun i ↦ hlam.dualSlack_nonneg i,
      LinearProgramming.transpose_mulVec_add_dualSlack A c.ofLp lam,
      fun i ↦ (mul_comm _ _).trans (hcs i)⟩
  · rintro ⟨hx, lam, s, hs_nn, hdual_eq, hcs⟩
    have hs_eq : s = LinearProgramming.dualSlack A c.ofLp lam := by
      rw [LinearProgramming.dualSlack_def, eq_sub_of_add_eq' hdual_eq]
    have hlam := LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr
      fun i ↦ hs_eq ▸ hs_nn i
    have hgap := (LinearProgramming.complementary_slackness_iff hx hlam).mpr fun i ↦ by
      rw [← hs_eq, mul_comm]; exact hcs i
    exact LinearProgramming.isPrimalOptimal_iff_exists_isDualFeasible_eq.mpr ⟨hx, lam, hlam, hgap⟩

private lemma satisfiesComplBigM_inv_iff {ε xi si τi : ℝ} (hε : 0 < ε) :
    Optimization.SatisfiesComplBigM ε⁻¹ ε⁻¹ xi si τi ↔
      0 ≤ xi ∧ 0 ≤ si ∧ ε * xi ≤ τi ∧ τi ≤ 1 - ε * si := by
  rw [Optimization.satisfiesComplBigM_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [inv_mul_eq_div, le_div_iff₀' hε]
  · rw [inv_mul_eq_div, le_div_iff₀' hε, le_sub_iff_add_le, ← le_sub_iff_add_le']

/-- Unconditional soundness of the binary MILP linearization of complementary slackness via
`Optimization.SatisfiesComplBigM`: for any `ε > 0`, nonnegativity and `ε * xi ≤ τi ≤ 1 - ε * si`
with `τi ∈ {0, 1}` imply `xi * si = 0`. -/
theorem compSlack_of_binary_linearization {ε xi si τi : ℝ} (hε : 0 < ε) (hx : 0 ≤ xi)
    (hs : 0 ≤ si) (hτ : τi = 0 ∨ τi = 1) (hle₁ : ε * xi ≤ τi) (hle₂ : τi ≤ 1 - ε * si) :
    xi * si = 0 :=
  ((satisfiesComplBigM_inv_iff hε).mpr ⟨hx, hs, hle₁, hle₂⟩).mul_eq_zero hτ

/-- Bounded exactness of the binary MILP linearization of complementary slackness via
`Optimization.SatisfiesComplBigM`: when `xi ≤ ε⁻¹` and `si ≤ ε⁻¹`, `xi * si = 0` holds iff there
exists `τi ∈ {0, 1}` with `ε * xi ≤ τi ≤ 1 - ε * si`. -/
theorem compSlack_iff_exists_binary_linearization {ε xi si : ℝ} (hε : 0 < ε) (hx : 0 ≤ xi)
    (hs : 0 ≤ si) (hx_le : xi ≤ ε⁻¹) (hs_le : si ≤ ε⁻¹) :
    xi * si = 0 ↔ ∃ τi ∈ ({0, 1} : Set ℝ), ε * xi ≤ τi ∧ τi ≤ 1 - ε * si := by
  have hiff : ∀ τi : ℝ,
      (τi ∈ ({0, 1} : Set ℝ) ∧ ε * xi ≤ τi ∧ τi ≤ 1 - ε * si) ↔
        (Optimization.IsBinary τi ∧ Optimization.SatisfiesComplBigM ε⁻¹ ε⁻¹ xi si τi) := by
    intro τi
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, Optimization.isBinary_iff,
      satisfiesComplBigM_inv_iff hε]
    tauto
  simp_rw [hiff]
  exact ⟨fun huv ↦ (Optimization.exists_isBinary_satisfiesComplBigM_iff
      (inv_nonneg.mpr hε.le) (inv_nonneg.mpr hε.le)).mpr ⟨hx, hs, hx_le, hs_le, huv⟩,
    fun h ↦ ((Optimization.exists_isBinary_satisfiesComplBigM_iff
      (inv_nonneg.mpr hε.le) (inv_nonneg.mpr hε.le)).mp h).2.2.2.2⟩

/-- MILP constraints encoding optimality `x ∈ optimalSet (stdPolyhedron A b) c` via dual variable
`lam`, dual slack `s`, binary variable `τ`, and big-M tolerance `ε`. -/
def IsMILPOptimal {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) (s τ : Fin d → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible A b x.ofLp ∧
    (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧
    (∀ i, τ i ∈ ({0, 1} : Set ℝ)) ∧ ∀ i, ε * x i ≤ τ i ∧ τ i ≤ 1 - ε * s i

/-- Definitional unfolding of `IsMILPOptimal`. -/
theorem isMILPOptimal_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) (s τ : Fin d → ℝ) :
    IsMILPOptimal A b ε c x lam s τ =
      (LinearProgramming.IsPrimalFeasible A b x.ofLp ∧
        (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧
        (∀ i, τ i ∈ ({0, 1} : Set ℝ)) ∧ ∀ i, ε * x i ≤ τ i ∧ τ i ≤ 1 - ε * s i) := rfl

/-- Characterization of `IsMILPOptimal`. -/
@[simp, grind =]
theorem isMILPOptimal_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {ε : ℝ}
    {c x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} {s τ : Fin d → ℝ} :
    IsMILPOptimal A b ε c x lam s τ ↔
      LinearProgramming.IsPrimalFeasible A b x.ofLp ∧
        (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧
        (∀ i, τ i ∈ ({0, 1} : Set ℝ)) ∧ ∀ i, ε * x i ≤ τ i ∧ τ i ≤ 1 - ε * s i := Iff.rfl

/-- Equivalence between `IsMILPOptimal` and `Optimization.SatisfiesVecComplBigM` when `0 < ε`. -/
theorem isMILPOptimal_iff_satisfiesVecComplBigM {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε) {c x : EuclideanSpace ℝ (Fin d)}
    {lam : Fin m → ℝ} {s τ : Fin d → ℝ} :
    IsMILPOptimal A b ε c x lam s τ ↔
      LinearProgramming.IsPrimalFeasible A b x.ofLp ∧
        Aᵀ *ᵥ lam + s = c.ofLp ∧
        (∀ i, Optimization.IsBinary (τ i)) ∧
        Optimization.SatisfiesVecComplBigM (fun _ ↦ ε⁻¹) (fun _ ↦ ε⁻¹) x.ofLp s τ := by
  rw [isMILPOptimal_iff, Optimization.satisfiesVecComplBigM_iff]
  simp only [satisfiesComplBigM_inv_iff hε, Set.mem_insert_iff, Set.mem_singleton_iff,
    Optimization.isBinary_iff]
  constructor
  · rintro ⟨hx, hs, hdual, hτ, hlin⟩
    exact ⟨hx, hdual, hτ, fun i ↦ ⟨hx.nonneg i, hs i, (hlin i).1, (hlin i).2⟩⟩
  · rintro ⟨hx, hdual, hτ, hbig⟩
    exact ⟨hx, fun i ↦ (hbig i).2.1, hdual, hτ, fun i ↦ ⟨(hbig i).2.2.1, (hbig i).2.2.2⟩⟩

/-- Unconditional MILP soundness for `stdPolyhedron A b`: any feasible point of the linearized
MILP constraints with `ε > 0` belongs to `optimalSet (stdPolyhedron A b) c`. -/
theorem mem_optimalSet_stdPolyhedron_of_isMILPOptimal {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε)
    {c x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} {s τ : Fin d → ℝ}
    (hmilp : IsMILPOptimal A b ε c x lam s τ) :
    x ∈ optimalSet (stdPolyhedron A b) c := by
  rw [isMILPOptimal_iff] at hmilp
  rcases hmilp with ⟨hx, hs_nn, hdual, hτ, hlin⟩
  rw [mem_optimalSet_stdPolyhedron_iff_complementary_slackness]
  exact ⟨hx, lam, s, hs_nn, hdual, fun i ↦ compSlack_of_binary_linearization hε
    (hx.nonneg i) (hs_nn i) (by simpa using hτ i) (hlin i).1 (hlin i).2⟩

/-- Bounded MILP equivalence for `stdPolyhedron A b` under coordinate bounds `ε⁻¹` on `x` and
optimal dual slacks `s`. -/
theorem mem_optimalSet_stdPolyhedron_iff_exists_isMILPOptimal_of_bound {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε)
    {c x : EuclideanSpace ℝ (Fin d)}
    (hx_bdd : x ∈ optimalSet (stdPolyhedron A b) c →
      ∃ (lam : Fin m → ℝ) (s : Fin d → ℝ),
        (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧ (∀ i, x i * s i = 0) ∧
          ∀ i, x i ≤ ε⁻¹ ∧ s i ≤ ε⁻¹) :
    x ∈ optimalSet (stdPolyhedron A b) c ↔
      ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ := by
  refine ⟨fun hx_opt ↦ ?_, fun ⟨lam, s, τ, hmilp⟩ ↦
    mem_optimalSet_stdPolyhedron_of_isMILPOptimal hε hmilp⟩
  obtain ⟨lam, s, hs_nn, hdual, hcs, hle⟩ := hx_bdd hx_opt
  have hx_feas := mem_stdPolyhedron_iff_isPrimalFeasible.mp (optimalSet_subset _ _ hx_opt)
  have hτ_ex : ∀ i : Fin d, ∃ τi ∈ ({0, 1} : Set ℝ), ε * x i ≤ τi ∧ τi ≤ 1 - ε * s i :=
    fun i ↦ (compSlack_iff_exists_binary_linearization hε (hx_feas.nonneg i) (hs_nn i)
      (hle i).1 (hle i).2).mp (hcs i)
  choose τ hτ_mem hτ_lin using hτ_ex
  exact ⟨lam, s, τ, isMILPOptimal_iff.mpr ⟨hx_feas, hs_nn, hdual, hτ_mem, hτ_lin⟩⟩

private lemma conic_caratheodory_indexed {ι : Type*} {d : ℕ}
    (v : ι → (Fin d → ℝ)) {G : Finset ι} {c : Fin d → ℝ}
    (hc : ∃ w : ι → ℝ, (∀ g ∈ G, 0 ≤ w g) ∧ c = ∑ g ∈ G, w g • v g) :
    ∃ B ⊆ G, LinearIndepOn ℝ v (B : Set ι) ∧
      ∃ w : ι → ℝ, (∀ g ∈ B, 0 ≤ w g) ∧ c = ∑ g ∈ B, w g • v g := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset ι, S ⊆ G → S.card = n →
      (∃ w : ι → ℝ, (∀ g ∈ S, 0 ≤ w g) ∧ c = ∑ g ∈ S, w g • v g) →
      ∃ B ⊆ G, LinearIndepOn ℝ v (B : Set ι) ∧
        ∃ w : ι → ℝ, (∀ g ∈ B, 0 ≤ w g) ∧ c = ∑ g ∈ B, w g • v g from
    h G.card G Finset.Subset.rfl rfl hc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hSG hcard ⟨w, hw_nn, hsum⟩
    by_cases hli : LinearIndepOn ℝ v (S : Set ι)
    · exact ⟨S, hSG, hli, w, hw_nn, hsum⟩
    · rw [linearIndepOn_iff'] at hli; push Not at hli
      obtain ⟨T, a, hTS, hsum_a, g₀, hg₀T, ha₀⟩ := hli
      let a' : ι → ℝ := if 0 < a g₀ then a else -a
      have ha'_pos : 0 < a' g₀ := by
        dsimp [a']; split_ifs with h
        · exact h
        · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) ha₀)
      have hsum_a' : ∑ g ∈ T, a' g • v g = 0 := by
        dsimp [a']; split_ifs
        · exact hsum_a
        · simp [neg_smul, Finset.sum_neg_distrib, hsum_a]
      let P : Finset ι := T.filter (fun g ↦ 0 < a' g)
      have hPne : P.Nonempty := ⟨g₀, Finset.mem_filter.mpr ⟨hg₀T, ha'_pos⟩⟩
      obtain ⟨r, hr_mem, hr_min⟩ :=
        (P.image (fun g ↦ w g / a' g)).exists_min_image id (hPne.image _)
      obtain ⟨g_min, hg_minP, hrg_min⟩ := Finset.mem_image.mp hr_mem
      have hg_minT : g_min ∈ T := (Finset.mem_filter.mp hg_minP).1
      have hg_minS : g_min ∈ S := hTS hg_minT
      have ha_min_pos : 0 < a' g_min := (Finset.mem_filter.mp hg_minP).2
      have hr_nn : 0 ≤ r := hrg_min ▸ div_nonneg (hw_nn g_min hg_minS) ha_min_pos.le
      let w' : ι → ℝ := fun g ↦ if g ∈ T then w g - r * a' g else w g
      have hw'_zero : w' g_min = 0 := by
        dsimp [w']; split_ifs
        rw [← hrg_min, div_mul_cancel₀ _ ha_min_pos.ne', sub_self]
      have hw'_nn : ∀ g ∈ S.erase g_min, 0 ≤ w' g := fun g hg ↦ by
        have hgS := Finset.erase_subset _ _ hg
        dsimp [w']; split_ifs with hgT
        · by_cases hpos : 0 < a' g
          · have hle : r ≤ w g / a' g := hr_min (w g / a' g)
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hgT, hpos⟩))
            linarith [(le_div_iff₀ hpos).mp hle]
          · linarith [mul_nonpos_of_nonneg_of_nonpos hr_nn (not_lt.mp hpos), hw_nn g hgS]
        · exact hw_nn g hgS
      have hsum' : c = ∑ g ∈ S.erase g_min, w' g • v g := by
        have hT_sub : ∑ g ∈ T, (r * a' g) • v g = 0 := by
          have : ∑ g ∈ T, (r * a' g) • v g = r • ∑ g ∈ T, a' g • v g := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun g _ ↦ (smul_smul r (a' g) (v g)).symm
          rw [this, hsum_a', smul_zero]
        have hT_S : ∑ g ∈ S, (if g ∈ T then (r * a' g) • v g else 0) =
            ∑ g ∈ T, (r * a' g) • v g := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by
            ext g; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hg ↦ hTS hg)
            (fun _ _ ↦ rfl)
        have hS_eq : ∑ g ∈ S, w' g • v g = ∑ g ∈ S, w g • v g := by
          have hw_sub : ∑ g ∈ S, w' g • v g =
              ∑ g ∈ S, (w g • v g - if g ∈ T then (r * a' g) • v g else 0) :=
            Finset.sum_congr rfl fun g _ ↦ by dsimp [w']; split_ifs <;> simp [sub_smul]
          rw [hw_sub, Finset.sum_sub_distrib, hT_S, hT_sub, sub_zero]
        rw [hsum, ← hS_eq, ← Finset.add_sum_erase S (fun g ↦ w' g • v g) hg_minS, hw'_zero,
          zero_smul, zero_add]
      exact ih (S.erase g_min).card (hcard ▸ Finset.card_erase_lt_of_mem hg_minS)
        (S.erase g_min) ((Finset.erase_subset _ _).trans hSG) rfl ⟨w', hw'_nn, hsum'⟩

private lemma bounded_dual_slack_of_matrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c x : EuclideanSpace ℝ (Fin d)),
      (∃ (lam : Fin m → ℝ) (s : Fin d → ℝ),
        (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧ ∀ i, x i * s i = 0) →
      ∃ (lam : Fin m → ℝ) (s : Fin d → ℝ),
        (∀ i, 0 ≤ s i) ∧ Aᵀ *ᵥ lam + s = c.ofLp ∧ (∀ i, x i * s i = 0) ∧
          ∀ i, s i ≤ K * ‖c.ofLp‖ := by
  classical
  let ι := Fin d ⊕ Fin m ⊕ Fin m
  let v : ι → (Fin d → ℝ) := Sum.elim (fun j ↦ Pi.single j (1 : ℝ))
    (Sum.elim (fun i k ↦ A i k) (fun i k ↦ -A i k))
  let boundFor (B : Finset ι) : ℝ :=
    if h : LinearIndepOn ℝ v (B : Set ι) then
      let bas := Module.Basis.span (h : LinearIndependent ℝ (fun g : B ↦ v g.1))
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).toLinearMap.comp
        bas.repr.toLinearMap).toContinuousLinearMap.bound.choose
    else 1
  let K : ℝ := 1 + ∑ B : Finset ι, boundFor B
  have hbound_pos : ∀ B : Finset ι, 0 < boundFor B := fun B ↦ by
    dsimp [boundFor]; split_ifs with h
    · exact ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).toLinearMap.comp
        (Module.Basis.span (h : LinearIndependent ℝ (fun g : B ↦ v g.1))).repr.toLinearMap
        ).toContinuousLinearMap.bound.choose_spec.1
    · exact zero_lt_one
  have hK_pos : 0 < K :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun B _ ↦ (hbound_pos B).le)
  refine ⟨K, hK_pos, fun c x ⟨lam₀, s₀, hs₀_nn, hdual, hcs⟩ ↦ ?_⟩
  let G : Finset ι := Finset.univ.filter fun g ↦
    match g with | .inl j => x j = 0 | .inr _ => True
  let w₀ : ι → ℝ := fun g ↦ match g with
    | .inl j => s₀ j | .inr (.inl i) => max (lam₀ i) 0 | .inr (.inr i) => max (-lam₀ i) 0
  have hw₀_nn : ∀ g ∈ G, 0 ≤ w₀ g := fun g _ ↦ by
    rcases g with j | (i | i) <;> simp [w₀, hs₀_nn]
  have hsum_c : c.ofLp = ∑ g ∈ G, w₀ g • v g := by
    ext k
    rw [Finset.sum_apply, ← Finset.univ_inter G, ← Finset.sum_ite_mem,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ j : Fin d, if Sum.inl j ∈ G then (w₀ (.inl j) • v (.inl j)) k else 0) = s₀ k := by
      by_cases hxk : x k = 0
      · rw [Finset.sum_eq_single k]
        · simp [G, w₀, v, hxk]
        · intro j _ hj; simp [G, v, hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [(mul_eq_zero.mp (hcs k)).resolve_left hxk]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp [G, hxk]
        · simp [v, Ne.symm hjk]
    have h2 : (∑ i : Fin m, if Sum.inr (.inl i) ∈ G then (w₀ (.inr (.inl i)) • v (.inr (.inl i))) k
        else 0) + (∑ i : Fin m, if Sum.inr (.inr i) ∈ G then
        (w₀ (.inr (.inr i)) • v (.inr (.inr i))) k else 0) = (Aᵀ *ᵥ lam₀) k := by
      rw [← Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, w₀, v,
        Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
      rcases le_total (lam₀ i) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
    rw [h1, h2, ← congrFun hdual k, Pi.add_apply, add_comm]
  obtain ⟨B, hBG, hBli, w, hw_nn, hsum_B⟩ := conic_caratheodory_indexed v ⟨w₀, hw₀_nn, hsum_c⟩
  let s : Fin d → ℝ := fun j ↦ if Sum.inl j ∈ B then w (.inl j) else 0
  let lam : Fin m → ℝ := fun i ↦
    (if Sum.inr (.inl i) ∈ B then w (.inr (.inl i)) else 0) -
      (if Sum.inr (.inr i) ∈ B then w (.inr (.inr i)) else 0)
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by
    dsimp [s]; split_ifs with h
    · exact hw_nn _ h
    · exact le_rfl
  have hcs_new : ∀ j, x j * s j = 0 := fun j ↦ by
    dsimp [s]; split_ifs with h
    · have hjG := hBG h
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hjG; rw [hjG, zero_mul]
    · rw [mul_zero]
  have hdual_new : Aᵀ *ᵥ lam + s = c.ofLp := by
    ext k
    rw [hsum_B, Finset.sum_apply, ← Finset.univ_inter B, ← Finset.sum_ite_mem,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ j : Fin d, if Sum.inl j ∈ B then (w (.inl j) • v (.inl j)) k else 0) = s k := by
      rw [Finset.sum_eq_single k]
      · dsimp [s, v]; split_ifs <;> simp
      · intro j _ hj; dsimp [v]; split_ifs <;> simp [hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ i : Fin m, if Sum.inr (.inl i) ∈ B then (w (.inr (.inl i)) • v (.inr (.inl i))) k
        else 0) + (∑ i : Fin m, if Sum.inr (.inr i) ∈ B then
        (w (.inr (.inr i)) • v (.inr (.inr i))) k else 0) = (Aᵀ *ᵥ lam) k := by
      rw [← Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [lam, v]; split_ifs <;> simp <;> ring
    rw [h1, h2, Pi.add_apply, add_comm]
  have hs_le : ∀ j, s j ≤ K * ‖c.ofLp‖ := fun j ↦ by
    dsimp [s]; split_ifs with h
    · let bas := Module.Basis.span (hBli : LinearIndependent ℝ (fun g : B ↦ v g.1))
      let φ : Submodule.span ℝ (Set.range (fun g : B ↦ v g.1)) →ₗ[ℝ] (B → ℝ) :=
        (Finsupp.linearEquivFunOnFinite ℝ ℝ B).toLinearMap.comp bas.repr.toLinearMap
      have hbound_le : ∀ y, ‖φ.toContinuousLinearMap y‖ ≤ boundFor B * ‖(y : Fin d → ℝ)‖ := by
        simpa [boundFor, hBli] using φ.toContinuousLinearMap.bound.choose_spec.2
      have hc_mem : c.ofLp ∈ Submodule.span ℝ (Set.range (fun g : B ↦ v g.1)) := by
        rw [hsum_B]
        exact Submodule.sum_mem _ fun g hg ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)
      have hc_eq : (⟨c.ofLp, hc_mem⟩ : Submodule.span ℝ (Set.range (fun g : B ↦ v g.1))) =
          ∑ g : B, w g.1 • bas g := by
        apply Subtype.ext
        calc (⟨c.ofLp, hc_mem⟩ : Submodule.span ℝ (Set.range (fun g : B ↦ v g.1))).1
            = ∑ g ∈ B, w g • v g := hsum_B
          _ = ∑ g : B, w g.1 • v g.1 := by
            rw [← Finset.sum_attach (s := B), ← Finset.univ_eq_attach]
          _ = (∑ g : B, w g.1 • bas g : Submodule.span ℝ _).1 := by
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun g _ ↦ congrArg (w g.1 • ·) ?_
            exact (congrArg Subtype.val (Module.Basis.span_apply hBli g)).symm
      have hrepr : φ ⟨c.ofLp, hc_mem⟩ ⟨.inl j, h⟩ = w (.inl j) := by
        rw [hc_eq, map_sum, Finset.sum_apply, Finset.sum_eq_single ⟨.inl j, h⟩]
        · simp [φ, bas.repr_self]
        · intro g _ hg; simp [φ, bas.repr_self, Pi.single_eq_of_ne hg.symm]
        · intro hg; exact absurd (Finset.mem_univ _) hg
      have hle1 : |w (.inl j)| ≤ ‖φ.toContinuousLinearMap ⟨c.ofLp, hc_mem⟩‖ := by
        rw [← hrepr]; exact norm_le_pi_norm (φ ⟨c.ofLp, hc_mem⟩) ⟨.inl j, h⟩
      have hleK : boundFor B ≤ K := by
        have := Finset.single_le_sum (fun B' _ ↦ (hbound_pos B').le) (Finset.mem_univ B)
        dsimp [K]; linarith
      calc w (.inl j) ≤ |w (.inl j)| := le_abs_self _
        _ ≤ boundFor B * ‖c.ofLp‖ := hle1.trans (hbound_le ⟨c.ofLp, hc_mem⟩)
        _ ≤ K * ‖c.ofLp‖ := mul_le_mul_of_nonneg_right hleK (norm_nonneg _)
    · exact mul_nonneg hK_pos.le (norm_nonneg _)
  exact ⟨lam, s, hs_nn, hdual_new, hcs_new, hs_le⟩

/-- **Full uniform MILP feasibility equivalence**: when both `stdPolyhedron A b` and `C` are
bounded, there exists `ε > 0` such that for every `c ∈ C` and `x`, `x ∈ optimalSet X c` iff
`(x, lam, s, τ)` is feasible for the linearized MILP constraints. -/
theorem exists_pos_eps_optimalSet_iff_exists_isMILPOptimal {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hbddX : Bornology.IsBounded (stdPolyhedron A b)) (hbddC : Bornology.IsBounded C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ C, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ optimalSet (stdPolyhedron A b) c ↔
        ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ := by
  obtain ⟨Rx, hRx⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin d))).mp hbddX
  obtain ⟨Rc, hRc⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin d))).mp hbddC
  obtain ⟨K, hK_pos, hK⟩ := bounded_dual_slack_of_matrix A
  let M : ℝ := max 1 (max Rx (K * max Rc 0))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun c hc x ↦
    mem_optimalSet_stdPolyhedron_iff_exists_isMILPOptimal_of_bound (inv_pos.mpr hM_pos)
      fun hx_opt ↦ ?_⟩
  obtain ⟨_, lam₀, s₀, hs₀_nn, hdual₀, hcs₀⟩ :=
    mem_optimalSet_stdPolyhedron_iff_complementary_slackness.mp hx_opt
  obtain ⟨lam, s, hs_nn, hdual, hcs, hs_le⟩ := hK c x ⟨lam₀, s₀, hs₀_nn, hdual₀, hcs₀⟩
  have hnormc : ‖c.ofLp‖ ≤ max Rc 0 :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr (PiLp.norm_apply_le c)).trans
      ((by simpa [dist_zero_right] using hRc hc : ‖c‖ ≤ Rc).trans (le_max_left Rc 0))
  refine ⟨lam, s, hs_nn, hdual, hcs, fun i ↦ ?_⟩
  rw [inv_inv]
  refine ⟨(le_abs_self _).trans ((PiLp.norm_apply_le x i |>.trans
    (by simpa [dist_zero_right] using hRx (optimalSet_subset _ _ hx_opt))).trans
    ((le_max_left _ _).trans (le_max_right _ _))),
    (hs_le i).trans ((mul_le_mul_of_nonneg_left hnormc hK_pos.le).trans
      ((le_max_right Rx _).trans (le_max_right 1 _)))⟩

end MILPLinearization

/-! ### 3. Gaussian nullity and probability-1 termination of Algorithms 2 and 7 -/

section RandomizedTermination

/-- Standard `d`-dimensional Gaussian product measure on `Fin d → ℝ`. -/
noncomputable def stdGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianPi`. -/
theorem stdGaussianPi_def (d : ℕ) :
    stdGaussianPi d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureStdGaussianPi (d : ℕ) :
    IsProbabilityMeasure (stdGaussianPi d) := by
  rw [stdGaussianPi_def]; infer_instance

/-- Any proper subspace `W ≠ ⊤` of `EuclideanSpace ℝ (Fin d)` has `stdGaussianPi d`-measure `0`. -/
theorem measure_stdGaussianPi_ker_eq_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : W ≠ ⊤) :
    stdGaussianPi d {α | WithLp.toLp 2 α ∈ W} = 0 := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let W' : Submodule ℝ (Fin d → ℝ) := W.comap e.toLinearMap
  have hW' : W' ≠ ⊤ := by
    intro htop; apply hW; rw [eq_top_iff]; intro x _
    simpa [W', e] using (htop ▸ Submodule.mem_top : e.symm x ∈ W')
  have hvol : (volume : Measure (Fin d → ℝ)) (W' : Set (Fin d → ℝ)) = 0 :=
    Measure.addHaar_submodule volume W' hW'
  have hac : stdGaussianPi d ≪ (volume : Measure (Fin d → ℝ)) := by
    rw [stdGaussianPi_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity, ← volume_pi]
    exact withDensity_absolutelyContinuous _ _
  exact hac hvol

/-- For any nonzero vector `v : EuclideanSpace ℝ (Fin d)`, the hyperplane
`{α | ⟪WithLp.toLp 2 α, v⟫_ℝ = 0}` has `stdGaussianPi d`-measure `0`. -/
theorem measure_stdGaussianPi_inner_eq_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    stdGaussianPi d {α | ⟪WithLp.toLp 2 α, v⟫_ℝ = 0} = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hW : W ≠ ⊤ := fun htop ↦ by
    have hvW : v ∈ W := htop ▸ Submodule.mem_top
    change ⟪v, v⟫_ℝ = 0 at hvW
    rw [inner_self_eq_zero] at hvW
    exact hv hvW
  have heq : {α : Fin d → ℝ | ⟪WithLp.toLp 2 α, v⟫_ℝ = 0} =
      {α : Fin d → ℝ | WithLp.toLp 2 α ∈ W} := by
    ext α; simp [W, real_inner_comm]
  rw [heq]
  exact measure_stdGaussianPi_ker_eq_zero W hW

section ExtremePointAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any convex polytope `X` and nonempty `C`, `reachableSols X C ∩ X.extremePoints ℝ` is
finite and nonempty, and its convex hull contains `reachableSols X C`. -/
theorem reachableSols_subset_convexHull_extremePoints {X C : Set E}
    (hX : Convex.IsPolytope X) (hXne : X.Nonempty) (hCne : C.Nonempty) :
    (reachableSols X C ∩ X.extremePoints ℝ).Finite ∧
      (reachableSols X C ∩ X.extremePoints ℝ).Nonempty ∧
      reachableSols X C ⊆ convexHull ℝ (reachableSols X C ∩ X.extremePoints ℝ) := by
  refine ⟨hX.extremePoints_finite.subset inter_subset_right, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hcC⟩ := hCne
    obtain ⟨y, hy⟩ := optimalSet_nonempty hX.isCompact hXne c
    have hconv := optimalSet_eq_convexHull_extremePoints hX c
    by_contra hempty
    have hemp_c : X.extremePoints ℝ ∩ optimalSet X c = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hz_ext hz_opt ↦ hempty ⟨z, mem_reachableSols_iff.mpr ⟨c, hcC, hz_opt⟩, hz_ext⟩
    rw [hemp_c, convexHull_empty] at hconv
    exact Set.notMem_empty y (hconv ▸ hy)
  · obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
    rw [optimalSet_eq_convexHull_extremePoints hX c] at hx_opt
    refine convexHull_mono (fun z hz ↦ ?_) hx_opt
    exact ⟨mem_reachableSols_iff.mpr ⟨c, hcC, hz.2⟩, hz.1⟩

/-- Any linear functional attains both its minimum and maximum over `reachableSols X C` at extreme
points in `reachableSols X C ∩ X.extremePoints ℝ`. -/
theorem isLeast_and_isGreatest_reachableSols_extremePoints {X C : Set E}
    (hX : Convex.IsPolytope X) (hXne : X.Nonempty) (hCne : C.Nonempty) (f : E →ₗ[ℝ] ℝ) :
    ∃ x_min ∈ reachableSols X C ∩ X.extremePoints ℝ,
      ∃ x_max ∈ reachableSols X C ∩ X.extremePoints ℝ,
        IsLeast (f '' reachableSols X C) (f x_min) ∧
        IsGreatest (f '' reachableSols X C) (f x_max) := by
  classical
  obtain ⟨hfin, hne, hsub⟩ := reachableSols_subset_convexHull_extremePoints hX hXne hCne
  let S : Finset E := hfin.toFinset
  have hSne : S.Nonempty := Finset.coe_nonempty.mp (by rw [hfin.coe_toFinset]; exact hne)
  obtain ⟨x_min, hx_minS, hmin⟩ := S.exists_min_image f hSne
  obtain ⟨x_max, hx_maxS, hmax⟩ := S.exists_max_image f hSne
  refine ⟨x_min, hfin.mem_toFinset.mp hx_minS, x_max, hfin.mem_toFinset.mp hx_maxS,
    ⟨⟨x_min, (hfin.mem_toFinset.mp hx_minS).1, rfl⟩, ?_⟩,
    ⟨⟨x_max, (hfin.mem_toFinset.mp hx_maxS).1, rfl⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact convexHull_min (fun z hz ↦ hmin z (hfin.mem_toFinset.mpr hz))
      ((convex_Ici (f x_min)).linear_preimage f) (hsub hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact convexHull_min (fun z hz ↦ hmax z (hfin.mem_toFinset.mpr hz))
      ((convex_Iic (f x_max)).linear_preimage f) (hsub hy)

/-- If a linear functional `f` takes a value different from `f x₀` at some point of
`optimalSet X c`, it also takes a value different from `f x₀` at some extreme point in
`X.extremePoints ℝ ∩ optimalSet X c` (simplex step of `\label{alg:modified-algorithm}`). -/
theorem exists_extremePoint_ne_of_optimalSet {X : Set E} (hX : Convex.IsPolytope X)
    {c x x₀ : E} (f : E →ₗ[ℝ] ℝ) (hx : x ∈ optimalSet X c) (hne : f x ≠ f x₀) :
    ∃ xStar ∈ X.extremePoints ℝ ∩ optimalSet X c, f xStar ≠ f x₀ := by
  by_contra hall; push Not at hall
  have hx_mem : x ∈ convexHull ℝ (X.extremePoints ℝ ∩ optimalSet X c) :=
    (optimalSet_eq_convexHull_extremePoints hX c) ▸ hx
  exact hne (convexHull_min (fun z hz ↦ hall z hz)
    ((convex_singleton (f x₀)).linear_preimage f) hx_mem)

end ExtremePointAttainment

section BasisAlgorithms

/-- Linearized projection objective
`⟪WithLp.toLp 2 α, (span ℝ D.toFinset)ᗮ.starProjection (x₀ - x)⟫_ℝ` used in the randomized
basis and extreme-point algorithms. -/
noncomputable def basisStepObj {d : ℕ} (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪WithLp.toLp 2 α, (Submodule.span ℝ (D.toFinset : Set _))ᗮ.starProjection (x₀ - x)⟫_ℝ

/-- Definitional unfolding of `basisStepObj`. -/
theorem basisStepObj_def {d : ℕ} (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    basisStepObj D x₀ α x =
      ⟪WithLp.toLp 2 α, (Submodule.span ℝ (D.toFinset : Set _))ᗮ.starProjection (x₀ - x)⟫_ℝ :=
  rfl

private noncomputable def basisStepLin {d : ℕ} (D : List (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 α)).toLinearMap.comp
    (Submodule.span ℝ (D.toFinset : Set _))ᗮ.starProjection.toLinearMap

private lemma basisStepObj_eq_sub {d : ℕ} (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    basisStepObj D x₀ α x = basisStepLin D α x₀ - basisStepLin D α x := by
  rw [basisStepObj_def]
  change (innerSL ℝ (WithLp.toLp 2 α))
    ((Submodule.span ℝ (D.toFinset : Set _))ᗮ.starProjection (x₀ - x)) = _
  rw [map_sub, map_sub]; rfl

private lemma basisStepObj_isLeast_and_isGreatest {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCne : C.Nonempty) (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    ∃ x_lo ∈ reachableSols X C ∩ X.extremePoints ℝ,
      ∃ x_hi ∈ reachableSols X C ∩ X.extremePoints ℝ,
        IsLeast (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x_lo) ∧
        IsGreatest (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x_hi) := by
  obtain ⟨x_min, hx_min, x_max, hx_max, hmin_lin, hmax_lin⟩ :=
    isLeast_and_isGreatest_reachableSols_extremePoints hX hXne hCne (basisStepLin D α)
  refine ⟨x_max, hx_max, x_min, hx_min,
    ⟨⟨x_max, hx_max.1, rfl⟩, fun _ ⟨y, hy, hy_eq⟩ ↦ ?_⟩,
    ⟨⟨x_min, hx_min.1, rfl⟩, fun _ ⟨y, hy, hy_eq⟩ ↦ ?_⟩⟩
  · rw [← hy_eq, basisStepObj_eq_sub, basisStepObj_eq_sub]
    exact sub_le_sub_left (hmax_lin.2 ⟨y, hy, rfl⟩) _
  · rw [← hy_eq, basisStepObj_eq_sub, basisStepObj_eq_sub]
    exact sub_le_sub_left (hmin_lin.2 ⟨y, hy, rfl⟩) _

/-- Either the minimization or maximization problem over `reachableSols X C` attains a nonzero
value under `basisStepObj` iff some reachable solution has nonzero `basisStepObj`. -/
theorem exists_reachableSols_ne_zero_iff_sInf_or_sSup_ne_zero {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCne : C.Nonempty) (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    (∃ x ∈ reachableSols X C, basisStepObj D x₀ α x ≠ 0) ↔
      sInf (basisStepObj D x₀ α '' reachableSols X C) ≠ 0 ∨
        sSup (basisStepObj D x₀ α '' reachableSols X C) ≠ 0 := by
  obtain ⟨x_lo, hx_lo, x_hi, hx_hi, hmin, hmax⟩ :=
    basisStepObj_isLeast_and_isGreatest hX hXne hCne D x₀ α
  rw [hmin.csInf_eq, hmax.csSup_eq]
  refine ⟨fun ⟨x, hx, hx_ne⟩ ↦ ?_,
    fun h ↦ h.elim (fun hlo ↦ ⟨x_lo, hx_lo.1, hlo⟩) (fun hhi ↦ ⟨x_hi, hx_hi.1, hhi⟩)⟩
  have hle := hmin.2 ⟨x, hx, rfl⟩
  have hge := hmax.2 ⟨x, hx, rfl⟩
  rcases lt_or_gt_of_ne hx_ne with _ | _
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Equivalence between `∃ x ∈ reachableSols X C, basisStepObj D x₀ α x ≠ 0` and attaining a
nonzero `IsLeast` or `IsGreatest` at an extreme point in `reachableSols X C ∩ X.extremePoints ℝ`.
-/
theorem exists_reachableSols_ne_zero_iff_exists_extreme_opt {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCne : C.Nonempty) (D : List (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    (∃ x ∈ reachableSols X C, basisStepObj D x₀ α x ≠ 0) ↔
      (∃ x ∈ reachableSols X C ∩ X.extremePoints ℝ,
        IsLeast (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x) ∧
        basisStepObj D x₀ α x ≠ 0) ∨
      (∃ x ∈ reachableSols X C ∩ X.extremePoints ℝ,
        IsGreatest (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x) ∧
        basisStepObj D x₀ α x ≠ 0) := by
  obtain ⟨x_lo, hx_lo, x_hi, hx_hi, hmin, hmax⟩ :=
    basisStepObj_isLeast_and_isGreatest hX hXne hCne D x₀ α
  refine ⟨fun ⟨x, hx, hx_ne⟩ ↦ ?_,
    fun h ↦ h.elim (fun ⟨x, hx, _, hx_ne⟩ ↦ ⟨x, hx.1, hx_ne⟩)
      (fun ⟨x, hx, _, hx_ne⟩ ↦ ⟨x, hx.1, hx_ne⟩)⟩
  have hle := hmin.2 ⟨x, hx, rfl⟩
  have hge := hmax.2 ⟨x, hx, rfl⟩
  rcases lt_or_gt_of_ne hx_ne with _ | _
  · exact Or.inl ⟨x_lo, hx_lo, hmin, by linarith⟩
  · exact Or.inr ⟨x_hi, hx_hi, hmax, by linarith⟩

/-- MILP equivalence for the randomized basis-algorithm stopping check:
when `stdPolyhedron A b` is nonempty and bounded and `C` is nonempty, for `ε > 0` witnessing
MILP exactness, the `min`/`max` MILP problems attaining nonzero optimal value is equivalent to
`∃ x ∈ reachableSols (stdPolyhedron A b) C, basisStepObj D x₀ α x ≠ 0`. -/
theorem exists_reachableSols_ne_zero_iff_milp_min_or_max_ne_zero {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : (stdPolyhedron A b).Nonempty) (hbddX : Bornology.IsBounded (stdPolyhedron A b))
    (hCne : C.Nonempty) {ε : ℝ}
    (hmilp : ∀ c ∈ C, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ optimalSet (stdPolyhedron A b) c ↔
        ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (D : List (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℝ) :
    let milpFeas : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∃ c ∈ C, ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ}
    (∃ x ∈ reachableSols (stdPolyhedron A b) C, basisStepObj D x₀ α x ≠ 0) ↔
      sInf (basisStepObj D x₀ α '' milpFeas) ≠ 0 ∨
        sSup (basisStepObj D x₀ α '' milpFeas) ≠ 0 := by
  have heq : {x | ∃ c ∈ C, ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ),
      IsMILPOptimal A b ε c x lam s τ} = reachableSols (stdPolyhedron A b) C := by
    ext x
    simp only [mem_ofPred_eq, mem_reachableSols_iff]
    exact exists_congr fun c ↦ and_congr_right fun hc ↦ (hmilp c hc x).symm
  dsimp only; rw [heq]
  exact exists_reachableSols_ne_zero_iff_sInf_or_sSup_ne_zero
    (isPolytope_of_stdPolyhedron hXne hbddX) hXne hCne D x₀ α

/-- Canonical deterministic LP/MILP minimizer-or-maximizer step selector returning an extreme point
in `reachableSols X C ∩ X.extremePoints ℝ` attaining `IsLeast` or `IsGreatest` of
`basisStepObj D x₀ α` with nonzero value, or `none` if all reachable solutions vanish under
`basisStepObj`. -/
noncomputable def chooseOptimalStep {d : ℕ} (X C : Set (EuclideanSpace ℝ (Fin d)))
    (D : List (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    Option (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ∃ x ∈ reachableSols X C ∩ X.extremePoints ℝ,
      (IsLeast (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x) ∨
        IsGreatest (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x)) ∧
      basisStepObj D x₀ α x ≠ 0
    then some h.choose else none

/-- `chooseOptimalStep` returns `none` iff every reachable solution has zero `basisStepObj`. -/
theorem chooseOptimalStep_eq_none_iff {d : ℕ} {X C : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Convex.IsPolytope X) (hXne : X.Nonempty) (hCne : C.Nonempty)
    (D : List (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    chooseOptimalStep X C D x₀ α = none ↔
      ∀ x ∈ reachableSols X C, basisStepObj D x₀ α x = 0 := by
  classical
  dsimp [chooseOptimalStep]
  split_ifs with h
  · simp only [false_iff]; push Not
    obtain ⟨x, hx, _, hxne⟩ := h; exact ⟨x, hx.1, hxne⟩
  · simp only [true_iff]; intro x hx; by_contra hxne
    rcases (exists_reachableSols_ne_zero_iff_exists_extreme_opt
        hX hXne hCne D x₀ α).mp ⟨x, hx, hxne⟩ with
      ⟨y, hy, hmin, hyne⟩ | ⟨y, hy, hmax, hyne⟩
    · exact h ⟨y, hy, Or.inl hmin, hyne⟩
    · exact h ⟨y, hy, Or.inr hmax, hyne⟩

/-- Whenever `chooseOptimalStep` returns `some x`, `x` is an extreme point in `reachableSols X C`
attaining `IsLeast` or `IsGreatest` of `basisStepObj D x₀ α` with nonzero value. -/
theorem chooseOptimalStep_eq_some {d : ℕ} {X C : Set (EuclideanSpace ℝ (Fin d))}
    (D : List (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hsome : chooseOptimalStep X C D x₀ α = some x) :
    x ∈ reachableSols X C ∩ X.extremePoints ℝ ∧
      (IsLeast (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x) ∨
        IsGreatest (basisStepObj D x₀ α '' reachableSols X C) (basisStepObj D x₀ α x)) ∧
      basisStepObj D x₀ α x ≠ 0 := by
  classical
  dsimp [chooseOptimalStep] at hsome
  split_ifs at hsome with h
  exact (Option.some.inj hsome) ▸ h.choose_spec

/-- Direct MILP stopping equivalence for `chooseOptimalStep`: on a nonempty bounded standard-form
polyhedron with MILP tolerance `ε`, `chooseOptimalStep (stdPolyhedron A b) C D x₀ α ≠ none` iff
the `min` or `max` MILP problem attains a nonzero optimal value. -/
theorem chooseOptimalStep_ne_none_iff_milp_min_or_max_ne_zero {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : (stdPolyhedron A b).Nonempty) (hbddX : Bornology.IsBounded (stdPolyhedron A b))
    (hCne : C.Nonempty) {ε : ℝ}
    (hmilp : ∀ c ∈ C, ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ optimalSet (stdPolyhedron A b) c ↔
        ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ)
    (D : List (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℝ) :
    let milpFeas : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∃ c ∈ C, ∃ (lam : Fin m → ℝ) (s τ : Fin d → ℝ), IsMILPOptimal A b ε c x lam s τ}
    chooseOptimalStep (stdPolyhedron A b) C D x₀ α ≠ none ↔
      sInf (basisStepObj D x₀ α '' milpFeas) ≠ 0 ∨
        sSup (basisStepObj D x₀ α '' milpFeas) ≠ 0 := by
  have hnone := not_congr (chooseOptimalStep_eq_none_iff
    (isPolytope_of_stdPolyhedron hXne hbddX) hXne hCne D x₀ α)
  push Not at hnone
  exact hnone.trans
    (exists_reachableSols_ne_zero_iff_milp_min_or_max_ne_zero hXne hbddX hCne hmilp x₀ D α)

/-- Recursive trajectory loop from step `i` and direction list `D`. -/
def runBasisAlgFrom {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    (i : ℕ) (D : List (EuclideanSpace ℝ (Fin d))) :
    List (EuclideanSpace ℝ (Fin d)) × ℕ :=
  if hi : i < d then
    match chooseStep D x₀ (α ⟨i, hi⟩) with
    | none => (D, i)
    | some x => runBasisAlgFrom chooseStep x₀ α (i + 1) ((x - x₀) :: D)
  else (D, d)
termination_by d - i

/-- Randomized trajectory on Gaussian draws `α : Fin d → Fin d → ℝ`,
returning the basis list `D` and termination iteration count. -/
def runBasisAlg {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ)) :
    List (EuclideanSpace ℝ (Fin d)) × ℕ :=
  runBasisAlgFrom chooseStep x₀ α 0 []

/-- Definitional unfolding of `runBasisAlg`. -/
theorem runBasisAlg_def {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ)) :
    runBasisAlg chooseStep x₀ α = runBasisAlgFrom chooseStep x₀ α 0 [] := rfl

/-- Recursive trajectory loop maintaining both extreme
points `U` and difference vectors `D`. -/
def runExtremeAlgFrom {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    (i : ℕ) (U D : List (EuclideanSpace ℝ (Fin d))) :
    List (EuclideanSpace ℝ (Fin d)) × List (EuclideanSpace ℝ (Fin d)) × ℕ :=
  if hi : i < d then
    match chooseStep D x₀ (α ⟨i, hi⟩) with
    | none => (U, D, i)
    | some x => runExtremeAlgFrom chooseStep x₀ α (i + 1) (x :: U) ((x - x₀) :: D)
  else (U, D, d)
termination_by d - i

/-- Randomized trajectory returning the selected extreme
points `U` (initialized with `[x₀]`) and termination iteration count. -/
def runExtremeAlg {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ)) :
    List (EuclideanSpace ℝ (Fin d)) × ℕ :=
  let res := runExtremeAlgFrom chooseStep x₀ α 0 [x₀] []
  (res.1, res.2.2)

/-- Definitional unfolding of `runExtremeAlg`. -/
theorem runExtremeAlg_def {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ)) :
    runExtremeAlg chooseStep x₀ α =
      let res := runExtremeAlgFrom chooseStep x₀ α 0 [x₀] []
      (res.1, res.2.2) := rfl

private lemma runExtremeAlgFrom_spec {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    (T : Set (EuclideanSpace ℝ (Fin d)))
    (hsome : ∀ D β x, chooseStep D x₀ β = some x → x ∈ T)
    (i : ℕ) (U D : List (EuclideanSpace ℝ (Fin d)))
    (hlen : U.length = D.length + 1) (hmap : ∀ v ∈ D, ∃ x ∈ U, v = x - x₀)
    (hUT : ∀ x ∈ U, x ∈ T) :
    let res := runExtremeAlgFrom chooseStep x₀ α i U D
    res.2 = runBasisAlgFrom chooseStep x₀ α i D ∧
      res.1.length = res.2.1.length + 1 ∧ (∀ v ∈ res.2.1, ∃ x ∈ res.1, v = x - x₀) ∧
      ∀ x ∈ res.1, x ∈ T := by
  unfold runExtremeAlgFrom runBasisAlgFrom
  split_ifs with hi
  · cases hstep : chooseStep D x₀ (α ⟨i, hi⟩) with
    | none => exact ⟨rfl, hlen, hmap, hUT⟩
    | some x =>
      refine runExtremeAlgFrom_spec chooseStep x₀ α T hsome (i + 1) (x :: U) ((x - x₀) :: D)
        (by simp [hlen]) (fun v hv ↦ ?_) fun y hy ↦ ?_
      · rcases List.mem_cons.mp hv with rfl | hvD
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hyU, rfl⟩ := hmap v hvD; exact ⟨y, List.mem_cons_of_mem x hyU, rfl⟩
      · rcases List.mem_cons.mp hy with rfl | hyU
        · exact hsome D (α ⟨i, hi⟩) y hstep
        · exact hUT y hyU
  · exact ⟨rfl, hlen, hmap, hUT⟩
termination_by d - i

private lemma ae_avoids_bad_hyperplanes {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_cnt : T.Countable) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
      ∀ (i : Fin d) (D : List (EuclideanSpace ℝ (Fin d))),
        D.length < d → (∀ v ∈ D, v ∈ (· - x₀) '' T) →
        ¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (D.toFinset : Set _) →
        ∃ x ∈ reachableSols X C, basisStepObj D x₀ (α i) x ≠ 0 := by
  classical
  let V := vectorSpan ℝ (reachableSols X C)
  let S_T : Set (EuclideanSpace ℝ (Fin d)) := (· - x₀) '' T
  have : Countable S_T := (hT_cnt.image _).to_subtype
  let L_all : Set (List (EuclideanSpace ℝ (Fin d))) :=
    Set.range (fun l : List S_T ↦ l.map Subtype.val)
  have hL_cnt : L_all.Countable := Set.countable_range _
  let L_bad : Set (List (EuclideanSpace ℝ (Fin d))) :=
    {D ∈ L_all | D.length < d ∧ ¬ V ≤ Submodule.span ℝ (D.toFinset : Set _)}
  have : Countable L_bad := (hL_cnt.mono (Set.sep_subset L_all _)).to_subtype
  let P : Measure (Fin d → (Fin d → ℝ)) := Measure.pi fun _ : Fin d ↦ stdGaussianPi d
  have h_ex : ∀ D ∈ L_bad, ∃ y ∈ reachableSols X C,
      (Submodule.span ℝ (D.toFinset : Set _))ᗮ.starProjection (x₀ - y) ≠ 0 := by
    intro D hD
    have hnot : ¬ V ≤ Submodule.span ℝ (D.toFinset : Set _) := hD.2.2
    rw [← forall_optimalSet_proj_eq_zero_iff_le hx₀ (D.toFinset : Set _)] at hnot
    push Not at hnot
    obtain ⟨c, hc, xStar, hxStar, hproj⟩ := hnot
    refine ⟨xStar, mem_reachableSols_iff.mpr ⟨c, hc, hxStar⟩, ?_⟩
    rw [show x₀ - xStar = -(xStar - x₀) from (neg_sub xStar x₀).symm, map_neg, neg_ne_zero]
    exact hproj
  choose y_bad hy_mem hy_proj using fun D : L_bad ↦ h_ex D.1 D.2
  let Bad : Set (Fin d → (Fin d → ℝ)) :=
    ⋃ (i : Fin d), ⋃ (D : L_bad),
      {α | ⟪WithLp.toLp 2 (α i),
        (Submodule.span ℝ (D.1.toFinset : Set _))ᗮ.starProjection (x₀ - y_bad D)⟫_ℝ = 0}
  have hBad_null : P Bad = 0 := by
    rw [measure_iUnion_null_iff]; intro i
    rw [measure_iUnion_null_iff]; intro D
    let v : EuclideanSpace ℝ (Fin d) :=
      (Submodule.span ℝ (D.1.toFinset : Set _))ᗮ.starProjection (x₀ - y_bad D)
    let H : Set (Fin d → ℝ) := {β | ⟪WithLp.toLp 2 β, v⟫_ℝ = 0}
    have hH_closed : IsClosed H := isClosed_singleton.preimage
      ((continuous_id.inner continuous_const).comp
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous))
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ stdGaussianPi d) i
    change P (Function.eval i ⁻¹' H) = 0
    rw [hmp.measure_preimage hH_closed.nullMeasurableSet]
    exact measure_stdGaussianPi_inner_eq_zero (hy_proj D)
  filter_upwards [compl_mem_ae_iff.mpr hBad_null] with α hα i D hlen hDT hnotV
  have hDL : D ∈ L_bad := by
    refine ⟨?_, hlen, hnotV⟩
    clear hα hnotV hlen
    induction D with
    | nil => exact ⟨[], rfl⟩
    | cons a t ih =>
      obtain ⟨l, hl⟩ := ih fun v hv ↦ hDT v (List.mem_cons_of_mem a hv)
      exact ⟨⟨a, hDT a List.mem_cons_self⟩ :: l, by simp [hl]⟩
  refine ⟨y_bad ⟨D, hDL⟩, hy_mem ⟨D, hDL⟩, fun heq ↦
    hα (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨D, hDL⟩, heq⟩⟩)⟩

private lemma runBasisAlgFrom_eq_none {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    {i : ℕ} (hi : i < d) (D : List (EuclideanSpace ℝ (Fin d)))
    (hnone : chooseStep D x₀ (α ⟨i, hi⟩) = none) :
    runBasisAlgFrom chooseStep x₀ α i D = (D, i) := by
  conv_lhs => unfold runBasisAlgFrom; rw [dite_eq_left hi, hnone]

private lemma runBasisAlgFrom_eq_some {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    {i : ℕ} (hi : i < d) (D : List (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d)}
    (hsome : chooseStep D x₀ (α ⟨i, hi⟩) = some x) :
    runBasisAlgFrom chooseStep x₀ α i D =
      runBasisAlgFrom chooseStep x₀ α (i + 1) ((x - x₀) :: D) := by
  conv_lhs => unfold runBasisAlgFrom; rw [dite_eq_left hi, hsome]

private lemma runBasisAlgFrom_eq_end {d : ℕ}
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (α : Fin d → (Fin d → ℝ))
    {i : ℕ} (hi : ¬ i < d) (D : List (EuclideanSpace ℝ (Fin d))) :
    runBasisAlgFrom chooseStep x₀ α i D = (D, d) := by
  conv_lhs => unfold runBasisAlgFrom; rw [dite_eq_right hi]

private lemma runBasisAlgFrom_deterministic_of_avoids {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C)
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_sub : T ⊆ reachableSols X C)
    (hnone : ∀ D β, chooseStep D x₀ β = none ↔
      ∀ x ∈ reachableSols X C, basisStepObj D x₀ β x = 0)
    (hsome : ∀ D β x, chooseStep D x₀ β = some x →
      x ∈ T ∧ basisStepObj D x₀ β x ≠ 0)
    {α : Fin d → (Fin d → ℝ)}
    (havoid : ∀ (i : Fin d) (D : List (EuclideanSpace ℝ (Fin d))),
      D.length < d → (∀ v ∈ D, v ∈ (· - x₀) '' T) →
      ¬ vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (D.toFinset : Set _) →
      ∃ x ∈ reachableSols X C, basisStepObj D x₀ (α i) x ≠ 0)
    (i : ℕ) (hi_le : i ≤ d) (D : List (EuclideanSpace ℝ (Fin d)))
    (hlen : D.length = i) (hnodup : D.Nodup)
    (hli : LinearIndepOn ℝ id (D.toFinset : Set (EuclideanSpace ℝ (Fin d))))
    (hsub : Submodule.span ℝ (D.toFinset : Set _) ≤ vectorSpan ℝ (reachableSols X C))
    (hDT : ∀ v ∈ D, v ∈ (· - x₀) '' T) :
    let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
    let res := runBasisAlgFrom chooseStep x₀ α i D
    res.2 = r ∧ res.1.length = r ∧ res.1.Nodup ∧
      LinearIndepOn ℝ id (res.1.toFinset : Set (EuclideanSpace ℝ (Fin d))) ∧
      Submodule.span ℝ (res.1.toFinset : Set _) = vectorSpan ℝ (reachableSols X C) := by
  suffices h : ∀ k i D, d - i = k → i ≤ d → D.length = i → D.Nodup →
      LinearIndepOn ℝ id (D.toFinset : Set (EuclideanSpace ℝ (Fin d))) →
      Submodule.span ℝ (D.toFinset : Set _) ≤ vectorSpan ℝ (reachableSols X C) →
      (∀ v ∈ D, v ∈ (· - x₀) '' T) →
      let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
      let res := runBasisAlgFrom chooseStep x₀ α i D
      res.2 = r ∧ res.1.length = r ∧ res.1.Nodup ∧
        LinearIndepOn ℝ id (res.1.toFinset : Set (EuclideanSpace ℝ (Fin d))) ∧
        Submodule.span ℝ (res.1.toFinset : Set _) = vectorSpan ℝ (reachableSols X C) from
    h (d - i) i D rfl hi_le hlen hnodup hli hsub hDT
  clear i hi_le D hlen hnodup hli hsub hDT
  intro k; induction k with
  | zero =>
    intro i D hk hi_le hlen hnodup hli hsub _
    have hi_eq : i = d := by omega
    have hi : ¬ i < d := by omega
    have hfin_D : Module.finrank ℝ
        ↥(Submodule.span ℝ (D.toFinset : Set (EuclideanSpace ℝ (Fin d)))) = i := by
      rw [finrank_span_set_eq_ncard hli, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
        hlen]
    have hr_le_d : Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) ≤ d := by
      simpa [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (vectorSpan ℝ (reachableSols X C))
    have hi_le_r : i ≤ Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) :=
      hfin_D ▸ Submodule.finrank_mono hsub
    have hr_eq : Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) = d :=
      le_antisymm hr_le_d (hi_eq ▸ hi_le_r)
    have hspan_eq := Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfin_D, hi_eq, hr_eq])
    dsimp only; rw [runBasisAlgFrom_eq_end chooseStep x₀ α hi D]
    exact ⟨hr_eq.symm, by rw [hlen, hi_eq, hr_eq], hnodup, hli, hspan_eq⟩
  | succ k ih =>
    intro i D hk hi_le hlen hnodup hli hsub hDT
    have hi : i < d := by omega
    have hfin_D : Module.finrank ℝ
        ↥(Submodule.span ℝ (D.toFinset : Set (EuclideanSpace ℝ (Fin d)))) = i := by
      rw [finrank_span_set_eq_ncard hli, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
        hlen]
    by_cases hV : vectorSpan ℝ (reachableSols X C) ≤ Submodule.span ℝ (D.toFinset : Set _)
    · have hspan_eq := le_antisymm hsub hV
      have hr_eq : Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) = i := by
        rw [← hfin_D, hspan_eq]
      have hnone_step : chooseStep D x₀ (α ⟨i, hi⟩) = none := (hnone _ _).mpr fun x hx ↦ by
        have hmem : x₀ - x ∈ Submodule.span ℝ (D.toFinset : Set _) :=
          hspan_eq.symm ▸ vsub_mem_vectorSpan ℝ hx₀ hx
        rw [basisStepObj_def, (orthogonal_starProjection_span_eq_zero_iff _ _).mpr hmem,
          inner_zero_right]
      dsimp only; rw [runBasisAlgFrom_eq_none chooseStep x₀ α hi D hnone_step]
      exact ⟨hr_eq.symm, hr_eq ▸ hlen, hnodup, hli, hspan_eq⟩
    · obtain ⟨y, hy_mem, hy_ne⟩ := havoid ⟨i, hi⟩ D (hlen ▸ hi) hDT hV
      have hnot_none : chooseStep D x₀ (α ⟨i, hi⟩) ≠ none := fun hcon ↦
        hy_ne ((hnone D (α ⟨i, hi⟩)).mp hcon y hy_mem)
      obtain ⟨x, hsome_eq⟩ := Option.ne_none_iff_exists'.mp hnot_none
      obtain ⟨hxT, hx_ne⟩ := hsome D (α ⟨i, hi⟩) x hsome_eq
      obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp (hT_sub hxT)
      have hnot_span : x - x₀ ∉ Submodule.span ℝ (D.toFinset : Set _) := fun hmem ↦ hx_ne <| by
        have hmem' : x₀ - x ∈ Submodule.span ℝ (D.toFinset : Set _) := by
          rw [← neg_sub x x₀]; exact Submodule.neg_mem _ hmem
        rw [basisStepObj_def, (orthogonal_starProjection_span_eq_zero_iff _ _).mpr hmem',
          inner_zero_right]
      have hnot_mem_D : x - x₀ ∉ D := fun hmem ↦
        hnot_span (Submodule.subset_span (List.mem_toFinset.mpr hmem))
      have hinv := alg1_step_invariant hx₀ hli hsub hcC hx_opt hnot_span
      have hcoe_ins : (((x - x₀) :: D).toFinset : Set (EuclideanSpace ℝ (Fin d))) =
          insert (x - x₀) (D.toFinset : Set (EuclideanSpace ℝ (Fin d))) := by ext z; simp
      dsimp only; rw [runBasisAlgFrom_eq_some chooseStep x₀ α hi D hsome_eq]
      exact ih (i + 1) ((x - x₀) :: D) (by omega) hi (by simp [hlen])
        (List.nodup_cons.mpr ⟨hnot_mem_D, hnodup⟩) (hcoe_ins ▸ hinv.1) (hcoe_ins ▸ hinv.2.2)
        fun v hv ↦ (List.mem_cons.mp hv).elim (fun heq ↦ ⟨x, hxT, heq.symm⟩) (hDT v)

/-- **Probability-1 termination**: under
independent standard Gaussian draws `Measure.pi (fun _ : Fin d ↦ stdGaussianPi d)`, almost
everywhere `runBasisAlg` terminates in exact
`r := Module.finrank ℝ (vectorSpan ℝ (reachableSols X C))` iterations (`r ≤ d`) and outputs a
linearly independent basis of length `r` spanning `vectorSpan ℝ (reachableSols X C)`. -/
theorem runBasisAlg_ae_terminates {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C)
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_cnt : T.Countable) (hT_sub : T ⊆ reachableSols X C)
    (hnone : ∀ D β, chooseStep D x₀ β = none ↔
      ∀ x ∈ reachableSols X C, basisStepObj D x₀ β x = 0)
    (hsome : ∀ D β x, chooseStep D x₀ β = some x →
      x ∈ T ∧ basisStepObj D x₀ β x ≠ 0) :
    let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
    r ≤ d ∧
      ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
        let res := runBasisAlg chooseStep x₀ α
        res.2 = r ∧ res.1.length = r ∧ res.1.Nodup ∧
          LinearIndepOn ℝ id (res.1.toFinset : Set (EuclideanSpace ℝ (Fin d))) ∧
          Submodule.span ℝ (res.1.toFinset : Set _) = vectorSpan ℝ (reachableSols X C) := by
  refine ⟨by simpa [finrank_euclideanSpace_fin] using
    Submodule.finrank_le (vectorSpan ℝ (reachableSols X C)), ?_⟩
  filter_upwards [ae_avoids_bad_hyperplanes hx₀ hT_cnt] with α hα
  rw [runBasisAlg_def]
  exact runBasisAlgFrom_deterministic_of_avoids hx₀ chooseStep hT_sub hnone hsome hα
    0 (Nat.zero_le d) [] rfl List.nodup_nil (by simp) (by simp) (fun _ h ↦ by cases h)

/-- Specialization of `runBasisAlg_ae_terminates` to `chooseOptimalStep X C` on any nonempty
convex polytope `X` and nonempty `C`. -/
theorem alg2_chooseOptimalStep_ae_terminates {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCne : C.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ reachableSols X C) :
    let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
    r ≤ d ∧
      ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
        let res := runBasisAlg (chooseOptimalStep X C) x₀ α
        res.2 = r ∧ res.1.length = r ∧ res.1.Nodup ∧
          LinearIndepOn ℝ id (res.1.toFinset : Set (EuclideanSpace ℝ (Fin d))) ∧
          Submodule.span ℝ (res.1.toFinset : Set _) = vectorSpan ℝ (reachableSols X C) := by
  have hfin := (reachableSols_subset_convexHull_extremePoints hX hXne hCne).1
  exact runBasisAlg_ae_terminates hx₀ (chooseOptimalStep X C) hfin.countable inter_subset_left
    (fun D β ↦ chooseOptimalStep_eq_none_iff hX hXne hCne D x₀ β)
    (fun D β x hx ↦ let h := chooseOptimalStep_eq_some D x₀ β hx; ⟨h.1, h.2.2⟩)

/-- **Probability-1 termination**: outputs extreme points
`U ⊆ reachableSols X C ∩ X.extremePoints ℝ` of cardinality `≤ r + 1` (exact `r + 1` under
`Nodup`) whose differences from `x₀` span `vectorSpan ℝ (reachableSols X C)`. -/
theorem runExtremeAlg_ae_terminates {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ)
    (chooseStep : List (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → Option (EuclideanSpace ℝ (Fin d)))
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_cnt : T.Countable)
    (hT_sub : T ⊆ reachableSols X C ∩ X.extremePoints ℝ)
    (hnone : ∀ D β, chooseStep D x₀ β = none ↔
      ∀ x ∈ reachableSols X C, basisStepObj D x₀ β x = 0)
    (hsome : ∀ D β x, chooseStep D x₀ β = some x →
      x ∈ T ∧ basisStepObj D x₀ β x ≠ 0) :
    let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
    r ≤ d ∧
      ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
        let res := runExtremeAlg chooseStep x₀ α
        res.2 = r ∧ res.1.length = r + 1 ∧ res.1.toFinset.card ≤ r + 1 ∧
          (res.1.toFinset : Set _) ⊆ reachableSols X C ∩ X.extremePoints ℝ ∧
          Submodule.span ℝ ((· - x₀) '' (res.1.toFinset : Set _)) =
            vectorSpan ℝ (reachableSols X C) := by
  have hbasis := runBasisAlg_ae_terminates hx₀.1 chooseStep hT_cnt
    (hT_sub.trans inter_subset_left) hnone hsome
  refine ⟨hbasis.1, ?_⟩
  filter_upwards [hbasis.2] with α hα
  rw [runExtremeAlg_def]
  obtain ⟨hrel, hUlen_rel, hmap, hUT⟩ := runExtremeAlgFrom_spec chooseStep x₀ α (insert x₀ T)
    (fun D β x hx ↦ Or.inr (hsome D β x hx).1) 0 [x₀] [] rfl (fun _ h ↦ by cases h)
    (fun y hy ↦ (List.mem_singleton.mp hy) ▸ Or.inl rfl)
  rw [← runBasisAlg_def] at hrel
  have hsteps : (runExtremeAlgFrom chooseStep x₀ α 0 [x₀] []).2.2 =
      Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) := hrel ▸ hα.1
  have hUlen : (runExtremeAlgFrom chooseStep x₀ α 0 [x₀] []).1.length =
      Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C)) + 1 := by
    rw [hUlen_rel, hrel, hα.2.1]
  have hUsub : ((runExtremeAlgFrom chooseStep x₀ α 0 [x₀] []).1.toFinset : Set _) ⊆
      reachableSols X C ∩ X.extremePoints ℝ := fun y hy ↦
    (hUT y (List.mem_toFinset.mp hy)).elim (fun heq ↦ heq ▸ hx₀) (fun hyT ↦ hT_sub hyT)
  refine ⟨hsteps, hUlen, (List.toFinset_card_le _).trans hUlen.le, hUsub,
    le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact vsub_mem_vectorSpan ℝ (hUsub hy).1 hx₀.1
  · rw [← hα.2.2.2.2, ← hrel, Submodule.span_le]
    intro v hv
    obtain ⟨y, hyU, rfl⟩ := hmap v (List.mem_toFinset.mp hv)
    exact Submodule.subset_span ⟨y, List.mem_toFinset.mpr hyU, rfl⟩

/-- Specialization of `runExtremeAlg_ae_terminates` to `chooseOptimalStep X C`. -/
theorem alg4_chooseOptimalStep_ae_terminates {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hCne : C.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ) :
    let r := Module.finrank ℝ ↥(vectorSpan ℝ (reachableSols X C))
    r ≤ d ∧
      ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
        let res := runExtremeAlg (chooseOptimalStep X C) x₀ α
        res.2 = r ∧ res.1.length = r + 1 ∧ res.1.toFinset.card ≤ r + 1 ∧
          (res.1.toFinset : Set _) ⊆ reachableSols X C ∩ X.extremePoints ℝ ∧
          Submodule.span ℝ ((· - x₀) '' (res.1.toFinset : Set _)) =
            vectorSpan ℝ (reachableSols X C) := by
  have hfin := (reachableSols_subset_convexHull_extremePoints hX hXne hCne).1
  exact runExtremeAlg_ae_terminates hx₀ (chooseOptimalStep X C) hfin.countable Subset.rfl
    (fun D β ↦ chooseOptimalStep_eq_none_iff hX hXne hCne D x₀ β)
    (fun D β x hx ↦ let h := chooseOptimalStep_eq_some D x₀ β hx; ⟨h.1, h.2.2⟩)

/-- **End-to-end extreme-point sufficiency**: for nonempty polytope `X`, convex
nonempty `C`, and `x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ`, a.e.
`extremePointsQuerySet C x₀ (runExtremeAlg (chooseOptimalStep X C) x₀ α).1.toFinset` lies in
`X.extremePoints ℝ`, is sufficient for `(X, C)`, and has card `missingInfoSet X C + 1`. -/
theorem alg4_extremePointsQuerySet_ae_isSufficient {d : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex.IsPolytope X) (hXne : X.Nonempty)
    (hC : Convex ℝ C) (hCne : C.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ reachableSols X C ∩ X.extremePoints ℝ) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin d ↦ stdGaussianPi d),
      let U := (runExtremeAlg (chooseOptimalStep X C) x₀ α).1.toFinset
      (extremePointsQuerySet C x₀ U : Set _) ⊆ X.extremePoints ℝ ∧
        IsSufficientDataset X C (extremePointsQuerySet C x₀ U : Set _) ∧
        (extremePointsQuerySet C x₀ U).card = missingInfoSet X C + 1 := by
  filter_upwards [(alg4_chooseOptimalStep_ae_terminates hX hXne hCne hx₀).2] with α hα
  exact extremePointsQuerySet_isSufficient hX hC hx₀ hα.2.2.2.1 hα.2.2.2.2.ge

end BasisAlgorithms

end RandomizedTermination

/-! ### 4. Algorithm 4 projection matrix identity and Algorithm 8 decision-making -/

section ProjectionAndDecisionMaking

/-- **Projection matrix identity**: if
`M : Matrix (Fin d) (Fin k) ℝ` has linearly independent columns, then `Mᵀ * M` is invertible
(`IsUnit (Mᵀ * M)`) and `(M * (Mᵀ * M)⁻¹ * Mᵀ).toEuclideanLin` equals the orthogonal projection
onto the column space of `M`. -/
theorem projection_matrix_isUnit_and_toEuclideanLin_eq_starProjection {d k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℝ)
    (hli : LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin d ↦ M i j)) :
    IsUnit (Mᵀ * M) ∧
      (M * (Mᵀ * M)⁻¹ * Mᵀ).toEuclideanLin =
        (Submodule.span ℝ (Set.range fun j : Fin k ↦
          WithLp.toLp 2 fun i : Fin d ↦ M i j)).starProjection.toLinearMap := by
  have hinj : ∀ u : Fin k → ℝ, (Mᵀ * M) *ᵥ u = 0 → u = 0 := fun u hu ↦ by
    have hdot : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = 0 := by
      calc (M *ᵥ u) ⬝ᵥ (M *ᵥ u)
          = (u ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ u) := congrArg (· ⬝ᵥ (M *ᵥ u)) (Matrix.vecMul_transpose M u).symm
        _ = u ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ u)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu, dotProduct_zero]
    have hMu0 : M *ᵥ u = 0 := by
      ext i
      have hsq : ∑ j : Fin d, (M *ᵥ u) j * (M *ᵥ u) j = 0 := hdot
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)] at hsq
      exact mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))
    have hsum : ∑ j : Fin k, u j • (fun i : Fin d ↦ M i j) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMu0 i
    exact funext (Fintype.linearIndependent_iff.mp hli u hsum)
  have hdet_unit : IsUnit (Mᵀ * M).det := isUnit_iff_ne_zero.mpr fun hdet ↦ by
    obtain ⟨u, hu_ne, hu0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    exact hu_ne (hinj u hu0)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit, ?_⟩
  ext1 x
  let W := Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 fun i : Fin d ↦ M i j)
  let y := (M * (Mᵀ * M)⁻¹ * Mᵀ).toEuclideanLin x
  change y = W.starProjection x
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · let u : Fin k → ℝ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ x.ofLp)
    have hy_eq : y = ∑ j : Fin k, u j • WithLp.toLp 2 fun i : Fin d ↦ M i j := by
      ext i
      change ((M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ x.ofLp) i = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (M *ᵥ u) i = _
      rw [WithLp.ofLp_sum]
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.mem_orthogonal']
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      have hy_eq : Mᵀ *ᵥ y.ofLp = Mᵀ *ᵥ x.ofLp := by
        change Mᵀ *ᵥ ((M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ x.ofLp) = Mᵀ *ᵥ x.ofLp
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc M, ← Matrix.mul_assoc Mᵀ,
          ← Matrix.mul_assoc (Mᵀ * M), Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mul]
      have h0 : (Mᵀ *ᵥ (x.ofLp - y.ofLp)) j = 0 := by
        rw [Matrix.mulVec_sub, hy_eq, sub_self, Pi.zero_apply]
      rw [real_inner_comm]
      change ∑ i : Fin d, (x - y).ofLp i * M i j = 0
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]

section DecisionMaking

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Least-squares projection recovery**: given `c ∈ C` and
noiseless data `o i = ⟪c, q i⟫_ℝ`, any minimizer `cHat` of
`c' ↦ ∑ i, (⟪c', q i⟫_ℝ - o i) ^ 2` over `C` satisfies `⟪cHat, q i⟫_ℝ = ⟪c, q i⟫_ℝ`. -/
theorem decisionMaking_minimizer_eq_inner {C : Set E} {N : ℕ} {q : Fin N → E} {c cHat : E}
    {o : Fin N → ℝ} (hc : c ∈ C) (ho : ∀ i, o i = ⟪c, q i⟫_ℝ)
    (hmin : ∀ c' ∈ C, ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤
      ∑ i : Fin N, (⟪c', q i⟫_ℝ - o i) ^ 2) :
    ∀ i : Fin N, ⟪cHat, q i⟫_ℝ = ⟪c, q i⟫_ℝ := by
  have hle0 : ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤ 0 :=
    (hmin c hc).trans_eq (Finset.sum_eq_zero fun i _ ↦ by simp [ho i])
  have heq0 := le_antisymm hle0 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at heq0
  intro i; rw [← ho i, ← sub_eq_zero]
  exact sq_eq_zero_iff.mp (heq0 i (Finset.mem_univ i))

/-- Under `IsSufficientTuple X C q`, solving the LP with any least-squares cost estimate `cHat ∈ C`
from noiseless observations `o i = ⟪c, q i⟫_ℝ` recovers the exact optimal solution set
`optimalSet X c`. -/
theorem decisionMaking_optimalSet_eq_of_isSufficientTuple {X C : Set E} {N : ℕ} {q : Fin N → E}
    (hsuff : IsSufficientTuple X C q) {c cHat : E} {o : Fin N → ℝ}
    (hc : c ∈ C) (ho : ∀ i, o i = ⟪c, q i⟫_ℝ) (hcHat : cHat ∈ C)
    (hmin : ∀ c' ∈ C, ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤
      ∑ i : Fin N, (⟪c', q i⟫_ℝ - o i) ^ 2) :
    optimalSet X cHat = optimalSet X c ∧
      ∀ xHat ∈ optimalSet X cHat, xHat ∈ optimalSet X c := by
  obtain ⟨Xhat, _, hrec⟩ := (isSufficientTuple_iff).mp hsuff
  have hobs : (fun i ↦ ⟪cHat, q i⟫_ℝ) = fun i ↦ ⟪c, q i⟫_ℝ :=
    funext (decisionMaking_minimizer_eq_inner hc ho hmin)
  have hopt : optimalSet X cHat = optimalSet X c := by
    rw [← hrec cHat hcHat, ← hrec c hc, hobs]
  exact ⟨hopt, fun xHat hxHat ↦ hopt ▸ hxHat⟩

end DecisionMaking

section DecisionMakingNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection-space form of `decisionMaking_minimizer_eq_inner` in finite dimensions: `cHat` and
`c` have identical orthogonal projection onto `Submodule.span ℝ (Set.range q)`. -/
theorem decisionMaking_starProjection_eq [FiniteDimensional ℝ E] {C : Set E} {N : ℕ}
    {q : Fin N → E} {c cHat : E} {o : Fin N → ℝ} (hc : c ∈ C) (ho : ∀ i, o i = ⟪c, q i⟫_ℝ)
    (hmin : ∀ c' ∈ C, ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤
      ∑ i : Fin N, (⟪c', q i⟫_ℝ - o i) ^ 2) :
    (Submodule.span ℝ (Set.range q)).starProjection cHat =
      (Submodule.span ℝ (Set.range q)).starProjection c := by
  refine (starProjection_span_eq_iff (Set.range q) cHat c).mpr ?_
  rintro _ ⟨i, rfl⟩
  exact decisionMaking_minimizer_eq_inner hc ho hmin i

/-- **Decision-making map**: given a nonempty compact
decision set `X`, uncertainty set `C`, and observations `o : Fin N → ℝ` from queries `q`,
selects a least-squares cost estimate `cHat ∈ C` and returns an optimal point in
`optimalSet X cHat`. -/
noncomputable def algDecisionMaking (X C : Set E) {N : ℕ} (q : Fin N → E) (o : Fin N → ℝ)
    (hX : IsCompact X) (hXne : X.Nonempty)
    (hex : ∃ cHat ∈ C, ∀ c' ∈ C, ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤
      ∑ i : Fin N, (⟪c', q i⟫_ℝ - o i) ^ 2) : E :=
  (optimalSet_nonempty hX hXne hex.choose).some

/-- **Decision-making correctness**: when `q` is sufficient
for `(X, C)` and `o i = ⟪c, q i⟫_ℝ` (`c ∈ C`), `algDecisionMaking ... ∈ optimalSet X c`. -/
theorem algDecisionMaking_mem_optimalSet {X C : Set E} {N : ℕ} {q : Fin N → E} {c : E}
    {o : Fin N → ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hsuff : IsSufficientTuple X C q) (hc : c ∈ C) (ho : ∀ i, o i = ⟪c, q i⟫_ℝ) :
    let hex : ∃ cHat ∈ C, ∀ c' ∈ C, ∑ i : Fin N, (⟪cHat, q i⟫_ℝ - o i) ^ 2 ≤
        ∑ i : Fin N, (⟪c', q i⟫_ℝ - o i) ^ 2 :=
      ⟨c, hc, fun c' _ ↦
        (Finset.sum_eq_zero fun i _ ↦ by simp [ho i]).trans_le
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)⟩
    algDecisionMaking X C q o hX hXne hex ∈ optimalSet X c := by
  intro hex
  exact (decisionMaking_optimalSet_eq_of_isSufficientTuple hsuff hc ho hex.choose_spec.1
    hex.choose_spec.2).2 _ (optimalSet_nonempty hX hXne hex.choose).some_mem

end DecisionMakingNormed

end ProjectionAndDecisionMaking

end Papers.arxiv_2602_15365
