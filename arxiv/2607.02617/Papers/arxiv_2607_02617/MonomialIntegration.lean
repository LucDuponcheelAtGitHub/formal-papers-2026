module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.RiccatiCorrespondence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.OuterMeasure.AE
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Partial Integration of Monomial Parts and Block Coordinate Reduction

Partial integration of the `m` monomial-eigenfunction parts of a `ModularKuramotoGraph`: rotating
monomial invariants, `(m - 1)`-dimensional orthogonal-complement constants of motion, determinant
and explicit inversion of `V`, bidirectional phase/complex reduction, and coupling closure under
standard Lean axioms (`arXiv:2607.02617v1`, Sec. III.A, III.C, Table II; source discrepancies:
None).
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix
open scoped ComplexConjugate

private lemma eqOn_Icc_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt g 0 (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, g t = g 0 := fun t ht ↦ by
  have hU := uniqueDiffOn_Icc (by linarith : -a < a)
  exact (convex_Icc (-a) a).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableWithinAt)
    (fun s hs ↦ by rw [(hg s hs).hasFDerivWithinAt.fderivWithin (hU s hs)]; ext; simp)
    ht ⟨by linarith, by linarith⟩
private lemma hasDerivWithinAt_torusPoint {V : Type*} {ϕ : ℝ → V → ℝ} {d : ℝ} {s : Set ℝ}
    {t : ℝ} {j : V} (h : HasDerivWithinAt (fun r ↦ ϕ r j) d s t) :
    HasDerivWithinAt (fun r ↦ torusPoint (ϕ r) j) (I * torusPoint (ϕ t) j * (d : ℂ)) s t := by
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ (ϕ r j : ℂ)) (d : ℂ) s t := by
    simpa [Function.comp_def] using
      HasDerivAt.scomp_hasDerivWithinAt t (ofRealCLM.hasDerivAt (x := ϕ t j)) h
  exact ((h1.const_mul I).cexp.congr (fun r _ ↦ torusPoint_apply (ϕ r) j)
    (torusPoint_apply (ϕ t) j)).congr_deriv (by rw [torusPoint_apply]; ring)
private lemma complexPair_torusPoint {V : Type*} {w : ℂ} {β κ : ℝ} (ϕ : V → ℝ) (j : V)
    (hw : w = exp (I * (β : ℂ))) :
    w * exp (-I * (κ : ℂ)) - conj w * torusPoint ϕ j ^ 2 * exp (I * (κ : ℂ)) =
      2 * I * torusPoint ϕ j * (Real.sin (β - ϕ j - κ) : ℂ) := by
  set δ : ℝ := β - ϕ j - κ
  have h1 : w * exp (-I * (κ : ℂ)) = torusPoint ϕ j * exp ((δ : ℂ) * I) := by
    rw [hw, torusPoint_apply, ← exp_add, ← exp_add]; congr 1; simp [δ]; ring
  have h2 : conj w * torusPoint ϕ j ^ 2 * exp (I * (κ : ℂ)) =
      torusPoint ϕ j * exp (((-δ : ℝ) : ℂ) * I) := by
    rw [hw, ← exp_conj, torusPoint_apply]
    simp only [map_mul, conj_I, conj_ofReal, sq, ofReal_neg, ← exp_add]; congr 1; simp [δ]; ring
  have hsin : exp ((δ : ℂ) * I) - exp (((-δ : ℝ) : ℂ) * I) = 2 * I * (Real.sin δ : ℂ) := by
    rw [exp_mul_I, exp_mul_I]; push_cast; simp; ring
  linear_combination h1 - h2 + torusPoint ϕ j * hsin
private lemma differentiableAt_phaseMonomial_coord {V : Type*} [Fintype V] (μ θ : V → ℝ) (j : V) :
    DifferentiableAt ℝ (fun s : ℝ ↦ phaseMonomial μ (coordUpdate θ j s)) (θ j) := by
  classical
  let c : ℂ := ∑ k ∈ Finset.univ.erase j, (μ k : ℂ) * (θ k : ℂ)
  have hsum (s : ℝ) : (∑ k : V, (μ k : ℂ) * ofReal (coordUpdate θ j s k)) =
      (μ j : ℂ) * (s : ℂ) + c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), coordUpdate_same]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦
      by rw [coordUpdate_ne _ _ (Finset.ne_of_mem_erase hk)])
  have h1 : HasDerivAt (fun s : ℝ ↦ (μ j : ℂ) * (s : ℂ)) (μ j : ℂ) (θ j) := by
    simpa [mul_one] using (ofRealCLM.hasDerivAt (x := θ j)).const_mul (μ j : ℂ)
  exact (((h1.add_const c).const_mul I).cexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      by simp only [phaseMonomial_apply, hsum s])).differentiableAt
/-- Eliminated oscillator subset `ℐ = {j_1, ..., j_{m-1}}`. -/
noncomputable def elimSet {V : Type*} {m : ℕ} (elimIdx : Fin (m - 1) → V) : Finset V := by
  classical exact Finset.univ.image elimIdx
theorem elimSet_def {V : Type*} [DecidableEq V] {m : ℕ} (elimIdx : Fin (m - 1) → V) :
    elimSet elimIdx = Finset.univ.image elimIdx := by ext v; simp [elimSet]
@[simp] theorem mem_elimSet {V : Type*} {m : ℕ} (elimIdx : Fin (m - 1) → V) (v : V) :
    v ∈ elimSet elimIdx ↔ ∃ η : Fin (m - 1), elimIdx η = v := by classical simp [elimSet]

section ModularMonomial
variable {V : Type*} [Fintype V] {m c : ℕ} (M : ModularKuramotoGraph V m c)

private lemma monomialExp_eq_zero_of_notMem {τ : Fin m} {j : V} (hj : j ∉ M.part.monomialPart τ) :
    M.monomialExp τ j = 0 := not_ne_iff.mp fun hne ↦ hj ((M.monomialExp_ne_zero_iff τ j).mp hne)
private lemma consecMonomialExp_eq_zero_of_notMem_union (η : Fin (m - 1)) {j : V}
    (hj : j ∉ M.part.monomialUnion) : M.consecMonomialExp η j = 0 := by
  rw [M.consecMonomialExp_apply,
    monomialExp_eq_zero_of_notMem M fun h ↦ hj ((M.part.mem_monomialUnion j).mpr ⟨_, h⟩),
    monomialExp_eq_zero_of_notMem M fun h ↦ hj ((M.part.mem_monomialUnion j).mpr ⟨_, h⟩)]; ring
private lemma weight_eq_zero_of_mem_notMem {τ : Fin m} {j k : V}
    (hj : j ∈ M.part.monomialPart τ) (hk : k ∉ M.part.monomialPart τ) :
    M.toKuramotoGraph.weight j k = 0 := by
  have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
  rw [M.toKuramotoGraph_weight, M.weightMatrix_of_mem_monomialPart hjk hj, M.symmBlockS_apply,
    M.blockMatB_blockDiag j k fun τ' ⟨hj', hk'⟩ ↦ hk (M.part.monomialPart_unique hj' hj ▸ hk'),
    M.blockMatB_blockDiag k j fun τ' ⟨hk', hj'⟩ ↦ hk (M.part.monomialPart_unique hj' hj ▸ hk'),
    add_zero, zero_div]
/-- Phase velocity right-hand side on monomial motif part `M.part.monomialPart τ`. -/
noncomputable def ModularKuramotoGraph.monomialPhaseRHS (τ : Fin m) (θ : V → ℝ) (j : V) : ℝ :=
  M.natFreq j + (1 / M.monomialExp τ j) *
    ∑ k ∈ M.part.monomialPart τ, M.symmBlockS j k * Real.sin (θ k - θ j - M.skewLagKappa j k)
@[simp] theorem ModularKuramotoGraph.monomialPhaseRHS_apply (τ : Fin m) (θ : V → ℝ) (j : V) :
    M.monomialPhaseRHS τ θ j = M.natFreq j + (1 / M.monomialExp τ j) *
      ∑ k ∈ M.part.monomialPart τ,
        M.symmBlockS j k * Real.sin (θ k - θ j - M.skewLagKappa j k) := by rfl
/-- On any monomial part, `kuramotoPhaseVec` decouples into `M.monomialPhaseRHS τ`. -/
theorem ModularKuramotoGraph.kuramotoPhaseVec_of_mem_monomialPart {τ : Fin m} {j : V}
    (hj : j ∈ M.part.monomialPart τ) (θ : V → ℝ) :
    kuramotoPhaseVec M.toKuramotoGraph θ j = M.monomialPhaseRHS τ θ j := by
  rw [kuramotoPhaseVec_apply, M.toKuramotoGraph_natFreq, M.monomialPhaseRHS_apply, Finset.mul_sum]
  refine congrArg (M.natFreq j + ·) ((Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
      by rw [weight_eq_zero_of_mem_notMem M hj hk, zero_mul])).symm
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [M.toKuramotoGraph_weight, M.toKuramotoGraph_phaseLag,
      M.weightMatrix_of_mem_monomialPart hjk hj,
      M.phaseLagMatrix_of_mem_monomialPart hjk hj]; ring
/-- Weighted sum of `M.monomialPhaseRHS τ` against `M.monomialExp τ` equals `M.monomialFreq τ`. -/
theorem ModularKuramotoGraph.sum_monomialExp_mul_monomialPhaseRHS (τ : Fin m) (θ : V → ℝ) :
    (∑ j ∈ M.part.monomialPart τ, M.monomialExp τ j * M.monomialPhaseRHS τ θ j) =
      M.monomialFreq τ := by
  have hfreq : M.monomialFreq τ =
      ∑ j ∈ M.part.monomialPart τ, M.monomialExp τ j * M.natFreq j := by
    rw [M.monomialFreq_apply]; exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      by rw [monomialExp_eq_zero_of_notMem M hj, zero_mul]).symm
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [M.monomialPhaseRHS_apply, mul_add, ← mul_assoc,
      mul_one_div_cancel ((M.monomialExp_ne_zero_iff τ j).mpr hj), one_mul],
    Finset.sum_add_distrib, ← hfreq]
  set S := ∑ j ∈ M.part.monomialPart τ, ∑ k ∈ M.part.monomialPart τ,
    M.symmBlockS j k * Real.sin (θ k - θ j - M.skewLagKappa j k)
  have hanti : S = -S := by
    dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [M.symmBlockS_symm k j, show θ j - θ k - M.skewLagKappa k j =
      -(θ k - θ j - M.skewLagKappa j k) by rw [M.skewLagKappa_skew k j]; ring, Real.sin_neg]; ring
  linarith
private lemma sum_monomialExp_kuramotoPhaseVec (τ : Fin m) (θ : V → ℝ) :
    ∑ j : V, M.monomialExp τ j * kuramotoPhaseVec M.toKuramotoGraph θ j = M.monomialFreq τ := by
  rw [← M.sum_monomialExp_mul_monomialPhaseRHS τ θ]
  exact ((Finset.sum_congr rfl fun j hj ↦ by rw [M.kuramotoPhaseVec_of_mem_monomialPart hj]).trans
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      by rw [monomialExp_eq_zero_of_notMem M hj, zero_mul])).symm
/-- Each `phaseMonomial (M.monomialExp τ)` is a Koopman eigenfunction with eigenvalue `i ω̃_τ`. -/
theorem ModularKuramotoGraph.isPhaseKoopmanEigenfunction_monomialExp (τ : Fin m) :
    IsPhaseKoopmanEigenfunction M.toKuramotoGraph (phaseMonomial (M.monomialExp τ))
      (I * (M.monomialFreq τ : ℂ)) := by
  rw [isPhaseKoopmanEigenfunction_iff]
  refine ⟨differentiableAt_phaseMonomial_coord (M.monomialExp τ), fun θ ↦ ?_⟩
  rw [phaseKoopmanGen_phaseMonomial]; congr 2
  exact_mod_cast sum_monomialExp_kuramotoPhaseVec M τ θ
private lemma linearPhase_monomialPart_eq (τ : Fin m) {θ : ℝ → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, (∑ j : V, M.monomialExp τ j * θ t j) =
      (∑ j : V, M.monomialExp τ j * θ 0 j) + M.monomialFreq τ * t := fun t ht ↦ by
  have hs (s : ℝ) : (∑ j : V, M.monomialExp τ j * θ s j) =
      ∑ j ∈ M.part.monomialPart τ, M.monomialExp τ j * θ s j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      by rw [monomialExp_eq_zero_of_notMem M hj, zero_mul]).symm
  have hg (r : ℝ) (hr : r ∈ Set.Icc (-a) a) : HasDerivWithinAt (fun s ↦
      (∑ j : V, M.monomialExp τ j * θ s j) - M.monomialFreq τ * s) 0 (Set.Icc (-a) a) r :=
    ((((HasDerivWithinAt.fun_sum fun j hj ↦ (hθ r hr j hj).const_mul (M.monomialExp τ j)
      ).congr_deriv (M.sum_monomialExp_mul_monomialPhaseRHS τ (θ r))).congr (fun s _ ↦ hs s)
      (hs r)).sub (((hasDerivWithinAt_id r _).const_mul _).congr_deriv (mul_one _))).congr_deriv
      (sub_self _)
  linarith [eqOn_Icc_of_deriv_zero ha hg t ht, mul_zero (M.monomialFreq τ)]
/-- Rotating monomial conservation law along any trajectory of `M.monomialPhaseRHS τ`. -/
theorem ModularKuramotoGraph.phaseMonomial_rotating_invariant (τ : Fin m) {θ : ℝ → V → ℝ} {a : ℝ}
    (ha : 0 < a) (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a,
      phaseMonomial (M.monomialExp τ) (θ t) * exp (-I * (M.monomialFreq τ : ℂ) * (t : ℂ)) =
        phaseMonomial (M.monomialExp τ) (θ 0) := fun t ht ↦ by
  have hcast : (∑ j : V, (M.monomialExp τ j : ℂ) * (θ t j : ℂ)) =
      (∑ j : V, (M.monomialExp τ j : ℂ) * (θ 0 j : ℂ)) + (M.monomialFreq τ : ℂ) * (t : ℂ) := by
    exact_mod_cast linearPhase_monomialPart_eq M τ ha hθ t ht
  rw [phaseMonomial_apply, phaseMonomial_apply, ← exp_add, hcast]; congr 1; ring
/-- When `M.monomialFreq τ = 0`, `phaseMonomial (M.monomialExp τ)` is time-independent. -/
theorem ModularKuramotoGraph.phaseMonomial_eq_const_of_monomialFreq_zero (τ : Fin m)
    (hfreq : M.monomialFreq τ = 0) {θ : ℝ → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a,
      phaseMonomial (M.monomialExp τ) (θ t) = phaseMonomial (M.monomialExp τ) (θ 0) :=
  fun t ht ↦ by
    have h := M.phaseMonomial_rotating_invariant τ ha hθ t ht; rw [hfreq] at h; simpa using h
/-- Euclidean vector of the `m` monomial eigenfrequencies. -/
noncomputable def ModularKuramotoGraph.monomialFreqVec : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 M.monomialFreq
@[simp] theorem ModularKuramotoGraph.monomialFreqVec_apply (τ : Fin m) :
    M.monomialFreqVec.ofLp τ = M.monomialFreq τ := by rfl
/-- When `M.monomialFreqVec ≠ 0`, its orthogonal complement in `ℝ^m` has dimension `m - 1`. -/
theorem ModularKuramotoGraph.finrank_monomialFreqVec_orthogonal (hne : M.monomialFreqVec ≠ 0) :
    Module.finrank ℝ (ℝ ∙ M.monomialFreqVec)ᗮ = m - 1 := by
  rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hne,
    finrank_euclideanSpace_fin]
/-- Linear independence of the `m` disjointly supported monomial exponent vectors `μ_τ`. -/
theorem ModularKuramotoGraph.linearIndependent_monomialExp :
    LinearIndependent ℝ M.monomialExp := by
  refine Fintype.linearIndependent_iff.mpr fun g hg τ ↦ ?_
  obtain ⟨j, hj⟩ := M.part.monomialPart_nonempty τ; have hj_eval := congr_fun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_eval
  rw [Finset.sum_eq_single τ (fun τ' _ hne ↦ by
      rw [monomialExp_eq_zero_of_notMem M fun hj' ↦ hne (M.part.monomialPart_unique hj' hj),
        mul_zero]) (fun h ↦ absurd (Finset.mem_univ τ) h)] at hj_eval
  exact (mul_eq_zero.mp hj_eval).resolve_right ((M.monomialExp_ne_zero_iff τ j).mpr hj)
/-- Exponent vectors `ν_η = ∑_τ a_{η τ} μ_τ` built from `m - 1` coefficient vectors in `ℝ^m`. -/
noncomputable def ModularKuramotoGraph.orthoMonomialExp (a : Fin (m - 1) → Fin m → ℝ)
    (η : Fin (m - 1)) (j : V) : ℝ := ∑ τ : Fin m, a η τ * M.monomialExp τ j
@[simp] theorem ModularKuramotoGraph.orthoMonomialExp_apply (a : Fin (m - 1) → Fin m → ℝ)
    (η : Fin (m - 1)) (j : V) :
    M.orthoMonomialExp a η j = ∑ τ : Fin m, a η τ * M.monomialExp τ j := by rfl
private lemma isPhaseKoopmanEigenfunction_orthoMonomialExp {a : Fin (m - 1) → Fin m → ℝ}
    (hortho : ∀ η, ∑ τ, a η τ * M.monomialFreq τ = 0) (η : Fin (m - 1)) :
    IsPhaseKoopmanEigenfunction M.toKuramotoGraph (phaseMonomial (M.orthoMonomialExp a η)) 0 := by
  rw [isPhaseKoopmanEigenfunction_iff]
  refine ⟨differentiableAt_phaseMonomial_coord (M.orthoMonomialExp a η), fun θ ↦ ?_⟩
  have hreal : (∑ j : V,
      M.orthoMonomialExp a η j * kuramotoPhaseVec M.toKuramotoGraph θ j) = 0 := by
    simp only [M.orthoMonomialExp_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_monomialExp_kuramotoPhaseVec]
    exact hortho η
  rw [phaseKoopmanGen_phaseMonomial, show (∑ j : V, (M.orthoMonomialExp a η j : ℂ) *
    (kuramotoPhaseVec M.toKuramotoGraph θ j : ℂ)) = 0 by exact_mod_cast hreal]; ring
private lemma sum_orthoMonomialExp_conserved {a : Fin (m - 1) → Fin m → ℝ}
    (hortho : ∀ η, ∑ τ, a η τ * M.monomialFreq τ = 0) {θ : ℝ → V → ℝ} {r : ℝ} (hr : 0 < r)
    (hθ : ∀ t ∈ Set.Icc (-r) r, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-r) r) t)
    {t : ℝ} (ht : t ∈ Set.Icc (-r) r) (η : Fin (m - 1)) :
    ∑ j : V, M.orthoMonomialExp a η j * θ t j = ∑ j : V, M.orthoMonomialExp a η j * θ 0 j := by
  have hswap (s : ℝ) : (∑ j : V, M.orthoMonomialExp a η j * θ s j) =
      ∑ τ : Fin m, a η τ * ∑ j : V, M.monomialExp τ j * θ s j := by
    simp only [M.orthoMonomialExp_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [hswap t, hswap 0, Finset.sum_congr rfl fun τ _ ↦ by
    rw [linearPhase_monomialPart_eq M τ hr (fun s hs j hj ↦ hθ s hs τ j hj) t ht]]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hortho η, zero_mul, add_zero]
/-- Any linearly independent family `a` orthogonal to `M.monomialFreq` yields `m - 1` linearly
independent null-eigenvalue monomial constants of motion and conserved linear phases. -/
theorem ModularKuramotoGraph.orthoMonomialExp_invariants {a : Fin (m - 1) → Fin m → ℝ}
    (hli : LinearIndependent ℝ a) (hortho : ∀ η, ∑ τ, a η τ * M.monomialFreq τ = 0) :
    LinearIndependent ℝ (M.orthoMonomialExp a) ∧
    (∀ η, IsPhaseKoopmanEigenfunction M.toKuramotoGraph
      (phaseMonomial (M.orthoMonomialExp a η)) 0) ∧
    ∀ {θ : ℝ → V → ℝ} {r : ℝ}, 0 < r →
      (∀ t ∈ Set.Icc (-r) r, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
        HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-r) r) t) →
      ∀ t ∈ Set.Icc (-r) r, ∀ η,
        (∑ j : V, M.orthoMonomialExp a η j * θ t j = ∑ j : V, M.orthoMonomialExp a η j * θ 0 j) ∧
        phaseMonomial (M.orthoMonomialExp a η) (θ t) =
          phaseMonomial (M.orthoMonomialExp a η) (θ 0) := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_,
    isPhaseKoopmanEigenfunction_orthoMonomialExp M hortho, fun hr hθ t ht η ↦ ?_⟩
  · have hμ : ∑ τ : Fin m, (∑ η : Fin (m - 1), g η * a η τ) • M.monomialExp τ = 0 := by
      ext j; have hj := congr_fun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        M.orthoMonomialExp_apply, Finset.mul_sum, Finset.sum_mul] at hj ⊢
      rw [Finset.sum_comm]; simpa only [mul_assoc] using hj
    have ha_zero : ∑ η : Fin (m - 1), g η • a η = 0 := by
      ext τ; simpa [Finset.sum_apply, smul_eq_mul] using
        Fintype.linearIndependent_iff.mp M.linearIndependent_monomialExp _ hμ τ
    exact Fintype.linearIndependent_iff.mp hli g ha_zero
  · have hlin := sum_orthoMonomialExp_conserved M hortho hr hθ ht η
    exact ⟨hlin, by rw [phaseMonomial_apply, phaseMonomial_apply]; congr 2; exact_mod_cast hlin⟩
/-- Consecutive orthogonal-complement basis vectors `a_η = ω̃_{η+1} e_η - ω̃_η e_{η+1}`. -/
noncomputable def ModularKuramotoGraph.consecBasisVec (η : Fin (m - 1)) : Fin m → ℝ :=
  M.monomialFreq ⟨η.1 + 1, by omega⟩ • Pi.single ⟨η.1, by omega⟩ 1 -
    M.monomialFreq ⟨η.1, by omega⟩ • Pi.single ⟨η.1 + 1, by omega⟩ 1
@[simp] theorem ModularKuramotoGraph.consecBasisVec_apply (η : Fin (m - 1)) (τ : Fin m) :
    M.consecBasisVec η τ =
      (if τ = ⟨η.1, by omega⟩ then M.monomialFreq ⟨η.1 + 1, by omega⟩ else 0) -
        if τ = ⟨η.1 + 1, by omega⟩ then M.monomialFreq ⟨η.1, by omega⟩ else 0 := by
  simp [ModularKuramotoGraph.consecBasisVec, Pi.single_apply]
/-- Agreement between `M.consecMonomialExp` and `M.orthoMonomialExp M.consecBasisVec`. -/
theorem ModularKuramotoGraph.consecMonomialExp_eq_orthoMonomialExp :
    M.consecMonomialExp = M.orthoMonomialExp M.consecBasisVec := by
  ext η j; rw [M.consecMonomialExp_apply, M.orthoMonomialExp_apply]
  simp [sub_mul, Finset.sum_sub_distrib]
/-- Orthogonality `∑_τ a_{η τ} ω̃_τ = 0` of `M.consecBasisVec`. -/
theorem ModularKuramotoGraph.sum_consecBasisVec_mul_monomialFreq (η : Fin (m - 1)) :
    ∑ τ : Fin m, M.consecBasisVec η τ * M.monomialFreq τ = 0 := by
  simp only [M.consecBasisVec_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
/-- Null-eigenvalue property and linear phase conservation of `M.consecMonomialExp η`. -/
theorem ModularKuramotoGraph.consecMonomialExp_conservation (η : Fin (m - 1)) :
    IsPhaseKoopmanEigenfunction M.toKuramotoGraph (phaseMonomial (M.consecMonomialExp η)) 0 ∧
      ∀ {θ : ℝ → V → ℝ} {a : ℝ}, 0 < a →
        (∀ t ∈ Set.Icc (-a) a, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
          HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) →
        ∀ t ∈ Set.Icc (-a) a, ∑ j : V, M.consecMonomialExp η j * θ t j =
          ∑ j : V, M.consecMonomialExp η j * θ 0 j := by
  rw [M.consecMonomialExp_eq_orthoMonomialExp]
  exact ⟨isPhaseKoopmanEigenfunction_orthoMonomialExp M M.sum_consecBasisVec_mul_monomialFreq η,
    fun ha hθ t ht ↦
      sum_orthoMonomialExp_conserved M M.sum_consecBasisVec_mul_monomialFreq ha hθ ht η⟩
/-- Linear independence of `M.consecBasisVec` and `M.consecMonomialExp` when `ω̃_{η+1} ≠ 0`. -/
theorem ModularKuramotoGraph.linearIndependent_consecMonomialExp
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) :
    LinearIndependent ℝ M.consecBasisVec ∧ LinearIndependent ℝ M.consecMonomialExp := by
  have hli : LinearIndependent ℝ M.consecBasisVec :=
    Fintype.linearIndependent_iff.mpr fun g hg η ↦ (Nat.strongRecOn (motive := fun k ↦
        ∀ hk : k < m - 1, g ⟨k, hk⟩ = 0) η.1 (fun k ih hk ↦ by
      have hval := congr_fun hg ⟨k, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        M.consecBasisVec_apply, Fin.ext_iff] at hval
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun x _ hx ↦ by
        by_cases hlt : x.1 < k
        · rw [show g x = 0 from ih x.1 hlt x.2, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hx,
            ite_eq_right_iff.mpr (by omega), sub_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hval
      dsimp only at hval; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr (by omega), sub_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_right (hfreq ⟨k, hk⟩)) η.2)
  exact ⟨hli, M.consecMonomialExp_eq_orthoMonomialExp ▸
    (M.orthoMonomialExp_invariants hli M.sum_consecBasisVec_mul_monomialFreq).1⟩

/-- Existence of an eliminated representative `elimIdx η ∈ M.part.monomialPart η` for each `η`. -/
theorem ModularKuramotoGraph.exists_elimIdx :
    ∃ elimIdx : Fin (m - 1) → V, ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩ :=
  ⟨fun η ↦ (M.part.monomialPart_nonempty ⟨η.1, by omega⟩).choose,
    fun η ↦ (M.part.monomialPart_nonempty ⟨η.1, by omega⟩).choose_spec⟩
/-- Canonical maximum-element choice `j_η = max ℳ_η` when `V` carries a linear order. -/
def ModularKuramotoGraph.maxElimIdx [LinearOrder V] (η : Fin (m - 1)) : V :=
  (M.part.monomialPart ⟨η.1, by omega⟩).max' (M.part.monomialPart_nonempty ⟨η.1, by omega⟩)
@[simp] theorem ModularKuramotoGraph.maxElimIdx_apply [LinearOrder V] (η : Fin (m - 1)) :
    M.maxElimIdx η = (M.part.monomialPart ⟨η.1, by omega⟩).max'
      (M.part.monomialPart_nonempty ⟨η.1, by omega⟩) := by rfl
theorem ModularKuramotoGraph.maxElimIdx_mem [LinearOrder V] (η : Fin (m - 1)) :
    M.maxElimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩ := Finset.max'_mem _ _
/-- Any choice `elimIdx η ∈ M.part.monomialPart η` is injective. -/
theorem ModularKuramotoGraph.elimIdx_injective {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    Function.Injective elimIdx := fun _ _ h ↦
  Fin.ext (Fin.mk.inj (M.part.monomialPart_unique (h ▸ helim _) (helim _)))
/-- Cardinality, inclusion, disjointness from `ℳ_m`, and partwise uniqueness of `elimSet`. -/
theorem elimSet_properties {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    (elimSet elimIdx).card = m - 1 ∧ elimSet elimIdx ⊆ M.part.monomialUnion ∧
      (∀ _hm : 1 ≤ m, Disjoint (elimSet elimIdx) (M.part.monomialPart ⟨m - 1, by omega⟩)) ∧
      ∀ (η : Fin (m - 1)) (v : V),
        v ∈ elimSet elimIdx ∧ v ∈ M.part.monomialPart ⟨η.1, by omega⟩ ↔ v = elimIdx η := by
  classical
  refine ⟨by rw [elimSet_def, Finset.card_image_of_injective _ (M.elimIdx_injective helim),
      Finset.card_fin],
    fun v hv ↦ by obtain ⟨η, rfl⟩ := (mem_elimSet elimIdx v).mp hv
                  exact (M.part.mem_monomialUnion _).mpr ⟨⟨η.1, by omega⟩, helim η⟩,
    fun hm ↦ Finset.disjoint_left.mpr fun v hv hlast ↦ by
      obtain ⟨η, rfl⟩ := (mem_elimSet elimIdx v).mp hv
      have := Fin.mk.inj (M.part.monomialPart_unique (helim η) hlast); omega,
    fun η v ↦ ⟨fun ⟨hvE, hvM⟩ ↦ ?_, fun h ↦ ⟨h ▸ (mem_elimSet _ _).mpr ⟨η, rfl⟩, h ▸ helim η⟩⟩⟩
  obtain ⟨ε, rfl⟩ := (mem_elimSet elimIdx v).mp hvE
  exact congrArg elimIdx (Fin.ext (Fin.mk.inj (M.part.monomialPart_unique (helim ε) hvM)))
/-- Kept monomial vertex subset `ℳ \ ℐ`. -/
noncomputable def monomialKeptSet (elimIdx : Fin (m - 1) → V) : Finset V := by
  classical exact M.part.monomialUnion \ elimSet elimIdx
theorem monomialKeptSet_def [DecidableEq V] (elimIdx : Fin (m - 1) → V) :
    monomialKeptSet M elimIdx = M.part.monomialUnion \ elimSet elimIdx := by
  ext v; simp [monomialKeptSet]
@[simp] theorem mem_monomialKeptSet (elimIdx : Fin (m - 1) → V) (v : V) :
    v ∈ monomialKeptSet M elimIdx ↔ v ∈ M.part.monomialUnion ∧ v ∉ elimSet elimIdx := by
  classical simp [monomialKeptSet]
/-- Cardinality of `ℳ` equals `∑_τ d_τ` and `#(ℳ \ ℐ) = ∑_τ d_τ - (m - 1)`. -/
theorem card_monomialKeptSet {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    M.part.monomialUnion.card = (∑ τ : Fin m, (M.part.monomialPart τ).card) ∧
      (monomialKeptSet M elimIdx).card =
        (∑ τ : Fin m, (M.part.monomialPart τ).card) - (m - 1) := by
  classical
  have hcardU : M.part.monomialUnion.card = ∑ τ : Fin m, (M.part.monomialPart τ).card := by
    rw [show M.part.monomialUnion = Finset.univ.biUnion M.part.monomialPart by ext v; simp,
      Finset.card_biUnion fun _ _ _ _ hne ↦ M.part.disjoint_monomial hne]
  have hp := elimSet_properties M helim
  exact ⟨hcardU, by rw [monomialKeptSet_def, Finset.card_sdiff_of_subset hp.2.1, hcardU, hp.1]⟩
/-- Lower-right `(m - 1) × (m - 1)` upper-bidiagonal block `V₂₂` of `V`. -/
noncomputable def monomialUpperBidiag (elimIdx : Fin (m - 1) → V) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Matrix.of fun η ε ↦ M.consecMonomialExp η (elimIdx ε)
@[simp] theorem monomialUpperBidiag_apply (elimIdx : Fin (m - 1) → V) (η ε : Fin (m - 1)) :
    monomialUpperBidiag M elimIdx η ε = M.consecMonomialExp η (elimIdx ε) := by rfl
/-- Full block matrix `V = Matrix.fromBlocks 1 0 V₂₁ V₂₂` on `(ℳ \ ℐ) ⊕ Fin (m - 1)`. -/
noncomputable def monomialCoordMatrix [DecidableEq V] (elimIdx : Fin (m - 1) → V) :
    Matrix (↥(monomialKeptSet M elimIdx) ⊕ Fin (m - 1))
      (↥(monomialKeptSet M elimIdx) ⊕ Fin (m - 1)) ℝ :=
  Matrix.fromBlocks 1 0
    (Matrix.of fun η (ℓ : ↥(monomialKeptSet M elimIdx)) ↦ M.consecMonomialExp η ℓ.1)
    (monomialUpperBidiag M elimIdx)
theorem monomialCoordMatrix_def [DecidableEq V] (elimIdx : Fin (m - 1) → V) :
    monomialCoordMatrix M elimIdx = Matrix.fromBlocks 1 0
      (Matrix.of fun η (ℓ : ↥(monomialKeptSet M elimIdx)) ↦ M.consecMonomialExp η ℓ.1)
      (monomialUpperBidiag M elimIdx) := by rfl
private lemma sum_consecMonomialExp_split {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (η : Fin (m - 1)) (f : V → ℝ) :
    (∑ k : V, M.consecMonomialExp η k * f k) =
      (∑ ℓ ∈ monomialKeptSet M elimIdx, M.consecMonomialExp η ℓ * f ℓ) +
        ∑ ε : Fin (m - 1), M.consecMonomialExp η (elimIdx ε) * f (elimIdx ε) := by
  classical
  rw [(Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
      by rw [consecMonomialExp_eq_zero_of_notMem_union M η hk, zero_mul]).symm,
    ← Finset.sum_sdiff (elimSet_properties M helim).2.1, ← monomialKeptSet_def,
    elimSet_def, Finset.sum_image fun _ _ _ _ h ↦ M.elimIdx_injective helim h]
/-- Action of `monomialCoordMatrix M elimIdx` on reordered monomial phases `(θ_{ℳ \ ℐ}, θ_ℐ)`. -/
theorem monomialCoordMatrix_mulVec [DecidableEq V] {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (θ : V → ℝ) :
    monomialCoordMatrix M elimIdx *ᵥ Sum.elim (fun ℓ ↦ θ ℓ.1) (fun ε ↦ θ (elimIdx ε)) =
      Sum.elim (fun ℓ ↦ θ ℓ.1) (fun η ↦ ∑ k : V, M.consecMonomialExp η k * θ k) := by
  rw [monomialCoordMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, add_zero]; congr 1; ext η
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, monomialUpperBidiag_apply,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun k ↦ M.consecMonomialExp η k * θ k)]
  exact (sum_consecMonomialExp_split M helim η θ).symm
/-- Upper-bidiagonal structure and diagonal entries of `monomialUpperBidiag M elimIdx`. -/
theorem monomialUpperBidiag_entries {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    (monomialUpperBidiag M elimIdx).IsUpperTriangular ∧
      (∀ η ε : Fin (m - 1), η.1 + 1 < ε.1 → monomialUpperBidiag M elimIdx η ε = 0) ∧
      ∀ η : Fin (m - 1), monomialUpperBidiag M elimIdx η η =
        M.monomialFreq ⟨η.1 + 1, by omega⟩ * M.monomialExp ⟨η.1, by omega⟩ (elimIdx η) := by
  have hnot (k : ℕ) (hk : k < m) (ε : Fin (m - 1)) (hne : k ≠ ε.1) :
      M.monomialExp ⟨k, hk⟩ (elimIdx ε) = 0 :=
    monomialExp_eq_zero_of_notMem M fun hm ↦
      hne (Fin.mk.inj (M.part.monomialPart_unique hm (helim ε)))
  have hoff (η ε : Fin (m - 1)) (h1 : η.1 ≠ ε.1) (h2 : η.1 + 1 ≠ ε.1) :
      monomialUpperBidiag M elimIdx η ε = 0 := by
    rw [monomialUpperBidiag_apply, M.consecMonomialExp_apply,
      hnot η.1 (by omega) ε h1, hnot (η.1 + 1) (by omega) ε h2]; ring
  refine ⟨fun η ε hlt ↦ hoff η ε (by have : ε.1 < η.1 := hlt; omega)
    (by have : ε.1 < η.1 := hlt; omega), fun η ε hgt ↦ hoff η ε (by omega) (by omega), fun η ↦ ?_⟩
  rw [monomialUpperBidiag_apply, M.consecMonomialExp_apply,
    hnot (η.1 + 1) (by omega) η (by omega)]; ring
/-- Determinant of `monomialUpperBidiag M elimIdx`. -/
theorem det_monomialUpperBidiag {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    (monomialUpperBidiag M elimIdx).det = ∏ η : Fin (m - 1),
      (M.monomialFreq ⟨η.1 + 1, by omega⟩ * M.monomialExp ⟨η.1, by omega⟩ (elimIdx η)) := by
  have hent := monomialUpperBidiag_entries M helim
  rw [Matrix.det_of_isUpperTriangular hent.1]; exact Finset.prod_congr rfl fun η _ ↦ hent.2.2 η
/-- Determinant of the full coordinate-change matrix `monomialCoordMatrix M elimIdx`. -/
theorem det_monomialCoordMatrix [DecidableEq V] {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    (monomialCoordMatrix M elimIdx).det = ∏ η : Fin (m - 1),
      (M.monomialFreq ⟨η.1 + 1, by omega⟩ * M.monomialExp ⟨η.1, by omega⟩ (elimIdx η)) := by
  rw [monomialCoordMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    det_monomialUpperBidiag M helim]
/-- Invertibility criterion `IsUnit V₂₂.det ↔ ∀ η, ω̃_{η+1} ≠ 0`. -/
theorem isUnit_det_monomialUpperBidiag_iff {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    IsUnit (monomialUpperBidiag M elimIdx).det ↔
      ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0 := by
  rw [det_monomialUpperBidiag M helim, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact ⟨fun h η ↦ (mul_ne_zero_iff.mp (h η (Finset.mem_univ η))).1, fun h η _ ↦
    mul_ne_zero (h η) ((M.monomialExp_ne_zero_iff ⟨η.1, by omega⟩ (elimIdx η)).mpr (helim η))⟩
/-- Invertibility criterion for the full block matrix `monomialCoordMatrix M elimIdx`. -/
theorem isUnit_det_monomialCoordMatrix_iff [DecidableEq V] {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) :
    IsUnit (monomialCoordMatrix M elimIdx).det ↔
      ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0 := by
  rw [monomialCoordMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    isUnit_det_monomialUpperBidiag_iff M helim]
/-- Off-diagonal inverse matrix entry `V⁻¹_{j_η, ℓ} = -(V₂₂⁻¹ * V₂₁)_{η, ℓ}`. -/
noncomputable def monomialInvCoeff (elimIdx : Fin (m - 1) → V) (η : Fin (m - 1)) (ℓ : V) : ℝ :=
  -∑ ε : Fin (m - 1), (monomialUpperBidiag M elimIdx)⁻¹ η ε * M.consecMonomialExp ε ℓ
@[simp] theorem monomialInvCoeff_apply (elimIdx : Fin (m - 1) → V) (η : Fin (m - 1)) (ℓ : V) :
    monomialInvCoeff M elimIdx η ℓ = -∑ ε : Fin (m - 1),
      (monomialUpperBidiag M elimIdx)⁻¹ η ε * M.consecMonomialExp ε ℓ := by rfl
/-- Explicit block-matrix inverse of `monomialCoordMatrix M elimIdx`. -/
theorem inv_monomialCoordMatrix [DecidableEq V] {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0) :
    (monomialCoordMatrix M elimIdx)⁻¹ = Matrix.fromBlocks 1 0
      (Matrix.of fun η (ℓ : ↥(monomialKeptSet M elimIdx)) ↦ monomialInvCoeff M elimIdx η ℓ.1)
      (monomialUpperBidiag M elimIdx)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [show (Matrix.of fun η (ℓ : ↥(monomialKeptSet M elimIdx)) ↦
      monomialInvCoeff M elimIdx η ℓ.1) = -(monomialUpperBidiag M elimIdx)⁻¹ *
        Matrix.of fun η ℓ ↦ M.consecMonomialExp η ℓ.1 by ext η ℓ; simp [Matrix.mul_apply],
    monomialCoordMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.nonsing_inv_mul _ ((isUnit_det_monomialUpperBidiag_iff M helim).mpr hfreq)]
  simp [Matrix.fromBlocks_one]
/-- Constant-of-motion phase lag `κ_η = ∑_ε (V₂₂⁻¹)_{η ε} (ν_εᵀ θ₀)`. -/
noncomputable def kappaPhaseLag (elimIdx : Fin (m - 1) → V) (θ₀ : V → ℝ) (η : Fin (m - 1)) : ℝ :=
  ∑ ε : Fin (m - 1),
    (monomialUpperBidiag M elimIdx)⁻¹ η ε * ∑ k : V, M.consecMonomialExp ε k * θ₀ k
@[simp] theorem kappaPhaseLag_apply (elimIdx : Fin (m - 1) → V) (θ₀ : V → ℝ) (η : Fin (m - 1)) :
    kappaPhaseLag M elimIdx θ₀ η = ∑ ε : Fin (m - 1),
      (monomialUpperBidiag M elimIdx)⁻¹ η ε * ∑ k : V, M.consecMonomialExp ε k * θ₀ k := by rfl
/-- Complex monomial factor `ξ^{v_ε} = exp(i ∑_{ℓ ∈ ℳ \ ℐ} V⁻¹_{j_ε, ℓ} ϕ_ℓ)`. -/
noncomputable def monomialPhaseTerm (elimIdx : Fin (m - 1) → V) (ϕ : V → ℝ)
    (ε : Fin (m - 1)) : ℂ :=
  exp (I * ∑ ℓ ∈ monomialKeptSet M elimIdx, (monomialInvCoeff M elimIdx ε ℓ : ℂ) * (ϕ ℓ : ℂ))
@[simp] theorem monomialPhaseTerm_apply (elimIdx : Fin (m - 1) → V) (ϕ : V → ℝ)
    (ε : Fin (m - 1)) : monomialPhaseTerm M elimIdx ϕ ε = exp (I *
      ∑ ℓ ∈ monomialKeptSet M elimIdx, (monomialInvCoeff M elimIdx ε ℓ : ℂ) * (ϕ ℓ : ℂ)) := by rfl
/-- Principal-branch product formula for `monomialPhaseTerm` when `ϕ ℓ ∈ (-π, π]` on `ℳ \ ℐ`. -/
theorem monomialPhaseTerm_eq_prod_cpow (elimIdx : Fin (m - 1) → V) (ϕ : V → ℝ) (ε : Fin (m - 1))
    (hϕ : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ ℓ ∈ Set.Ioc (-Real.pi) Real.pi) :
    monomialPhaseTerm M elimIdx ϕ ε =
      ∏ ℓ ∈ monomialKeptSet M elimIdx, torusPoint ϕ ℓ ^ (monomialInvCoeff M elimIdx ε ℓ : ℂ) := by
  rw [monomialPhaseTerm_apply, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  rw [torusPoint_apply, cpow_def_of_ne_zero (exp_ne_zero _), show I * (ϕ ℓ : ℂ) = (ϕ ℓ : ℂ) * I by
    ring, log_exp (by simpa using (hϕ ℓ hℓ).1) (by simpa using (hϕ ℓ hℓ).2)]; congr 1; ring
/-- Eliminated complex factor `e^{i κ_ε} ξ^{v_ε}` entering `reducedCouplingF` and `G`. -/
noncomputable def monomialElimTerm (elimIdx : Fin (m - 1) → V) (θ₀ ϕ : V → ℝ) (ε : Fin (m - 1)) :
    ℂ := exp (I * (kappaPhaseLag M elimIdx θ₀ ε : ℂ)) * monomialPhaseTerm M elimIdx ϕ ε
@[simp] theorem monomialElimTerm_apply (elimIdx : Fin (m - 1) → V) (θ₀ ϕ : V → ℝ)
    (ε : Fin (m - 1)) : monomialElimTerm M elimIdx θ₀ ϕ ε =
      exp (I * (kappaPhaseLag M elimIdx θ₀ ε : ℂ)) * monomialPhaseTerm M elimIdx ϕ ε := by rfl
/-- Exact recovery of `θ (elimIdx η)` from `θ` on `ℳ \ ℐ` and the linear invariants `ν_εᵀ θ`. -/
theorem elimIdx_coord_eq_inv_linearComb {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0)
    (θ : V → ℝ) (η : Fin (m - 1)) :
    θ (elimIdx η) = (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * θ ℓ) +
      kappaPhaseLag M elimIdx θ η := by
  have hkap : kappaPhaseLag M elimIdx θ η =
      -(∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * θ ℓ) +
        ∑ δ : Fin (m - 1), ((monomialUpperBidiag M elimIdx)⁻¹ *
          monomialUpperBidiag M elimIdx) η δ * θ (elimIdx δ) := by
    rw [kappaPhaseLag_apply]
    simp_rw [sum_consecMonomialExp_split M helim _ θ, mul_add, Finset.sum_add_distrib]; congr 1
    · simp only [monomialInvCoeff_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    · simp only [Matrix.mul_apply, monomialUpperBidiag_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]; exact Finset.sum_comm
  rw [hkap, Matrix.nonsing_inv_mul _ ((isUnit_det_monomialUpperBidiag_iff M helim).mpr hfreq)]
  simp [Matrix.one_apply]

/-- Transformed coordinates `ϕ` keeping `θ` outside `ℐ` and `ϕ (elimIdx η) = ∑_k ν_{η k} θ_k`. -/
noncomputable def monomialCoordMap (elimIdx : Fin (m - 1) → V) (θ : V → ℝ) (j : V) : ℝ := by
  classical exact if h : ∃ η : Fin (m - 1), elimIdx η = j then
    ∑ k : V, M.consecMonomialExp h.choose k * θ k else θ j
theorem monomialCoordMap_of_notMem_elimSet (elimIdx : Fin (m - 1) → V) (θ : V → ℝ) {j : V}
    (hj : j ∉ elimSet elimIdx) : monomialCoordMap M elimIdx θ j = θ j := by
  classical simp [monomialCoordMap, show ¬ ∃ η, elimIdx η = j by simpa [mem_elimSet] using hj]
theorem monomialCoordMap_elimIdx {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (θ : V → ℝ) (η : Fin (m - 1)) :
    monomialCoordMap M elimIdx θ (elimIdx η) = ∑ k : V, M.consecMonomialExp η k * θ k := by
  classical have hex : ∃ ε : Fin (m - 1), elimIdx ε = elimIdx η := ⟨η, rfl⟩
  simp [monomialCoordMap, hex, M.elimIdx_injective helim hex.choose_spec]
/-- Phase configuration `θ` reconstructed from reduced phases `ϕ` on `ℳ \ ℐ` and `θ₀`. -/
noncomputable def monomialReconstructPhase (elimIdx : Fin (m - 1) → V) (θ₀ ϕ : V → ℝ)
    (j : V) : ℝ := by
  classical exact if h : ∃ η : Fin (m - 1), elimIdx η = j then
    (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx h.choose ℓ * ϕ ℓ) +
      kappaPhaseLag M elimIdx θ₀ h.choose else ϕ j
theorem monomialReconstructPhase_of_notMem_elimSet (elimIdx : Fin (m - 1) → V) (θ₀ ϕ : V → ℝ)
    {j : V} (hj : j ∉ elimSet elimIdx) : monomialReconstructPhase M elimIdx θ₀ ϕ j = ϕ j := by
  classical simp [monomialReconstructPhase,
    show ¬ ∃ η, elimIdx η = j by simpa [mem_elimSet] using hj]
theorem monomialReconstructPhase_elimIdx {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (θ₀ ϕ : V → ℝ)
    (η : Fin (m - 1)) : monomialReconstructPhase M elimIdx θ₀ ϕ (elimIdx η) =
      (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ ℓ) +
        kappaPhaseLag M elimIdx θ₀ η := by
  classical have hex : ∃ ε : Fin (m - 1), elimIdx ε = elimIdx η := ⟨η, rfl⟩
  simp [monomialReconstructPhase, hex, M.elimIdx_injective helim hex.choose_spec]
/-- Reduced real-phase right-hand side on `ℳ_η \ {j_η}` (`η < m - 1`). -/
noncomputable def reducedMonomialInitRHS [DecidableEq V] (elimIdx : Fin (m - 1) → V)
    (θ₀ ϕ : V → ℝ) (η : Fin (m - 1)) (j : V) : ℝ :=
  M.natFreq j + (1 / M.monomialExp ⟨η.1, by omega⟩ j) *
      (∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
        M.symmBlockS j k * Real.sin (ϕ k - ϕ j - M.skewLagKappa j k)) +
    (1 / M.monomialExp ⟨η.1, by omega⟩ j) * M.symmBlockS j (elimIdx η) *
      Real.sin ((∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ ℓ) -
        ϕ j - M.skewLagKappa j (elimIdx η) + kappaPhaseLag M elimIdx θ₀ η)
@[simp] theorem reducedMonomialInitRHS_apply [DecidableEq V] (elimIdx : Fin (m - 1) → V)
    (θ₀ ϕ : V → ℝ) (η : Fin (m - 1)) (j : V) : reducedMonomialInitRHS M elimIdx θ₀ ϕ η j =
      M.natFreq j + (1 / M.monomialExp ⟨η.1, by omega⟩ j) *
          (∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
            M.symmBlockS j k * Real.sin (ϕ k - ϕ j - M.skewLagKappa j k)) +
        (1 / M.monomialExp ⟨η.1, by omega⟩ j) * M.symmBlockS j (elimIdx η) *
          Real.sin ((∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ ℓ) -
            ϕ j - M.skewLagKappa j (elimIdx η) + kappaPhaseLag M elimIdx θ₀ η) := by rfl
private lemma monomialPhaseRHS_reconstruct_eq [DecidableEq V] {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) (θ₀ ϕ : V → ℝ) :
    (∀ (hm : 1 ≤ m), ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩,
      M.monomialPhaseRHS ⟨m - 1, by omega⟩ (monomialReconstructPhase M elimIdx θ₀ ϕ) j =
        M.monomialPhaseRHS ⟨m - 1, by omega⟩ ϕ j) ∧
    ∀ (η : Fin (m - 1)), ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩, j ≠ elimIdx η →
      M.monomialPhaseRHS ⟨η.1, by omega⟩ (monomialReconstructPhase M elimIdx θ₀ ϕ) j =
        reducedMonomialInitRHS M elimIdx θ₀ ϕ η j := by
  have hp := elimSet_properties M helim; refine ⟨fun hm j hj ↦ ?_, fun η j hj hj_ne ↦ ?_⟩
  · have hnot (k) (hk : k ∈ M.part.monomialPart ⟨m - 1, by omega⟩) : k ∉ elimSet elimIdx :=
      fun hkE ↦ Finset.disjoint_left.mp (hp.2.2.1 hm) hkE hk
    rw [M.monomialPhaseRHS_apply, M.monomialPhaseRHS_apply]; congr 2
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ ϕ (hnot k hk),
        monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ ϕ (hnot j hj)]
  · have herase : (∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
        M.symmBlockS j k * Real.sin
          (monomialReconstructPhase M elimIdx θ₀ ϕ k - ϕ j - M.skewLagKappa j k)) =
        ∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
          M.symmBlockS j k * Real.sin (ϕ k - ϕ j - M.skewLagKappa j k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ ϕ fun hE ↦
          (Finset.ne_of_mem_erase hk) ((hp.2.2.2 η k).mp ⟨hE, Finset.mem_of_mem_erase hk⟩)]
    rw [M.monomialPhaseRHS_apply, reducedMonomialInitRHS_apply,
      ← Finset.add_sum_erase _ _ (helim η), monomialReconstructPhase_elimIdx M helim θ₀ ϕ η,
      monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ ϕ
        (fun hE ↦ hj_ne ((hp.2.2.2 η j).mp ⟨hE, hj⟩)), herase]
    ring_nf
/-- Forward partial integration of the monomial phase subsystem onto `ℳ \ ℐ`. -/
theorem ModularKuramotoGraph.monomial_phase_reduction_forward [DecidableEq V]
    {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0)
    {θ : ℝ → V → ℝ} {θ₀ : V → ℝ} {a : ℝ} (ha : 0 < a) (hθ0 : θ 0 = θ₀)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) :
    let ϕ : ℝ → V → ℝ := fun t ↦ monomialCoordMap M elimIdx (θ t)
    (∀ t ∈ Set.Icc (-a) a, ∀ η, HasDerivWithinAt (fun s ↦ ϕ s (elimIdx η)) 0 (Set.Icc (-a) a) t ∧
      ϕ t (elimIdx η) = ∑ k : V, M.consecMonomialExp η k * θ₀ k) ∧
    (∀ t ∈ Set.Icc (-a) a, ∀ η, θ t (elimIdx η) =
      (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ t ℓ) +
        kappaPhaseLag M elimIdx θ₀ η) ∧
    (∀ (hm : 1 ≤ m), ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩,
      HasDerivWithinAt (fun s ↦ ϕ s j)
        (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t) ∧
    ∀ t ∈ Set.Icc (-a) a, ∀ (η : Fin (m - 1)),
      ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩, j ≠ elimIdx η →
        HasDerivWithinAt (fun s ↦ ϕ s j)
          (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j) (Set.Icc (-a) a) t := by
  intro ϕ
  have hcons (t) (ht : t ∈ Set.Icc (-a) a) (η : Fin (m - 1)) :
      (∑ k : V, M.consecMonomialExp η k * θ t k) = ∑ k : V, M.consecMonomialExp η k * θ₀ k :=
    hθ0 ▸ (M.consecMonomialExp_conservation η).2 ha hθ t ht
  have hrec_θ (t) (ht : t ∈ Set.Icc (-a) a) (η : Fin (m - 1)) : θ t (elimIdx η) =
      (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ t ℓ) +
        kappaPhaseLag M elimIdx θ₀ η := by
    rw [elimIdx_coord_eq_inv_linearComb M helim hfreq (θ t) η]; refine congrArg₂ _
      (Finset.sum_congr rfl fun ℓ hℓ ↦ by dsimp only [ϕ]; rw [
        monomialCoordMap_of_notMem_elimSet M elimIdx (θ t) ((mem_monomialKeptSet M _ ℓ).mp hℓ).2])
      (by simp only [kappaPhaseLag_apply]
          exact Finset.sum_congr rfl fun ε _ ↦ by rw [hcons t ht ε])
  have hrec_eq (t) (ht : t ∈ Set.Icc (-a) a) :
      monomialReconstructPhase M elimIdx θ₀ (ϕ t) = θ t := funext fun k ↦ by
    by_cases hkE : k ∈ elimSet elimIdx
    · obtain ⟨η, rfl⟩ := (mem_elimSet elimIdx k).mp hkE
      rw [monomialReconstructPhase_elimIdx M helim θ₀ (ϕ t) η, hrec_θ t ht η]
    · exact (monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ _ hkE).trans
        (monomialCoordMap_of_notMem_elimSet M elimIdx (θ t) hkE)
  have hp := elimSet_properties M helim
  refine ⟨fun t ht η ↦ ?_, hrec_θ, fun hm t ht j hj ↦ ?_, fun t ht η j hj hj_ne ↦ ?_⟩
  · have hval (s) (hs : s ∈ Set.Icc (-a) a) : ϕ s (elimIdx η) =
        ∑ k : V, M.consecMonomialExp η k * θ₀ k := by
      dsimp only [ϕ]; rw [monomialCoordMap_elimIdx M helim (θ s) η, hcons s hs η]
    exact ⟨(hasDerivWithinAt_const t _ _).congr hval (hval t ht), hval t ht⟩
  · have hj_not : j ∉ elimSet elimIdx := fun hE ↦ Finset.disjoint_left.mp (hp.2.2.1 hm) hE hj
    exact ((hθ t ht ⟨m - 1, by omega⟩ j hj).congr
      (fun s _ ↦ monomialCoordMap_of_notMem_elimSet M elimIdx (θ s) hj_not)
      (monomialCoordMap_of_notMem_elimSet M elimIdx (θ t) hj_not)).congr_deriv
      (by rw [← hrec_eq t ht, (monomialPhaseRHS_reconstruct_eq M helim θ₀ (ϕ t)).1 hm j hj])
  · have hj_not : j ∉ elimSet elimIdx := fun hE ↦ hj_ne ((hp.2.2.2 η j).mp ⟨hE, hj⟩)
    exact ((hθ t ht ⟨η.1, by omega⟩ j hj).congr
      (fun s _ ↦ monomialCoordMap_of_notMem_elimSet M elimIdx (θ s) hj_not)
      (monomialCoordMap_of_notMem_elimSet M elimIdx (θ t) hj_not)).congr_deriv
      (by rw [← hrec_eq t ht, (monomialPhaseRHS_reconstruct_eq M helim θ₀ (ϕ t)).2 η j hj hj_ne])
/-- Converse partial integration reconstructing a full phase solution `θ` on `ℳ` from `ϕ`. -/
theorem ModularKuramotoGraph.monomial_phase_reduction_converse [DecidableEq V]
    {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0)
    {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ} {a : ℝ} (hϕ0 : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ)
    (hϕ_last : ∀ (hm : 1 ≤ m), ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩,
      HasDerivWithinAt (fun s ↦ ϕ s j)
        (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
    (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ (η : Fin (m - 1)),
      ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩, j ≠ elimIdx η →
        HasDerivWithinAt (fun s ↦ ϕ s j)
          (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j) (Set.Icc (-a) a) t) :
    let θ : ℝ → V → ℝ := fun t ↦ monomialReconstructPhase M elimIdx θ₀ (ϕ t)
    (∀ j ∈ M.part.monomialUnion, θ 0 j = θ₀ j) ∧
      ∀ t ∈ Set.Icc (-a) a, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
        HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t := by
  intro θ; refine ⟨fun j hj ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [θ]; by_cases hjE : j ∈ elimSet elimIdx
    · obtain ⟨η, rfl⟩ := (mem_elimSet elimIdx j).mp hjE
      rw [monomialReconstructPhase_elimIdx M helim θ₀ (ϕ 0) η, Finset.sum_congr rfl fun ℓ hℓ ↦
        by rw [hϕ0 ℓ hℓ], ← elimIdx_coord_eq_inv_linearComb M helim hfreq θ₀ η]
    · rw [monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ (ϕ 0) hjE,
        hϕ0 j ((mem_monomialKeptSet M elimIdx j).mpr ⟨hj, hjE⟩)]
  · have hϕ_part (τ : Fin m) (j : V) (hj : j ∈ M.part.monomialPart τ)
        (hj_not : j ∉ elimSet elimIdx) :
        HasDerivWithinAt (fun s ↦ ϕ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t := by
      have hm : 1 ≤ m := by have := τ.2; omega
      by_cases hlast : τ.1 = m - 1
      · have hτ : τ = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hlast; subst hτ
        exact (hϕ_last hm t ht j hj).congr_deriv
          ((monomialPhaseRHS_reconstruct_eq M helim θ₀ (ϕ t)).1 hm j hj).symm
      · let η : Fin (m - 1) := ⟨τ.1, by omega⟩
        have hj_ne : j ≠ elimIdx η := fun h ↦ hj_not (h ▸ (mem_elimSet _ _).mpr ⟨η, rfl⟩)
        exact (hϕ_init t ht η j hj hj_ne).congr_deriv
          ((monomialPhaseRHS_reconstruct_eq M helim θ₀ (ϕ t)).2 η j hj hj_ne).symm
    have hϕ_deriv (ℓ : V) (hℓ : ℓ ∈ monomialKeptSet M elimIdx) : HasDerivWithinAt (fun s ↦ ϕ s ℓ)
        (kuramotoPhaseVec M.toKuramotoGraph (θ t) ℓ) (Set.Icc (-a) a) t := by
      obtain ⟨hU, hnot⟩ := (mem_monomialKeptSet M elimIdx ℓ).mp hℓ
      obtain ⟨τ, hτ⟩ := (M.part.mem_monomialUnion ℓ).mp hU
      exact (hϕ_part τ ℓ hτ hnot).congr_deriv
        (M.kuramotoPhaseVec_of_mem_monomialPart hτ (θ t)).symm
    intro τ j hj; by_cases hjE : j ∈ elimSet elimIdx
    · obtain ⟨δ, rfl⟩ := (mem_elimSet elimIdx j).mp hjE
      have hτ : τ = ⟨δ.1, by omega⟩ := M.part.monomialPart_unique hj (helim δ); subst hτ
      have hν (ε : Fin (m - 1)) : (∑ k : V,
          M.consecMonomialExp ε k * kuramotoPhaseVec M.toKuramotoGraph (θ t) k) = 0 := by
        simp only [M.consecMonomialExp_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum, sum_monomialExp_kuramotoPhaseVec]; ring
      have hid := elimIdx_coord_eq_inv_linearComb M helim hfreq
        (kuramotoPhaseVec M.toKuramotoGraph (θ t)) δ
      rw [kappaPhaseLag_apply, show (∑ ε, (monomialUpperBidiag M elimIdx)⁻¹ δ ε * _) = 0 by
          simp_rw [hν, mul_zero, Finset.sum_const_zero], add_zero,
        M.kuramotoPhaseVec_of_mem_monomialPart (helim δ) (θ t)] at hid
      exact (((HasDerivWithinAt.fun_sum fun ℓ hℓ ↦ (hϕ_deriv ℓ hℓ).const_mul _).add_const _).congr
        (fun s _ ↦ monomialReconstructPhase_elimIdx M helim θ₀ (ϕ s) δ)
        (monomialReconstructPhase_elimIdx M helim θ₀ (ϕ t) δ)).congr_deriv hid.symm
    · exact (hϕ_part τ j hj hjE).congr
        (fun s _ ↦ monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ (ϕ s) hjE)
        (monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ (ϕ t) hjE)
/-- Closure of `∑_{k ∈ ℳ} c_k e^{i θ_k}` via `ξ_k = e^{i ϕ_k}` and `monomialElimTerm`. -/
theorem ModularKuramotoGraph.sum_monomialUnion_torusPoint_eq {elimIdx : Fin (m - 1) → V}
    (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩) {θ ϕ θ₀ : V → ℝ}
    (hkept : ∀ k ∈ monomialKeptSet M elimIdx, θ k = ϕ k)
    (helim_θ : ∀ ε, θ (elimIdx ε) =
      (∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx ε ℓ * ϕ ℓ) +
        kappaPhaseLag M elimIdx θ₀ ε) (ccoeff : V → ℂ) :
    (∑ k ∈ M.part.monomialUnion, ccoeff k * torusPoint θ k) =
      (∑ k ∈ monomialKeptSet M elimIdx, ccoeff k * torusPoint ϕ k) +
        ∑ ε : Fin (m - 1), ccoeff (elimIdx ε) * monomialElimTerm M elimIdx θ₀ ϕ ε := by
  classical
  rw [← Finset.sum_sdiff (elimSet_properties M helim).2.1, ← monomialKeptSet_def, elimSet_def,
    Finset.sum_image fun _ _ _ _ h ↦ M.elimIdx_injective helim h]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk ↦ by rw [torusPoint_apply, torusPoint_apply,
    hkept k hk]) (Finset.sum_congr rfl fun ε _ ↦ ?_)
  rw [torusPoint_apply, helim_θ ε, monomialElimTerm_apply, monomialPhaseTerm_apply, ← exp_add]
  congr 2; push_cast; ring
/-- Complex monomial velocity right-hand side on `M.part.monomialPart τ`. -/
noncomputable def ModularKuramotoGraph.monomialComplexRHS (τ : Fin m) (ξ : V → ℂ) (j : V) : ℂ :=
  I * (M.natFreq j : ℂ) * ξ j + (1 / (2 * (M.monomialExp τ j : ℂ))) *
    ∑ k ∈ M.part.monomialPart τ, (M.symmBlockS j k : ℂ) *
      (ξ k * exp (-I * (M.skewLagKappa j k : ℂ)) -
        conj (ξ k) * ξ j ^ 2 * exp (I * (M.skewLagKappa j k : ℂ)))
@[simp] theorem ModularKuramotoGraph.monomialComplexRHS_apply (τ : Fin m) (ξ : V → ℂ) (j : V) :
    M.monomialComplexRHS τ ξ j = I * (M.natFreq j : ℂ) * ξ j +
      (1 / (2 * (M.monomialExp τ j : ℂ))) * ∑ k ∈ M.part.monomialPart τ,
        (M.symmBlockS j k : ℂ) * (ξ k * exp (-I * (M.skewLagKappa j k : ℂ)) -
          conj (ξ k) * ξ j ^ 2 * exp (I * (M.skewLagKappa j k : ℂ))) := by rfl
/-- Reduced complex monomial velocity right-hand side on `ℳ_η \ {j_η}`. -/
noncomputable def reducedMonomialComplexInitRHS [DecidableEq V] (elimIdx : Fin (m - 1) → V)
    (κ : Fin (m - 1) → ℝ) (ξ : V → ℂ) (ξv : Fin (m - 1) → ℂ) (η : Fin (m - 1)) (j : V) : ℂ :=
  I * (M.natFreq j : ℂ) * ξ j +
    (1 / (2 * (M.monomialExp ⟨η.1, by omega⟩ j : ℂ))) *
      (∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
        (M.symmBlockS j k : ℂ) * (ξ k * exp (-I * (M.skewLagKappa j k : ℂ)) -
          conj (ξ k) * ξ j ^ 2 * exp (I * (M.skewLagKappa j k : ℂ)))) +
    (1 / (2 * (M.monomialExp ⟨η.1, by omega⟩ j : ℂ))) * (M.symmBlockS j (elimIdx η) : ℂ) *
      (ξv η * exp (I * ((κ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ))) -
        conj (ξv η) * ξ j ^ 2 * exp (-I * ((κ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ))))
@[simp] theorem reducedMonomialComplexInitRHS_apply [DecidableEq V] (elimIdx : Fin (m - 1) → V)
    (κ : Fin (m - 1) → ℝ) (ξ : V → ℂ) (ξv : Fin (m - 1) → ℂ) (η : Fin (m - 1)) (j : V) :
    reducedMonomialComplexInitRHS M elimIdx κ ξ ξv η j = I * (M.natFreq j : ℂ) * ξ j +
      (1 / (2 * (M.monomialExp ⟨η.1, by omega⟩ j : ℂ))) *
        (∑ k ∈ (M.part.monomialPart ⟨η.1, by omega⟩).erase (elimIdx η),
          (M.symmBlockS j k : ℂ) * (ξ k * exp (-I * (M.skewLagKappa j k : ℂ)) -
            conj (ξ k) * ξ j ^ 2 * exp (I * (M.skewLagKappa j k : ℂ)))) +
      (1 / (2 * (M.monomialExp ⟨η.1, by omega⟩ j : ℂ))) * (M.symmBlockS j (elimIdx η) : ℂ) *
        (ξv η * exp (I * ((κ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ))) -
          conj (ξv η) * ξ j ^ 2 *
            exp (-I * ((κ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ)))) := by rfl
private lemma torusPoint_skewLag_diff (ϕ : V → ℝ) (j k : V) :
    torusPoint ϕ k * exp (-I * (M.skewLagKappa j k : ℂ)) -
        conj (torusPoint ϕ k) * torusPoint ϕ j ^ 2 * exp (I * (M.skewLagKappa j k : ℂ)) =
      2 * I * torusPoint ϕ j * (Real.sin (ϕ k - ϕ j - M.skewLagKappa j k) : ℂ) :=
  complexPair_torusPoint ϕ j (torusPoint_apply ϕ k)
/-- Agreement of `M.monomialComplexRHS` on `torusPoint ϕ` with `M.monomialPhaseRHS`. -/
theorem ModularKuramotoGraph.monomialComplexRHS_torusPoint (τ : Fin m) (ϕ : V → ℝ) (j : V) :
    M.monomialComplexRHS τ (torusPoint ϕ) j =
      I * torusPoint ϕ j * (M.monomialPhaseRHS τ ϕ j : ℂ) := by
  rw [M.monomialComplexRHS_apply, M.monomialPhaseRHS_apply]; simp_rw [torusPoint_skewLag_diff]
  rw [ofReal_add, ofReal_mul, ofReal_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ ↦ by
    rw [ofReal_mul, ofReal_div, ofReal_one, one_div, one_div, mul_inv]; ring)
/-- Agreement of `reducedMonomialComplexInitRHS` on `torusPoint ϕ` with real phase RHS. -/
theorem reducedMonomialComplexInitRHS_torusPoint [DecidableEq V] (elimIdx : Fin (m - 1) → V)
    (θ₀ ϕ : V → ℝ) (η : Fin (m - 1)) (j : V) :
    reducedMonomialComplexInitRHS M elimIdx (kappaPhaseLag M elimIdx θ₀) (torusPoint ϕ)
        (monomialPhaseTerm M elimIdx ϕ) η j =
      I * torusPoint ϕ j * (reducedMonomialInitRHS M elimIdx θ₀ ϕ η j : ℂ) := by
  rw [reducedMonomialComplexInitRHS_apply, reducedMonomialInitRHS_apply]
  set β : ℝ := ∑ ℓ ∈ monomialKeptSet M elimIdx, monomialInvCoeff M elimIdx η ℓ * ϕ ℓ
  set κ' : ℝ := M.skewLagKappa j (elimIdx η) - kappaPhaseLag M elimIdx θ₀ η
  have he_diff := complexPair_torusPoint (κ := κ') ϕ j
    (show monomialPhaseTerm M elimIdx ϕ η = exp (I * (β : ℂ)) by
      rw [monomialPhaseTerm_apply]; dsimp only [β]; push_cast; rfl)
  rw [show I * ((kappaPhaseLag M elimIdx θ₀ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ)) =
      -I * (κ' : ℂ) by dsimp only [κ']; push_cast; ring,
    show -I * ((kappaPhaseLag M elimIdx θ₀ η : ℂ) - (M.skewLagKappa j (elimIdx η) : ℂ)) =
      I * (κ' : ℂ) by dsimp only [κ']; push_cast; ring]
  simp_rw [torusPoint_skewLag_diff, he_diff, show β - ϕ j - M.skewLagKappa j (elimIdx η) +
    kappaPhaseLag M elimIdx θ₀ η = β - ϕ j - κ' by dsimp only [κ']; ring]
  rw [ofReal_add, ofReal_add, ofReal_mul, ofReal_sum, mul_add, mul_add, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ _ (congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ ↦ ?_)) ?_
  · rw [ofReal_mul, ofReal_div, ofReal_one, one_div, one_div, mul_inv]; ring
  · rw [ofReal_mul, ofReal_mul, ofReal_div, ofReal_one, one_div, one_div, mul_inv]; ring
/-- Forward complex reduction of the monomial subsystem (`tab:partially_integrated`). -/
theorem ModularKuramotoGraph.monomial_complex_reduction_forward [DecidableEq V]
    {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0)
    {θ : ℝ → V → ℝ} {θ₀ : V → ℝ} {a : ℝ} (ha : 0 < a) (hθ0 : θ 0 = θ₀)
    (hθ : ∀ t ∈ Set.Icc (-a) a, ∀ τ, ∀ j ∈ M.part.monomialPart τ,
      HasDerivWithinAt (fun s ↦ θ s j) (M.monomialPhaseRHS τ (θ t) j) (Set.Icc (-a) a) t) :
    let ϕ : ℝ → V → ℝ := fun t ↦ monomialCoordMap M elimIdx (θ t)
    let ξ : ℝ → V → ℂ := fun t ↦ torusPoint (ϕ t)
    (∀ t ∈ Set.Icc (-a) a, ∀ η, HasDerivWithinAt (fun s ↦ ξ s (elimIdx η)) 0 (Set.Icc (-a) a) t ∧
      torusPoint (θ t) (elimIdx η) = monomialElimTerm M elimIdx θ₀ (ϕ t) η) ∧
    (∀ (hm : 1 ≤ m), ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩,
      HasDerivWithinAt (fun s ↦ ξ s j)
        (M.monomialComplexRHS ⟨m - 1, by omega⟩ (ξ t) j) (Set.Icc (-a) a) t) ∧
    ∀ t ∈ Set.Icc (-a) a, ∀ (η : Fin (m - 1)),
      ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩, j ≠ elimIdx η →
        HasDerivWithinAt (fun s ↦ ξ s j)
          (reducedMonomialComplexInitRHS M elimIdx (kappaPhaseLag M elimIdx θ₀) (ξ t)
            (monomialPhaseTerm M elimIdx (ϕ t)) η j) (Set.Icc (-a) a) t := by
  intro ϕ ξ
  obtain ⟨hI, hrec, hlast, hinit⟩ := M.monomial_phase_reduction_forward helim hfreq ha hθ0 hθ
  refine ⟨fun t ht η ↦ ⟨(hasDerivWithinAt_torusPoint (hI t ht η).1).congr_deriv (by simp), ?_⟩,
    fun hm t ht j hj ↦ (hasDerivWithinAt_torusPoint (hlast hm t ht j hj)).congr_deriv
      (M.monomialComplexRHS_torusPoint _ (ϕ t) j).symm,
    fun t ht η j hj hj_ne ↦ (hasDerivWithinAt_torusPoint (hinit t ht η j hj hj_ne)).congr_deriv
      (reducedMonomialComplexInitRHS_torusPoint M elimIdx θ₀ (ϕ t) η j).symm⟩
  rw [torusPoint_apply, hrec t ht η, monomialElimTerm_apply, monomialPhaseTerm_apply, ← exp_add]
  congr 1; push_cast; ring
/-- Converse complex reduction lifting reduced monomial phases to `kuramotoComplexVec` on `ℳ`. -/
theorem ModularKuramotoGraph.monomial_complex_reduction_converse [DecidableEq V]
    {elimIdx : Fin (m - 1) → V} (helim : ∀ η, elimIdx η ∈ M.part.monomialPart ⟨η.1, by omega⟩)
    (hfreq : ∀ η : Fin (m - 1), M.monomialFreq ⟨η.1 + 1, by omega⟩ ≠ 0)
    {ϕ : ℝ → V → ℝ} {θ₀ : V → ℝ} {z : ℝ → V → ℂ} {a : ℝ}
    (hϕ0 : ∀ ℓ ∈ monomialKeptSet M elimIdx, ϕ 0 ℓ = θ₀ ℓ)
    (hϕ_last : ∀ (hm : 1 ≤ m), ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialPart ⟨m - 1, by omega⟩,
      HasDerivWithinAt (fun s ↦ ϕ s j)
        (M.monomialPhaseRHS ⟨m - 1, by omega⟩ (ϕ t) j) (Set.Icc (-a) a) t)
    (hϕ_init : ∀ t ∈ Set.Icc (-a) a, ∀ (η : Fin (m - 1)),
      ∀ j ∈ M.part.monomialPart ⟨η.1, by omega⟩, j ≠ elimIdx η →
        HasDerivWithinAt (fun s ↦ ϕ s j)
          (reducedMonomialInitRHS M elimIdx θ₀ (ϕ t) η j) (Set.Icc (-a) a) t)
    (hz_kept : ∀ t ∈ Set.Icc (-a) a, ∀ k ∈ monomialKeptSet M elimIdx, z t k = torusPoint (ϕ t) k)
    (hz_elim : ∀ t ∈ Set.Icc (-a) a, ∀ ε,
      z t (elimIdx ε) = monomialElimTerm M elimIdx θ₀ (ϕ t) ε) :
    ∀ t ∈ Set.Icc (-a) a, ∀ j ∈ M.part.monomialUnion, HasDerivWithinAt (fun s ↦ z s j)
      (kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) (z t) j) (Set.Icc (-a) a) t := by
  let θ : ℝ → V → ℝ := fun t ↦ monomialReconstructPhase M elimIdx θ₀ (ϕ t)
  obtain ⟨_, hθ_ode⟩ := M.monomial_phase_reduction_converse helim hfreq hϕ0 hϕ_last hϕ_init
  have hz_eq (s) (hs : s ∈ Set.Icc (-a) a) (k) (hk : k ∈ M.part.monomialUnion) :
      z s k = torusPoint (θ s) k := by
    dsimp only [θ]; by_cases hkE : k ∈ elimSet elimIdx
    · obtain ⟨ε, rfl⟩ := (mem_elimSet elimIdx k).mp hkE
      rw [hz_elim s hs ε, torusPoint_apply, monomialReconstructPhase_elimIdx M helim θ₀ (ϕ s) ε,
        monomialElimTerm_apply, monomialPhaseTerm_apply, ← exp_add]; congr 1; push_cast; ring
    · rw [hz_kept s hs k ((mem_monomialKeptSet M elimIdx k).mpr ⟨hk, hkE⟩), torusPoint_apply,
        torusPoint_apply, monomialReconstructPhase_of_notMem_elimSet M elimIdx θ₀ (ϕ s) hkE]
  intro t ht j hjU; obtain ⟨τ, hj⟩ := (M.part.mem_monomialUnion j).mp hjU
  have hord : kuramotoOrderField (interactionMatrix M.toKuramotoGraph) (z t) j =
      kuramotoOrderField (interactionMatrix M.toKuramotoGraph) (torusPoint (θ t)) j := by
    rw [kuramotoOrderField_apply, kuramotoOrderField_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ M.part.monomialPart τ
    · rw [hz_eq t ht k ((M.part.mem_monomialUnion k).mpr ⟨τ, hk⟩)]
    · have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      rw [interactionMatrix_offDiag M.toKuramotoGraph hjk,
        weight_eq_zero_of_mem_notMem M hj hk]; simp
  exact ((hasDerivWithinAt_torusPoint (hθ_ode t ht τ j hj)).congr (fun s hs ↦ hz_eq s hs j hjU)
    (hz_eq t ht j hjU)).congr_deriv (by rw [kuramotoComplexVec_apply, hord, hz_eq t ht j hjU,
      ← kuramotoComplexVec_apply, kuramotoComplexVec_torusPoint,
      M.kuramotoPhaseVec_of_mem_monomialPart hj])

end ModularMonomial

/-- Almost-everywhere invertibility when each `ω̃_{η+1}` has measure-zero vanishing locus. -/
theorem ae_isUnit_det_monomialCoordMatrix {Ω₀ V : Type*} [MeasurableSpace Ω₀]
    (μP : MeasureTheory.Measure Ω₀) [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : Ω₀ → ModularKuramotoGraph V m c) (elimIdx : Ω₀ → Fin (m - 1) → V)
    (helim : ∀ ω₀ η, elimIdx ω₀ η ∈ (M ω₀).part.monomialPart ⟨η.1, by omega⟩)
    (hnull : ∀ η : Fin (m - 1),
      μP {ω₀ : Ω₀ | (M ω₀).monomialFreq ⟨η.1 + 1, by omega⟩ = 0} = 0) :
    ∀ᵐ ω₀ ∂μP, IsUnit (monomialCoordMatrix (M ω₀) (elimIdx ω₀)).det := by
  simp_rw [isUnit_det_monomialCoordMatrix_iff _ (helim _), MeasureTheory.ae_all_iff]
  exact fun η ↦ MeasureTheory.compl_mem_ae_iff.mpr (hnull η)

end Papers.arxiv_2607_02617
