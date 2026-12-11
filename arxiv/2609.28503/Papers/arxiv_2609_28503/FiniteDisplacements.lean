module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveMarginals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28503.LogConcaveMoments
public import Papers.arxiv_2609_28503.NetworkResistance
public import Papers.arxiv_2609_28503.PalmEnsemble

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2609_28503.ConvexBrascampLieb
import Papers.arxiv_2609_28503.KernelEstimates
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite-Volume Displacement Bounds for Anchored Particle-Palm Ensembles

Formalizes Section 2 of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms: strict convexity,
Hessian, log-concavity and arc moments, network resistance, truncated Brascamp–Lieb, and the
finite-volume theorem.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_28503

/-! ### 1. Strict Convexity, Conductance Matrix, Hessian, and Log-Concavity -/

/-- Strict convexity of `periodicKernel a N` on `[0, N]` for `a ∈ (0, 1)` and `N ≥ 1`. -/
theorem strictConvexOn_periodicKernel_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : StrictConvexOn ℝ (Icc (0 : ℝ) (N : ℝ)) (periodicKernel a N) :=
  strictConvexOn_of_deriv2_pos (convex_Icc 0 (N : ℝ)) (continuous_periodicKernel ha0 N).continuousOn
    fun _ hx ↦ by rw [interior_Icc] at hx; simpa [Function.iterate_succ_apply'] using
      deriv2_periodicKernel_pos ha0 ha1 hN hx.1 hx.2

private lemma extendGrounded_linear {N : ℕ} (y₁ y₂ : Fin (N - 1) → ℝ) (a₀ b₀ : ℝ) (q : Fin N) :
    extendGrounded (a₀ • y₁ + b₀ • y₂) q = a₀ * extendGrounded y₁ q + b₀ * extendGrounded y₂ q := by
  by_cases hq : q.1 = 0 <;> simp [extendGrounded_of_val_eq_zero, extendGrounded_of_val_ne_zero, hq]
private lemma extendGrounded_sub_linear {N : ℕ} (y₁ y₂ : Fin (N - 1) → ℝ) (a₀ b₀ : ℝ)
    (i j : Fin N) : extendGrounded (a₀ • y₁ + b₀ • y₂) j - extendGrounded (a₀ • y₁ + b₀ • y₂) i =
      a₀ * (extendGrounded y₁ j - extendGrounded y₁ i) +
        b₀ * (extendGrounded y₂ j - extendGrounded y₂ i) := by
  simp only [extendGrounded_linear]; ring
private lemma continuous_extendGrounded_coord (N : ℕ) (k : Fin N) :
    Continuous (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y k) :=
  if hk : k.1 = 0 then continuous_const.congr fun y ↦ (extendGrounded_of_val_eq_zero y hk).symm
  else (continuous_apply ⟨k.1 - 1, by omega⟩).congr fun y ↦
    (extendGrounded_of_val_ne_zero y hk).symm
private def pairDiffCLM (N : ℕ) (i j : Fin N) : (Fin (N - 1) → ℝ) →L[ℝ] ℝ where
  toFun y := extendGrounded y j - extendGrounded y i
  map_add' y₁ y₂ := by simpa using extendGrounded_sub_linear y₁ y₂ 1 1 i j
  map_smul' c y := by simpa using extendGrounded_sub_linear y 0 c 0 i j
  cont := (continuous_extendGrounded_coord N j).sub (continuous_extendGrounded_coord N i)
private lemma extendGrounded_sub_mem_Ioo_of_mem_chamber {N : ℕ} {y : Fin (N - 1) → ℝ}
    (hy : y ∈ anchoredChamber N) {i j : Fin N} (hij : i < j) :
    extendGrounded y j - extendGrounded y i ∈ Ioo (0 : ℝ) (N : ℝ) := by
  rw [anchoredChamber_def] at hy
  have h0 := hy.1.monotone (Fin.le_def.mpr (Nat.zero_le i.1) : (⟨0, Fin.pos i⟩ : Fin N) ≤ i)
  rw [extendGrounded_zero (Fin.pos i)] at h0; exact ⟨sub_pos.mpr (hy.1 hij), by linarith [hy.2 j]⟩

/-- Convexity of `palmEnergy a N` on `closure (anchoredChamber N)`. -/
theorem convexOn_palmEnergy_closure_anchoredChamber {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : ConvexOn ℝ (closure (anchoredChamber N)) (palmEnergy a N) := by
  refine ⟨(convex_anchoredChamber hN).closure, fun y₁ hy₁ y₂ hy₂ a₀ b₀ ha₀' hb₀' hab ↦ ?_⟩
  simp only [palmEnergy_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i < j <;> simp only [hij, ↓reduceIte, mul_zero, add_zero, le_rfl]
  have hm {y} (hy : y ∈ closure (anchoredChamber N)) :
      extendGrounded y j - extendGrounded y i ∈ Icc (0 : ℝ) (N : ℝ) :=
    ⟨(extendGrounded_sub_eq_sum_cyclicGap y hij.le).symm ▸ Finset.sum_nonneg fun m _ ↦
      (closure_anchoredChamber hN ▸ hy) m, by linarith [(extendGrounded_mem_Icc_of_mem_closure
      hN hy i).1, (extendGrounded_mem_Icc_of_mem_closure hN hy j).2]⟩
  exact extendGrounded_sub_linear .. ▸
    (strictConvexOn_periodicKernel_Icc ha0 ha1 hN).convexOn.2 (hm hy₁) (hm hy₂) ha₀' hb₀' hab

/-- Strict convexity of `palmEnergy a N` on `anchoredChamber N` for `N ≥ 2`. -/
theorem strictConvexOn_palmEnergy_anchoredChamber {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 2 ≤ N) : StrictConvexOn ℝ (anchoredChamber N) (palmEnergy a N) := by
  have hsc := strictConvexOn_periodicKernel_Icc ha0 ha1 (by omega : 1 ≤ N)
  refine ⟨convex_anchoredChamber (by omega), fun y₁ hy₁ y₂ hy₂ hne a₀ b₀ ha₀' hb₀' hab ↦ ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  let i₀ : Fin N := ⟨0, by omega⟩; let j₀ : Fin N := ⟨k.1 + 1, by omega⟩
  have hsub {y} (hy : y ∈ anchoredChamber N) {i j : Fin N} (hij : i < j) :=
    Ioo_subset_Icc_self (extendGrounded_sub_mem_Ioo_of_mem_chamber hy hij)
  let term y (i j : Fin N) :=
    if i < j then periodicKernel a N (extendGrounded y j - extendGrounded y i) else 0
  have hterm i j : term (a₀ • y₁ + b₀ • y₂) i j ≤ a₀ * term y₁ i j + b₀ * term y₂ i j := by
    by_cases hij : i < j <;> simp only [term, hij, ↓reduceIte, mul_zero, add_zero, le_rfl]
    rw [extendGrounded_sub_linear]
    exact hsc.convexOn.2 (hsub hy₁ hij) (hsub hy₂ hij) ha₀'.le hb₀'.le hab
  simp only [palmEnergy_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j) ⟨i₀,
    Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ hterm i₀ j) ⟨j₀, Finset.mem_univ _, ?_⟩⟩
  have hij₀ : i₀ < j₀ := Fin.lt_def.mpr (by simp [i₀, j₀])
  simpa only [term, hij₀, ↓reduceIte, extendGrounded_sub_linear, smul_eq_mul] using
    hsc.2 (hsub hy₁ hij₀) (hsub hy₂ hij₀) (fun h ↦ hk <| by
      simpa [i₀, j₀, extendGrounded_zero (by omega : 1 ≤ N), extendGrounded_succ] using h)
      ha₀' hb₀' hab

/-- Random edge conductance `c_{ij}(Y) = g_N''(|Y_j - Y_i|)` for `i ≠ j` (and `0` on diag). -/
def palmConductance (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) (i j : Fin N) : ℝ :=
  if i = j then 0 else deriv (deriv (periodicKernel a N)) |extendGrounded y j - extendGrounded y i|
/-- Definitional equation for `palmConductance`. -/
theorem palmConductance_def (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) (i j : Fin N) :
    palmConductance a N y i j = if i = j then 0
      else deriv (deriv (periodicKernel a N)) |extendGrounded y j - extendGrounded y i| := by
  rfl
@[simp] theorem palmConductance_self (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) (i : Fin N) :
    palmConductance a N y i i = 0 := by simp [palmConductance_def]
/-- Symmetry of `palmConductance`. -/
theorem palmConductance_symm (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) (i j : Fin N) :
    palmConductance a N y i j = palmConductance a N y j i := by
  by_cases h : i = j <;> simp [palmConductance_def, h, Ne.symm, abs_sub_comm]
/-- On `anchoredChamber N` and for `i < j`, `palmConductance` removes the absolute value. -/
theorem palmConductance_eq_of_lt {a : ℝ} {N : ℕ} {y : Fin (N - 1) → ℝ}
    (hy : y ∈ anchoredChamber N) {i j : Fin N} (hij : i < j) : palmConductance a N y i j =
      deriv (deriv (periodicKernel a N)) (extendGrounded y j - extendGrounded y i) := by
  rw [palmConductance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne,
    abs_of_pos (sub_pos.mpr ((anchoredChamber_def N ▸ hy).1 hij))]
/-- Strict positivity and symmetry (`IsPositiveConductance`) on `anchoredChamber N`. -/
theorem isPositiveConductance_palmConductance {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {y : Fin (N - 1) → ℝ} (hy : y ∈ anchoredChamber N) :
    IsPositiveConductance (palmConductance a N y) := by
  have hlt {p q : Fin N} (hpq : p < q) : 0 < palmConductance a N y p q :=
    have hm := extendGrounded_sub_mem_Ioo_of_mem_chamber hy hpq
    (palmConductance_eq_of_lt hy hpq).symm ▸ deriv2_periodicKernel_pos ha0 ha1 hN hm.1 hm.2
  rw [isPositiveConductance_def]
  exact ⟨palmConductance_symm a N y, fun i j hij ↦
    (lt_or_gt_of_ne hij).elim hlt fun h ↦ (palmConductance_symm a N y i j).symm ▸ hlt h⟩

/-- Resistor network on `Fin N` with conductances `palmConductance a N y`. -/
def palmNetwork (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) :
    ElectricalNetwork.ResistorNetwork (Fin N) :=
  posPartNetwork (palmConductance a N y) (palmConductance_symm a N y)

/-- Definitional equation for `palmNetwork`. -/
theorem palmNetwork_def (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) :
    palmNetwork a N y = posPartNetwork (palmConductance a N y) (palmConductance_symm a N y) := by
  rfl

/-- On `anchoredChamber N`, `(palmNetwork a N y).conductance` agrees with
`palmConductance a N y`. -/
theorem palmNetwork_conductance_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {y : Fin (N - 1) → ℝ} (hy : y ∈ anchoredChamber N) (i j : Fin N) :
    (palmNetwork a N y).conductance i j = palmConductance a N y i j := by
  have hpc := (isPositiveConductance_def _).mp (isPositiveConductance_palmConductance ha0 ha1 hN hy)
  refine posPartNetwork_conductance_eq (palmConductance_symm a N y) (fun u v ↦ ?_)
    (palmConductance_self a N y) i j
  by_cases huv : u = v
  · subst huv; simp
  · exact (hpc.2 u v huv).le

/-- Strict positivity and symmetry (`IsPositiveConductance`) of `(palmNetwork a N y).conductance`
on `anchoredChamber N`. -/
theorem isPositiveConductance_palmNetwork {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {y : Fin (N - 1) → ℝ} (hy : y ∈ anchoredChamber N) :
    IsPositiveConductance (palmNetwork a N y).conductance := by
  have hpc := (isPositiveConductance_def _).mp (isPositiveConductance_palmConductance ha0 ha1 hN hy)
  rw [isPositiveConductance_def]
  refine ⟨(palmNetwork a N y).conductance_symm, fun i j hij ↦ ?_⟩
  rw [palmNetwork_conductance_eq ha0 ha1 hN hy i j]
  exact hpc.2 i j hij

/-- `ContDiffOn ℝ 2` smoothness of `palmEnergy a N` on `anchoredChamber N`. -/
theorem contDiffOn_palmEnergy_anchoredChamber {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : ContDiffOn ℝ 2 (palmEnergy a N) (anchoredChamber N) := by
  rw [show palmEnergy a N = fun y ↦ ∑ i : Fin N, ∑ j : Fin N, if i < j then
      periodicKernel a N (pairDiffCLM N i j y) else 0 from funext (palmEnergy_def a N)]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  by_cases hij : i < j <;> simp only [hij, ↓reduceIte, contDiffOn_const]
  exact (contDiffOn_periodicKernel ha0 ha1 hN).comp (pairDiffCLM N i j).contDiff.contDiffOn
    fun _ hy ↦ extendGrounded_sub_mem_Ioo_of_mem_chamber hy hij

/-- Sum representation of the Hessian of `palmEnergy a N`. -/
theorem hessian_palmEnergy_eq_sum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {y : Fin (N - 1) → ℝ} (hy : y ∈ anchoredChamber N) (u v : Fin (N - 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (palmEnergy a N)) y u v = ∑ i : Fin N, ∑ j : Fin N with i < j,
      palmConductance a N y i j *
        (extendGrounded u j - extendGrounded u i) * (extendGrounded v j - extendGrounded v i) := by
  let g := periodicKernel a N; let D := pairDiffCLM N
  have hg2 := contDiffOn_periodicKernel ha0 ha1 hN
  have hg1 := hg2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  let G i j z := if i < j then deriv g (D i j z) • D i j else 0
  let H i j := if i < j then (deriv (deriv g) (D i j y) • D i j).smulRight (D i j) else 0
  have hm {w} (hw : w ∈ anchoredChamber N) {i j} (hij : i < j) :=
    isOpen_Ioo.mem_nhds (extendGrounded_sub_mem_Ioo_of_mem_chamber hw hij)
  rw [show palmEnergy a N = fun w ↦ ∑ i, ∑ j, if i < j then g (D i j w) else 0 from
    funext (palmEnergy_def a N)]
  have hloc : fderiv ℝ (fun w ↦ ∑ i, ∑ j, if i < j then g (D i j w) else 0) =ᶠ[𝓝 y]
      fun z ↦ ∑ i, ∑ j, G i j z :=
    Filter.eventually_of_mem ((isOpen_anchoredChamber hN).mem_nhds hy) fun z hz ↦
      (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ by
        by_cases hij : i < j <;> simp only [G, g, hij, ↓reduceIte]
        exacts [((hg2.contDiffAt (hm hz hij)).differentiableAt
          two_ne_zero).hasDerivAt.comp_hasFDerivAt z (D i j).hasFDerivAt, hasFDerivAt_const 0 z]
      ).fderiv
  have hG2 (i j : Fin N) : HasFDerivAt (G i j) (H i j) y := by
    by_cases hij : i < j <;> simp only [G, H, hij, ↓reduceIte]
    exacts [(((hg1.contDiffAt (hm hy hij)).differentiableAt
      one_ne_zero).hasDerivAt.comp_hasFDerivAt y (D i j).hasFDerivAt).smul_const (D i j),
      hasFDerivAt_const 0 y]
  rw [hloc.fderiv_eq, (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hG2 i j).fderiv]
  simp only [sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [H, D, pairDiffCLM, g, hij, palmConductance_eq_of_lt hy]

/-- Hessian-Laplacian identity: `∇² H_N(y)` equals
`groundedLaplacian (palmNetwork a N y)` on `anchoredChamber N`. -/
theorem hessian_palmEnergy {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {y : Fin (N - 1) → ℝ} (hy : y ∈ anchoredChamber N) (u v : Fin (N - 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (palmEnergy a N)) y u v =
      u ⬝ᵥ (groundedLaplacian (palmNetwork a N y) *ᵥ v) := by
  rcases lt_or_ge N 2 with hN1 | hN2
  · have hz (w : Fin (N - 1) → ℝ) : w = 0 := funext fun k ↦ (by have := k.2; omega : False).elim
    simp [hz u, hz v]
  · let R := palmNetwork a N y
    let A := groundedLaplacian R
    have hdiag w : fderiv ℝ (fderiv ℝ (palmEnergy a N)) y w w = w ⬝ᵥ (A *ᵥ w) := by
      rw [hessian_palmEnergy_eq_sum ha0 ha1 hN hy w w, groundedLaplacian_quadratic_form hN2 R w,
        dirichletEnergy_eq_sum_lt]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [palmNetwork_conductance_eq ha0 ha1 hN hy i j]; ring
    have hv_u : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (groundedLaplacian_isSymm R).eq,
        dotProduct_comm]
    have h1 := hdiag (u + v)
    simp only [map_add, add_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
    linarith [hdiag u, hdiag v, ((contDiffOn_palmEnergy_anchoredChamber ha0 ha1 hN).contDiffAt
      ((isOpen_anchoredChamber hN).mem_nhds hy)).isSymmSndFDerivAt (by simp) v u]

/-- Measurable equivalence identifying `Fin m → ℝ` with `EuclideanSpace ℝ (Fin m)`. -/
def toLpEquiv (m : ℕ) : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
  MeasurableEquiv.toLp 2 (Fin m → ℝ)
/-- Definitional equation for `toLpEquiv`. -/
theorem toLpEquiv_def (m : ℕ) : toLpEquiv m = MeasurableEquiv.toLp 2 (Fin m → ℝ) := by rfl
@[simp] theorem toLpEquiv_apply (m : ℕ) (y : Fin m → ℝ) (i : Fin m) :
    toLpEquiv m y i = y i := by rw [toLpEquiv_def, MeasurableEquiv.toLp_apply]
@[simp] theorem toLpEquiv_symm_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (toLpEquiv m).symm x i = x i := by rw [toLpEquiv_def, MeasurableEquiv.toLp_symm_apply]

private lemma isLogConcaveMeasure_gibbs_toLp {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) {S : Set (Fin (N - 1) → ℝ)} (hS_conv : Convex ℝ S)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ closure (anchoredChamber N)) {Z : ℝ} (hZ : 0 < Z)
    (hprob : IsProbabilityMeasure ((volume.restrict S).withDensity
      fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z))) :
    MeasureTheory.IsLogConcaveMeasure (((volume.restrict S).withDensity
      fun y ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / Z)).map (toLpEquiv (N - 1))) := by
  let e := toLpEquiv (N - 1); let S' := e.symm ⁻¹' S
  let g x := S'.indicator
    (fun x ↦ ENNReal.ofReal (Real.exp (-β * palmEnergy a N (e.symm x) - Real.log Z))) x
  have haff x₁ x₂ (a₀ b₀ : ℝ) : e.symm (a₀ • x₁ + b₀ • x₂) = a₀ • e.symm x₁ + b₀ • e.symm x₂ := by
    ext i; simp [e]
  have hS' : Convex ℝ S' := fun _ hx₁ _ hx₂ _ _ ha₀' hb₀' hab ↦
    show e.symm (_ + _) ∈ S from haff .. ▸ hS_conv hx₁ hx₂ ha₀' hb₀' hab
  have hg_lc : TauCeti.LogConcave g := TauCeti.logConcave_def.mpr fun x₁ x₂ a₀ b₀ ha₀' hb₀' hab ↦ by
    rcases ha₀'.eq_or_lt with rfl | hap; · simp [show b₀ = 1 by linarith]
    rcases hb₀'.eq_or_lt with rfl | hbp; · simp [show a₀ = 1 by linarith]
    by_cases hx₁ : x₁ ∈ S'; swap; · simp [g, indicator_of_notMem hx₁, ENNReal.zero_rpow_of_pos hap]
    by_cases hx₂ : x₂ ∈ S'; swap; · simp [g, indicator_of_notMem hx₂, ENNReal.zero_rpow_of_pos hbp]
    simp only [g, indicator_of_mem hx₁, indicator_of_mem hx₂, indicator_of_mem
      (hS' hx₁ hx₂ ha₀' hb₀' hab), ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha₀',
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb₀', ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hce := mul_le_mul_of_nonneg_left (((convexOn_palmEnergy_closure_anchoredChamber ha0 ha1 hN
      ).subset hS_sub hS_conv).2 hx₁ hx₂ ha₀' hb₀' hab) hβ
    rw [← haff] at hce; simp only [smul_eq_mul] at hce
    have hlog : a₀ * Real.log Z + b₀ * Real.log Z = Real.log Z := by rw [← add_mul, hab, one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have he_mp : MeasurePreserving e volume volume := by
    simpa only [e, toLpEquiv_def, MeasurableEquiv.symm_symm] using
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (N - 1))).symm
  refine (MeasureTheory.isLogConcaveMeasure_def _).mpr ⟨(Measure.isProbabilityMeasure_map_iff
    e.measurable.aemeasurable).mpr hprob, g, ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_palmEnergy ha0 N).comp e.symm.measurable)).sub
        measurable_const)).ennreal_ofReal).indicator (e.symm.measurable hS_meas), hg_lc, ?_⟩
  rw [← withDensity_indicator hS_meas, MeasurableEquiv.map_withDensity, he_mp.map_eq]
  congr 1; ext x; by_cases hx : x ∈ S'
  · have hxS : (toLpEquiv (N - 1)).symm x ∈ S := hx
    simp only [g, e, indicator_of_mem hx, indicator_of_mem hxS, Real.exp_sub, Real.exp_log hZ]
  · have hxS : (toLpEquiv (N - 1)).symm x ∉ S := hx
    simp only [g, indicator_of_notMem hx, indicator_of_notMem hxS]

/-- Log-concavity of `palmLaw a β N` pushed forward to `EuclideanSpace ℝ (Fin (N - 1))`. -/
theorem isLogConcaveMeasure_palmLaw_toLp {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.IsLogConcaveMeasure ((palmLaw a β N).map (toLpEquiv (N - 1))) :=
  palmLaw_def a β N ▸ isLogConcaveMeasure_gibbs_toLp ha0 ha1 hβ hN (convex_anchoredChamber hN)
    (measurableSet_anchoredChamber hN) subset_closure (palmPartitionFn_pos ha0 β hN)
    (palmLaw_def a β N ▸ isProbabilityMeasure_palmLaw ha0 β hN)
/-- Log-concavity of `truncatedPalmLaw a β N u` pushed forward to `EuclideanSpace`. -/
theorem isLogConcaveMeasure_truncatedPalmLaw_toLp {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    MeasureTheory.IsLogConcaveMeasure ((truncatedPalmLaw a β N u).map (toLpEquiv (N - 1))) :=
  truncatedPalmLaw_def a β N u ▸ isLogConcaveMeasure_gibbs_toLp ha0 ha1 hβ hN
    (convex_truncatedChamber N u) (measurableSet_truncatedChamber N u)
    (truncatedChamber_subset_closure hN hu0) (truncatedPalmPartitionFn_pos ha0 β hN hu0 hu1)
    (truncatedPalmLaw_def a β N u ▸ isProbabilityMeasure_truncatedPalmLaw ha0 β hN hu0 hu1)
/-- Translation invariance of 1D log-concave probability measures (`x ↦ x + c`). -/
theorem IsLogConcaveMeasure.map_add_const {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) (c : ℝ) :
    MeasureTheory.IsLogConcaveMeasure (ν.map (fun x : ℝ ↦ x + c)) := by
  simpa [add_comm] using hν.map_add_left c
/-- Any affine functional `y ↦ ∑ k, w k * y k + c` with `w ≠ 0` preserves log-concavity. -/
theorem isLogConcaveMeasure_map_affine_of_toLp {m : ℕ} {μ : Measure (Fin m → ℝ)}
    (hμ : MeasureTheory.IsLogConcaveMeasure (μ.map (toLpEquiv m)))
    {w : Fin m → ℝ} (hw : w ≠ 0) (c : ℝ) : MeasureTheory.IsLogConcaveMeasure
      (μ.map (fun y : Fin m → ℝ ↦ (∑ k : Fin m, w k * y k) + c)) := by
  have htrans := IsLogConcaveMeasure.map_add_const
    (PaperLib.MeasureTheory.IsLogConcaveMeasure.map_inner hμ (θ := toLpEquiv m w)
      fun h0 ↦ hw <| funext fun k ↦ by simpa using congrArg (fun z ↦ z k) h0) c
  rwa [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (toLpEquiv m).measurable,
    show ((fun t ↦ t + c) ∘ fun x ↦ ⟪x, toLpEquiv m w⟫) ∘ toLpEquiv m =
      fun y ↦ (∑ k, w k * y k) + c from funext fun y ↦ by simp [PiLp.inner_apply]] at htrans
/-- Pushforward of `palmLaw a β N` along any nondegenerate affine functional (`w ≠ 0`). -/
theorem isLogConcaveMeasure_palmLaw_map_affine {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) {w : Fin (N - 1) → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.IsLogConcaveMeasure
      ((palmLaw a β N).map (fun y : Fin (N - 1) → ℝ ↦ (∑ k : Fin (N - 1), w k * y k) + c)) :=
  isLogConcaveMeasure_map_affine_of_toLp (isLogConcaveMeasure_palmLaw_toLp ha0 ha1 hβ hN) hw c
/-- Pushforward of `truncatedPalmLaw a β N u` along any nondegenerate affine functional. -/
theorem isLogConcaveMeasure_truncatedPalmLaw_map_affine {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) (hu0 : 0 ≤ u) (hu1 : u < 1)
    {w : Fin (N - 1) → ℝ} (hw : w ≠ 0) (c : ℝ) : MeasureTheory.IsLogConcaveMeasure
      ((truncatedPalmLaw a β N u).map
        (fun y : Fin (N - 1) → ℝ ↦ (∑ k : Fin (N - 1), w k * y k) + c)) :=
  isLogConcaveMeasure_map_affine_of_toLp
    (isLogConcaveMeasure_truncatedPalmLaw_toLp ha0 ha1 hβ hN hu0 hu1) hw c

/-! ### 2. Cyclic Arc Moments -/

/-- Sum of `k` consecutive cyclic gaps starting at `s`. -/
def cyclicArcSum (N : ℕ) (y : Fin (N - 1) → ℝ) (s : Fin N) (k : ℕ) : ℝ :=
  ∑ t : Fin k, cyclicGap N y ⟨(s.1 + t.1) % N, Nat.mod_lt _ (Fin.pos s)⟩
/-- Definitional equation for `cyclicArcSum`. -/
theorem cyclicArcSum_def (N : ℕ) (y : Fin (N - 1) → ℝ) (s : Fin N) (k : ℕ) :
    cyclicArcSum N y s k =
      ∑ t : Fin k, cyclicGap N y ⟨(s.1 + t.1) % N, Nat.mod_lt _ (Fin.pos s)⟩ := by rfl
@[simp] theorem cyclicArcSum_apply (N : ℕ) (y : Fin (N - 1) → ℝ) (s : Fin N) (k : ℕ) :
    cyclicArcSum N y s k =
      ∑ t : Fin k, cyclicGap N y ⟨(s.1 + t.1) % N, Nat.mod_lt _ (Fin.pos s)⟩ := by rfl
private lemma continuous_cyclicArcSum (N : ℕ) (s : Fin N) (k : ℕ) :
    Continuous (fun y : Fin (N - 1) → ℝ ↦ cyclicArcSum N y s k) :=
  (funext fun y ↦ cyclicArcSum_def N y s k) ▸ continuous_finsetSum _ fun _ _ ↦
    continuous_cyclicGap N _

/-- Telescoping evaluation of `cyclicArcSum N y s k` for all `k ≤ N`. -/
theorem cyclicArcSum_eq {N : ℕ} (y : Fin (N - 1) → ℝ) (s : Fin N) {k : ℕ} (hk : k ≤ N) :
    cyclicArcSum N y s k = extendGrounded y ⟨(s.1 + k) % N, Nat.mod_lt _ (Fin.pos s)⟩ -
      extendGrounded y s + (if s.1 + k < N then 0 else (N : ℝ)) := by
  let F n := extendGrounded y ⟨n % N, Nat.mod_lt _ (Fin.pos s)⟩ + if n < N then 0 else (N : ℝ)
  have hstep t (ht : t < k) : cyclicGap N y ⟨(s.1 + t) % N, Nat.mod_lt _ (Fin.pos s)⟩ =
      F (s.1 + (t + 1)) - F (s.1 + t) := by
    rw [cyclicGap_def]; dsimp only [F]; have := s.2
    by_cases hi : (s.1 + t) % N + 1 < N
    · have hmod : (s.1 + (t + 1)) % N = (s.1 + t) % N + 1 := by
        rw [← add_assoc, Nat.add_mod _ 1, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hi]
      have hiff : s.1 + (t + 1) < N ↔ s.1 + t < N :=
        ⟨fun h ↦ by omega, fun h ↦ by rwa [Nat.mod_eq_of_lt h] at hi⟩
      simp only [hi, ↓reduceDIte, hmod, hiff]; split_ifs <;> ring
    · have hltN : s.1 + t < N := by
        by_contra h; rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)] at hi
        omega
      have heqN : s.1 + (t + 1) = N := by have := Nat.mod_eq_of_lt hltN; omega
      simp only [hi, ↓reduceDIte, heqN, Nat.mod_self, extendGrounded_zero (Fin.pos s)]
      rw [ite_eq_left_iff.mpr (absurd hltN), ite_eq_right_iff.mpr fun _ ↦ by omega]; ring
  let g (t : ℕ) : ℝ := cyclicGap N y ⟨(s.1 + t) % N, Nat.mod_lt _ (Fin.pos s)⟩
  rw [cyclicArcSum_def]
  change (∑ t : Fin k, g t) = _
  rw [Fin.sum_univ_eq_sum_range g, Finset.sum_congr rfl fun t ht ↦
      hstep t (Finset.mem_range.mp ht), Finset.sum_range_sub (fun t ↦ F (s.1 + t)) k]
  simp only [F, add_zero, show (⟨s.1 % N, Nat.mod_lt _ (Fin.pos s)⟩ : Fin N) = s from
    Fin.ext (Nat.mod_eq_of_lt s.2)]
  rw [ite_eq_left_iff.mpr (absurd s.2)]; ring

private lemma cyclicArcSum_eq_affine_of_lt {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    ∃ (w : Fin (N - 1) → ℝ) (c : ℝ), w ≠ 0 ∧
      ∀ y : Fin (N - 1) → ℝ, cyclicArcSum N y s k = (∑ j : Fin (N - 1), w j * y j) + c := by
  let e : Fin N := ⟨(s.1 + k) % N, Nat.mod_lt _ (Fin.pos s)⟩
  have he_ne : e ≠ s := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [e] at hv; have := s.2
    by_cases hlt : s.1 + k < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)] at hv; omega
  let cv (q : Fin N) : Fin (N - 1) → ℝ :=
    if hq : q.1 = 0 then 0 else Pi.single ⟨q.1 - 1, by have := q.2; omega⟩ 1
  have hsum q y : ∑ j, cv q j * y j = extendGrounded y q := by
    by_cases hq : q.1 = 0 <;>
      simp [cv, hq, extendGrounded_of_val_eq_zero, extendGrounded_of_val_ne_zero, Pi.single_apply]
  refine ⟨cv e - cv s, if s.1 + k < N then 0 else (N : ℝ), fun hw0 ↦ ?_, fun y ↦ ?_⟩
  · let y₀ : Fin (N - 1) → ℝ := fun j ↦ (j.1 : ℝ) + 1
    have hy₀ (q : Fin N) : extendGrounded y₀ q = (q.1 : ℝ) := by
      by_cases hq : q.1 = 0
      · simp only [extendGrounded_of_val_eq_zero y₀ hq, hq, Nat.cast_zero]
      · simp only [extendGrounded_of_val_ne_zero y₀ hq, y₀]
        exact_mod_cast (by omega : q.1 - 1 + 1 = q.1)
    have hq : ∑ j, cv e j * y₀ j = ∑ j, cv s j * y₀ j := by simp [sub_eq_zero.mp hw0]
    rw [hsum, hsum, hy₀, hy₀] at hq; exact he_ne (Fin.ext (by exact_mod_cast hq))
  · rw [cyclicArcSum_eq y s hkN.le]; change extendGrounded y e - extendGrounded y s + _ = _
    simp [sub_mul, Finset.sum_sub_distrib, hsum e y, hsum s y]

/-- For `1 ≤ k < N`, pushing `palmLaw a β N` along `cyclicArcSum N · s k` is 1D log-concave. -/
theorem isLogConcaveMeasure_palmLaw_map_cyclicArcSum {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    MeasureTheory.IsLogConcaveMeasure ((palmLaw a β N).map (fun y ↦ cyclicArcSum N y s k)) :=
  let ⟨_, c, hw, heq⟩ := cyclicArcSum_eq_affine_of_lt s hk1 hkN
  (funext heq).symm ▸ isLogConcaveMeasure_palmLaw_map_affine ha0 ha1 hβ (Fin.pos s) hw c
/-- For `1 ≤ k < N` and `0 ≤ u < 1`, `truncatedPalmLaw` along `cyclicArcSum` is 1D log-concave. -/
theorem isLogConcaveMeasure_truncatedPalmLaw_map_cyclicArcSum {a β u : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hβ : 0 ≤ β) {N : ℕ} (hu0 : 0 ≤ u) (hu1 : u < 1) (s : Fin N) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k < N) : MeasureTheory.IsLogConcaveMeasure
      ((truncatedPalmLaw a β N u).map (fun y ↦ cyclicArcSum N y s k)) :=
  let ⟨_, c, hw, heq⟩ := cyclicArcSum_eq_affine_of_lt s hk1 hkN
  (funext heq).symm ▸
    isLogConcaveMeasure_truncatedPalmLaw_map_affine ha0 ha1 hβ (Fin.pos s) hu0 hu1 hw c

private lemma integrable_of_compact_closure_supp {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, y ∈ closure (anchoredChamber N)) {g : (Fin (N - 1) → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  let ⟨y₀, _, hy₀⟩ := (isCompact_closure_anchoredChamber hN).exists_isMaxOn
    ⟨equalConfig N, subset_closure (equalConfig_mem_anchoredChamber hN)⟩ hg.abs.continuousOn
  Integrable.of_bound hg.aestronglyMeasurable |g y₀|
    (hsupp.mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy₀ hy)
private lemma ae_mem_anchoredChamber_palmLaw (a β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ y ∂(palmLaw a β N), y ∈ anchoredChamber N :=
  palmLaw_def a β N ▸ withDensity_absolutelyContinuous _ _
    (ae_restrict_mem (measurableSet_anchoredChamber hN))
private lemma ae_mem_truncatedChamber_truncatedPalmLaw (a β : ℝ) {N : ℕ} (u : ℝ) :
    ∀ᵐ y ∂(truncatedPalmLaw a β N u), y ∈ truncatedChamber N u :=
  truncatedPalmLaw_def a β N u ▸ withDensity_absolutelyContinuous _ _
    (ae_restrict_mem (measurableSet_truncatedChamber N u))

private abbrev ArcMoments (N : ℕ) (μ : Measure (Fin (N - 1) → ℝ)) (s : Fin N) (k : ℕ)
    (a : ℝ) : Prop :=
  ∫ y, cyclicArcSum N y s k ∂μ = (k : ℝ) ∧
    ∫ y, (cyclicArcSum N y s k) ^ 2 ∂μ ≤ 2 * (k : ℝ) ^ 2 ∧
    ∫ y, |cyclicArcSum N y s k| ^ (2 - a) ∂μ ≤ 2 ^ ((2 - a) / 2) * (k : ℝ) ^ (2 - a)

private lemma cyclicArcSum_moments_of_isLogConcave {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, y ∈ closure (anchoredChamber N))
    (hgap : ∀ i : Fin N, ∫ y, cyclicGap N y i ∂μ = 1) (s : Fin N) {k : ℕ} (hkN : k ≤ N)
    (hlc : k < N → MeasureTheory.IsLogConcaveMeasure (μ.map (fun y ↦ cyclicArcSum N y s k))) :
    ArcMoments N μ s k a := by
  have hR_cont := continuous_cyclicArcSum N s k
  have hmean : ∫ y, cyclicArcSum N y s k ∂μ = (k : ℝ) := by
    simp_rw [cyclicArcSum_def]
    rw [integral_finsetSum _ fun _ _ ↦
      integrable_of_compact_closure_supp hN hsupp (continuous_cyclicGap N _)]
    simp [hgap]
  refine ⟨hmean, ?_⟩
  rcases eq_or_lt_of_le hkN with hk_eq | hlt
  · have hconst (y : Fin (N - 1) → ℝ) : cyclicArcSum N y s k = (k : ℝ) := by
      rw [cyclicArcSum_eq y s hk_eq.le, show (⟨(s.1 + k) % N, Nat.mod_lt _ (Fin.pos s)⟩ : Fin N) =
        s from Fin.ext (by simp [hk_eq, Nat.mod_eq_of_lt s.2]),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hk_eq]; ring
    simp only [hconst, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), integral_const,
      probReal_univ, one_smul]
    exact ⟨by nlinarith, le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by norm_num) (by linarith))⟩
  · set R := fun y : Fin (N - 1) → ℝ ↦ cyclicArcSum N y s k
    have hν0 : (μ.map R) (Iio 0) = 0 := (Measure.map_apply hR_cont.measurable measurableSet_Iio
      ).symm ▸ measure_mono_null (t := {y | y ∉ closure (anchoredChamber N)}) (fun y hy hcl ↦
        absurd (mem_Iio.mp (mem_preimage.mp hy)) (not_lt.mpr (Finset.sum_nonneg fun t _ ↦
          (closure_anchoredChamber hN ▸ hcl) _))) (ae_iff.mp hsupp)
    obtain ⟨_, hsq, _, hrpow⟩ := logConcave_nonneg_moments (hlc hlt) hν0
      ((integrable_map_measure aestronglyMeasurable_id hR_cont.measurable.aemeasurable).mpr
        (integrable_of_compact_closure_supp hN hsupp hR_cont)) (by
          change ∫ x, id x ∂(μ.map R) = (k : ℝ)
          rwa [integral_map hR_cont.measurable.aemeasurable aestronglyMeasurable_id]) ha0 ha1
    rw [integral_map hR_cont.measurable.aemeasurable (by fun_prop)] at hsq
    rw [integral_map hR_cont.measurable.aemeasurable
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable] at hrpow
    exact ⟨hsq, hrpow⟩

private lemma palmLaw_arc_moments {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ArcMoments N (palmLaw a β N) s k a :=
  have := isProbabilityMeasure_palmLaw ha0 β (Fin.pos s)
  cyclicArcSum_moments_of_isLogConcave ha0 ha1 (Fin.pos s)
    ((ae_mem_anchoredChamber_palmLaw a β (Fin.pos s)).mono fun _ h ↦ subset_closure h)
    (integral_cyclicGap_palmLaw ha0 β (Fin.pos s)) s hkN
    (isLogConcaveMeasure_palmLaw_map_cyclicArcSum ha0 ha1 hβ s hk1 ·)
private lemma truncatedPalmLaw_arc_moments {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u < 1) {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) : ArcMoments N (truncatedPalmLaw a β N u) s k a :=
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β (Fin.pos s) hu0 hu1
  cyclicArcSum_moments_of_isLogConcave ha0 ha1 (Fin.pos s)
    ((ae_mem_truncatedChamber_truncatedPalmLaw a β u).mono fun _ h ↦
      truncatedChamber_subset_closure (Fin.pos s) hu0 h)
    (integral_cyclicGap_truncatedPalmLaw ha0 β (Fin.pos s) hu0 hu1) s hkN
    (isLogConcaveMeasure_truncatedPalmLaw_map_cyclicArcSum ha0 ha1 hβ hu0 hu1 s hk1 ·)

/-- Expected cyclic arc length `E[R] = k` under `palmLaw a β N`. -/
theorem integral_cyclicArcSum_palmLaw {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ y, cyclicArcSum N y s k ∂(palmLaw a β N) = (k : ℝ) :=
  (palmLaw_arc_moments ha0 ha1 hβ s hk1 hkN).1
/-- Second moment `E[R^2] ≤ 2 k^2` under `palmLaw a β N`. -/
theorem integral_sq_cyclicArcSum_palmLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ y, (cyclicArcSum N y s k) ^ 2 ∂(palmLaw a β N) ≤ 2 * (k : ℝ) ^ 2 :=
  (palmLaw_arc_moments ha0 ha1 hβ s hk1 hkN).2.1
/-- `(2 - a)`-moment `E[|R|^{2 - a}] ≤ 2^{(2 - a)/2} k^{2 - a}` under `palmLaw a β N`. -/
theorem integral_rpow_cyclicArcSum_palmLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 ≤ β)
    {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ y, |cyclicArcSum N y s k| ^ (2 - a) ∂(palmLaw a β N) ≤
      2 ^ ((2 - a) / 2) * (k : ℝ) ^ (2 - a) :=
  (palmLaw_arc_moments ha0 ha1 hβ s hk1 hkN).2.2
/-- Expected cyclic arc length `E_u[R] = k` under `truncatedPalmLaw a β N u`. -/
theorem integral_cyclicArcSum_truncatedPalmLaw {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u < 1) {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) : ∫ y, cyclicArcSum N y s k ∂(truncatedPalmLaw a β N u) = (k : ℝ) :=
  (truncatedPalmLaw_arc_moments ha0 ha1 hβ hu0 hu1 s hk1 hkN).1
/-- Second moment `E_u[R^2] ≤ 2 k^2` under `truncatedPalmLaw a β N u`. -/
theorem integral_sq_cyclicArcSum_truncatedPalmLaw_le {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u < 1) {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) :
    ∫ y, (cyclicArcSum N y s k) ^ 2 ∂(truncatedPalmLaw a β N u) ≤ 2 * (k : ℝ) ^ 2 :=
  (truncatedPalmLaw_arc_moments ha0 ha1 hβ hu0 hu1 s hk1 hkN).2.1
/-- `(2 - a)`-moment `E_u[|R|^{2 - a}] ≤ 2^{(2 - a)/2} k^{2 - a}` under `truncatedPalmLaw`. -/
theorem integral_rpow_cyclicArcSum_truncatedPalmLaw_le {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u < 1) {N : ℕ} (s : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) :
    ∫ y, |cyclicArcSum N y s k| ^ (2 - a) ∂(truncatedPalmLaw a β N u) ≤
      2 ^ ((2 - a) / 2) * (k : ℝ) ^ (2 - a) :=
  (truncatedPalmLaw_arc_moments ha0 ha1 hβ hu0 hu1 s hk1 hkN).2.2

/-! ### 3. Network Resistance Comparison Specialization -/

private lemma palmConductance_inv_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 2 ≤ N)
    {v w : Fin N} (hvw : v ≠ w) : ∃ s : Fin N, ∀ {y : Fin (N - 1) → ℝ}, y ∈ anchoredChamber N →
      0 < cyclicArcSum N y s (cycleNatDist N v.1 w.1) ∧
      cyclicArcSum N y s (cycleNatDist N v.1 w.1) ≤ (N : ℝ) ∧
      (palmConductance a N y v w)⁻¹ ≤
        (a * (1 - a))⁻¹ * (cyclicArcSum N y s (cycleNatDist N v.1 w.1)) ^ (2 - a) := by
  wlog hlt : v < w generalizing v w
  · obtain ⟨s, hs⟩ := this hvw.symm (lt_of_le_of_ne (le_of_not_gt hlt) hvw.symm)
    have hsym : cycleNatDist N w.1 v.1 = cycleNatDist N v.1 w.1 := by
      change min (Int.natAbs ((w.1 : ℤ) - v.1)) (N - Int.natAbs ((w.1 : ℤ) - v.1)) =
        min (Int.natAbs ((v.1 : ℤ) - w.1)) (N - Int.natAbs ((v.1 : ℤ) - w.1))
      rw [show (w.1 : ℤ) - v.1 = -((v.1 : ℤ) - w.1) by ring, Int.natAbs_neg]
    exact ⟨s, fun hy ↦ by rw [palmConductance_symm, ← hsym]; exact hs hy⟩
  let Δ := w.1 - v.1
  have hd : cycleNatDist N v.1 w.1 = min Δ (N - Δ) := by
    change min (Int.natAbs ((v.1 : ℤ) - w.1)) _ = _
    rw [show Int.natAbs ((v.1 : ℤ) - w.1) = Δ by have : v.1 < w.1 := hlt; dsimp [Δ]; omega]
  refine ⟨if Δ ≤ N - Δ then v else w, fun {y} hy ↦ ?_⟩
  have hr := extendGrounded_sub_mem_Ioo_of_mem_chamber hy hlt
  set r := extendGrounded y w - extendGrounded y v
  set d := cyclicArcSum N y (if Δ ≤ N - Δ then v else w) (cycleNatDist N v.1 w.1)
  have hs : d = r ∨ d = (N : ℝ) - r := by
    by_cases hh : Δ ≤ N - Δ <;> simp only [d, hh, ↓reduceIte, hd]
    · rw [min_eq_left hh, cyclicArcSum_eq y v (by have := w.2; omega), show (⟨(v.1 + Δ) % N,
          Nat.mod_lt _ (Fin.pos v)⟩ : Fin N) = w from Fin.ext (by simp [Δ, show v.1 + (w.1 -
          v.1) = w.1 by omega, Nat.mod_eq_of_lt w.2]), ite_eq_left_iff.mpr fun h ↦ absurd
          (by have := w.2; omega : v.1 + Δ < N) h]; exact Or.inl (by ring)
    · rw [min_eq_right (le_of_not_ge hh), cyclicArcSum_eq y w (by omega), show (⟨(w.1 + (N - Δ)) %
          N, Nat.mod_lt _ (Fin.pos w)⟩ : Fin N) = v from Fin.ext (by simp [Δ, show w.1 + (N -
          (w.1 - v.1)) = v.1 + N by have := w.2; omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt v.2]), ite_eq_right_iff.mpr fun h ↦ by have : v.1 < w.1 := hlt; omega]
      exact Or.inr (by ring)
  have hcurv := deriv2_periodicKernel_ge_circleDist ha0 ha1 (by omega) hr.1 hr.2
  rw [circleDist_zero_eq hr.1.le hr.2.le] at hcurv
  have hd_pos : 0 < d := by rcases hs with h | h <;> rw [h]; exacts [hr.1, sub_pos.mpr hr.2]
  refine ⟨hd_pos, by rcases hs with h | h <;> rw [h]; exacts [hr.2.le, by linarith [hr.1]], ?_⟩
  rw [palmConductance_eq_of_lt hy hlt]
  refine (inv_anti₀ (mul_pos (by nlinarith) (Real.rpow_pos_of_pos hd_pos _))
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (lt_min hr.1 (sub_pos.mpr hr.2))
      (by rcases hs with h | h <;> rw [h]; exacts [min_le_left _ _, min_le_right _ _])
      (by linarith)) (by nlinarith)).trans hcurv)).trans_eq ?_
  rw [mul_inv, ← Real.rpow_neg hd_pos.le, show -(a - 2) = 2 - a by ring]

private lemma continuousOn_deriv2_periodicKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : ContinuousOn (deriv (deriv (periodicKernel a N))) (Ioo 0 (N : ℝ)) :=
  (((contDiffOn_periodicKernel ha0 ha1 hN).deriv_of_isOpen isOpen_Ioo
    (m := 1) (by norm_num)).deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn

private lemma continuousOn_palmConductance {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ}
    (hN : 1 ≤ N) (v w : Fin N) :
    ContinuousOn (fun y : Fin (N - 1) → ℝ ↦ palmConductance a N y v w) (anchoredChamber N) :=
  let hlt {p q : Fin N} (hpq : p < q) := ((continuousOn_deriv2_periodicKernel ha0 ha1 hN).comp
    (pairDiffCLM N p q).continuous.continuousOn fun _ hy ↦
      extendGrounded_sub_mem_Ioo_of_mem_chamber hy hpq).congr fun _ hy ↦
    palmConductance_eq_of_lt hy hpq
  match lt_trichotomy v w with
  | Or.inl h => hlt h
  | Or.inr (Or.inl h) => h ▸ by simp only [palmConductance_self]; exact continuousOn_const
  | Or.inr (Or.inr h) => (hlt h).congr fun y _ ↦ palmConductance_symm a N y v w

private lemma integral_effectiveResistance_palmNetwork_le_of_ae {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {N : ℕ} (hN : 2 ≤ N) {μ : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, y ∈ anchoredChamber N) (hrpow_le : ∀ (s : Fin N) {k : ℕ}, 1 ≤ k → k ≤ N →
      ∫ y, |cyclicArcSum N y s k| ^ (2 - a) ∂μ ≤ 2 ^ ((2 - a) / 2) * (k : ℝ) ^ (2 - a))
    (i : Fin N) :
    ∫ y, (palmNetwork a N y).effectiveResistance ⟨0, by omega⟩ i ∂μ ≤ constC a := by
  have hc_int (v w : Fin N) (hvw : v ≠ w) :
      Integrable (fun y ↦ ((palmNetwork a N y).conductance v w)⁻¹) μ := by
    classical
    obtain ⟨s, hs⟩ := palmConductance_inv_bound ha0 ha1 hN hvw
    have hm := ((continuousOn_palmConductance ha0 ha1 (by omega) v w).inv₀ fun _ hy ↦
      (((isPositiveConductance_def _).mp
        (isPositiveConductance_palmConductance ha0 ha1 (by omega) hy)).2 v w hvw).ne'
      ).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
        (measurableSet_anchoredChamber (by omega))
    refine Integrable.of_bound (hm.aestronglyMeasurable.congr (hsupp.mono fun y hy ↦ by
      dsimp only
      rw [Set.piecewise_eq_of_mem _ _ _ hy, palmNetwork_conductance_eq ha0 ha1 (by omega) hy]; rfl))
      ((a * (1 - a))⁻¹ * (N : ℝ) ^ (2 - a)) (hsupp.mono fun y hy ↦ ?_)
    obtain ⟨hpos, hleN, hbd⟩ := hs hy
    rw [palmNetwork_conductance_eq ha0 ha1 (by omega) hy,
      Real.norm_of_nonneg (inv_nonneg.mpr (((isPositiveConductance_def _).mp
        (isPositiveConductance_palmConductance ha0 ha1 (by omega) hy)).2 v w hvw).le)]
    exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hleN (by linarith))
      (inv_nonneg.mpr (by nlinarith)))
  refine expected_resistance_le_constC ha0 ha1 hN (hsupp.mono fun _ hy ↦
    isPositiveConductance_palmNetwork ha0 ha1 (by omega) hy) hc_int (fun v w hvw ↦ ?_) i
  obtain ⟨s, hs⟩ := palmConductance_inv_bound ha0 ha1 hN hvw
  set d := cycleNatDist N v.1 w.1
  have hd_bnd : 1 ≤ d ∧ d < N := by
    have : v.1 ≠ w.1 := fun h ↦ hvw (Fin.ext h); have := v.2; have := w.2
    change 1 ≤ min _ _ ∧ min _ _ < N; omega
  have h1 := integral_mono_ae (hc_int v w hvw) (integrable_of_compact_closure_supp (by omega)
    (hsupp.mono fun _ h ↦ subset_closure h) (((continuous_cyclicArcSum N s d).abs.rpow_const
      (p := 2 - a) fun _ ↦ Or.inr (by linarith)).const_mul (a * (1 - a))⁻¹))
    (hsupp.mono fun y hy ↦ by
      obtain ⟨hpos, _, hbd⟩ := hs hy
      dsimp only
      rwa [palmNetwork_conductance_eq ha0 ha1 (by omega) hy, abs_of_pos hpos])
  rw [integral_const_mul] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_left (hrpow_le s hd_bnd.1 hd_bnd.2.le)
    (inv_nonneg.mpr (by nlinarith)))).trans_eq ?_
  rw [detConductance_def, ite_eq_right_iff.mpr (absurd · hvw),
    constB_def, div_eq_mul_inv (2 ^ ((2 - a) / 2) / (a * (1 - a))),
    ← Real.rpow_neg (Nat.cast_pos.mpr hd_bnd.1).le, neg_sub]; ring

/-- Expected resistance comparison under `palmLaw a β N`. -/
theorem integral_effectiveResistance_palmConductance_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 ≤ β) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∫ y, (palmNetwork a N y).effectiveResistance ⟨0, by omega⟩ i ∂(palmLaw a β N) ≤ constC a :=
  have := isProbabilityMeasure_palmLaw ha0 β (by omega : 1 ≤ N)
  integral_effectiveResistance_palmNetwork_le_of_ae ha0 ha1 hN
    (ae_mem_anchoredChamber_palmLaw a β (by omega))
    (fun s {_} hk1 hkN ↦ integral_rpow_cyclicArcSum_palmLaw_le ha0 ha1 hβ s hk1 hkN) i

/-- Expected resistance comparison under `truncatedPalmLaw a β N u`. -/
theorem integral_effectiveResistance_palmConductance_truncatedPalmLaw_le {a β u : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hβ : 0 ≤ β) {N : ℕ} (hN : 2 ≤ N) (hu0 : 0 < u) (hu1 : u < 1) (i : Fin N) :
    ∫ y, (palmNetwork a N y).effectiveResistance ⟨0, by omega⟩ i
      ∂(truncatedPalmLaw a β N u) ≤ constC a :=
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β (by omega : 1 ≤ N) hu0.le hu1
  integral_effectiveResistance_palmNetwork_le_of_ae ha0 ha1 hN
    ((ae_mem_truncatedChamber_truncatedPalmLaw a β u).mono fun _ h ↦
      truncatedChamber_subset_anchoredChamber (by omega) hu0 h)
    (fun s {_} hk1 hkN ↦
      integral_rpow_cyclicArcSum_truncatedPalmLaw_le ha0 ha1 hβ hu0.le hu1 s hk1 hkN) i


/-! ### 4. Truncated Brascamp–Lieb and `u ↓ 0` Limit -/

private lemma ae_mem_convexGibbsMeasure {E : Type*} [MeasureSpace E] (K : Set E)
    (hK : MeasurableSet K) (V : E → ℝ) : ∀ᵐ x ∂convexGibbsMeasure K V, x ∈ K :=
  convexGibbsMeasure_def K V ▸ withDensity_absolutelyContinuous _ _ (ae_restrict_mem hK)

/-- Explicit 1D integration-by-parts verification of  for `N = 2`. -/
theorem variance_truncatedPalmLaw_N2_via_IBP {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) (hu0 : 0 < u) (hu1 : u < 1) (i : Fin 2) :
    variance (fun y ↦ extendGrounded (N := 2) y i) (truncatedPalmLaw a β 2 u) ≤ constC a / β := by
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β (by norm_num : 1 ≤ 2) hu0.le hu1
  by_cases hi0 : i.1 = 0
  · rw [show (fun y : Fin (2 - 1) → ℝ ↦ extendGrounded (N := 2) y i) = 0 from
      funext fun y ↦ extendGrounded_of_val_eq_zero y hi0, variance_zero]
    exact div_nonneg (constC_pos ha0 ha1).le hβ.le
  · obtain rfl : i = 1 := Fin.ext (by have := i.2; omega)
    let e1 := MeasurableEquiv.funUnique (Fin 1) ℝ; let V1 x := β * periodicKernel a 2 x
    have he1 := volume_preserving_funUnique (Fin 1) ℝ
    have h0 y : extendGrounded (N := 2) y 0 = 0 := extendGrounded_of_val_eq_zero y rfl
    have h1 y : extendGrounded (N := 2) y 1 = y 0 := extendGrounded_succ y 0 (by norm_num)
    have hE2 x : palmEnergy a 2 (fun _ : Fin (2 - 1) ↦ x) = periodicKernel a 2 x := by
      simp [palmEnergy_def, Fin.sum_univ_two, h0, h1]
    have hT2 y : y ∈ truncatedChamber 2 u ↔ y 0 ∈ Icc u (2 - u) := by
      simp only [mem_truncatedChamber, Fin.forall_fin_two, cyclicGap_def, Fin.isValue,
        show (0 : Fin 2).1 + 1 < 2 by decide, ↓reduceDIte, Nat.cast_ofNat,
        show ¬((1 : Fin 2).1 + 1 < 2) by decide,
        show (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 from rfl, h0, h1, sub_zero]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩⟩
    have hZ_eq : truncatedPalmPartitionFn a β 2 u = convexGibbsPartition (Icc u (2 - u)) V1 := by
      rw [truncatedPalmPartitionFn_def, convexGibbsPartition_def, ← he1.setIntegral_preimage_emb
        e1.measurableEmbedding (fun x ↦ Real.exp (-V1 x)) _,
        show e1 ⁻¹' Icc u (2 - u) = truncatedChamber 2 u from by ext y; simp [e1, hT2]]
      refine setIntegral_congr_fun (measurableSet_truncatedChamber 2 u) fun y _ ↦ ?_
      rw [show y = fun _ ↦ y 0 from funext fun k ↦ congrArg y (Fin.ext (by omega)), hE2]
      simp [V1, neg_mul]
    have hlaw_eq : (truncatedPalmLaw a β 2 u).map e1 = convexGibbsMeasure (Icc u (2 - u)) V1 := by
      rw [truncatedPalmLaw_def, convexGibbsMeasure_def, ← withDensity_indicator
        (measurableSet_truncatedChamber 2 u), MeasurableEquiv.map_withDensity,
        show Measure.map e1 volume = volume from he1.map_eq, ← withDensity_indicator
          measurableSet_Icc]
      congr 1; ext x; by_cases hx : x ∈ Icc u (2 - u) <;>
        simp [hx, hT2, e1, show e1.symm x = fun _ ↦ x from rfl, hE2, hZ_eq, V1]
    have hsub : Icc u (2 - u) ⊆ Ioo (0 : ℝ) 2 := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hV1'' x : deriv (deriv V1) x = β * deriv (deriv (periodicKernel a 2)) x := by
      rw [show deriv V1 = fun z ↦ β * deriv (periodicKernel a 2) z from
        funext fun _ ↦ deriv_const_mul_field β, deriv_const_mul_field]
    have hV1_pos x (hx : x ∈ Icc u (2 - u)) : 0 < deriv (deriv V1) x := hV1'' x ▸
      mul_pos hβ (deriv2_periodicKernel_pos ha0 ha1 (by norm_num) (hsub hx).1 (hsub hx).2)
    have hcarre x (hx : x ∈ Icc u (2 - u)) :
        potentialCarreDuChamp V1 id id x = (β * deriv (deriv (periodicKernel a 2)) x)⁻¹ := by
      have hp := hV1_pos x hx
      have hH : potentialHessian V1 x = deriv (deriv V1) x • LinearMap.id := by
        ext; rw [potentialHessian_apply, show gradient V1 = deriv V1 from
          funext fun _ ↦ gradient_eq_deriv', fderiv_apply_one_eq_deriv]; simp
      have hinj : Function.Injective (potentialHessian V1 x) := fun (u v : ℝ) h ↦
        mul_left_cancel₀ hp.ne' (by simpa [hH] using h)
      have hinv1 : potentialHessianInv V1 x 1 = (deriv (deriv V1) x)⁻¹ :=
        mul_left_cancel₀ hp.ne' (by
          simpa [hH, mul_inv_cancel₀ hp.ne'] using
            LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) 1)
      rw [potentialCarreDuChamp_def, gradient_eq_deriv', deriv_id x,
        show (1 : ℝ) = (1 : ℝ) • (1 : ℝ) by simp, map_smul, hinv1, hV1'' x, smul_eq_mul,
        smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]; ring
    have hc : ContinuousOn (fun x ↦ (β * deriv (deriv (periodicKernel a 2)) x)⁻¹) (Icc u (2 - u)) :=
      (continuousOn_const.mul ((continuousOn_deriv2_periodicKernel ha0 ha1 (by norm_num)).mono
        (by simpa using hsub))).inv₀ fun x hx ↦ (hV1'' x ▸ hV1_pos x hx).ne'
    rw [show variance (fun y : Fin (2 - 1) → ℝ ↦ extendGrounded (N := 2) y 1)
        (truncatedPalmLaw a β 2 u) = variance id (convexGibbsMeasure (Icc u (2 - u)) V1) by
      rw [← hlaw_eq, variance_map aemeasurable_id e1.measurable.aemeasurable]
      exact congrArg (variance · _) (funext fun y ↦ by simp [e1, h1])]
    refine ((variance_convexGibbsMeasure_Icc_le (V := V1) (by linarith : u < 2 - u) isOpen_Ioo hsub
      (((contDiffOn_const (c := β)).smul (contDiffOn_periodicKernel ha0 ha1
        (by norm_num : 1 ≤ 2))).congr_mono (fun _ _ ↦ rfl) (by norm_num))
      (contDiffOn_id : ContDiffOn ℝ 1 id (Ioo (0 : ℝ) 2)) hV1_pos).trans_eq ?_).trans
      ((mul_le_mul_of_nonneg_left (integral_effectiveResistance_palmConductance_truncatedPalmLaw_le
        ha0 ha1 hβ.le (by norm_num : 2 ≤ 2) hu0 hu1 ⟨1, by decide⟩)
        (inv_nonneg.mpr hβ.le)).trans_eq (inv_mul_eq_div _ _))
    rw [integral_congr_ae ((ae_mem_convexGibbsMeasure (Icc u (2 - u)) measurableSet_Icc V1).mono
      hcarre), ← hlaw_eq, integral_map e1.measurable.aemeasurable ((hc.aestronglyMeasurable
        measurableSet_Icc).mono_ac (hlaw_eq ▸ convexGibbsMeasure_def (Icc u (2 - u)) V1 ▸
          withDensity_absolutelyContinuous _ _)), ← integral_const_mul]
    refine integral_congr_ae ((ae_mem_truncatedChamber_truncatedPalmLaw a β u).mono fun y hyT ↦ ?_)
    have hy := truncatedChamber_subset_anchoredChamber (by norm_num) hu0 hyT
    have hconn := isConnected_of_isPositiveConductance (by norm_num : 1 ≤ 2)
      (isPositiveConductance_palmNetwork ha0 ha1 (by norm_num) hy)
    have hA00 : groundedLaplacian (palmNetwork a 2 y) 0 0 = palmConductance a 2 y 0 1 := by
      have hidx : (⟨(0 : Fin (2 - 1)).1 + 1, by omega⟩ : Fin 2) = 1 := by decide
      rw [groundedLaplacian_apply, hidx, (palmNetwork a 2 y).laplacianMatrix_apply_diag 1,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 2)),
        (palmNetwork a 2 y).conductance_self 1, zero_add,
        show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        palmNetwork_conductance_eq ha0 ha1 (by norm_num) hy 1 0, palmConductance_symm]
    have hmul0 := congrFun (congrFun (groundedLaplacian_mul_inv (by norm_num : 2 ≤ 2) hconn) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hA00] at hmul0
    have hres : (palmNetwork a 2 y).effectiveResistance ⟨0, by decide⟩ ⟨1, by decide⟩ =
        (palmConductance a 2 y 0 1)⁻¹ :=
      (effectiveResistance_eq_groundedInv (by norm_num : 2 ≤ 2) hconn ⟨0, by decide⟩).trans
        (eq_inv_of_mul_eq_one_right hmul0)
    dsimp only; rw [show e1 y = y 0 from rfl, hres, palmConductance_eq_of_lt hy
      (by decide : (0 : Fin 2) < 1), h0, h1, sub_zero, mul_inv, mul_comm]

private lemma volume_truncatedChamber_diff_strict_eq_zero {N : ℕ} (hN : 2 ≤ N) (u : ℝ) :
    volume (truncatedChamber N u \ {y | ∀ j : Fin N, u < cyclicGap N y j}) = 0 := by
  refine measure_mono_null (t := ⋃ j : Fin N, {y : Fin (N - 1) → ℝ | cyclicGap N y j = u})
    (fun y ⟨h1, h2⟩ ↦ let ⟨j, hj⟩ := not_forall.mp h2
      mem_iUnion.mpr ⟨j, le_antisymm (not_lt.mp hj) (mem_truncatedChamber.mp h1 j)⟩)
    (measure_iUnion_null fun j ↦ ?_)
  let L : (Fin (N - 1) → ℝ) →ₗ[ℝ] ℝ := if h : j.1 + 1 < N then
    (pairDiffCLM N j ⟨j.1 + 1, h⟩).toLinearMap else -(pairDiffCLM N ⟨0, Fin.pos j⟩ j).toLinearMap
  let c : ℝ := if j.1 + 1 < N then 0 else (N : ℝ)
  have hgap y : cyclicGap N y j = L y + c := by
    rw [cyclicGap_def]; by_cases hj : j.1 + 1 < N <;>
      simp [L, c, hj, pairDiffCLM, extendGrounded_zero (Fin.pos j)]; ring
  have hv₀ : L (equalConfig N) ≠ 0 := by
    have h1 := hgap (equalConfig N); rw [cyclicGap_equalConfig (by omega)] at h1
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    by_cases hj : j.1 + 1 < N <;> simp only [c, hj, ↓reduceIte] at h1 <;> linarith
  let y₀ := ((u - c) / L (equalConfig N)) • equalConfig N
  rw [show {y | cyclicGap N y j = u} = (· + (-y₀)) ⁻¹' (LinearMap.ker L : Set _) from by
      ext y; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hgap,
        map_add, map_neg, show L y₀ = u - c by simp [y₀, hv₀]]; constructor <;> intro <;> linarith,
    (measurePreserving_add_right volume (-y₀)).measure_preimage
      (Submodule.isClosed_of_finiteDimensional _).measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule volume _ fun h ↦
    hv₀ (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top))

private lemma continuousOn_groundedLaplacian_inv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) : ContinuousOn (fun y : Fin (N - 1) → ℝ ↦
      (groundedLaplacian (palmNetwork a N y))⁻¹ k k) (anchoredChamber N) := by
  have hmat r s : ContinuousOn (fun y ↦ groundedLaplacian (palmNetwork a N y) r s)
      (anchoredChamber N) := by
    by_cases h : r = s
    · subst h
      have heq : Set.EqOn (fun y ↦ groundedLaplacian (palmNetwork a N y) r r)
          (fun y ↦ ∑ j ∈ Finset.univ.erase ⟨r.1 + 1, by omega⟩,
            palmConductance a N y ⟨r.1 + 1, by omega⟩ j) (anchoredChamber N) := by
        intro y hy
        dsimp only
        rw [groundedLaplacian_apply, (palmNetwork a N y).laplacianMatrix_apply_diag _,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨r.1 + 1, by omega⟩ : Fin N)),
          (palmNetwork a N y).conductance_self _, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ palmNetwork_conductance_eq ha0 ha1 (by omega) hy _ j
      exact (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_palmConductance ha0 ha1 (by omega) _ j).congr heq
    · have hne : (⟨r.1 + 1, by omega⟩ : Fin N) ≠ ⟨s.1 + 1, by omega⟩ := fun heq ↦
        h (Fin.ext (by have := congrArg Fin.val heq; have hr := r.2; have hs := s.2
                       dsimp at this; omega))
      have heq : Set.EqOn (fun y ↦ groundedLaplacian (palmNetwork a N y) r s)
          (fun y ↦ -palmConductance a N y ⟨r.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩)
          (anchoredChamber N) := by
        intro y hy
        dsimp only
        rw [groundedLaplacian_apply, (palmNetwork a N y).laplacianMatrix_apply_ne hne,
          palmNetwork_conductance_eq ha0 ha1 (by omega) hy _ _]
      exact (continuousOn_palmConductance ha0 ha1 (by omega) _ _).neg.congr heq
  have hdet (M : (Fin (N - 1) → ℝ) → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
      (hM : ∀ r s, ContinuousOn (fun y ↦ M y r s) (anchoredChamber N)) :=
    (funext fun y ↦ Matrix.det_apply (M y)) ▸ continuousOn_finsetSum _ fun _ _ ↦
      ContinuousOn.const_smul (continuousOn_finsetProd _ fun _ _ ↦ hM _ _) _
  rw [show (fun y ↦ (groundedLaplacian (palmNetwork a N y))⁻¹ k k) = fun y ↦
      (groundedLaplacian (palmNetwork a N y)).det⁻¹ * ((groundedLaplacian
        (palmNetwork a N y)).updateRow k (Pi.single k 1)).det from funext fun y ↦ by
      simp [Matrix.inv_def, Matrix.adjugate_apply]]
  exact ((hdet _ hmat).inv₀ fun y hy ↦ (groundedLaplacian_det_isUnit hN
    (isConnected_of_isPositiveConductance (by omega)
      (isPositiveConductance_palmNetwork ha0 ha1 (by omega) hy))).ne_zero).mul (hdet _ fun r _ ↦
      if hr : r = k then hr ▸ by simp [Matrix.updateRow_apply, continuousOn_const]
      else by simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hmat r _)

private lemma tendsto_gibbs_integral_of_palm {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ}
    {K₀ : Set (Fin (N - 1) → ℝ)} (hK₀ : IsCompact K₀) {S : ℕ → Set (Fin (N - 1) → ℝ)}
    {T : Set (Fin (N - 1) → ℝ)} (hS_m : ∀ n, MeasurableSet (S n)) (hT_m : MeasurableSet T)
    (hS_s : ∀ n, S n ⊆ K₀) (hZ_T : 0 < ∫ y in T, Real.exp (-β * palmEnergy a N y))
    (h_ae : ∀ᵐ y ∂volume, ∀ᶠ n in atTop, (y ∈ S n ↔ y ∈ T))
    {μ : ℕ → Measure (Fin (N - 1) → ℝ)} {ν : Measure (Fin (N - 1) → ℝ)}
    (hμ_eq : ∀ n (g : (Fin (N - 1) → ℝ) → ℝ), ∫ y, g y ∂(μ n) =
      (∫ y in S n, Real.exp (-β * palmEnergy a N y))⁻¹ *
        ∫ y in S n, Real.exp (-β * palmEnergy a N y) * g y)
    (hν_eq : ∀ (g : (Fin (N - 1) → ℝ) → ℝ), ∫ y, g y ∂ν =
      (∫ y in T, Real.exp (-β * palmEnergy a N y))⁻¹ *
        ∫ y in T, Real.exp (-β * palmEnergy a N y) * g y)
    {g : (Fin (N - 1) → ℝ) → ℝ} (hg : ContinuousOn g K₀) :
    Tendsto (fun n ↦ ∫ y, g y ∂(μ n)) atTop (𝓝 (∫ y, g y ∂ν)) := by
  have hlim {h} (hh : ContinuousOn h K₀) :
      Tendsto (fun n ↦ ∫ y in S n, Real.exp (-β * palmEnergy a N y) * h y)
        atTop (𝓝 (∫ y in T, Real.exp (-β * palmEnergy a N y) * h y)) := by
    let φ y := Real.exp (-β * palmEnergy a N y) * h y
    have hφ : ContinuousOn φ K₀ := (Real.continuous_exp.comp_continuousOn
      (continuous_const.mul (continuous_palmEnergy ha0 N)).continuousOn).mul hh
    simpa only [integral_indicator (hS_m _), integral_indicator hT_m, φ] using
      tendsto_integral_of_dominated_convergence (fun y ↦ ‖K₀.indicator φ y‖)
        (fun n ↦ (aestronglyMeasurable_indicator_iff (hS_m n)).mpr
          ((hφ.mono (hS_s n)).aestronglyMeasurable (hS_m n)))
        ((hφ.integrableOn_compact hK₀).integrable_indicator hK₀.isClosed.measurableSet).norm
        (fun n ↦ ae_of_all _ fun y ↦ by by_cases hy : y ∈ S n <;> simp [indicator, hy, fun h ↦
          hS_s n h]) (h_ae.mono fun y hy ↦ (tendsto_const_nhds (x := T.indicator φ y)).congr' <|
          hy.mono fun n hn ↦ by by_cases hyT : y ∈ T <;> simp only [indicator, hn, hyT, ↓reduceIte])
  have hZ := hlim (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) K₀)
  simp only [mul_one] at hZ; simpa only [hμ_eq _ g, hν_eq g] using (hZ.inv₀ hZ_T.ne').mul (hlim hg)

private lemma tendsto_variance_of_gibbs {N : ℕ} (hN : 1 ≤ N) {μ : ℕ → Measure (Fin (N - 1) → ℝ)}
    {ν : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure ν] (hμp : ∀ n, IsProbabilityMeasure (μ n))
    (hsμ : ∀ n, ∀ᵐ y ∂(μ n), y ∈ closure (anchoredChamber N))
    (hsν : ∀ᵐ y ∂ν, y ∈ closure (anchoredChamber N)) (hlim : ∀ {g : (Fin (N - 1) → ℝ) → ℝ},
      Continuous g → Tendsto (fun n ↦ ∫ y, g y ∂(μ n)) atTop (𝓝 (∫ y, g y ∂ν)))
    {Y : (Fin (N - 1) → ℝ) → ℝ} (hY : Continuous Y) :
    Tendsto (fun n ↦ variance Y (μ n)) atTop (𝓝 (variance Y ν)) := by
  have hsq {ρ} [IsProbabilityMeasure ρ] (hs : ∀ᵐ y ∂ρ, y ∈ closure (anchoredChamber N)) :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr
      (integrable_of_compact_closure_supp hN hs (hY.pow 2))
  rw [variance_eq_sub (hsq hsν)]
  refine ((hlim (hY.pow 2)).sub ((hlim hY).pow 2)).congr fun n ↦ ?_
  have := hμp n; rw [variance_eq_sub (hsq (hsμ n))]

/-- Truncated-domain Brascamp–Lieb variance bound:
for `a ∈ (0, 1)`, `β > 0`, `N ≥ 2`, `u ∈ (0, 1)`, and `i : Fin N`, `Var_u(Y_i) ≤ constC a / β`. -/
theorem variance_extendGrounded_truncatedPalmLaw_le {a β u : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (hu0 : 0 < u) (hu1 : u < 1) (i : Fin N) :
    variance (fun y ↦ extendGrounded (N := N) y i) (truncatedPalmLaw a β N u) ≤ constC a / β := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β hN1 hu0.le hu1
  by_cases hi0 : i.1 = 0
  · rw [show (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) = 0 from
      funext fun y ↦ extendGrounded_of_val_eq_zero y hi0, variance_zero]
    exact div_nonneg (constC_pos ha0 ha1).le hβ.le
  · let k : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hi_eq : i = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [show (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) = fun y ↦ y k from
      funext fun y ↦ extendGrounded_of_val_ne_zero y hi0]
    let t (n : ℕ) := Real.log (N : ℝ) / (1 - u) + (n : ℝ) + 1
    let K n := convexSublevelSet (fun j y ↦ cyclicGap N y j) u (t n)
    let V y := β * palmEnergy a N y; let H y := β • groundedLaplacian (palmNetwork a N y)
    have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
    have ht_pos n : 0 < t n := by
      have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
      have : 0 < 1 - u := by linarith;
      positivity
    have hK_sub n : K n ⊆ truncatedChamber N u := fun _ hy ↦ mem_truncatedChamber.mpr fun j ↦
      (convexSublevelSet_subset_strict (by simpa using hN) (ht_pos n) hy j).le
    have hK_open n : K n ⊆ anchoredChamber N :=
      (hK_sub n).trans (truncatedChamber_subset_anchoredChamber hN1 hu0)
    have hK_cpt n : IsCompact (K n) := isCompact_convexSublevelSet (continuous_cyclicGap N)
      (ht_pos n) (by simpa only [truncatedChamber_def] using isCompact_truncatedChamber hN1 hu0.le)
    have hK_vol n : 0 < volume (K n) := volume_convexSublevelSet_pos (continuous_cyclicGap N)
      (u := u) (δ := 1 - u) (t := t n) (x₀ := equalConfig N) (by linarith)
      (fun j ↦ by simp [cyclicGap_equalConfig hN1])
      (by rw [Fintype.card_fin]; dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hV_cont : Continuous V := continuous_const.mul (continuous_palmEnergy ha0 N)
    have hK_ae : ∀ᵐ y ∂volume, ∀ᶠ n in atTop, (y ∈ K n ↔ y ∈ truncatedChamber N u) := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_truncatedChamber_diff_strict_eq_zero hN u)]
        with y hy
      by_cases hyT : y ∈ truncatedChamber N u
      · exact (((tendsto_atTop_add_const_left atTop (Real.log (N : ℝ) / (1 - u))
          tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).eventually
            (eventually_mem_convexSublevelSet_of_gt (g := fun j y ↦ cyclicGap N y j) fun j ↦
              lt_of_not_ge fun hj ↦ hy ⟨hyT, fun hall ↦ not_lt_of_ge hj (hall j)⟩)).mono
          fun _ hn ↦ iff_of_true hn hyT
      · exact Eventually.of_forall fun n ↦ iff_of_false (fun h ↦ hyT (hK_sub n h)) hyT
    have hlim_gibbs {g} (hg : ContinuousOn g (truncatedChamber N u)) : Tendsto (fun n ↦
        ∫ y, g y ∂(convexGibbsMeasure (K n) V)) atTop (𝓝 (∫ y, g y ∂(truncatedPalmLaw a β N u))) :=
      tendsto_gibbs_integral_of_palm ha0 β (isCompact_truncatedChamber hN1 hu0.le)
        (fun n ↦ (hK_cpt n).isClosed.measurableSet) (measurableSet_truncatedChamber N u) hK_sub
        (truncatedPalmPartitionFn_def a β N u ▸ truncatedPalmPartitionFn_pos ha0 β hN1 hu0.le hu1)
        hK_ae (fun n h ↦ by
          rw [integral_convexGibbsMeasure (hK_cpt n).isClosed.measurableSet
            (hV_cont.continuousOn.mono (hK_open n)), convexGibbsPartition_def]
          simp_rw [neg_mul]; rfl)
        (fun h ↦ by
          rw [integral_truncatedPalmLaw ha0 β hN1 hu0.le hu1, truncatedPalmPartitionFn_def]) hg
    have hvar_lim := tendsto_variance_of_gibbs hN1 (fun n ↦ isProbabilityMeasure_convexGibbsMeasure
        (hK_cpt n) (hK_cpt n).isClosed.measurableSet (hK_vol n)
        (hV_cont.continuousOn.mono (hK_open n)))
      (fun n ↦ (ae_mem_convexGibbsMeasure (K n) (hK_cpt n).isClosed.measurableSet V).mono
        fun _ h ↦ subset_closure (hK_open n h)) ((ae_mem_truncatedChamber_truncatedPalmLaw a β u
        ).mono fun _ h ↦ truncatedChamber_subset_closure hN1 hu0.le h)
      (fun hg ↦ hlim_gibbs hg.continuousOn) (continuous_apply k)
    have hres_cont : ContinuousOn (fun y ↦ (palmNetwork a N y).effectiveResistance
        ⟨0, by omega⟩ i) (truncatedChamber N u) := ((continuousOn_groundedLaplacian_inv ha0 ha1 hN
        k).mono (truncatedChamber_subset_anchoredChamber hN1 hu0)).congr fun y hy ↦ by
      have hconn := isConnected_of_isPositiveConductance hN1
        (isPositiveConductance_palmNetwork ha0 ha1 hN1
          (truncatedChamber_subset_anchoredChamber hN1 hu0 hy))
      rw [hi_eq, effectiveResistance_eq_groundedInv hN hconn k]
    refine (le_of_tendsto_of_tendsto' hvar_lim ((hlim_gibbs hres_cont).const_mul β⁻¹)
      fun n ↦ ?_).trans ((mul_le_mul_of_nonneg_left
        (integral_effectiveResistance_palmConductance_truncatedPalmLaw_le
          ha0 ha1 hβ.le hN hu0 hu1 i) (inv_nonneg.mpr hβ.le)).trans_eq (inv_mul_eq_div _ _))
    have hcd := contDiffOn_palmEnergy_anchoredChamber ha0 ha1 hN1
    have hopen := isOpen_anchoredChamber hN1
    refine (variance_convexGibbsMeasure_pi_coord_le k (hK_cpt n) (convex_convexSublevelSet
      (fun j y₁ y₂ _ _ hab ↦ cyclicGap_affine y₁ y₂ hab j) u (t n)) (hK_vol n) hopen (hK_open n)
      (contDiffOn_const.mul hcd) (fun y hy ↦ (groundedLaplacian_posDef hN
        (isConnected_of_isPositiveConductance hN1
          (isPositiveConductance_palmNetwork ha0 ha1 hN1 (hK_open n hy)))).smul hβ)
      (fun y hy _ _ ↦ by
        have hloc : fderiv ℝ V =ᶠ[𝓝 y] β • fderiv ℝ (palmEnergy a N) := Filter.eventually_of_mem
          (hopen.mem_nhds (hK_open n hy)) fun z hz ↦ fderiv_const_mul
            ((hcd.contDiffAt (hopen.mem_nhds hz)).differentiableAt two_ne_zero) β
        rw [hloc.fderiv_eq, fderiv_const_smul (((hcd.contDiffAt (hopen.mem_nhds
          (hK_open n hy))).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
        simp [hessian_palmEnergy ha0 ha1 hN1 (hK_open n hy), Matrix.smul_mulVec])).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_mem_convexGibbsMeasure (K n)
      (hK_cpt n).isClosed.measurableSet V).mono fun y hy ↦ ?_)
    have hconn := isConnected_of_isPositiveConductance hN1
      (isPositiveConductance_palmNetwork ha0 ha1 hN1 (hK_open n hy))
    have hmul : H y * (β⁻¹ • (groundedLaplacian (palmNetwork a N y))⁻¹) = 1 := by
      dsimp [H]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ.ne',
        one_smul, groundedLaplacian_mul_inv hN hconn]
    dsimp only; rw [Matrix.inv_eq_right_inv hmul, Matrix.smul_apply, smul_eq_mul, hi_eq,
      effectiveResistance_eq_groundedInv hN hconn k]

private lemma integral_extendGrounded_eq_of_gaps {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure (Fin (N - 1) → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, y ∈ closure (anchoredChamber N))
    (hgap : ∀ m : Fin N, ∫ y, cyclicGap N y m ∂μ = 1) (i : Fin N) :
    ∫ y, extendGrounded (N := N) y i ∂μ = (i.1 : ℝ) := by
  have heq y : extendGrounded (N := N) y i = cyclicArcSum N y ⟨0, hN⟩ i.1 := by
    rw [cyclicArcSum_eq y _ i.2.le, show (⟨(0 + i.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = i from
      Fin.ext (by simp [Nat.mod_eq_of_lt i.2]), extendGrounded_zero hN, sub_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [i.2]) h), add_zero]
  simp_rw [heq, cyclicArcSum_def]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_of_compact_closure_supp hN hsupp
    (continuous_cyclicGap N _)]; simp [hgap]

/-- Expected particle position `E_u[Y_i] = i` under `truncatedPalmLaw a β N u`. -/
theorem integral_extendGrounded_truncatedPalmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ}
    (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (i : Fin N) :
    ∫ y, extendGrounded (N := N) y i ∂(truncatedPalmLaw a β N u) = (i.1 : ℝ) :=
  have := isProbabilityMeasure_truncatedPalmLaw ha0 β hN hu0 hu1
  integral_extendGrounded_eq_of_gaps hN ((ae_mem_truncatedChamber_truncatedPalmLaw a β u).mono
    fun _ h ↦ truncatedChamber_subset_closure hN hu0 h)
    (integral_cyclicGap_truncatedPalmLaw ha0 β hN hu0 hu1) i

/-- Expected particle position `E[Y_i] = i` under `palmLaw a β N`. -/
theorem integral_extendGrounded_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) : ∫ y, extendGrounded (N := N) y i ∂(palmLaw a β N) = (i.1 : ℝ) :=
  have := isProbabilityMeasure_palmLaw ha0 β hN
  integral_extendGrounded_eq_of_gaps hN ((ae_mem_anchoredChamber_palmLaw a β hN).mono fun _ h ↦
    subset_closure h) (integral_cyclicGap_palmLaw ha0 β hN) i

/-- Uniform finite-volume variance bound `Var(Y_i) ≤ constC a / β` under `palmLaw a β N`. -/
theorem variance_extendGrounded_palmLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    variance (fun y ↦ extendGrounded (N := N) y i) (palmLaw a β N) ≤ constC a / β := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_palmLaw ha0 β hN1
  let u (n : ℕ) : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
  have hu0 n : 0 < u n := by positivity
  have hu1 n : u n < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
  have hmem_ind y : ∀ᶠ n in atTop, (y ∈ truncatedChamber N (u n) ↔ y ∈ anchoredChamber N) := by
    by_cases hy : y ∈ anchoredChamber N
    · obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_min_image
        (fun j : Fin N ↦ cyclicGap N y j) ⟨⟨0, hN1⟩, Finset.mem_univ _⟩
      exact ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 2)) : Tendsto u atTop (𝓝 0)).eventually (Iic_mem_nhds
        ((mem_anchoredChamber_iff_cyclicGap_pos hN1).mp hy j₀))).mono fun n hn ↦
          iff_of_true (mem_truncatedChamber.mpr fun j ↦ le_trans hn (hj₀ j (Finset.mem_univ j))) hy
    · exact Eventually.of_forall fun n ↦
        iff_of_false (fun h ↦ hy (truncatedChamber_subset_anchoredChamber hN1 (hu0 n) h)) hy
  exact le_of_tendsto (tendsto_variance_of_gibbs hN1
    (fun n ↦ isProbabilityMeasure_truncatedPalmLaw ha0 β hN1 (hu0 n).le (hu1 n))
    (fun n ↦ (ae_mem_truncatedChamber_truncatedPalmLaw a β (u n)).mono fun _ h ↦
      truncatedChamber_subset_closure hN1 (hu0 n).le h)
    ((ae_mem_anchoredChamber_palmLaw a β hN1).mono fun _ h ↦ subset_closure h)
    (fun {g} hg ↦ tendsto_gibbs_integral_of_palm ha0 β (isCompact_closure_anchoredChamber hN1)
      (fun n ↦ measurableSet_truncatedChamber N (u n)) (measurableSet_anchoredChamber hN1)
      (fun n ↦ truncatedChamber_subset_closure hN1 (hu0 n).le)
      (palmPartitionFn_def a β N ▸ palmPartitionFn_pos ha0 β hN1) (ae_of_all _ hmem_ind)
      (fun n h ↦ by rw [integral_truncatedPalmLaw ha0 β hN1 (hu0 n).le (hu1 n),
        truncatedPalmPartitionFn_def])
      (fun h ↦ by rw [integral_palmLaw ha0 β hN1, palmPartitionFn_def]) hg.continuousOn)
    (continuous_extendGrounded_coord N i)) (Eventually.of_forall fun n ↦
      variance_extendGrounded_truncatedPalmLaw_le ha0 ha1 hβ hN (hu0 n) (hu1 n) i)

/-- Quadratic displacement bound `E[(Y_i - i)^2] ≤ constC a / β` under `palmLaw a β N`. -/
theorem integral_sq_extendGrounded_sub_palmLaw_le {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∫ y, (extendGrounded (N := N) y i - (i.1 : ℝ)) ^ 2 ∂(palmLaw a β N) ≤ constC a / β := by
  have hvar := variance_extendGrounded_palmLaw_le ha0 ha1 hβ hN i
  rwa [variance_eq_integral (continuous_extendGrounded_coord N i).aemeasurable,
    integral_extendGrounded_palmLaw ha0 β (by omega : 1 ≤ N) i] at hvar

private lemma palmLaw_disp_tail_and_mgf {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : (∀ t : ℝ, 0 ≤ t → (palmLaw a β N).real
      {y : Fin (N - 1) → ℝ | t < |extendGrounded (N := N) y i - (i.1 : ℝ)|} ≤
        2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β))) ∧
      Integrable (fun y : Fin (N - 1) → ℝ ↦ Real.exp (expTailRate *
        |extendGrounded (N := N) y i - (i.1 : ℝ)| / (2 * Real.sqrt (constC a / β))))
        (palmLaw a β N) ∧
      ∫ y : Fin (N - 1) → ℝ, Real.exp (expTailRate * |extendGrounded (N := N) y i - (i.1 : ℝ)| /
        (2 * Real.sqrt (constC a / β))) ∂(palmLaw a β N) ≤ 3 := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_palmLaw ha0 β hN1
  let σ := Real.sqrt (constC a / β)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos (constC_pos ha0 ha1) hβ)
  by_cases hi0 : i.1 = 0
  · have hz y : extendGrounded (N := N) y i - (i.1 : ℝ) = 0 := by
      rw [extendGrounded_of_val_eq_zero y hi0, hi0, Nat.cast_zero, sub_zero]
    refine ⟨fun t ht ↦ ?_, by simp only [hz]; exact integrable_const _, by simp only [hz]; norm_num⟩
    rw [show {y : Fin (N - 1) → ℝ | t < |extendGrounded y i - (i.1 : ℝ)|} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun y ↦ by simp [hz y, ht], measureReal_empty]; positivity
  · let k : Fin (N - 1) := ⟨i.1 - 1, by omega⟩; let w : Fin (N - 1) → ℝ := Pi.single k 1
    let f (y : Fin (N - 1) → ℝ) := extendGrounded (N := N) y i - (i.1 : ℝ)
    have hf_cont : Continuous f := (continuous_extendGrounded_coord N i).sub continuous_const
    have hsupp := (ae_mem_anchoredChamber_palmLaw a β hN1).mono fun _ h ↦ subset_closure h
    have hmean : ∫ x, x ∂((palmLaw a β N).map f) = 0 := by
      change ∫ x, id x ∂((palmLaw a β N).map f) = 0
      rw [integral_map hf_cont.measurable.aemeasurable aestronglyMeasurable_id]
      simp [f, integral_sub (integrable_of_compact_closure_supp hN1 hsupp
        (continuous_extendGrounded_coord N i)) (integrable_const _),
        integral_extendGrounded_palmLaw ha0 β hN1 i]
    have hvar : ∫ x, x ^ 2 ∂((palmLaw a β N).map f) ≤ σ ^ 2 := by
      rw [integral_map hf_cont.measurable.aemeasurable (by fun_prop),
        Real.sq_sqrt (div_pos (constC_pos ha0 ha1) hβ).le]
      exact integral_sq_extendGrounded_sub_palmLaw_le ha0 ha1 hβ hN i
    obtain ⟨htail, hmgf_int, hmgf_le⟩ := logConcave_exp_tail_and_mgf
      ((funext fun y ↦ by simp [f, extendGrounded_of_val_ne_zero y hi0, w, Pi.single_apply, k,
        sub_eq_add_neg] : f = fun y ↦ (∑ j, w j * y j) + (-(i.1 : ℝ))) ▸
          isLogConcaveMeasure_palmLaw_map_affine ha0 ha1 hβ.le hN1
            (fun h0 ↦ by have := congrArg (· k) h0; simp [w] at this) _)
      ((integrable_map_measure aestronglyMeasurable_id hf_cont.measurable.aemeasurable).mpr
        (integrable_of_compact_closure_supp hN1 hsupp hf_cont)) hmean
      ((integrable_map_measure (by fun_prop) hf_cont.measurable.aemeasurable).mpr
        (integrable_of_compact_closure_supp hN1 hsupp (hf_cont.pow 2))) hσ hvar
    refine ⟨fun t ht ↦ ?_, (integrable_map_measure (by fun_prop)
      hf_cont.measurable.aemeasurable).mp hmgf_int,
      by rwa [integral_map hf_cont.measurable.aemeasurable (by fun_prop)] at hmgf_le⟩
    have hev := htail t ht
    rw [measureReal_def, Measure.map_apply hf_cont.measurable
      (measurableSet_lt measurable_const continuous_abs.measurable)] at hev
    simpa only [measureReal_def, Set.preimage_ofPred_eq, f] using hev

/-- Exponential displacement tail bound `\Prob(|Y_i - i| > t) ≤ 2 e^{-κ t / σ}` under
`palmLaw a β N`. -/
theorem prob_abs_extendGrounded_sub_gt_le_palmLaw {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (palmLaw a β N).real {y : Fin (N - 1) → ℝ | t < |extendGrounded (N := N) y i - (i.1 : ℝ)|} ≤
      2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β)) :=
  (palmLaw_disp_tail_and_mgf ha0 ha1 hβ hN i).1 t ht

/-- Exponential displacement MGF bound `E[e^{κ |Y_i - i| / (2 σ)}] ≤ 3` under `palmLaw a β N`. -/
theorem integral_exp_abs_extendGrounded_sub_le_palmLaw {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    Integrable (fun y : Fin (N - 1) → ℝ ↦
      Real.exp (expTailRate * |extendGrounded (N := N) y i - (i.1 : ℝ)| /
        (2 * Real.sqrt (constC a / β)))) (palmLaw a β N) ∧
    ∫ y : Fin (N - 1) → ℝ, Real.exp
      (expTailRate * |extendGrounded (N := N) y i - (i.1 : ℝ)| /
        (2 * Real.sqrt (constC a / β))) ∂(palmLaw a β N) ≤ 3 :=
  (palmLaw_disp_tail_and_mgf ha0 ha1 hβ hN i).2

end Papers.arxiv_2609_28503
