module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_22066.JetSpaces
public import Papers.arxiv_2609_22066.NonlocalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Generalized Functional Derivative and Variational Identities

Formalizes the generalized functional derivative, its space-time bridge to
`generalizedEulerLagrange`, Riesz first-variation formula, total spatial derivative invariance, and
parity-antisymmetric vanishing from Section 2 (Part II) and Section 3 (line 373) of Pazarci,
Ghazanfari, and Gahramanov (`arXiv:2609.22066v1`).

## Main declarations

* `Papers.arxiv_2609_22066.spatialPartialLoc`, `Papers.arxiv_2609_22066.spatialPartialRefl`,
  `Papers.arxiv_2609_22066.fderiv_spatialJetPair_apply`: spatial jet partial derivatives.
* `Papers.arxiv_2609_22066.genFuncDerivNonAut`, `Papers.arxiv_2609_22066.genFuncDeriv`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrange_timeIndep_eq_genFuncDeriv`,
  `Papers.arxiv_2609_22066.hasDerivAt_spatialIntegralDiffNonAut`,
  `Papers.arxiv_2609_22066.genFuncDeriv_eq_of_sub_eq_deriv`,
  `Papers.arxiv_2609_22066.genFuncDeriv_eq_zero_of_parity_antisymm`: generalized functional
  derivatives, Riesz first variation, total derivative invariance, and parity vanishing.

## Source correspondence

Section 2 (Part II, lines 167–176) and Section 3 (line 373) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2609_22066

/-! ### Spatial Partial Derivatives and Fréchet Expansion -/

/-- Local partial derivative `∂F / ∂φ^α_{kx}(x)` on `SpatialJet N n × SpatialJet N n → ℝ`. -/
def spatialPartialLoc {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (p : SpatialJet N n × SpatialJet N n) (α : Fin N) (k : Fin (n + 1)) : ℝ :=
  fderiv ℝ F p (Pi.single α (Pi.single k 1), 0)

/-- Reflected partial derivative `∂F / ∂φ^α_{kx}(-x)` on `SpatialJet N n × SpatialJet N n → ℝ`. -/
def spatialPartialRefl {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (p : SpatialJet N n × SpatialJet N n) (α : Fin N) (k : Fin (n + 1)) : ℝ :=
  fderiv ℝ F p (0, Pi.single α (Pi.single k 1))

theorem spatialPartialLoc_def {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (p : SpatialJet N n × SpatialJet N n) (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialLoc F p α k = fderiv ℝ F p (Pi.single α (Pi.single k 1), 0) := (rfl)
theorem spatialPartialRefl_def {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (p : SpatialJet N n × SpatialJet N n) (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialRefl F p α k = fderiv ℝ F p (0, Pi.single α (Pi.single k 1)) := (rfl)

@[simp] theorem spatialPartialLoc_zero {N n : ℕ} (p : SpatialJet N n × SpatialJet N n)
    (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialLoc (0 : SpatialJet N n × SpatialJet N n → ℝ) p α k = 0 := by
  simp [spatialPartialLoc_def]
@[simp] theorem spatialPartialRefl_zero {N n : ℕ} (p : SpatialJet N n × SpatialJet N n)
    (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialRefl (0 : SpatialJet N n × SpatialJet N n → ℝ) p α k = 0 := by
  simp [spatialPartialRefl_def]

theorem spatialPartialLoc_eq_of_hasFDerivAt {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    {f : SpatialJet N n × SpatialJet N n →L[ℝ] ℝ} {p : SpatialJet N n × SpatialJet N n}
    (h : HasFDerivAt F f p) (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialLoc F p α k = f (Pi.single α (Pi.single k 1), 0) := by
  rw [spatialPartialLoc_def, h.fderiv]
theorem spatialPartialRefl_eq_of_hasFDerivAt {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    {f : SpatialJet N n × SpatialJet N n →L[ℝ] ℝ} {p : SpatialJet N n × SpatialJet N n}
    (h : HasFDerivAt F f p) (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialRefl F p α k = f (0, Pi.single α (Pi.single k 1)) := by
  rw [spatialPartialRefl_def, h.fderiv]

private lemma fderiv_snd_eq_zero_of_local {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : E₁ × E₂ → ℝ}
    (hloc : ∀ p₁ p₂, F (p₁, p₂) = F (p₁, 0)) {p : E₁ × E₂} (hd : DifferentiableAt ℝ F p)
    (w : E₂) :
    fderiv ℝ F p (0, w) = 0 := by
  have hg : HasFDerivAt (fun q : E₂ ↦ (p.1, q)) (ContinuousLinearMap.inr ℝ E₁ E₂) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp := hd.hasFDerivAt.comp p.2 hg
  have hconst : (F ∘ fun q : E₂ ↦ (p.1, q)) = fun _ ↦ F (p.1, 0) := funext fun q ↦ hloc p.1 q
  rw [hconst] at hcomp
  exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (F (p.1, 0)) p.2)) w

theorem spatialPartialRefl_eq_zero_of_local {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hloc : ∀ p₁ p₂ : SpatialJet N n, F (p₁, p₂) = F (p₁, 0))
    {p : SpatialJet N n × SpatialJet N n} (hd : DifferentiableAt ℝ F p)
    (α : Fin N) (k : Fin (n + 1)) :
    spatialPartialRefl F p α k = 0 :=
  fderiv_snd_eq_zero_of_local hloc hd (Pi.single α (Pi.single k 1))

private lemma spatialJet_basis_decomp {N n : ℕ} (w : SpatialJet N n) :
    w = ∑ α : Fin N, ∑ k : Fin (n + 1), w α k • Pi.single α (Pi.single k (1 : ℝ)) := by
  classical
  ext β j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single β (fun α hα ↦ by simp [Pi.single_eq_of_ne hα.symm])]
  simp only [Pi.single_eq_same]
  rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [Pi.single_eq_of_ne hk.symm]),
    Pi.single_eq_same, mul_one]

/-- Coordinate expansion of `fderiv ℝ F p (v₁, v₂)` on spatial jet pairs. -/
theorem fderiv_spatialJetPair_apply {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (p : SpatialJet N n × SpatialJet N n) (v₁ v₂ : SpatialJet N n) :
    fderiv ℝ F p (v₁, v₂) =
      (∑ α : Fin N, ∑ k : Fin (n + 1), spatialPartialLoc F p α k * v₁ α k) +
      (∑ α : Fin N, ∑ k : Fin (n + 1), spatialPartialRefl F p α k * v₂ α k) := by
  let inl := ContinuousLinearMap.inl ℝ (SpatialJet N n) (SpatialJet N n)
  let inr := ContinuousLinearMap.inr ℝ (SpatialJet N n) (SpatialJet N n)
  have hsplit : (v₁, v₂) = inl v₁ + inr v₂ := by ext <;> simp [inl, inr]
  rw [hsplit]; conv_lhs => rw [spatialJet_basis_decomp v₁, spatialJet_basis_decomp v₂]
  simp only [map_add, map_sum, map_smul, inl, inr, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul, mul_comm,
    spatialPartialLoc_def, spatialPartialRefl_def]

/-! ### Generalized Functional Derivative -/

/-- Local part of the non-autonomous generalized functional derivative. -/
def genFuncDerivNonAutLocal {N n : ℕ} (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
    iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x

/-- Reflected part of the non-autonomous generalized functional derivative (before `x ↦ -x`). -/
def genFuncDerivNonAutReflected {N n : ℕ} (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  ∑ k : Fin (n + 1),
    iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) x

/-- Non-autonomous generalized functional derivative `δF[φ]/δφ^α(x)`. -/
def genFuncDerivNonAut {N n : ℕ} (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivNonAutLocal F φ x α + genFuncDerivNonAutReflected F φ (-x) α

/-- Local part of the autonomous generalized functional derivative. -/
def genFuncDerivLocal {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivNonAutLocal (fun _ ↦ F) φ x α

/-- Reflected part of the autonomous generalized functional derivative (before `x ↦ -x`). -/
def genFuncDerivReflected {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivNonAutReflected (fun _ ↦ F) φ x α

/-- Autonomous generalized functional derivative `δF[φ]/δφ^α(x)`. -/
def genFuncDeriv {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivLocal F φ x α + genFuncDerivReflected F φ (-x) α

theorem genFuncDerivNonAutLocal_def {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAutLocal F φ x α =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x := (rfl)
theorem genFuncDerivNonAutReflected_def {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAutReflected F φ x α =
      ∑ k : Fin (n + 1),
        iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) x := (rfl)
theorem genFuncDerivNonAut_def {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut F φ x α =
      genFuncDerivNonAutLocal F φ x α + genFuncDerivNonAutReflected F φ (-x) α := (rfl)
theorem genFuncDerivLocal_def {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivLocal F φ x α =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc F (spatialJetPair N n φ y) α k) x := (rfl)
theorem genFuncDerivReflected_def {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivReflected F φ x α =
      ∑ k : Fin (n + 1),
        iteratedDeriv k (fun y ↦ spatialPartialRefl F (spatialJetPair N n φ y) α k) x := (rfl)
theorem genFuncDeriv_def {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv F φ x α = genFuncDerivLocal F φ x α + genFuncDerivReflected F φ (-x) α := (rfl)
theorem genFuncDeriv_eq_nonAut {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv F φ x α = genFuncDerivNonAut (fun _ ↦ F) φ x α := (rfl)

@[simp] theorem genFuncDerivNonAut_zero {N n : ℕ} (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut (0 : ℝ → SpatialJet N n × SpatialJet N n → ℝ) φ x α = 0 := by
  simp [genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def, genFuncDerivNonAutReflected_def]
@[simp] theorem genFuncDeriv_zero {N n : ℕ} (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (0 : SpatialJet N n × SpatialJet N n → ℝ) φ x α = 0 := by
  simp [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def]

theorem genFuncDeriv_const {N n : ℕ} (c : ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (fun _ : SpatialJet N n × SpatialJet N n ↦ c) φ x α = 0 := by
  have h1 : ∀ (p : SpatialJet N n × SpatialJet N n) (β : Fin N) (k : Fin (n + 1)),
      spatialPartialLoc (fun _ ↦ c) p β k = 0 := fun _ _ _ ↦ by simp [spatialPartialLoc_def]
  have h2 : ∀ (p : SpatialJet N n × SpatialJet N n) (β : Fin N) (k : Fin (n + 1)),
      spatialPartialRefl (fun _ ↦ c) p β k = 0 := fun _ _ _ ↦ by simp [spatialPartialRefl_def]
  simp [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def, h1, h2]

/-- Space-time bridge: when `L` is independent of time velocities, `generalizedEulerLagrange`
coincides with `genFuncDeriv`. -/
theorem generalizedEulerLagrange_timeIndep_eq_genFuncDeriv {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ} {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hL : ∀ p₁ p₂ : FieldJet N n, L (p₁, p₂) = F (p₁.2, p₂.2)) (hF : Differentiable ℝ F)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    generalizedEulerLagrange L u x t α = genFuncDeriv F (fun y ↦ u y t) x α := by
  let P : (FieldJet N n × FieldJet N n) →L[ℝ] (SpatialJet N n × SpatialJet N n) :=
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (SpatialJet N n)).prodMap
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (SpatialJet N n))
  have hLP : L = F ∘ P := funext fun p ↦ hL p.1 p.2
  have hpart : ∀ p : FieldJet N n × FieldJet N n,
      (∀ β, partialVelLoc L p β = 0) ∧ (∀ β, partialVelRefl L p β = 0) ∧
      (∀ β k, partialJetLoc L p β k = spatialPartialLoc F (p.1.2, p.2.2) β k) ∧
      (∀ β k, partialJetRefl L p β k = spatialPartialRefl F (p.1.2, p.2.2) β k) := by
    intro p
    have hfd : HasFDerivAt L ((fderiv ℝ F (p.1.2, p.2.2)).comp P) p := by
      rw [hLP]; exact (hF (p.1.2, p.2.2)).hasFDerivAt.comp p P.hasFDerivAt
    refine ⟨fun β ↦ ?_, fun β ↦ ?_, fun β k ↦ ?_, fun β k ↦ ?_⟩
    · rw [partialVelLoc_eq_of_hasFDerivAt hfd β]; exact (fderiv ℝ F (p.1.2, p.2.2)).map_zero
    · rw [partialVelRefl_eq_of_hasFDerivAt hfd β]; exact (fderiv ℝ F (p.1.2, p.2.2)).map_zero
    · rw [partialJetLoc_eq_of_hasFDerivAt hfd β k, spatialPartialLoc_def]; rfl
    · rw [partialJetRefl_eq_of_hasFDerivAt hfd β k, spatialPartialRefl_def]; rfl
  have hjet : ∀ y : ℝ, ((spaceTimeJetPair N n u y t).1.2, (spaceTimeJetPair N n u y t).2.2) =
      spatialJetPair N n (fun z ↦ u z t) y := fun y ↦ by
    rw [spaceTimeJetPair_fst, spaceTimeJetPair_snd, spaceTimeJet_snd_eq_spatialJet,
      spaceTimeJet_snd_eq_spatialJet, ← spatialJetPair_def]
  simp only [generalizedEulerLagrange_def, eulerLagrangeLocal_def, eulerLagrangeReflected_def,
    genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def]
  simp_rw [(hpart _).1, (hpart _).2.1, (hpart _).2.2.1, (hpart _).2.2.2, hjet,
    deriv_const, sub_zero]

/-- Reduction of `genFuncDeriv` to `genFuncDerivLocal` when `F` depends only on local jets. -/
theorem genFuncDeriv_of_local {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hloc : ∀ p₁ p₂ : SpatialJet N n, F (p₁, p₂) = F (p₁, 0)) (hF : Differentiable ℝ F)
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv F φ x α = genFuncDerivLocal F φ x α := by
  have hrefl : genFuncDerivReflected F φ (-x) α = 0 := by
    simp [genFuncDerivReflected_def, spatialPartialRefl_eq_zero_of_local hloc (hF _)]
  rw [genFuncDeriv_def, hrefl, add_zero]

private lemma fderiv_uncurry_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : E₁ → E₂ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (y : E₁) (p v : E₂) :
    fderiv ℝ (F y) p v = fderiv ℝ (Function.uncurry F) (y, p) (0, v) := by
  have hinr : HasFDerivAt (fun q : E₂ ↦ (y, q)) (ContinuousLinearMap.inr ℝ E₁ E₂) p :=
    (hasFDerivAt_const y p).prodMk (hasFDerivAt_id p)
  have hcomp := (((hF.differentiable one_ne_zero (y, p)).hasFDerivAt).comp p hinr).fderiv
  change fderiv ℝ (F y) p = _ at hcomp; rw [hcomp]; rfl

private lemma contDiff_spatialPartial_slice {N n : ℕ}
    {F : ℝ → SpatialJet N n × SpatialJet N n → ℝ}
    (hF : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F))
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ)
    (v : SpatialJet N n × SpatialJet N n) :
    ContDiff ℝ n (fun y : ℝ ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) := by
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (le_max_left _ _)
  have heq : (fun y : ℝ ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) =
      fun y : ℝ ↦ fderiv ℝ (Function.uncurry F) (y, spatialJetPair N n φ y) (0, v) :=
    funext fun y ↦ fderiv_uncurry_snd hF1 y (spatialJetPair N n φ y) v
  rw [heq]
  have hFn : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry F) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hF1
    · exact hF.of_le (le_max_of_le_right le_rfl)
  have hφn : ContDiff ℝ ((n : WithTop ℕ∞) + n) φ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hφ.of_le zero_le_one
    · exact hφ.of_le (le_max_of_le_right (by exact_mod_cast (by omega : n + n ≤ 2 * n)))
  exact ((hFn.fderiv_right le_rfl).comp
    (contDiff_id.prodMk (contDiff_spatialJetPair hφn))).clm_apply contDiff_const

private lemma contDiffAt_spatialPartial_k {N n : ℕ}
    {F : ℝ → SpatialJet N n × SpatialJet N n → ℝ}
    (hF : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F))
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ)
    (v : SpatialJet N n × SpatialJet N n) (k : Fin (n + 1)) (x : ℝ) :
    ContDiffAt ℝ k (fun y : ℝ ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) x :=
  ((contDiff_spatialPartial_slice hF hφ v).of_le
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))).contDiffAt

private lemma genFuncDerivNonAut_linear_comb {M n : ℕ}
    (F G₁ G₂ : ℝ → SpatialJet M n × SpatialJet M n → ℝ) (c₁ c₂ : ℝ)
    (ψ : ℝ → Fin M → ℝ) (x : ℝ) (γ : Fin M)
    (hloc : ∀ (k : Fin (n + 1)) (z : ℝ),
      iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair M n ψ y) γ k) z =
        c₁ * iteratedDeriv k (fun y ↦ spatialPartialLoc (G₁ y) (spatialJetPair M n ψ y) γ k) z +
        c₂ * iteratedDeriv k (fun y ↦ spatialPartialLoc (G₂ y) (spatialJetPair M n ψ y) γ k) z)
    (hrefl : ∀ (k : Fin (n + 1)) (z : ℝ),
      iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair M n ψ y) γ k) z =
        c₁ * iteratedDeriv k (fun y ↦ spatialPartialRefl (G₁ y) (spatialJetPair M n ψ y) γ k) z +
        c₂ * iteratedDeriv k (fun y ↦ spatialPartialRefl (G₂ y) (spatialJetPair M n ψ y) γ k) z) :
    genFuncDerivNonAut F ψ x γ =
      c₁ * genFuncDerivNonAut G₁ ψ x γ + c₂ * genFuncDerivNonAut G₂ ψ x γ := by
  simp only [genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
    genFuncDerivNonAutReflected_def, hloc _ x, hrefl _ (-x),
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem genFuncDerivNonAut_add {N n : ℕ}
    {F₁ F₂ : ℝ → SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F₁))
    (hF₂ : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F₂))
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut (F₁ + F₂) φ x α =
      genFuncDerivNonAut F₁ φ x α + genFuncDerivNonAut F₂ φ x α := by
  have hdiff : ∀ (G : ℝ → SpatialJet N n × SpatialJet N n → ℝ),
      ContDiff ℝ (max 1 (n + 1)) (Function.uncurry G) → ∀ y p, DifferentiableAt ℝ (G y) p :=
    fun G hG y p ↦ (((hG.of_le (le_max_left _ _)).differentiable one_ne_zero (y, p)).comp p
      ((differentiableAt_const y).prodMk differentiableAt_id))
  have hid : ∀ (v : SpatialJet N n × SpatialJet N n) (k : Fin (n + 1)) (z : ℝ),
      iteratedDeriv k (fun y ↦ fderiv ℝ ((F₁ + F₂) y) (spatialJetPair N n φ y) v) z =
        1 * iteratedDeriv k (fun y ↦ fderiv ℝ (F₁ y) (spatialJetPair N n φ y) v) z +
        1 * iteratedDeriv k (fun y ↦ fderiv ℝ (F₂ y) (spatialJetPair N n φ y) v) z := by
    intro v k z
    have hfun : (fun y ↦ fderiv ℝ ((F₁ + F₂) y) (spatialJetPair N n φ y) v) =
        fun y ↦ fderiv ℝ (F₁ y) (spatialJetPair N n φ y) v +
          fderiv ℝ (F₂ y) (spatialJetPair N n φ y) v := funext fun y ↦ by
      change fderiv ℝ (F₁ y + F₂ y) _ v = _
      rw [fderiv_add (hdiff F₁ hF₁ y _) (hdiff F₂ hF₂ y _)]; rfl
    rw [hfun, iteratedDeriv_fun_add
      (contDiffAt_spatialPartial_k hF₁ hφ v k z) (contDiffAt_spatialPartial_k hF₂ hφ v k z),
      one_mul, one_mul]
  simpa using genFuncDerivNonAut_linear_comb (F₁ + F₂) F₁ F₂ 1 1 φ x α
    (fun k z ↦ hid _ k z) (fun k z ↦ hid _ k z)

theorem genFuncDerivNonAut_const_smul {N n : ℕ} (c : ℝ)
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut (c • F) φ x α = c * genFuncDerivNonAut F φ x α := by
  have hid : ∀ (v : SpatialJet N n × SpatialJet N n) (k : Fin (n + 1)) (z : ℝ),
      iteratedDeriv k (fun y ↦ fderiv ℝ ((c • F) y) (spatialJetPair N n φ y) v) z =
        c * iteratedDeriv k (fun y ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) z +
        0 * iteratedDeriv k (fun y ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) z := by
    intro v k z
    have hfun : (fun y ↦ fderiv ℝ ((c • F) y) (spatialJetPair N n φ y) v) =
        fun y ↦ c * fderiv ℝ (F y) (spatialJetPair N n φ y) v := funext fun y ↦ by
      change fderiv ℝ (c • F y) (spatialJetPair N n φ y) v = _
      rw [fderiv_const_smul_field]
      simp [smul_eq_mul]
    rw [hfun]
    have hmul := iteratedDeriv_fun_const_smul_field c
      (fun y ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) (x := z) (n := k)
    simp only [smul_eq_mul] at hmul
    rw [hmul]; ring
  simpa using genFuncDerivNonAut_linear_comb (c • F) F F c 0 φ x α
    (fun k z ↦ hid _ k z) (fun k z ↦ hid _ k z)

theorem genFuncDerivNonAut_neg {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut (-F) φ x α = -genFuncDerivNonAut F φ x α := by
  simpa using genFuncDerivNonAut_const_smul (-1 : ℝ) F φ x α

theorem genFuncDerivNonAut_sub {N n : ℕ}
    {F₁ F₂ : ℝ → SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F₁))
    (hF₂ : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F₂))
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ) (x : ℝ) (α : Fin N) :
    genFuncDerivNonAut (F₁ - F₂) φ x α =
      genFuncDerivNonAut F₁ φ x α - genFuncDerivNonAut F₂ φ x α := by
  have hneg : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry (-F₂)) := hF₂.neg
  rw [sub_eq_add_neg, genFuncDerivNonAut_add hF₁ hneg hφ x α, genFuncDerivNonAut_neg,
    sub_eq_add_neg]

theorem genFuncDeriv_add {N n : ℕ}
    {F₁ F₂ : SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) F₁) (hF₂ : ContDiff ℝ (max 1 (n + 1)) F₂)
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (F₁ + F₂) φ x α = genFuncDeriv F₁ φ x α + genFuncDeriv F₂ φ x α :=
  genFuncDerivNonAut_add (hF₁.comp contDiff_snd) (hF₂.comp contDiff_snd) hφ x α
theorem genFuncDeriv_const_smul {N n : ℕ} (c : ℝ)
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (c • F) φ x α = c * genFuncDeriv F φ x α :=
  genFuncDerivNonAut_const_smul c (fun _ ↦ F) φ x α
theorem genFuncDeriv_neg {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (-F) φ x α = -genFuncDeriv F φ x α :=
  genFuncDerivNonAut_neg (fun _ ↦ F) φ x α
theorem genFuncDeriv_sub {N n : ℕ}
    {F₁ F₂ : SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) F₁) (hF₂ : ContDiff ℝ (max 1 (n + 1)) F₂)
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ) (x : ℝ) (α : Fin N) :
    genFuncDeriv (F₁ - F₂) φ x α = genFuncDeriv F₁ φ x α - genFuncDeriv F₂ φ x α :=
  genFuncDerivNonAut_sub (hF₁.comp contDiff_snd) (hF₂.comp contDiff_snd) hφ x α

/-! ### First Variation, Total Spatial Derivatives, and Parity-Antisymmetric Vanishing -/

/-- Relative spatial functional difference `∫ (F(x, j^n(φ + η)) - F(x, j^n φ)) dx`. -/
def spatialIntegralDiffNonAut {N n : ℕ} (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ)
    (φ η : ℝ → Fin N → ℝ) : ℝ :=
  ∫ x : ℝ, (F x (spatialJetPair N n (φ + η) x) - F x (spatialJetPair N n φ x))

/-- Autonomous relative spatial functional difference `∫ (F(j^n(φ + η)) - F(j^n φ)) dx`. -/
def spatialIntegralDiff {N n : ℕ} (F : SpatialJet N n × SpatialJet N n → ℝ)
    (φ η : ℝ → Fin N → ℝ) : ℝ :=
  ∫ x : ℝ, (F (spatialJetPair N n (φ + η) x) - F (spatialJetPair N n φ x))

theorem spatialIntegralDiffNonAut_def {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ η : ℝ → Fin N → ℝ) :
    spatialIntegralDiffNonAut F φ η =
      ∫ x : ℝ, (F x (spatialJetPair N n (φ + η) x) - F x (spatialJetPair N n φ x)) := (rfl)
theorem spatialIntegralDiff_def {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ η : ℝ → Fin N → ℝ) :
    spatialIntegralDiff F φ η =
      ∫ x : ℝ, (F (spatialJetPair N n (φ + η) x) - F (spatialJetPair N n φ x)) := (rfl)

@[simp] theorem spatialIntegralDiffNonAut_zero {N n : ℕ}
    (F : ℝ → SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) :
    spatialIntegralDiffNonAut F φ 0 = 0 := by simp [spatialIntegralDiffNonAut_def]
@[simp] theorem spatialIntegralDiff_zero {N n : ℕ}
    (F : SpatialJet N n × SpatialJet N n → ℝ) (φ : ℝ → Fin N → ℝ) :
    spatialIntegralDiff F φ 0 = 0 := by simp [spatialIntegralDiff_def]

private lemma n_add_one_le_max_two_mul (n : ℕ) :
    (n : WithTop ℕ∞) + 1 ≤ max 1 (2 * (n : WithTop ℕ∞)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_max_of_le_right (by exact_mod_cast (by omega : n + 1 ≤ 2 * n))

private lemma hasCompactSupport_of_vanish_Icc {f : ℝ → ℝ} {R : ℝ}
    (hvan : ∀ x : ℝ, x ∉ Set.Icc (-R) R → f x = 0) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f)
    (closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hvan x hnot)) isClosed_Icc)

private lemma hasCompactSupport_spatialJet_diff {N n : ℕ}
    {G : SpatialJet N n × SpatialJet N n → ℝ} (hG : ContDiff ℝ 1 G)
    {φ η : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (n + 1) φ) (hη : ContDiff ℝ (n + 1) η)
    (hηsupp : HasCompactSupport η) :
    HasCompactSupport (fun y : ℝ ↦ G (spatialJetPair N n (φ + η) y) - G (spatialJetPair N n φ y)) ∧
    Integrable (fun y : ℝ ↦ G (spatialJetPair N n (φ + η) y) - G (spatialJetPair N n φ y)) := by
  obtain ⟨R, _, hR⟩ := compactSupport_spatialJet_vanish (N := N) (n := n) hηsupp
  have hφ_n : ContDiff ℝ n φ := hφ.of_le le_self_add
  have hη_n : ContDiff ℝ n η := hη.of_le le_self_add
  have hsupp : HasCompactSupport (fun y : ℝ ↦
      G (spatialJetPair N n (φ + η) y) - G (spatialJetPair N n φ y)) :=
    hasCompactSupport_of_vanish_Icc fun y hnot ↦ by
      have hjet : spatialJetPair N n (φ + η) y = spatialJetPair N n φ y := by
        rw [spatialJetPair_add N n hφ_n hη_n,
          hR y (fun hm ↦ hnot (Ioc_subset_Icc_self hm)), add_zero]
      exact sub_eq_zero.mpr (congrArg G hjet)
  have hcont : Continuous (fun y : ℝ ↦
      G (spatialJetPair N n (φ + η) y) - G (spatialJetPair N n φ y)) :=
    (hG.continuous.comp (contDiff_spatialJetPair (hφ.add hη)).continuous).sub
      (hG.continuous.comp (contDiff_spatialJetPair hφ).continuous)
  exact ⟨hsupp, hcont.integrable_of_hasCompactSupport hsupp⟩

/-- First-variation Riesz representation for non-autonomous spatial functionals:
`d/dε |_{ε=0} ∫ F(x, j^n(φ + ε η)) dx = ∫ ∑_α (δF[φ]/δφ^α(x)) η^α(x) dx`. -/
theorem hasDerivAt_spatialIntegralDiffNonAut {N n : ℕ}
    {F : ℝ → SpatialJet N n × SpatialJet N n → ℝ}
    (hF : ContDiff ℝ (max 1 (n + 1)) (Function.uncurry F))
    {φ η : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ)
    (hη : ContDiff ℝ (n + 1) η) (hηsupp : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ ↦ spatialIntegralDiffNonAut F φ (ε • η))
      (∫ x : ℝ, ∑ α : Fin N, genFuncDerivNonAut F φ x α * η x α) 0 := by
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (le_max_left _ _)
  have hφ_n1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) φ := hφ.of_le (n_add_one_le_max_two_mul n)
  have hφ_n : ContDiff ℝ n φ := hφ_n1.of_le le_self_add
  have hη_n : ContDiff ℝ n η := hη.of_le le_self_add
  let Φ : ℝ × ℝ → ℝ := fun q ↦
    F q.2 (spatialJetPair N n φ q.2 + q.1 • spatialJetPair N n η q.2) -
      F q.2 (spatialJetPair N n φ q.2)
  have hΦ : ContDiff ℝ 1 Φ :=
    (hF1.comp (contDiff_snd.prodMk (((contDiff_spatialJetPair hφ_n1).comp contDiff_snd).add
      (contDiff_fst.smul ((contDiff_spatialJetPair hη).comp contDiff_snd))))).sub
      (hF1.comp (contDiff_snd.prodMk ((contDiff_spatialJetPair hφ_n1).comp contDiff_snd)))
  obtain ⟨R, _, hRvan⟩ := compactSupport_spatialJet_vanish (N := N) (n := n) hηsupp
  have hvan_icc : ∀ x : ℝ, x ∉ Set.Icc (-R) R → spatialJetPair N n η x = 0 :=
    fun x hx ↦ hRvan x fun hm ↦ hx (Ioc_subset_Icc_self hm)
  have hd_Φ : ∀ x : ℝ, fderiv ℝ Φ (0, x) (1, 0) =
      fderiv ℝ (F x) (spatialJetPair N n φ x) (spatialJetPair N n η x) := fun x ↦ by
    let p₀ := spatialJetPair N n φ x; let v₀ := spatialJetPair N n η x
    have h1 : HasDerivAt (fun ε : ℝ ↦ Φ (ε, x)) (fderiv ℝ Φ (0, x) (1, 0)) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
        (hΦ.differentiable one_ne_zero (0, x)).hasFDerivAt.comp_hasDerivAt 0
          (hasFDerivAt_prodMk_left (0 : ℝ) x).hasDerivAt
    have hline : HasDerivAt (fun ε : ℝ ↦ (x, p₀ + ε • v₀)) (0, v₀) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) x).hasFDerivAt.prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add p₀).hasFDerivAt).hasDerivAt
    have h2 : HasDerivAt (fun ε : ℝ ↦ Φ (ε, x))
        (fderiv ℝ (Function.uncurry F) (x, p₀) (0, v₀)) 0 := by
      simpa [Φ, p₀, v₀] using
        (((hF1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt 0 hline).sub_const
          (F x p₀)
    rw [h1.unique h2, fderiv_uncurry_snd hF1 x p₀ v₀]
  have hrel : (fun ε : ℝ ↦ spatialIntegralDiffNonAut F φ (ε • η)) =
      fun ε : ℝ ↦ ∫ x in (-R)..R, Φ (ε, x) := by
    ext ε; rw [spatialIntegralDiffNonAut_def, intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by simp [Φ, hRvan x hx])]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hεη : ContDiff ℝ n (ε • η) := hη_n.const_smul ε
    have hlin : spatialJetPair N n (φ + ε • η) x =
        spatialJetPair N n φ x + ε • spatialJetPair N n η x := by
      rw [spatialJetPair_add N n hφ_n hεη, spatialJetPair_const_smul]
    simp [Φ, hlin]
  rw [hrel]
  refine (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hΦ.contDiffOn
    (subset_univ _) (x₀ := 0) (a := -R) (b := R)).2.congr_deriv ?_
  simp_rw [hd_Φ]
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hRvan x hx]; simp)]
  have hη_supp_α : ∀ α : Fin N, HasCompactSupport (fun x : ℝ ↦ η x α) := fun α ↦
    hηsupp.mono fun x hx h0 ↦ hx (by simp [h0])
  have hη_cd_k : ∀ (α : Fin N) (k : Fin (n + 1)), ContDiff ℝ k (fun x : ℝ ↦ η x α) :=
    fun α k ↦ ((contDiff_pi.mp hη_n) α).of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  have hpart_cd : ∀ (v : SpatialJet N n × SpatialJet N n) (k : Fin (n + 1)),
      ContDiff ℝ k (fun y : ℝ ↦ fderiv ℝ (F y) (spatialJetPair N n φ y) v) := fun v k ↦
    (contDiff_spatialPartial_slice hF hφ v).of_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2))
  have hloc_int : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      spatialPartialLoc (F x) (spatialJetPair N n φ x) α k *
        iteratedDeriv k (fun y ↦ η y α) x) := fun α k ↦
    ((hpart_cd _ k).continuous.mul
      ((hη_cd_k α k).continuous_iteratedDeriv (m := k) le_rfl)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_Icc fun x hx ↦ by
        have h1 : iteratedDeriv k (fun y ↦ η y α) x = (spatialJetPair N n η x).1 α k := by
          rw [spatialJetPair_fst, spatialJet_apply, spatialIterDeriv_def]
        simp only [Pi.mul_apply]; rw [h1, hvan_icc x hx]; simp)
  have hrefl_int : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      spatialPartialRefl (F x) (spatialJetPair N n φ x) α k *
        iteratedDeriv k (fun y ↦ η y α) (-x)) := fun α k ↦
    ((hpart_cd _ k).continuous.mul
      (((hη_cd_k α k).continuous_iteratedDeriv (m := k) le_rfl).comp continuous_neg))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish_Icc fun x hx ↦ by
        have h2 : iteratedDeriv k (fun y ↦ η y α) (-x) = (spatialJetPair N n η x).2 α k := by
          rw [spatialJetPair_snd, spatialJet_apply, spatialIterDeriv_def]
        simp only [Pi.mul_apply]
        dsimp only [Function.comp_apply]
        rw [h2, hvan_icc x hx]; simp)
  have hloc_ibp : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      ((-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x) *
        η x α) := fun α k ↦
    ((continuous_const.mul ((hpart_cd _ k).continuous_iteratedDeriv (m := k) le_rfl)).mul
      (hη_cd_k α k).continuous).integrable_of_hasCompactSupport (hη_supp_α α).mul_left
  have hrefl_ibp : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) (-x) *
        η x α) := fun α k ↦
    ((((hpart_cd _ k).continuous_iteratedDeriv (m := k) le_rfl).comp continuous_neg).mul
      (hη_cd_k α k).continuous).integrable_of_hasCompactSupport (hη_supp_α α).mul_left
  have h_lhs_exp : ∀ x : ℝ,
      fderiv ℝ (F x) (spatialJetPair N n φ x) (spatialJetPair N n η x) =
        ∑ α : Fin N, ∑ k : Fin (n + 1),
          (spatialPartialLoc (F x) (spatialJetPair N n φ x) α k *
            iteratedDeriv k (fun y ↦ η y α) x +
           spatialPartialRefl (F x) (spatialJetPair N n φ x) α k *
            iteratedDeriv k (fun y ↦ η y α) (-x)) := fun x ↦ by
    rw [fderiv_spatialJetPair_apply, ← Finset.sum_add_distrib]
    simp only [spatialJetPair_fst, spatialJetPair_snd, spatialJet_apply, spatialIterDeriv_def]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_add_distrib.symm
  have h_rhs_exp : ∀ x : ℝ, (∑ α : Fin N, genFuncDerivNonAut F φ x α * η x α) =
      ∑ α : Fin N, ∑ k : Fin (n + 1),
        (((-1 : ℝ) ^ (k : ℕ) *
          iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x) *
          η x α +
         iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) (-x) *
          η x α) := fun x ↦
    Finset.sum_congr rfl fun α _ ↦ by
      simp only [genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def,
        genFuncDerivNonAutReflected_def, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have h_lhs_k_int : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      spatialPartialLoc (F x) (spatialJetPair N n φ x) α k * iteratedDeriv k (fun y ↦ η y α) x +
      spatialPartialRefl (F x) (spatialJetPair N n φ x) α k *
        iteratedDeriv k (fun y ↦ η y α) (-x)) :=
    fun α k ↦ (hloc_int α k).add (hrefl_int α k)
  have h_rhs_k_int : ∀ (α : Fin N) (k : Fin (n + 1)), Integrable (fun x : ℝ ↦
      ((-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x) *
        η x α +
      iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) (-x) *
        η x α) :=
    fun α k ↦ (hloc_ibp α k).add (hrefl_ibp α k)
  have h_lhs_α_int : ∀ α : Fin N, Integrable (fun x : ℝ ↦ ∑ k : Fin (n + 1),
      (spatialPartialLoc (F x) (spatialJetPair N n φ x) α k * iteratedDeriv k (fun y ↦ η y α) x +
      spatialPartialRefl (F x) (spatialJetPair N n φ x) α k *
        iteratedDeriv k (fun y ↦ η y α) (-x))) :=
    fun α ↦ integrable_finsetSum _ fun k _ ↦ h_lhs_k_int α k
  have h_rhs_α_int : ∀ α : Fin N, Integrable (fun x : ℝ ↦ ∑ k : Fin (n + 1),
      (((-1 : ℝ) ^ (k : ℕ) *
        iteratedDeriv k (fun y ↦ spatialPartialLoc (F y) (spatialJetPair N n φ y) α k) x) *
        η x α +
      iteratedDeriv k (fun y ↦ spatialPartialRefl (F y) (spatialJetPair N n φ y) α k) (-x) *
        η x α)) :=
    fun α ↦ integrable_finsetSum _ fun k _ ↦ h_rhs_k_int α k
  simp_rw [h_lhs_exp, h_rhs_exp]
  rw [integral_finsetSum _ (fun α _ ↦ h_lhs_α_int α),
      integral_finsetSum _ (fun α _ ↦ h_rhs_α_int α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ h_lhs_k_int α k),
      integral_finsetSum _ (fun k _ ↦ h_rhs_k_int α k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (hloc_int α k) (hrefl_int α k), integral_add (hloc_ibp α k) (hrefl_ibp α k)]
  simp only [spatialPartialLoc_def, spatialPartialRefl_def]
  rw [integral_mul_iteratedDeriv_eq_of_compactSupport (hpart_cd _ k) (hη_cd_k α k) (hη_supp_α α),
    integral_mul_iteratedDeriv_reflect_eq_of_compactSupport (hpart_cd _ k) (hη_cd_k α k)
      (hη_supp_α α),
    ← integral_const_mul,
    integral_mul_comp_neg_eq _ (fun y ↦ η y α)]
  congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem hasDerivAt_spatialIntegralDiff {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hF : ContDiff ℝ (max 1 (n + 1)) F)
    {φ η : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ)
    (hη : ContDiff ℝ (n + 1) η) (hηsupp : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ ↦ spatialIntegralDiff F φ (ε • η))
      (∫ x : ℝ, ∑ α : Fin N, genFuncDeriv F φ x α * η x α) 0 :=
  hasDerivAt_spatialIntegralDiffNonAut (hF.comp contDiff_snd) hφ hη hηsupp

theorem integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgsupp : HasCompactSupport g) :
    ∫ x : ℝ, deriv g x = 0 := by
  simpa using integral_mul_iteratedDeriv_eq_of_compactSupport (k := 1)
    (f := fun _ : ℝ ↦ (1 : ℝ)) (g := g) contDiff_const hg hgsupp

theorem genFuncDeriv_eq_of_integral_diff_eq {N n : ℕ}
    {F₁ F₂ : SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) F₁) (hF₂ : ContDiff ℝ (max 1 (n + 1)) F₂)
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max 1 (2 * n)) φ)
    (heq : ∀ η : ℝ → Fin N → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      spatialIntegralDiff F₁ φ η = spatialIntegralDiff F₂ φ η)
    (x : ℝ) (α₀ : Fin N) :
    genFuncDeriv F₁ φ x α₀ = genFuncDeriv F₂ φ x α₀ := by
  classical
  have hcont_gfd : ∀ (F : SpatialJet N n × SpatialJet N n → ℝ),
      ContDiff ℝ (max 1 (n + 1)) F → Continuous (fun y : ℝ ↦ genFuncDeriv F φ y α₀) := by
    intro F hF
    have hpart : ∀ (v : SpatialJet N n × SpatialJet N n) (k : Fin (n + 1)),
        ContDiff ℝ k (fun y : ℝ ↦ fderiv ℝ F (spatialJetPair N n φ y) v) := fun v k ↦
      ((contDiff_spatialPartial_slice (hF.comp contDiff_snd) hφ v).of_le
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)))
    rw [show (fun y : ℝ ↦ genFuncDeriv F φ y α₀) =
        (fun y ↦ ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
          iteratedDeriv k (fun z ↦ spatialPartialLoc F (spatialJetPair N n φ z) α₀ k) y) +
        (fun y ↦ ∑ k : Fin (n + 1),
          iteratedDeriv k (fun z ↦ spatialPartialRefl F (spatialJetPair N n φ z) α₀ k) (-y)) from
        rfl]
    refine Continuous.add (continuous_finsetSum _ fun k _ ↦ ?_)
      ((continuous_finsetSum _ fun k _ ↦ ?_).comp continuous_neg)
    · exact continuous_const.mul ((hpart _ k).continuous_iteratedDeriv (m := k) le_rfl)
    · exact (hpart _ k).continuous_iteratedDeriv (m := k) le_rfl
  suffices hzero : genFuncDeriv F₁ φ x α₀ - genFuncDeriv F₂ φ x α₀ = 0 from sub_eq_zero.mp hzero
  refine eq_zero_of_integral_contDiff_compactSupport_mul_eq_zero
    ((hcont_gfd F₁ hF₁).sub (hcont_gfd F₂ hF₂)) (fun ζ hζ hζsupp ↦ ?_) x
  let η : ℝ → Fin N → ℝ := fun y ↦ Pi.single α₀ (ζ y)
  have hη_cd : ContDiff ℝ ∞ η :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) α₀).contDiff.comp hζ
  have hη_supp : HasCompactSupport η :=
    hζsupp.mono fun y hy ↦ by
      simp only [Function.mem_support, η] at hy ⊢; exact fun h0 ↦ hy (by simp [h0])
  have hd1 := hasDerivAt_spatialIntegralDiff hF₁ hφ
    (hη_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hη_supp
  have hd2 := hasDerivAt_spatialIntegralDiff hF₂ hφ
    (hη_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hη_supp
  have hfun : (fun ε : ℝ ↦ spatialIntegralDiff F₁ φ (ε • η)) =
      fun ε : ℝ ↦ spatialIntegralDiff F₂ φ (ε • η) :=
    funext fun ε ↦ heq (ε • η) (hη_cd.const_smul ε) hη_supp.smul_left
  rw [hfun] at hd1
  have hint_eq := hd1.unique hd2
  have hsum : ∀ (F : SpatialJet N n × SpatialJet N n → ℝ) (y : ℝ),
      (∑ α : Fin N, genFuncDeriv F φ y α * η y α) = genFuncDeriv F φ y α₀ * ζ y := fun F y ↦ by
    simp [η, Pi.single_apply]
  simp_rw [hsum] at hint_eq
  have hint1 : Integrable (fun y : ℝ ↦ genFuncDeriv F₁ φ y α₀ * ζ y) :=
    ((hcont_gfd F₁ hF₁).mul hζ.continuous).integrable_of_hasCompactSupport hζsupp.mul_left
  have hint2 : Integrable (fun y : ℝ ↦ genFuncDeriv F₂ φ y α₀ * ζ y) :=
    ((hcont_gfd F₂ hF₂).mul hζ.continuous).integrable_of_hasCompactSupport hζsupp.mul_left
  have hsub_int := integral_sub hint1 hint2
  rw [hint_eq, sub_self] at hsub_int
  simpa only [← sub_mul, Pi.sub_apply] using hsub_int

/-- Total spatial derivative invariance: if two densities differ by `deriv` of a `C¹` jet-pair
function `B`, their generalized functional derivatives coincide. -/
theorem genFuncDeriv_eq_of_sub_eq_deriv {N n m : ℕ}
    {F₁ F₂ : SpatialJet N n × SpatialJet N n → ℝ}
    (hF₁ : ContDiff ℝ (max 1 (n + 1)) F₁) (hF₂ : ContDiff ℝ (max 1 (n + 1)) F₂)
    {B : SpatialJet N m × SpatialJet N m → ℝ} (hB : ContDiff ℝ 1 B)
    {φ : ℝ → Fin N → ℝ} (hφ : ContDiff ℝ (max (max 1 (2 * n)) (m + 1)) φ)
    (hsub : ∀ ψ : ℝ → Fin N → ℝ, ContDiff ℝ (max (max 1 (2 * n)) (m + 1)) ψ →
      ∀ y : ℝ, F₁ (spatialJetPair N n ψ y) - F₂ (spatialJetPair N n ψ y) =
        deriv (fun z ↦ B (spatialJetPair N m ψ z)) y)
    (x : ℝ) (α : Fin N) :
    genFuncDeriv F₁ φ x α = genFuncDeriv F₂ φ x α := by
  refine genFuncDeriv_eq_of_integral_diff_eq hF₁ hF₂ (hφ.of_le (le_max_left _ _))
    (fun η hη hηsupp ↦ ?_) x α
  have hη_top : ContDiff ℝ (max (max 1 (2 * n)) (m + 1)) η :=
    hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_m1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) φ := hφ.of_le (le_max_right _ _)
  have hη_m1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_n1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) φ :=
    (hφ.of_le (le_max_left _ _)).of_le (n_add_one_le_max_two_mul n)
  have hη_n1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  let b₁ : ℝ → ℝ := fun y ↦ B (spatialJetPair N m (φ + η) y)
  let b₀ : ℝ → ℝ := fun y ↦ B (spatialJetPair N m φ y)
  have hb₁ : ContDiff ℝ 1 b₁ := hB.comp (contDiff_spatialJetPair (hφ_m1.add hη_m1))
  have hb₀ : ContDiff ℝ 1 b₀ := hB.comp (contDiff_spatialJetPair hφ_m1)
  have hderiv_zero : ∫ y : ℝ, deriv (b₁ - b₀) y = 0 :=
    integral_deriv_eq_zero_of_hasCompactSupport (hb₁.sub hb₀)
      (hasCompactSupport_spatialJet_diff hB hφ_m1 hη_m1 hηsupp).1
  have hpt : (fun y : ℝ ↦ deriv (b₁ - b₀) y) =
      fun y : ℝ ↦ (F₁ (spatialJetPair N n (φ + η) y) - F₁ (spatialJetPair N n φ y)) -
        (F₂ (spatialJetPair N n (φ + η) y) - F₂ (spatialJetPair N n φ y)) := by
    ext y
    rw [deriv_sub (hb₁.differentiable one_ne_zero y) (hb₀.differentiable one_ne_zero y),
      ← hsub (φ + η) (hφ.add hη_top) y, ← hsub φ hφ y]
    ring
  rw [hpt, integral_sub
    (hasCompactSupport_spatialJet_diff (hF₁.of_le (le_max_left _ _)) hφ_n1 hη_n1 hηsupp).2
    (hasCompactSupport_spatialJet_diff (hF₂.of_le (le_max_left _ _)) hφ_n1 hη_n1 hηsupp).2]
    at hderiv_zero
  exact sub_eq_zero.mp hderiv_zero

/-- Parity-antisymmetric spatial densities integrate to zero over `ℝ` (line 373). -/
theorem integral_eq_zero_of_parity_antisymm {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hanti : ∀ p₁ p₂ : SpatialJet N n, F (p₂, p₁) = -F (p₁, p₂))
    (φ : ℝ → Fin N → ℝ) :
    ∫ x : ℝ, F (spatialJetPair N n φ x) = 0 := by
  refine integral_eq_zero_of_odd fun x ↦ ?_
  have hp : spatialJetPair N n φ (-x) = (spatialJet N n φ (-x), spatialJet N n φ x) := by
    ext α k <;> simp
  rw [hp, spatialJetPair_def, hanti]

/-- Parity-antisymmetric spatial densities have vanishing generalized functional derivatives. -/
theorem genFuncDeriv_eq_zero_of_parity_antisymm {N n : ℕ}
    {F : SpatialJet N n × SpatialJet N n → ℝ}
    (hanti : ∀ p₁ p₂ : SpatialJet N n, F (p₂, p₁) = -F (p₁, p₂))
    (φ : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDeriv F φ x α = 0 := by
  let swapE := ContinuousLinearEquiv.prodComm ℝ (SpatialJet N n) (SpatialJet N n)
  have hFe : F ∘ swapE = -F := funext fun p ↦ hanti p.1 p.2
  have hpart : ∀ (p₁ p₂ : SpatialJet N n) (k : Fin (n + 1)),
      spatialPartialRefl F (p₂, p₁) α k = -spatialPartialLoc F (p₁, p₂) α k := by
    intro p₁ p₂ k
    rw [spatialPartialRefl_def, spatialPartialLoc_def]
    have hcomp := DFunLike.congr_fun
      (swapE.comp_right_fderiv (f := F) (x := (p₁, p₂)))
      (Pi.single α (Pi.single k 1), 0)
    rw [hFe, fderiv_neg] at hcomp
    simpa [swapE] using hcomp.symm
  simp only [genFuncDeriv_def, genFuncDerivLocal_def, genFuncDerivReflected_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hfun : (fun y : ℝ ↦ spatialPartialRefl F (spatialJetPair N n φ y) α k) =
      fun y : ℝ ↦ -(spatialPartialLoc F (spatialJetPair N n φ (-y)) α k) :=
    funext fun y ↦ by
      have hp : spatialJetPair N n φ y = (spatialJet N n φ y, spatialJet N n φ (-y)) :=
        spatialJetPair_def N n φ y
      have hpn : spatialJetPair N n φ (-y) = (spatialJet N n φ (-y), spatialJet N n φ y) := by
        ext β j <;> simp
      rw [hp, hpn, hpart]
  rw [hfun, iteratedDeriv_fun_neg,
    iteratedDeriv_comp_neg k (fun y ↦ spatialPartialLoc F (spatialJetPair N n φ y) α k) (-x)]
  simp only [neg_neg, smul_eq_mul]; ring

end Papers.arxiv_2609_22066
