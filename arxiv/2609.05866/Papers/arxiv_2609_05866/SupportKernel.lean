module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2609_05866.CoherentJets

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Section 2: The Support–Kernel Layer (From Pure States to Mixed Constraint Information)

This module formalizes Section 2 (*The support--kernel layer: from pure states to mixed
constraint information*) of Trung Hoa Dinh, *Demailly's Conjecture in Quantum Language and Its
Solution* (`arXiv:2609.05866v2`), under standard Lean axioms:

1. **Local and global jet synthesis operators**: `JetDirectSum`, `localJetSynthesis`,
   `globalJetSynthesis` (`V_{d,m}`), `ExplicitJetDomain`, `localConstraintSynthesis`,
   `globalConstraintSynthesis`, `range_globalJetSynthesis`, and `range_globalConstraintSynthesis`.
2. **Positive constraint operator and dark subspace**: `constraintOp`
   (`H_{d,m} = V_{d,m} V_{d,m}†`), `explicitConstraintOp`, `constraintOp_eq_sum_adjoint`,
   `constraintOp_isPositive`, `inner_constraintOp_self`, `darkSubspace` (`ker H_{d,m}`),
   `darkSubspace_eq_orthogonal_range`, and `mem_darkSubspace_iff_mem_fatPointIdeal`.
3. **Support–kernel decomposition (Proposition 2.1)**: `constraintOp_ne_zero`,
   `trace_constraintOp_pos_of_ne_zero`, `constraintDensityOp` (`ρ_{d,m}`), and
   `prop_2_1_support_kernel_decomposition`.
4. **Dark-sector birth threshold**: `initialDegree_minimalSymbolicPow_eq_sInf_ker_ne_bot`,
   full-support below the threshold, and birth of the dark sector at `α(I^{(m)})`.
5. **Perturbative nulling along smooth curves**: `overlapAmplitude` and `perturbative_nulling`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial QuantumInformation
open scoped Asymptotics ComplexOrder InnerProductSpace Matrix Topology

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 0. Finite-Dimensionality and `PiLp` Direct-Sum Helpers -/

noncomputable scoped instance instModuleFiniteJetPiLp {ι : Type*} [Finite ι]
    (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, Module.Finite ℂ (E i)] :
    Module.Finite ℂ (PiLp 2 E) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (∀ i, E i)).symm

private noncomputable def piLpProj {ι : Type*} (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) :
    PiLp 2 E →ₗ[ℂ] E i :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℂ (∀ i, E i)).toLinearMap

private noncomputable def piLpInj {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i : ι) :
    E i →ₗ[ℂ] PiLp 2 E :=
  (WithLp.linearEquiv 2 ℂ (∀ i, E i)).symm.toLinearMap ∘ₗ LinearMap.single ℂ E i

private lemma piLpProj_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] (i : ι) :
    (piLpProj E i).adjoint = piLpInj E i := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro u Φ
  rw [PiLp.inner_apply]
  change (∑ j : ι, ⟪(Pi.single i u : ∀ j, E j) j, Φ j⟫_ℂ) = ⟪u, Φ i⟫_ℂ
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma piLpProj_comp_piLpInj {ι : Type*} [DecidableEq ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (i j : ι) :
    piLpProj E i ∘ₗ piLpInj E j =
      if h : i = j then h ▸ (LinearMap.id : E j →ₗ[ℂ] E j) else 0 := by
  by_cases h : i = j
  · subst h; simp only [↓reduceDIte]; ext u; simp [piLpProj, piLpInj]
  · simp only [h, ↓reduceDIte]; ext u; simp [piLpProj, piLpInj, h]

private lemma piLpSumMap_comp_adjoint_eq_sum {ι : Type*} [Fintype ι]
    (E : ι → Type*) (F : Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (f : ∀ i : ι, E i →ₗ[ℂ] F) :
    (∑ i : ι, f i ∘ₗ piLpProj E i) ∘ₗ (∑ i : ι, f i ∘ₗ piLpProj E i).adjoint =
      ∑ i : ι, f i ∘ₗ (f i).adjoint := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_sum, LinearMap.adjoint_comp, piLpProj_adjoint, LinearMap.comp_apply]
  rw [LinearMap.sum_apply, map_sum]; congr 1; rw [Finset.sum_eq_single i]
  · have h1 := LinearMap.congr_fun (piLpProj_comp_piLpInj E i i) ((f i).adjoint v)
    simpa [LinearMap.comp_apply] using h1
  · intro j _ hji
    have h1 := LinearMap.congr_fun (piLpProj_comp_piLpInj E i j) ((f j).adjoint v)
    simpa [LinearMap.comp_apply, hji.symm] using h1
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma polyState_sharpPoly_bosonicToPoly {n d : ℕ} (Φ : BosonicSector n d) :
    ∃ (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d),
      f = sharpPoly (bosonicToPoly n d Φ).1 ∧ polyState n d f hf = Φ := by
  let f := sharpPoly (bosonicToPoly n d Φ).1
  have hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d :=
    (mem_homogeneousSubmodule d f).mpr
      (isHomogeneous_sharpPoly ((mem_homogeneousSubmodule d _).mp (bosonicToPoly n d Φ).2))
  refine ⟨f, hf, rfl, ?_⟩
  apply (bosonicToPoly n d).injective; ext1; rw [bosonicToPoly_polyState]; simp [f]

private lemma range_smul_of_ne_zero {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {c : ℂ} (hc : c ≠ 0) (T : E →ₗ[ℂ] F) :
    LinearMap.range (c • T) = LinearMap.range T := by
  ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, (map_smul T c x).trans hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩

/-! ### 1. Local and Global Jet Synthesis Operators (`V_{i,d,m}`, `V_{d,m}`) -/

/-- Direct-sum Hilbert space `⊕_i ℋ_{min(m_i, d + 1) - 1}` serving as the uniform domain of
total-degree jet synthesis across all boson sectors `d : ℕ`. -/
abbrev JetDirectSum (n d : ℕ) {ι : Type*} (m : ι → ℕ) : Type _ :=
  PiLp 2 (fun i : ι ↦ BosonicSector n (min (m i) (d + 1) - 1))

/-- Local coherent jet synthesis operator `V_{i,d,m} : ℋ_{min(m_i, d + 1) - 1} →ₗ[ℂ] ℋ_d`. -/
noncomputable def localJetSynthesis (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (i : ι) :
    BosonicSector n (min (m i) (d + 1) - 1) →ₗ[ℂ] BosonicSector n d :=
  modeJetSynthesis n d (m i) (ψ i)

/-- Definitional expansion of `localJetSynthesis n d ψ m i`. -/
theorem localJetSynthesis_def (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (i : ι) :
    localJetSynthesis n d ψ m i = modeJetSynthesis n d (m i) (ψ i) := (rfl)

/-- Pointwise evaluation of `localJetSynthesis n d ψ m i`. -/
@[simp, grind =]
theorem localJetSynthesis_apply (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (i : ι) (x : BosonicSector n (min (m i) (d + 1) - 1)) :
    localJetSynthesis n d ψ m i x = modeJetSynthesis n d (m i) (ψ i) x := (rfl)

/-- Global coherent jet synthesis operator `V_{d,m} : ⊕_i ℋ_{min(m_i, d + 1) - 1} →ₗ[ℂ] ℋ_d`
summing `Φ ↦ ∑ i, V_{i,d,m}(Φ i)`. -/
noncomputable def globalJetSynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    JetDirectSum n d m →ₗ[ℂ] BosonicSector n d where
  toFun Φ := ∑ i : ι, localJetSynthesis n d ψ m i (Φ i)
  map_add' Φ₁ Φ₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c Φ := by simp [map_smul, Finset.smul_sum]

/-- Evaluation of `globalJetSynthesis n d ψ m` on `Φ`. -/
@[simp, grind =]
theorem globalJetSynthesis_apply (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (Φ : JetDirectSum n d m) :
    globalJetSynthesis n d ψ m Φ = ∑ i : ι, localJetSynthesis n d ψ m i (Φ i) := (rfl)

/-- Evaluating `globalJetSynthesis` on a single-summand vector recovers `localJetSynthesis`. -/
theorem globalJetSynthesis_single (n d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (i : ι)
    (u : BosonicSector n (min (m i) (d + 1) - 1)) :
    globalJetSynthesis n d ψ m (WithLp.toLp 2 (Pi.single i u)) =
      localJetSynthesis n d ψ m i u := by
  rw [globalJetSynthesis_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma globalJetSynthesis_eq_sum_comp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    globalJetSynthesis n d ψ m =
      ∑ i : ι, localJetSynthesis n d ψ m i ∘ₗ
        piLpProj (fun j : ι ↦ BosonicSector n (min (m j) (d + 1) - 1)) i := by
  ext Φ; simp [piLpProj]

/-- Explicit direct-sum domain `⊕_i ℋ_{m_i - 1}` for constraint synthesis when `m_i - 1 ≤ d`. -/
abbrev ExplicitJetDomain (n : ℕ) {ι : Type*} (m : ι → ℕ) : Type _ :=
  PiLp 2 (fun i : ι ↦ BosonicSector n (m i - 1))

/-- Local explicit-order constraint synthesis map `(a†(ψ_i))^{d - m_i + 1} : ℋ_{m_i - 1} →ₗ[ℂ] ℋ_d`
for `1 ≤ m_i` and `m_i - 1 ≤ d`. -/
noncomputable def localConstraintSynthesis (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) (i : ι) :
    BosonicSector n (m i - 1) →ₗ[ℂ] BosonicSector n d :=
  coherentJetMap n d (m i) (hm i) (hdm i) (ψ i)

/-- Definitional expansion of `localConstraintSynthesis n d ψ m hm hdm i`. -/
theorem localConstraintSynthesis_def (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) (i : ι) :
    localConstraintSynthesis n d ψ m hm hdm i =
      coherentJetMap n d (m i) (hm i) (hdm i) (ψ i) := (rfl)

/-- Pointwise evaluation of `localConstraintSynthesis n d ψ m hm hdm i`. -/
@[simp, grind =]
theorem localConstraintSynthesis_apply (n d : ℕ) {ι : Type*} (ψ : ι → OneParticleSpace n)
    (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) (i : ι)
    (x : BosonicSector n (m i - 1)) :
    localConstraintSynthesis n d ψ m hm hdm i x =
      coherentJetMap n d (m i) (hm i) (hdm i) (ψ i) x := (rfl)

/-- Global explicit-order constraint synthesis operator `⊕_i ℋ_{m_i - 1} →ₗ[ℂ] ℋ_d`. -/
noncomputable def globalConstraintSynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    ExplicitJetDomain n m →ₗ[ℂ] BosonicSector n d where
  toFun Φ := ∑ i : ι, localConstraintSynthesis n d ψ m hm hdm i (Φ i)
  map_add' Φ₁ Φ₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c Φ := by simp [map_smul, Finset.smul_sum]

/-- Evaluation of `globalConstraintSynthesis` on `Φ`. -/
@[simp, grind =]
theorem globalConstraintSynthesis_apply (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d)
    (Φ : ExplicitJetDomain n m) :
    globalConstraintSynthesis n d ψ m hm hdm Φ =
      ∑ i : ι, localConstraintSynthesis n d ψ m hm hdm i (Φ i) := (rfl)

/-- Evaluating `globalConstraintSynthesis` on a single-summand vector recovers
`localConstraintSynthesis`. -/
theorem globalConstraintSynthesis_single (n d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d)
    (i : ι) (u : BosonicSector n (m i - 1)) :
    globalConstraintSynthesis n d ψ m hm hdm (WithLp.toLp 2 (Pi.single i u)) =
      localConstraintSynthesis n d ψ m hm hdm i u := by
  rw [globalConstraintSynthesis_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma globalConstraintSynthesis_eq_sum_comp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    globalConstraintSynthesis n d ψ m hm hdm =
      ∑ i : ι, localConstraintSynthesis n d ψ m hm hdm i ∘ₗ
        piLpProj (fun j : ι ↦ BosonicSector n (m j - 1)) i := by
  ext Φ; simp [piLpProj]

/-- When `1 ≤ m_i` for all `i`, `Ran V_{d,m} = ∑_i 𝒥_d(ψ_i, m_i)`. -/
theorem range_globalJetSynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) :
    LinearMap.range (globalJetSynthesis n d ψ m) =
      ⨆ i : ι, coherentJetSector n d (ψ i) (m i) := by
  classical
  have hsec (i : ι) :
      coherentJetSector n d (ψ i) (m i) = LinearMap.range (localJetSynthesis n d ψ m i) := by
    have hne : m i ≠ 0 := by have := hm i; omega
    rw [coherentJetSector_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, localJetSynthesis_def]
  refine le_antisymm ?_ (iSup_le ?_)
  · rintro _ ⟨Φ, rfl⟩; rw [globalJetSynthesis_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ((hsec i).symm ▸ ⟨Φ i, rfl⟩)
  · rintro i _ hx; rw [hsec i] at hx; obtain ⟨u, rfl⟩ := hx
    exact ⟨WithLp.toLp 2 (Pi.single i u), globalJetSynthesis_single n d ψ m i u⟩

/-- When `1 ≤ m_i` and `m_i - 1 ≤ d` for all `i`, `globalConstraintSynthesis` has range
`∑_i 𝒥_d(ψ_i, m_i)`. -/
theorem range_globalConstraintSynthesis (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    LinearMap.range (globalConstraintSynthesis n d ψ m hm hdm) =
      ⨆ i : ι, coherentJetSector n d (ψ i) (m i) := by
  classical
  refine le_antisymm ?_ (iSup_le ?_)
  · rintro _ ⟨Φ, rfl⟩; rw [globalConstraintSynthesis_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
    rw [coherentJetSector_eq_range_coherentJetMap n d (m i) (hm i) (hdm i) (ψ i)]
    exact ⟨Φ i, rfl⟩
  · rintro i _ hx
    rw [coherentJetSector_eq_range_coherentJetMap n d (m i) (hm i) (hdm i) (ψ i)] at hx
    obtain ⟨u, rfl⟩ := hx
    exact ⟨WithLp.toLp 2 (Pi.single i u), globalConstraintSynthesis_single n d ψ m hm hdm i u⟩

/-! ### 2. Positive Constraint Operator (`eq:constraintH`) and Dark Subspace (`eq:darkkernel`) -/

/-- Positive constraint operator `H_{d,m} = V_{d,m} ∘ V_{d,m}†` on `BosonicSector n d`. -/
noncomputable def constraintOp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    BosonicSector n d →ₗ[ℂ] BosonicSector n d :=
  globalJetSynthesis n d ψ m ∘ₗ (globalJetSynthesis n d ψ m).adjoint

/-- Definitional expansion `H_{d,m} = V_{d,m} ∘ V_{d,m}†`. -/
theorem constraintOp_def (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    constraintOp n d ψ m = globalJetSynthesis n d ψ m ∘ₗ (globalJetSynthesis n d ψ m).adjoint :=
  (rfl)

/-- Explicit-order constraint operator `V_{d,m} ∘ V_{d,m}†` for `1 ≤ m_i` and `m_i - 1 ≤ d`. -/
noncomputable def explicitConstraintOp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    BosonicSector n d →ₗ[ℂ] BosonicSector n d :=
  globalConstraintSynthesis n d ψ m hm hdm ∘ₗ (globalConstraintSynthesis n d ψ m hm hdm).adjoint

/-- Definitional expansion of `explicitConstraintOp`. -/
theorem explicitConstraintOp_def (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    explicitConstraintOp n d ψ m hm hdm =
      globalConstraintSynthesis n d ψ m hm hdm ∘ₗ
        (globalConstraintSynthesis n d ψ m hm hdm).adjoint :=
  (rfl)

/-- Block-sum decomposition `H_{d,m} = ∑_i V_{i,d,m} ∘ V_{i,d,m}†`. -/
theorem constraintOp_eq_sum_adjoint (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    constraintOp n d ψ m =
      ∑ i : ι, localJetSynthesis n d ψ m i ∘ₗ (localJetSynthesis n d ψ m i).adjoint := by
  rw [constraintOp_def, globalJetSynthesis_eq_sum_comp]
  exact piLpSumMap_comp_adjoint_eq_sum _ _ (localJetSynthesis n d ψ m)

/-- Block-sum decomposition for `explicitConstraintOp`. -/
theorem explicitConstraintOp_eq_sum_adjoint (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    explicitConstraintOp n d ψ m hm hdm =
      ∑ i : ι, localConstraintSynthesis n d ψ m hm hdm i ∘ₗ
        (localConstraintSynthesis n d ψ m hm hdm i).adjoint := by
  rw [explicitConstraintOp_def, globalConstraintSynthesis_eq_sum_comp]
  exact piLpSumMap_comp_adjoint_eq_sum _ _ (localConstraintSynthesis n d ψ m hm hdm)

private lemma modeCreationPow_comp_adjoint_eq_cast {n r r' d : ℕ} (hrr' : r = r')
    (hrd : r ≤ d) (hr'd : r' ≤ d) (ψ : OneParticleSpace n) :
    modeCreationPow n r d hrd ψ ∘ₗ (modeCreationPow n r d hrd ψ).adjoint =
      modeCreationPow n r' d hr'd ψ ∘ₗ (modeCreationPow n r' d hr'd ψ).adjoint := by
  subst hrr'; rfl

/-- Under `1 ≤ m_i` and `m_i - 1 ≤ d`, `explicitConstraintOp` equals `constraintOp`. -/
theorem explicitConstraintOp_eq_constraintOp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    explicitConstraintOp n d ψ m hm hdm = constraintOp n d ψ m := by
  rw [explicitConstraintOp_eq_sum_adjoint, constraintOp_eq_sum_adjoint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmin : m i - 1 = min (m i) (d + 1) - 1 := by
    rw [Nat.min_eq_left (by have := hm i; have := hdm i; omega)]
  simpa [localConstraintSynthesis_def, coherentJetMap_def, localJetSynthesis_def,
    modeJetSynthesis_def] using modeCreationPow_comp_adjoint_eq_cast hmin (hdm i) (by omega) (ψ i)

/-- Positivity of the constraint operator `H_{d,m} = V_{d,m} V_{d,m}†`. -/
theorem constraintOp_isPositive (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    (constraintOp n d ψ m).IsPositive :=
  LinearMap.isPositive_self_comp_adjoint (globalJetSynthesis n d ψ m)

/-- Loewner nonnegativity `0 ≤ H_{d,m}` of the constraint operator. -/
theorem constraintOp_nonneg (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    0 ≤ constraintOp n d ψ m :=
  LinearMap.nonneg_iff_isPositive.mpr (constraintOp_isPositive n d ψ m)

/-- Self-adjointness of the constraint operator `H_{d,m}`. -/
theorem constraintOp_isSelfAdjoint (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    IsSelfAdjoint (constraintOp n d ψ m) :=
  (constraintOp_isPositive n d ψ m).isSelfAdjoint

/-- Positivity of `explicitConstraintOp`. -/
theorem explicitConstraintOp_isPositive (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) (hdm : ∀ i, m i - 1 ≤ d) :
    (explicitConstraintOp n d ψ m hm hdm).IsPositive :=
  LinearMap.isPositive_self_comp_adjoint (globalConstraintSynthesis n d ψ m hm hdm)

/-- Quadratic form of `H_{d,m}`: `⟪Φ, H_{d,m} Φ⟫_ℂ = ∑_i ‖V_{i,d,m}† Φ‖^2`. -/
theorem inner_constraintOp_self (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (Φ : BosonicSector n d) :
    ⟪Φ, constraintOp n d ψ m Φ⟫_ℂ =
      ∑ i : ι, (‖(localJetSynthesis n d ψ m i).adjoint Φ‖ ^ 2 : ℂ) := by
  rw [constraintOp_eq_sum_adjoint, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp

/-- Common dark subspace `𝒟_d(Ψ, m) = ker H_{d,m}` inside `BosonicSector n d`. -/
noncomputable def darkSubspace (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) : Submodule ℂ (BosonicSector n d) :=
  LinearMap.ker (constraintOp n d ψ m)

/-- Definitional expansion `𝒟_d(Ψ, m) = ker H_{d,m}`. -/
theorem darkSubspace_def (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    darkSubspace n d ψ m = LinearMap.ker (constraintOp n d ψ m) := (rfl)

/-- Membership in `darkSubspace` is vanishing under `constraintOp`. -/
@[simp, grind =]
theorem mem_darkSubspace_iff (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (Φ : BosonicSector n d) :
    Φ ∈ darkSubspace n d ψ m ↔ constraintOp n d ψ m Φ = 0 := Iff.rfl

/-- `ker H_{d,m} = (Ran V_{d,m})⊥` (`eq:darkkernel`). -/
theorem darkSubspace_eq_orthogonal_range (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    darkSubspace n d ψ m = (LinearMap.range (globalJetSynthesis n d ψ m))ᗮ := by
  rw [darkSubspace_def, constraintOp_def, LinearMap.ker_self_comp_adjoint,
    LinearMap.orthogonal_range]

/-- When `1 ≤ m_i` for all `i`, `𝒟_d(Ψ, m) = (∑_i 𝒥_d(ψ_i, m_i))⊥`. -/
theorem darkSubspace_eq_orthogonal_iSup_jet (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (hm : ∀ i, 1 ≤ m i) :
    darkSubspace n d ψ m = (⨆ i : ι, coherentJetSector n d (ψ i) (m i))ᗮ := by
  rw [darkSubspace_eq_orthogonal_range, range_globalJetSynthesis n d ψ m hm]

/-- Hilbert-space ideal bridge: for `P_i = [ψ_i]` and `1 ≤ m_i`,
`|Φ_f⟩ ∈ 𝒟_d(Ψ, m) ↔ f ∈ I(m)`. -/
theorem mem_darkSubspace_iff_mem_fatPointIdeal {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    polyState n d f hf ∈ darkSubspace n d ψ m ↔ f ∈ fatPointIdeal P m := by
  rw [darkSubspace_eq_orthogonal_iSup_jet n d ψ m hm,
    ← mem_fatPointIdeal_iff_polyState_mem_orthogonal hψ hP hm hf]

/-- Membership of `Φ` in `darkSubspace` is equivalent to `((U_d⁻¹ Φ).1)^♯ ∈ I(m)`. -/
theorem mem_darkSubspace_iff_sharpPoly_bosonicToPoly_mem {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) (Φ : BosonicSector n d) :
    Φ ∈ darkSubspace n d ψ m ↔ sharpPoly (bosonicToPoly n d Φ).1 ∈ fatPointIdeal P m := by
  obtain ⟨f, hf, hfeq, hΦ⟩ := polyState_sharpPoly_bosonicToPoly Φ
  rw [← hfeq]
  simpa [hΦ] using mem_darkSubspace_iff_mem_fatPointIdeal hψ hP hm hf

/-- Every dark state `Φ ∈ 𝒟_d(Ψ, m)` maps under `Φ ↦ (U_d⁻¹ Φ)^♯` into `I(m)_d`. -/
theorem sharpPoly_bosonicToPoly_mem_fatPointIdeal_of_mem_darkSubspace {n d : ℕ} {ι : Type*}
    [Fintype ι] {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) {Φ : BosonicSector n d}
    (hΦ : Φ ∈ darkSubspace n d ψ m) :
    sharpPoly (bosonicToPoly n d Φ).1 ∈ fatPointIdeal P m :=
  (mem_darkSubspace_iff_sharpPoly_bosonicToPoly_mem hψ hP hm Φ).mp hΦ

/-- Set-level identification of `𝒟_d(Ψ, m)` as the `polyState` image of `I(m) ∩ S_d`. -/
theorem coe_darkSubspace_eq_polyState_image {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} (hψ : ∀ i, (ψ i).ofLp ≠ 0)
    {P : ι → Projectivization ℂ (Fin (n + 1) → ℂ)}
    (hP : ∀ i, Projectivization.mk ℂ (ψ i).ofLp (hψ i) = P i)
    {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (darkSubspace n d ψ m : Set (BosonicSector n d)) =
      { Φ : BosonicSector n d |
        ∃ (f : MvPolynomial (Fin (n + 1)) ℂ)
          (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ fatPointIdeal P m ∧ polyState n d f hf = Φ } := by
  ext Φ; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hΦ
    obtain ⟨f, hf, hfeq, hΦ_eq⟩ := polyState_sharpPoly_bosonicToPoly Φ
    exact ⟨f, hf, hfeq ▸ sharpPoly_bosonicToPoly_mem_fatPointIdeal_of_mem_darkSubspace hψ hP hm hΦ,
      hΦ_eq⟩
  · rintro ⟨f, hf, hfI, rfl⟩
    exact (mem_darkSubspace_iff_mem_fatPointIdeal hψ hP hm hf).mpr hfI

/-! ### 3. Proposition 2.1 (`Support--kernel decomposition`) -/

/-- If `∀ i, 1 ≤ m_i` and some `ψ_i` is nonzero, then `H_{d,m} ≠ 0`. -/
theorem constraintOp_ne_zero {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hψ : ∃ i, (ψ i).ofLp ≠ 0) :
    constraintOp n d ψ m ≠ 0 := by
  obtain ⟨i, hi⟩ := hψ; intro hH0
  have hdark : darkSubspace n d ψ m = ⊤ := by rw [darkSubspace_def, hH0, LinearMap.ker_zero]
  rw [darkSubspace_eq_orthogonal_iSup_jet n d ψ m hm] at hdark
  have hbot : (⨆ j : ι, coherentJetSector n d (ψ j) (m j)) = ⊥ := by
    rw [← Submodule.orthogonal_orthogonal (⨆ j : ι, coherentJetSector n d (ψ j) (m j)), hdark,
      Submodule.top_orthogonal_eq_bot]
  have hsec_bot : coherentJetSector n d (ψ i) (m i) = ⊥ :=
    eq_bot_iff.mpr (hbot ▸ le_iSup (fun j : ι ↦ coherentJetSector n d (ψ j) (m j)) i)
  rw [coherentJetSector_def, ite_eq_right_iff.mpr fun h ↦ by have := hm i; omega] at hsec_bot
  let r := min (m i) (d + 1) - 1
  let p : homogeneousSubmodule (Fin (n + 1)) ℂ r := ⟨X 0 ^ r, (mem_homogeneousSubmodule r _).mpr
    (by simpa only [one_mul] using (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow r)⟩
  have hmem : modeJetSynthesis n d (m i) (ψ i) (polyToBosonic n r p) ∈
      LinearMap.range (modeJetSynthesis n d (m i) (ψ i)) := ⟨polyToBosonic n r p, rfl⟩
  rw [hsec_bot, Submodule.mem_bot, modeJetSynthesis_def, modeCreationPow_polyToBosonic] at hmem
  have hpoly0 := congrArg (fun x ↦ ((bosonicToPoly n d x).1 : MvPolynomial (Fin (n + 1)) ℂ)) hmem
  rw [← polyToBosonic_symm, LinearEquiv.symm_apply_apply, map_zero,
    ZeroMemClass.coe_zero] at hpoly0
  have hlin_ne : oneParticleLinearForm (ψ i) ≠ 0 := by
    rw [oneParticleLinearForm_def, ne_eq, linearForm_eq_zero_iff]; exact hi
  exact mul_ne_zero (pow_ne_zero _ hlin_ne) (pow_ne_zero _ (X_ne_zero 0)) hpoly0

/-- Nonvanishing of `H_{d,m}` when `ι` is nonempty, `∀ i, 1 ≤ m_i`, and `∀ i, ψ_i ≠ 0`. -/
theorem constraintOp_ne_zero_of_forall {n d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hψ : ∀ i, (ψ i).ofLp ≠ 0) :
    constraintOp n d ψ m ≠ 0 :=
  constraintOp_ne_zero hm ⟨Classical.arbitrary ι, hψ _⟩

private lemma trace_eq_sum_inner_occupationBasis {n d : ℕ}
    (A : BosonicSector n d →ₗ[ℂ] BosonicSector n d) :
    LinearMap.trace ℂ (BosonicSector n d) A =
      ∑ α : {α : Fin (n + 1) →₀ ℕ // α.degree = d},
        ⟪occupationOrthonormalBasis n d α, A (occupationOrthonormalBasis n d α)⟫_ℂ := by
  let b := occupationOrthonormalBasis n d
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis A, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    b.repr_apply_apply]
  rfl

/-- If `H_{d,m} ≠ 0`, then `Tr(H_{d,m})` is strictly positive real: `0 < (Tr H_{d,m}).re` and
`(Tr H_{d,m}).im = 0`. -/
theorem trace_constraintOp_pos_of_ne_zero {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    0 < (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m)).re ∧
      (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m)).im = 0 := by
  let V := globalJetSynthesis n d ψ m; let b := occupationOrthonormalBasis n d
  have htr : LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m) =
      ∑ α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}, ((‖V.adjoint (b α)‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_eq_sum_inner_occupationBasis]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change ⟪b α, constraintOp n d ψ m (b α)⟫_ℂ = ((‖V.adjoint (b α)‖ ^ 2 : ℝ) : ℂ)
    rw [constraintOp_def, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    dsimp only [V]; simp
  have him : (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m)).im = 0 := by
    rw [htr, Complex.im_sum]; exact Finset.sum_eq_zero fun α _ ↦ Complex.ofReal_im _
  have hre_eq : (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m)).re =
      ∑ α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}, ‖V.adjoint (b α)‖ ^ 2 := by
    rw [htr, Complex.re_sum]; exact Finset.sum_congr rfl fun α _ ↦ Complex.ofReal_re _
  have hre_ne : (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m)).re ≠ 0 := by
    intro hre0; rw [hre_eq] at hre0
    have hterm : ∀ α, ‖V.adjoint (b α)‖ ^ 2 = 0 := fun α ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun β _ ↦ sq_nonneg _)).mp hre0 α (Finset.mem_univ α)
    have hVadj : V.adjoint = 0 := b.toBasis.ext fun α ↦ by
      simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (hterm α))
    exact hH (by rw [constraintOp_def, hVadj, LinearMap.comp_zero])
  exact ⟨lt_of_le_of_ne (hre_eq ▸ Finset.sum_nonneg fun α _ ↦ sq_nonneg _) (Ne.symm hre_ne), him⟩

/-- If `H_{d,m} ≠ 0`, then `Tr(H_{d,m}) ≠ 0`. -/
theorem trace_constraintOp_ne_zero_of_ne_zero {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m) ≠ 0 := fun h0 ↦ by
  have hpos := (trace_constraintOp_pos_of_ne_zero hH).1
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Normalized constraint density operator `ρ_{d,m} = H_{d,m} / Tr(H_{d,m})` on
`BosonicSector n d`. -/
noncomputable def constraintDensityOp (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) : BosonicSector n d →ₗ[ℂ] BosonicSector n d :=
  (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m))⁻¹ • constraintOp n d ψ m

/-- Definitional expansion `ρ_{d,m} = (Tr H_{d,m})⁻¹ • H_{d,m}`. -/
theorem constraintDensityOp_def (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) :
    constraintDensityOp n d ψ m =
      (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m))⁻¹ • constraintOp n d ψ m :=
  (rfl)

/-- Pointwise action of `constraintDensityOp n d ψ m`. -/
@[simp, grind =]
theorem constraintDensityOp_apply (n d : ℕ) {ι : Type*} [Fintype ι]
    (ψ : ι → OneParticleSpace n) (m : ι → ℕ) (Φ : BosonicSector n d) :
    constraintDensityOp n d ψ m Φ =
      (LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m))⁻¹ •
        constraintOp n d ψ m Φ := (rfl)

/-- Whenever `H_{d,m} ≠ 0`, `ρ_{d,m} = H_{d,m} / Tr H_{d,m}` is a density operator on `ℋ_d`. -/
theorem isDensityOperator_constraintDensityOp {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    IsDensityOperator (constraintDensityOp n d ψ m) := by
  have htr_pos := trace_constraintOp_pos_of_ne_zero hH
  have htr_ne := trace_constraintOp_ne_zero_of_ne_zero hH
  have htr_nonneg : 0 ≤ LinearMap.trace ℂ (BosonicSector n d) (constraintOp n d ψ m) :=
    Complex.nonneg_iff.mpr ⟨htr_pos.1.le, htr_pos.2.symm⟩
  rw [isDensityOperator_iff, constraintDensityOp_def]
  refine ⟨(constraintOp_isPositive n d ψ m).smul_of_nonneg (inv_nonneg.mpr htr_nonneg), ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- Whenever `H_{d,m} ≠ 0` and `∀ i, 1 ≤ m_i`, `Ran ρ_{d,m} = ∑_i 𝒥_d(ψ_i, m_i)`. -/
theorem range_constraintDensityOp {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0)
    (hm : ∀ i, 1 ≤ m i) :
    LinearMap.range (constraintDensityOp n d ψ m) =
      ⨆ i : ι, coherentJetSector n d (ψ i) (m i) := by
  have hinv_ne := inv_ne_zero (trace_constraintOp_ne_zero_of_ne_zero hH)
  rw [constraintDensityOp_def, range_smul_of_ne_zero hinv_ne, constraintOp_def,
    LinearMap.range_self_comp_adjoint, range_globalJetSynthesis n d ψ m hm]

/-- Whenever `H_{d,m} ≠ 0`, `ker ρ_{d,m} = 𝒟_d(Ψ, m)`. -/
theorem ker_constraintDensityOp {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    LinearMap.ker (constraintDensityOp n d ψ m) = darkSubspace n d ψ m := by
  have hinv_ne := inv_ne_zero (trace_constraintOp_ne_zero_of_ne_zero hH)
  ext Φ; simp [constraintDensityOp_def, darkSubspace_def, hinv_ne]

/-- Whenever `H_{d,m} ≠ 0`, `(Ran ρ_{d,m})⊥ = ker ρ_{d,m}`. -/
theorem orthogonal_range_constraintDensityOp {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    (LinearMap.range (constraintDensityOp n d ψ m))ᗮ =
      LinearMap.ker (constraintDensityOp n d ψ m) := by
  have hinv_ne := inv_ne_zero (trace_constraintOp_ne_zero_of_ne_zero hH)
  rw [ker_constraintDensityOp hH, darkSubspace_eq_orthogonal_range, constraintDensityOp_def,
    range_smul_of_ne_zero hinv_ne, constraintOp_def, LinearMap.range_self_comp_adjoint]

/-- Orthogonal complementation `IsCompl (Ran ρ_{d,m}) (ker ρ_{d,m})` whenever `H_{d,m} ≠ 0`. -/
theorem isCompl_range_ker_constraintDensityOp {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0) :
    IsCompl (LinearMap.range (constraintDensityOp n d ψ m))
      (LinearMap.ker (constraintDensityOp n d ψ m)) := by
  rw [← orthogonal_range_constraintDensityOp hH]
  exact Submodule.isCompl_orthogonal (K := LinearMap.range (constraintDensityOp n d ψ m))

/-- **Proposition 2.1 (Support–kernel decomposition)**: assuming `H_{d,m} ≠ 0` and `∀ i, 1 ≤ m_i`,
`ρ_{d,m}` is a density operator with support `∑_i 𝒥_d(ψ_i, m_i)`, kernel `𝒟_d(Ψ, m)`, and
orthogonal splitting `ℋ_d = Ran ρ_{d,m} ⊕ ker ρ_{d,m}`. -/
theorem prop_2_1_support_kernel_decomposition {n d : ℕ} {ι : Type*} [Fintype ι]
    {ψ : ι → OneParticleSpace n} {m : ι → ℕ} (hH : constraintOp n d ψ m ≠ 0)
    (hm : ∀ i, 1 ≤ m i) :
    IsDensityOperator (constraintDensityOp n d ψ m) ∧
      LinearMap.range (constraintDensityOp n d ψ m) =
        ⨆ i : ι, coherentJetSector n d (ψ i) (m i) ∧
      LinearMap.ker (constraintDensityOp n d ψ m) = darkSubspace n d ψ m ∧
      IsCompl (LinearMap.range (constraintDensityOp n d ψ m))
        (LinearMap.ker (constraintDensityOp n d ψ m)) ∧
      (LinearMap.range (constraintDensityOp n d ψ m))ᗮ =
        LinearMap.ker (constraintDensityOp n d ψ m) :=
  ⟨isDensityOperator_constraintDensityOp hH, range_constraintDensityOp hH hm,
    ker_constraintDensityOp hH, isCompl_range_ker_constraintDensityOp hH,
    orthogonal_range_constraintDensityOp hH⟩

/-! ### 4. Dark-Sector Birth Threshold (`eq:supportthreshold`) -/

/-- For nonempty finite `Z ⊆ ℙ^n(ℂ)` and `m ≥ 1`, `H_{d,m} ≠ 0` in every sector `d : ℕ`. -/
theorem constraintOp_ne_zero_of_projPoints {n m : ℕ} (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) (d : ℕ) :
    constraintOp n d (fun P : Z ↦ unitRepOfProj P.1) (fun _ ↦ m) ≠ 0 := by
  obtain ⟨P₀, hP₀⟩ := hZ
  exact constraintOp_ne_zero (fun _ ↦ hm) ⟨⟨P₀, hP₀⟩, unitRepOfProj_ofLp_ne_zero P₀⟩

/-- For nonempty finite `Z ⊆ ℙ^n(ℂ)` and `m ≥ 1`, the sectors with nontrivial dark kernel
coincide for `ρ_{d,m}` and `H_{d,m}`. -/
theorem setOf_ker_constraintDensityOp_ne_bot_eq {n m : ℕ} (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    { d : ℕ | LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) ≠ ⊥ } =
      { d : ℕ | LinearMap.ker (constraintOp n d ψ (fun _ ↦ m)) ≠ ⊥ } := by
  intro ψ; ext d; simp only [Set.mem_ofPred_eq]
  rw [ker_constraintDensityOp (constraintOp_ne_zero_of_projPoints hm hZ d), darkSubspace_def]

private lemma exists_nonzero_homogeneous_mem_minimalSymbolicPow {n m : ℕ} (hn : 1 ≤ n)
    (Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))) :
    ∃ d : ℕ, ∃ f ∈ (projPointsIdeal
        (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m,
      f ≠ 0 ∧ f.IsHomogeneous d := by
  obtain ⟨d, f, hfI, hf0, hfhom⟩ :=
    exists_nonzero_homogeneous_mem_fatPointIdeal hn (fun P : Z ↦ P.1) (fun _ ↦ m)
  rw [← minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal n m Z] at hfI
  exact ⟨d, f, hfI, hf0, hfhom⟩

private lemma ker_constraintOp_ne_bot_iff_exists_nonzero_mem_minimalSymbolicPow {n m : ℕ}
    (hm : 1 ≤ m) {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (d : ℕ) :
    LinearMap.ker (constraintOp n d (fun P : Z ↦ unitRepOfProj P.1) (fun _ ↦ m)) ≠ ⊥ ↔
      ∃ f ∈ (projPointsIdeal
          (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m,
        f ≠ 0 ∧ f.IsHomogeneous d := by
  let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
  have hψ : ∀ P : Z, (ψ P).ofLp ≠ 0 := fun P ↦ unitRepOfProj_ofLp_ne_zero P.1
  have hP : ∀ P : Z, Projectivization.mk ℂ (ψ P).ofLp (hψ P) = P.1 :=
    fun P ↦ mk_unitRepOfProj_eq P.1
  have hI_fat := minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal n m Z
  change darkSubspace n d ψ (fun _ ↦ m) ≠ ⊥ ↔ _
  rw [ne_eq, Submodule.eq_bot_iff]; push Not
  constructor
  · rintro ⟨Φ, hΦ_mem, hΦ_ne⟩
    obtain ⟨f, hf, -, hΦ_eq⟩ := polyState_sharpPoly_bosonicToPoly Φ
    refine ⟨f, ?_, fun hf0 ↦ hΦ_ne ?_, (mem_homogeneousSubmodule d _).mp hf⟩
    · rw [hI_fat]
      exact (mem_darkSubspace_iff_mem_fatPointIdeal hψ hP (fun _ ↦ hm) hf).mp (hΦ_eq ▸ hΦ_mem)
    · rw [← hΦ_eq]; apply (bosonicToPoly n d).injective; ext1
      rw [bosonicToPoly_polyState, hf0, sharpPoly_zero, map_zero, ZeroMemClass.coe_zero]
  · rintro ⟨f, hfI, hf0, hfhom⟩
    have hf : f ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d :=
      (mem_homogeneousSubmodule d f).mpr hfhom
    refine ⟨polyState n d f hf, ?_, fun hstate0 ↦ hf0 ?_⟩
    · rw [hI_fat] at hfI
      exact (mem_darkSubspace_iff_mem_fatPointIdeal hψ hP (fun _ ↦ hm) hf).mpr hfI
    · have h0 := congrArg (fun x ↦ ((bosonicToPoly n d x).1 : MvPolynomial (Fin (n + 1)) ℂ))
        hstate0
      rw [bosonicToPoly_polyState, map_zero, ZeroMemClass.coe_zero] at h0
      simpa [sharpPoly_sharpPoly, sharpPoly_zero] using congrArg sharpPoly h0

/-- For `1 ≤ n`, `1 ≤ m`, and nonempty finite `Z ⊆ ℙ^n(ℂ)`, the set of particle-number sectors
where `ker ρ_{d,m} ≠ ⊥` is nonempty. -/
theorem nonempty_setOf_ker_constraintDensityOp_ne_bot {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    { d : ℕ | LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) ≠ ⊥ }.Nonempty := by
  intro ψ; rw [setOf_ker_constraintDensityOp_ne_bot_eq hm hZ]
  obtain ⟨d, f, hfI, hf0, hfhom⟩ := exists_nonzero_homogeneous_mem_minimalSymbolicPow hn Z
  exact ⟨d, (ker_constraintOp_ne_bot_iff_exists_nonzero_mem_minimalSymbolicPow hm d).mpr
    ⟨f, hfI, hf0, hfhom⟩⟩

/-- **Dark-sector birth threshold (`eq:supportthreshold`)**: for `1 ≤ m` and nonempty finite
`Z ⊆ ℙ^n(ℂ)`, `α(I^{(m)}) = min { d : ker ρ_{d,m} ≠ 0 }` (for `1 ≤ n`, the set is nonempty so
the minimum is attained). -/
theorem initialDegree_minimalSymbolicPow_eq_sInf_ker_ne_bot {n m : ℕ} (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    let I := (projPointsIdeal (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal
    initialDegree (I.minimalSymbolicPow m) =
      sInf { d : ℕ | LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) ≠ ⊥ } := by
  intro ψ I; rw [initialDegree_def, setOf_ker_constraintDensityOp_ne_bot_eq hm hZ]
  congr 1; ext d
  exact (ker_constraintOp_ne_bot_iff_exists_nonzero_mem_minimalSymbolicPow hm d).symm

/-- Before the birth threshold `d < α(I^{(m)})`, `ρ_{d,m}` has trivial kernel and full support
`Ran ρ_{d,m} = ℋ_d`. -/
theorem fullSupport_of_lt_initialDegree {n m d : ℕ} (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty)
    (hd : d < initialDegree ((projPointsIdeal
      (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m)) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) = ⊥ ∧
      LinearMap.range (constraintDensityOp n d ψ (fun _ ↦ m)) = ⊤ := by
  intro ψ; have hH := constraintOp_ne_zero_of_projPoints hm hZ d
  rw [initialDegree_minimalSymbolicPow_eq_sInf_ker_ne_bot hm hZ] at hd
  have hker : LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) = ⊥ := by
    by_contra hne
    exact absurd (Nat.sInf_le (s := { k : ℕ |
      LinearMap.ker (constraintDensityOp n k ψ (fun _ ↦ m)) ≠ ⊥ }) hne) (not_le_of_gt hd)
  exact ⟨hker, by rw [← Submodule.orthogonal_eq_bot_iff, orthogonal_range_constraintDensityOp hH,
    hker]⟩

/-- At the birth threshold `d = α(I^{(m)})`, the dark sector is nontrivial (`ker ρ_{d,m} ≠ ⊥`). -/
theorem ker_constraintDensityOp_ne_bot_at_initialDegree {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    let d₀ := initialDegree ((projPointsIdeal
      (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m)
    LinearMap.ker (constraintDensityOp n d₀ ψ (fun _ ↦ m)) ≠ ⊥ := by
  intro ψ d₀
  change d₀ ∈ { d : ℕ | LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) ≠ ⊥ }
  dsimp only [d₀]; rw [initialDegree_minimalSymbolicPow_eq_sInf_ker_ne_bot hm hZ]
  exact Nat.sInf_mem (nonempty_setOf_ker_constraintDensityOp_ne_bot hn hm hZ)

/-- Exact threshold equivalence for dark-sector presence: `ker ρ_{d,m} ≠ ⊥ ↔ α(I^{(m)}) ≤ d`. -/
theorem ker_constraintDensityOp_ne_bot_iff_initialDegree_le {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    LinearMap.ker (constraintDensityOp n d ψ (fun _ ↦ m)) ≠ ⊥ ↔
      initialDegree ((projPointsIdeal
        (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m) ≤ d := by
  intro ψ; constructor
  · intro hne; rw [initialDegree_minimalSymbolicPow_eq_sInf_ker_ne_bot hm hZ]
    exact Nat.sInf_le hne
  · intro hle; have hH := constraintOp_ne_zero_of_projPoints hm hZ d
    rw [ker_constraintDensityOp hH, darkSubspace_def]
    change LinearMap.ker (constraintOp n d (fun P : Z ↦ unitRepOfProj P.1) (fun _ ↦ m)) ≠ ⊥
    rw [ker_constraintOp_ne_bot_iff_exists_nonzero_mem_minimalSymbolicPow hm d]
    obtain ⟨f, hfI, hf0, hfhom⟩ :=
      exists_mem_initialDegree (exists_nonzero_homogeneous_mem_minimalSymbolicPow hn Z)
    let d₀ := initialDegree ((projPointsIdeal
      (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m)
    refine ⟨X 0 ^ (d - d₀) * f, Ideal.mul_mem_left _ _ hfI,
      mul_ne_zero (pow_ne_zero _ (X_ne_zero 0)) hf0, ?_⟩
    have hpow : ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ^ (d - d₀)).IsHomogeneous
        (d - d₀) := by
      simpa only [one_mul] using (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (d - d₀)
    have hmul := hpow.mul hfhom; rwa [Nat.sub_add_cancel hle] at hmul

/-- Exact threshold equivalence for full support: `Ran ρ_{d,m} = ℋ_d ↔ d < α(I^{(m)})`. -/
theorem range_constraintDensityOp_eq_top_iff_lt_initialDegree {n m d : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {Z : Finset (Projectivization ℂ (Fin (n + 1) → ℂ))} (hZ : Z.Nonempty) :
    let ψ : Z → OneParticleSpace n := fun P ↦ unitRepOfProj P.1
    LinearMap.range (constraintDensityOp n d ψ (fun _ ↦ m)) = ⊤ ↔
      d < initialDegree ((projPointsIdeal
        (Z : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))).toIdeal.minimalSymbolicPow m) := by
  intro ψ; have hH := constraintOp_ne_zero_of_projPoints hm hZ d
  rw [← Submodule.orthogonal_eq_bot_iff, orthogonal_range_constraintDensityOp hH,
    ← not_iff_not, ← ne_eq, not_lt]
  exact ker_constraintDensityOp_ne_bot_iff_initialDegree_le hn hm hZ

/-! ### 5. Perturbative Nulling Along Smooth Curves -/

/-- Overlap amplitude `A_Φ(ε) = ⟪Φ, |ψ(ε); d⟩⟫_ℂ` along a curve `ψCurve : ℝ → ℋ`. -/
noncomputable def overlapAmplitude {n d : ℕ} (Φ : BosonicSector n d)
    (ψCurve : ℝ → OneParticleSpace n) (ε : ℝ) : ℂ :=
  ⟪Φ, coherentProductState n d (ψCurve ε)⟫_ℂ

/-- Definitional expansion of `overlapAmplitude Φ ψCurve ε`. -/
theorem overlapAmplitude_def {n d : ℕ} (Φ : BosonicSector n d)
    (ψCurve : ℝ → OneParticleSpace n) (ε : ℝ) :
    overlapAmplitude Φ ψCurve ε = ⟪Φ, coherentProductState n d (ψCurve ε)⟫_ℂ := (rfl)

private lemma contDiff_ofLp_coord {n m : ℕ} {ψCurve : ℝ → OneParticleSpace n}
    (hSmooth : ContDiff ℝ m ψCurve) (i : Fin (n + 1)) :
    ContDiff ℝ m (fun ε : ℝ ↦ (ψCurve ε).ofLp i) :=
  (((EuclideanSpace.proj i).restrictScalars ℝ : OneParticleSpace n →L[ℝ] ℂ)).contDiff.comp hSmooth

private lemma contDiff_evalCurve {n m : ℕ} {ψCurve : ℝ → OneParticleSpace n}
    (hSmooth : ContDiff ℝ m ψCurve) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    ContDiff ℝ m (fun ε : ℝ ↦ MvPolynomial.eval (ψCurve ε).ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (contDiff_ofLp_coord hSmooth i)

private lemma eval_eq_zero_of_mem_projPointIdeal {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    {b : MvPolynomial (Fin (n + 1)) ℂ}
    (hb : b ∈ (projPointIdeal (Projectivization.mk ℂ v hv)).toIdeal) :
    MvPolynomial.eval v b = 0 := by
  conv_lhs => rw [← sum_homogeneousComponent b]
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  exact (eval_homogeneousComponent_eq_zero_iff_of_mk_eq hv rfl r b).mp
    (mem_projPointIdeal_iff.mp (HomogeneousIdeal.mem_iff.mp hb) r)

private lemma perturbative_ideal_pow_vanishing {n m : ℕ} (hm : 1 ≤ m)
    {ψCurve : ℝ → OneParticleSpace n} (hSmooth : ContDiff ℝ m ψCurve)
    (hv0 : (ψCurve 0).ofLp ≠ 0) :
    ∀ k ≤ m, ∀ p ∈ (projPointIdeal (Projectivization.mk ℂ (ψCurve 0).ofLp hv0)).toIdeal ^ k,
      (∀ j < k, iteratedDeriv j (fun ε : ℝ ↦ MvPolynomial.eval (ψCurve ε).ofLp p) 0 = 0) ∧
        (fun ε : ℝ ↦ MvPolynomial.eval (ψCurve ε).ofLp p) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ k) := by
  intro k hk p hp
  induction k generalizing p with
  | zero =>
    refine ⟨fun j hj ↦ False.elim (Nat.not_lt_zero j hj), ?_⟩
    have hcont : ContinuousAt (fun ε : ℝ ↦ MvPolynomial.eval (ψCurve ε).ofLp p) 0 :=
      (contDiff_evalCurve hSmooth p).continuous.continuousAt
    simpa only [pow_zero] using Asymptotics.isBigO_const_of_tendsto hcont.tendsto one_ne_zero
  | succ k ih =>
    have hkm : k ≤ m := by omega
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      obtain ⟨ha_deriv, ha_bigO⟩ := ih hkm a ha
      have ha_cd := contDiff_evalCurve hSmooth a; have hb_cd := contDiff_evalCurve hSmooth b
      have hb0 := eval_eq_zero_of_mem_projPointIdeal hv0 hb
      have hb_bigO : (fun ε : ℝ ↦ MvPolynomial.eval (ψCurve ε).ofLp b) =O[𝓝 0] (fun ε : ℝ ↦ ε) := by
        simpa [hb0] using
          ((hb_cd.differentiable (by exact_mod_cast (by omega : m ≠ 0))) 0).isBigO_sub
      refine ⟨fun j hj ↦ ?_, by simpa only [map_mul, pow_succ] using ha_bigO.mul hb_bigO⟩
      have hj_le : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast (by omega : j ≤ m)
      simp only [map_mul]
      rw [iteratedDeriv_fun_mul (ha_cd.contDiffAt.of_le hj_le) (hb_cd.contDiffAt.of_le hj_le)]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hij : i < j
      · rw [ha_deriv i (by omega), mul_zero, zero_mul]
      · have hij_eq : i = j := by omega
        subst hij_eq; rw [Nat.sub_self, iteratedDeriv_zero, hb0, mul_zero]
    · intro x y hx hy
      obtain ⟨hx_deriv, hx_bigO⟩ := hx; obtain ⟨hy_deriv, hy_bigO⟩ := hy
      have hx_cd := contDiff_evalCurve hSmooth x; have hy_cd := contDiff_evalCurve hSmooth y
      refine ⟨fun j hj ↦ ?_, by simpa only [map_add] using hx_bigO.add hy_bigO⟩
      have hj_le : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast (by omega : j ≤ m)
      simp only [map_add]
      rw [iteratedDeriv_fun_add (hx_cd.contDiffAt.of_le hj_le) (hy_cd.contDiffAt.of_le hj_le),
        hx_deriv j hj, hy_deriv j hj, add_zero]

/-- **Perturbative nulling along smooth curves**: if `1 ≤ m`, `ψCurve` is `C^m` and normalized,
and `Φ ⊥ 𝒥_d(ψ(0), m)`, then `A_Φ(ε) = ⟪Φ, |ψ(ε); d⟩⟫_ℂ` has `A_Φ^{(j)}(0) = 0` for `j < m`,
`A_Φ(ε) = O(ε^m)` near `0`, and `‖A_Φ(ε)‖^2 = O(‖ε‖^{2m})` near `0`. -/
theorem perturbative_nulling {n d m : ℕ} (hm : 1 ≤ m) {Φ : BosonicSector n d}
    {ψCurve : ℝ → OneParticleSpace n} (hSmooth : ContDiff ℝ m ψCurve)
    (hNorm : ∀ ε : ℝ, IsNormalizedState (ψCurve ε))
    (hΦ : Φ ∈ (coherentJetSector n d (ψCurve 0) m)ᗮ) :
    (∀ j < m, iteratedDeriv j (overlapAmplitude Φ ψCurve) 0 = 0) ∧
      overlapAmplitude Φ ψCurve =O[𝓝 0] (fun ε : ℝ ↦ ε ^ m) ∧
      (fun ε : ℝ ↦ ‖overlapAmplitude Φ ψCurve ε‖ ^ 2) =O[𝓝 0] (fun ε : ℝ ↦ ‖ε‖ ^ (2 * m)) := by
  have hnorm0 : ‖ψCurve 0‖ = 1 := (isNormalizedState_iff (ψCurve 0)).mp (hNorm 0)
  have hne0 : ψCurve 0 ≠ 0 := fun h0 ↦ by simp [h0] at hnorm0
  have hv0 : (ψCurve 0).ofLp ≠ 0 := fun h0 ↦ hne0 ((WithLp.equiv 2 _).injective h0)
  obtain ⟨f, hf, -, hΦ_eq⟩ := polyState_sharpPoly_bosonicToPoly Φ
  have hf_mem : f ∈ (projPointIdeal (Projectivization.mk ℂ (ψCurve 0).ofLp hv0)).toIdeal ^ m :=
    (mem_projPointIdeal_pow_iff_polyState_mem_orthogonal hm hv0 rfl hf).mpr (hΦ_eq ▸ hΦ)
  have hamp : overlapAmplitude Φ ψCurve =
      fun ε : ℝ ↦ (Real.sqrt (d.factorial : ℝ) : ℂ) * MvPolynomial.eval (ψCurve ε).ofLp f := by
    ext ε; have hev := eval_eq_overlap_coherentProductState n d f hf (ψCurve ε)
    have hs_ne : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))).ne'
    rw [hΦ_eq, ← overlapAmplitude_def] at hev
    rw [hev, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  obtain ⟨hderiv, hbigO⟩ := perturbative_ideal_pow_vanishing hm hSmooth hv0 m le_rfl f hf_mem
  have hbigO_amp : overlapAmplitude Φ ψCurve =O[𝓝 0] (fun ε : ℝ ↦ ε ^ m) := by
    rw [hamp]; exact hbigO.const_mul_left (Real.sqrt (d.factorial : ℝ) : ℂ)
  refine ⟨fun j hj ↦ ?_, hbigO_amp, ?_⟩
  · rw [hamp, iteratedDeriv_const_mul_field, hderiv j hj, mul_zero]
  · have hsq : (fun ε ↦ ‖overlapAmplitude Φ ψCurve ε‖ ^ 2) =O[𝓝 0] (fun ε ↦ (ε ^ m) ^ 2) := by
      simpa only [sq] using (hbigO_amp.norm_left.mul hbigO_amp.norm_left)
    simpa only [norm_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm m 2] using hsq.norm_right

end Papers.arxiv_2609_05866
