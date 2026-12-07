module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import PaperLib.NumberTheory.NumberField.CohenLenstra.PadicHaarMeasure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.ZMod.LocalRing
public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel
public import Papers.arxiv_2609_10894.SawinWoodFormula

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Nakayama
import Papers.arxiv_2609_10894.DynamicUniversality
import Papers.arxiv_2609_10894.SawinWoodMeasure
import Papers.arxiv_2609_10894.UniformMarkovChain
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-Adic Random Matrix Cokernels, Friedman–Washington Asymptotics, and $p$-Adic Universality

Normalized additive Haar probability measure on $\mathbb{Z}_p$, Nakayama cokernel reduction from
matrices over $\mathbb{Z}_p$ to residue rings $\mathbb{Z}/p^K\mathbb{Z}$, vanishing of the minimal
presentation index $d(A) = 0$ for $p^k$-torsion modules over $\mathbb{Z}/p^{k+1}\mathbb{Z}$,
deduction of the Friedman–Washington asymptotic Cohen–Lenstra theorems from the finite-local-ring
Sawin–Wood formula, the almost-sure ergodic theorem for uniform infinite random matrices over
$\mathbb{Z}_p$, and asymptotic and almost-sure Cesàro ergodic universality for i.i.d. random
matrices over $\mathbb{Z}_p$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_10894.padicHaarProbMeasure`,
  `Papers.arxiv_2609_10894.padicHaarProbMeasure_map_toZModPow`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_map_toZModPow`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_corner_map_toZModPow`:
  normalized additive Haar probability measure on `ℤ_[p]` (recalling
  `PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb`) and mod-$p^K$ pushforwards to
  `ZMod (p ^ K)` and `infMatrixMeasure`.
* `Papers.arxiv_2609_10894.nonempty_matrixCoker_padicInt_addEquiv_iff`,
  `Papers.arxiv_2609_10894.measurableSet_nonempty_matrixCoker_padicInt_addEquiv`:
  Nakayama reduction identifying `matrixCoker M ≃+ A` over `ℤ_[p]` with
  `matrixCoker (M.map (PadicInt.toZModPow K)) ≃+ A` whenever `(p ^ k) • A = 0` and `k + 1 ≤ K`.
* `Papers.arxiv_2609_10894.residueCard_zmod_prime_pow`,
  `Papers.arxiv_2609_10894.zmodLinearEquivEquivAddEquiv`,
  `Papers.arxiv_2609_10894.cokerDimDiff_zmod_prime_pow_succ_eq_zero`,
  `Papers.arxiv_2609_10894.cohenLenstraLocalWeight_zmod_prime_pow_succ`,
  `Papers.arxiv_2609_10894.cohenLenstraLocalWeight_zmod_prime_pow_succ_zero`:
  evaluation of `residueCard`, `cokerDimDiff`, and `cohenLenstraLocalWeight` over
  `ZMod (p ^ (k + 1))` and identification at `u = 0` with
  `NumberTheory.CohenLenstra.cohenLenstraWeight`.
* `Papers.arxiv_2609_10894.cohenLenstraPadicConst`,
  `Papers.arxiv_2609_10894.cohenLenstraPadicWeight`,
  `Papers.arxiv_2609_10894.tendsto_padicUniform_coker`,
  `Papers.arxiv_2609_10894.tendsto_padicUniform_coker_u`:
  Friedman–Washington asymptotic Cohen–Lenstra distributions for $n \times n$ and
  $n \times (n + u)$ Haar-uniform random matrices over `ℤ_[p]`.
* `Papers.arxiv_2609_10894.ae_tendsto_cesaro_padicUniform_coker_indicator`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_padicUniform_coker_zero_indicator`:
  almost-sure Cesàro ergodic theorem for corner cokernels of an infinite Haar-uniform random matrix
  over `ℤ_[p]`.
* `Papers.arxiv_2609_10894.NotSupportedOnPadicMaximalCoset`,
  `Papers.arxiv_2609_10894.notSupportedOnAddSubgroupCoset_map_toZModPow_of_padicMaximalCoset`,
  `Papers.arxiv_2609_10894.tendsto_padicIid_coker_u`,
  `Papers.arxiv_2609_10894.tendsto_padicIid_coker`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_padicIid_coker_indicator`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_padicIid_coker_zero_indicator`,
  `Papers.arxiv_2609_10894.padicBernoulliMeasure`:
  asymptotic and almost-sure Cesàro ergodic universality for i.i.d. random matrices over `ℤ_[p]`
  not concentrated on any coset of `p ℤ_[p]`, together with a discrete non-Haar Bernoulli witness.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`):

* Section 1, unnumbered Theorem (Friedman–Washington) and Equation (1.1) (lines 106–118, $u = 0$):
  `tendsto_padicUniform_coker`, `cohenLenstraPadicWeight_zero`.
* Section 1, Equation (1.2) (lines 122–136, $u \ge 0$, deduced from Equation (1.3) at line 161):
  `tendsto_padicUniform_coker_u`.
* Section 1, Equation (1.4) over $\mathbb{Z}_p$ (lines 163–173):
  `ae_tendsto_cesaro_padicUniform_coker_indicator`,
  `ae_tendsto_cesaro_padicUniform_coker_zero_indicator`.
* Section 2.1 Remark (lines 412–414, universality for i.i.d. random matrices over $\mathbb{Z}_p$):
  `NotSupportedOnPadicMaximalCoset`,
  `notSupportedOnAddSubgroupCoset_map_toZModPow_of_padicMaximalCoset`,
  `tendsto_padicIid_coker_u`, `tendsto_padicIid_coker`,
  `ae_tendsto_cesaro_padicIid_coker_indicator`,
  `ae_tendsto_cesaro_padicIid_coker_zero_indicator`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open PaperLib PaperLib.NumberTheory
open scoped BigOperators ENNReal NNReal Matrix TensorProduct Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Scoped measurable spaces, $p$-adic Haar measure, and mod-$p^K$ pushforwards -/

section PadicHaarMeasure

/-- Scoped Borel measurable space on `ℤ_[p]`. -/
noncomputable scoped instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] := borel ℤ_[p]

/-- Scoped `BorelSpace` witness on `ℤ_[p]`. -/
scoped instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] :
    BorelSpace ℤ_[p] := ⟨rfl⟩

/-- Scoped discrete measurable space on `ZMod N`. -/
scoped instance instMeasurableSpaceZMod (N : ℕ) :
    MeasurableSpace (ZMod N) := ⊤

/-- Scoped measurable-singleton witness on `ZMod N`. -/
scoped instance instMeasurableSingletonClassZMod (N : ℕ) :
    MeasurableSingletonClass (ZMod N) := ⟨fun _ ↦ trivial⟩

/-- Reduction modulo `p ^ K` on `ℤ_[p]` is measurable. -/
@[fun_prop]
theorem measurable_toZModPow (p : ℕ) [Fact p.Prime] (K : ℕ) :
    Measurable (PadicInt.toZModPow (p := p) K) :=
  CohenLenstra.measurable_toZModPow p K

/-- Reduction modulo `p` on `ℤ_[p]` is measurable. -/
@[fun_prop]
theorem measurable_toZMod (p : ℕ) [Fact p.Prime] :
    Measurable (PadicInt.toZMod (p := p)) :=
  fun s _ ↦ (PadicInt.continuous_toZMod.isOpen_preimage s (isOpen_discrete s)).measurableSet

/-- Entrywise application of a measurable map `f : R → S` to `n × m` matrices is measurable. -/
@[fun_prop]
theorem measurable_matrix_map {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {f : R → S} (hf : Measurable f) (n m : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin m) R ↦ M.map f) := by
  change Measurable fun (M : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) ↦ f (M i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact hf.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Entrywise application of a measurable map `f : R → S` to infinite matrices is measurable. -/
theorem measurable_infMatrix_map {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    {f : R → S} (hf : Measurable f) :
    Measurable (fun (M : InfMatrix R) (ij : ℕ × ℕ) ↦ f (M ij)) := by
  rw [measurable_pi_iff]; intro ij
  exact hf.comp (measurable_pi_apply ij)

/-- The full compact space `Set.univ : Set ℤ_[p]` as a positive compact subset of `ℤ_[p]`. -/
def padicUnivPositiveCompacts (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.PositiveCompacts ℤ_[p] :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Definitional unfolding of `padicUnivPositiveCompacts`. -/
theorem padicUnivPositiveCompacts_def (p : ℕ) [Fact p.Prime] :
    padicUnivPositiveCompacts p = ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ := (rfl)

/-- Underlying set of `padicUnivPositiveCompacts p` is `Set.univ`. -/
@[simp, grind =]
theorem coe_padicUnivPositiveCompacts (p : ℕ) [Fact p.Prime] :
    (padicUnivPositiveCompacts p : Set ℤ_[p]) = Set.univ := (rfl)

/-- Normalized additive Haar probability measure on `ℤ_[p]`, recalling
`PaperLib.NumberTheory.CohenLenstra.padicIntHaarProb`. -/
noncomputable abbrev padicHaarProbMeasure (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  NumberTheory.CohenLenstra.padicIntHaarProb p

/-- Definitional unfolding of `padicHaarProbMeasure`. -/
theorem padicHaarProbMeasure_def (p : ℕ) [Fact p.Prime] :
    padicHaarProbMeasure p = NumberTheory.CohenLenstra.padicIntHaarProb p := rfl

/-- Pushing `padicHaarProbMeasure p` forward along `PadicInt.toZModPow K` yields the uniform
probability measure on `ZMod (p ^ K)`. -/
theorem padicHaarProbMeasure_map_toZModPow (p : ℕ) [Fact p.Prime] (K : ℕ) :
    (padicHaarProbMeasure p).map (PadicInt.toZModPow K) =
      uniformFinMeasure (ZMod (p ^ K)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  rw [padicHaarProbMeasure_def, NumberTheory.CohenLenstra.map_toZModPow_padicIntHaarProb]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div, uniformFinMeasure_singleton]

/-- Pushing `infMatrixMeasure ξ` forward along entrywise application of a measurable map `f` agrees
with `infMatrixMeasure (ξ.map f)`. -/
theorem infMatrixMeasure_map_entrywise {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]
    (ξ : Measure R) [IsProbabilityMeasure ξ] {f : R → S} (hf : Measurable f) :
    (infMatrixMeasure ξ).map (fun (M : InfMatrix R) (ij : ℕ × ℕ) ↦ f (M ij)) =
      infMatrixMeasure (ξ.map f) := by
  simpa [infMatrixMeasure_def] using
    Measure.infinitePi_map_pi (fun _ : ℕ × ℕ ↦ ξ) (fun _ : ℕ × ℕ ↦ hf)

/-- Pushing `infMatrixMeasure ξ` on `InfMatrix ℤ_[p]` forward modulo `p ^ K` yields
`infMatrixMeasure (ξ.map (PadicInt.toZModPow K))`. -/
theorem infMatrixMeasure_map_toZModPow {p : ℕ} [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (K : ℕ) :
    (infMatrixMeasure ξ).map (fun (M : InfMatrix ℤ_[p]) (ij : ℕ × ℕ) ↦
        PadicInt.toZModPow K (M ij)) =
      infMatrixMeasure (ξ.map (PadicInt.toZModPow K)) :=
  infMatrixMeasure_map_entrywise ξ (CohenLenstra.measurable_toZModPow p K)

/-- Pushing `infMatrixMeasure (padicHaarProbMeasure p)` forward modulo `p ^ K` yields the uniform
infinite matrix measure `infMatrixMeasure (uniformFinMeasure (ZMod (p ^ K)))`. -/
theorem infMatrixMeasure_padicHaar_map_toZModPow (p : ℕ) [Fact p.Prime] (K : ℕ) :
    (infMatrixMeasure (padicHaarProbMeasure p)).map
        (fun (M : InfMatrix ℤ_[p]) (ij : ℕ × ℕ) ↦ PadicInt.toZModPow K (M ij)) =
      infMatrixMeasure (uniformFinMeasure (ZMod (p ^ K))) := by
  rw [infMatrixMeasure_map_toZModPow, padicHaarProbMeasure_map_toZModPow]

/-- Pushing a top-left `n × m` corner of `infMatrixMeasure ξ` forward modulo `p ^ K` yields the
top-left `n × m` corner of `infMatrixMeasure (ξ.map (PadicInt.toZModPow K))`. -/
theorem infMatrixMeasure_corner_map_toZModPow {p : ℕ} [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (n m K : ℕ) :
    ((infMatrixMeasure ξ).map (infCornerMatrix n m)).map
        (fun M : Matrix (Fin n) (Fin m) ℤ_[p] ↦ M.map (PadicInt.toZModPow K)) =
      (infMatrixMeasure (ξ.map (PadicInt.toZModPow K))).map (infCornerMatrix n m) := by
  have hm_mat := measurable_matrix_map (CohenLenstra.measurable_toZModPow p K) n m
  have hm_inf := measurable_infMatrix_map (CohenLenstra.measurable_toZModPow p K)
  have hcomp :
      (fun M : Matrix (Fin n) (Fin m) ℤ_[p] ↦ M.map (PadicInt.toZModPow K)) ∘
        infCornerMatrix n m =
      infCornerMatrix n m ∘
        (fun (M : InfMatrix ℤ_[p]) (ij : ℕ × ℕ) ↦ PadicInt.toZModPow K (M ij)) := by
    funext M; ext i j; rfl
  rw [Measure.map_map hm_mat (measurable_infCornerMatrix n m), hcomp,
    ← Measure.map_map (measurable_infCornerMatrix n m) hm_inf,
    infMatrixMeasure_map_toZModPow]

/-- Pushing a top-left `n × m` corner of `infMatrixMeasure (padicHaarProbMeasure p)` forward modulo
`p ^ K` yields `uniformFinMeasure (Matrix (Fin n) (Fin m) (ZMod (p ^ K)))`. -/
theorem infMatrixMeasure_padicHaar_corner_map_toZModPow (p : ℕ) [Fact p.Prime] (n m K : ℕ) :
    ((infMatrixMeasure (padicHaarProbMeasure p)).map (infCornerMatrix n m)).map
        (fun M : Matrix (Fin n) (Fin m) ℤ_[p] ↦ M.map (PadicInt.toZModPow K)) =
      uniformFinMeasure (Matrix (Fin n) (Fin m) (ZMod (p ^ K))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  rw [infMatrixMeasure_corner_map_toZModPow, padicHaarProbMeasure_map_toZModPow,
    infMatrixMeasure_uniform_map_infCornerMatrix]

end PadicHaarMeasure

/-! ### 2. Nakayama cokernel reduction from `ℤ_[p]` to `ZMod (p ^ K)` -/

section NakayamaReduction

private noncomputable def quotientAddEquivOfSurjectiveKerEq {R₁ R₂ E₁ E₂ : Type*} [CommRing R₁]
    [CommRing R₂] [AddCommGroup E₁] [Module R₁ E₁] [AddCommGroup E₂] [Module R₂ E₂]
    {S₁ : Submodule R₁ E₁} {S₂ : Submodule R₂ E₂} {Φ : E₁ →+ E₂}
    (hsurj : Function.Surjective Φ) (hker : ∀ x : E₁, Φ x ∈ S₂ ↔ x ∈ S₁) :
    (E₁ ⧸ S₁) ≃+ (E₂ ⧸ S₂) := by
  let f : (E₁ ⧸ S₁) → (E₂ ⧸ S₂) :=
    Quotient.lift (fun x ↦ Submodule.Quotient.mk (Φ x)) fun a b hab ↦ by
      rw [Submodule.Quotient.eq]
      have hsub : a - b ∈ S₁ := (Submodule.quotientRel_def S₁).mp hab
      rw [← map_sub]
      exact (hker (a - b)).mpr hsub
  have hf_zero : f 0 = 0 := by
    change Submodule.Quotient.mk (Φ 0) = 0
    rw [map_zero, Submodule.Quotient.mk_zero]
  have hf_add : ∀ x y : E₁ ⧸ S₁, f (x + y) = f x + f y :=
    Quotient.ind₂ fun a b ↦ by
      change Submodule.Quotient.mk (Φ (a + b)) =
        Submodule.Quotient.mk (Φ a) + Submodule.Quotient.mk (Φ b)
      rw [map_add, Submodule.Quotient.mk_add]
  have hbij : Function.Bijective f := by
    refine ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b hab ↦ ?_,
      fun z ↦ Quotient.inductionOn z fun y ↦ ?_⟩
    · change Submodule.Quotient.mk (Φ a) = Submodule.Quotient.mk (Φ b) at hab
      rw [Submodule.Quotient.eq, ← map_sub, hker] at hab
      exact (Submodule.Quotient.eq S₁).mpr hab
    · obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let fHom : (E₁ ⧸ S₁) →+ (E₂ ⧸ S₂) :=
    { toFun := f, map_zero' := hf_zero, map_add' := hf_add }
  exact AddEquiv.ofBijective fHom hbij

private lemma toZModPow_surjective (p : ℕ) [Fact p.Prime] (K : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) K) := fun y ↦ by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  exact ⟨(y.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

private noncomputable def piToZModPowAddHom (p : ℕ) [Fact p.Prime] (n K : ℕ) :
    (Fin n → ℤ_[p]) →+ (Fin n → ZMod (p ^ K)) where
  toFun v i := PadicInt.toZModPow K (v i)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

private lemma piToZModPowAddHom_surjective (p : ℕ) [Fact p.Prime] (n K : ℕ) :
    Function.Surjective (piToZModPowAddHom p n K) := fun w ↦ by
  choose u hu using fun i ↦ toZModPow_surjective p K (w i)
  exact ⟨u, funext hu⟩

private lemma piToZModPowAddHom_mulVec {p : ℕ} [Fact p.Prime] {n m K : ℕ}
    (M : Matrix (Fin n) (Fin m) ℤ_[p]) (u : Fin m → ℤ_[p]) :
    piToZModPowAddHom p n K (M.mulVecLin u) =
      (M.map (PadicInt.toZModPow K)).mulVecLin (piToZModPowAddHom p m K u) := by
  ext i
  simp only [piToZModPowAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

private lemma piToZModPowAddHom_mem_range_iff {p : ℕ} [Fact p.Prime] {n m K : ℕ}
    (M : Matrix (Fin n) (Fin m) ℤ_[p]) (v : Fin n → ℤ_[p]) :
    piToZModPowAddHom p n K v ∈
        LinearMap.range (M.map (PadicInt.toZModPow K)).mulVecLin ↔
      ∃ (u : Fin m → ℤ_[p]) (z : Fin n → ℤ_[p]),
        v - M.mulVecLin u = (p : ℤ_[p]) ^ K • z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := piToZModPowAddHom_surjective p m K w
    rw [← piToZModPowAddHom_mulVec] at hw
    have hdvd : ∀ i : Fin n, (p : ℤ_[p]) ^ K ∣ (v - M.mulVecLin u) i := fun i ↦ by
      rw [← PadicInt.toZModPow_eq_zero_iff_dvd, Pi.sub_apply, map_sub, sub_eq_zero]
      exact (congr_fun hw i).symm
    choose z hz using hdvd
    exact ⟨u, z, funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul]; exact hz i⟩
  · rintro ⟨u, z, hsub⟩
    refine ⟨piToZModPowAddHom p m K u, ?_⟩
    rw [← piToZModPowAddHom_mulVec]
    ext i
    have hi := congr_fun hsub i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h0 : PadicInt.toZModPow K ((v - M.mulVecLin u) i) = 0 :=
      (PadicInt.toZModPow_eq_zero_iff_dvd K _).mpr ⟨z i, hi⟩
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h0
    exact h0.symm

private noncomputable def matrixCokerPadicEquivZModPowOfPowMem {p : ℕ} [Fact p.Prime] {n m K : ℕ}
    (M : Matrix (Fin n) (Fin m) ℤ_[p])
    (hpow : ∀ z : Fin n → ℤ_[p], (p : ℤ_[p]) ^ K • z ∈ LinearMap.range M.mulVecLin) :
    matrixCoker M ≃+ matrixCoker (M.map (PadicInt.toZModPow K)) :=
  quotientAddEquivOfSurjectiveKerEq (piToZModPowAddHom_surjective p n K) fun v ↦ by
    rw [piToZModPowAddHom_mem_range_iff]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨u, z, hsub⟩
      have hv_eq : v = M.mulVecLin u + (p : ℤ_[p]) ^ K • z := sub_eq_iff_eq_add'.mp hsub
      rw [hv_eq]
      exact Submodule.add_mem _ (LinearMap.mem_range_self _ u) (hpow z)
    · obtain ⟨u, rfl⟩ := hv
      exact ⟨u, 0, by simp⟩

private lemma padic_pow_smul_eq_nsmul {p : ℕ} [Fact p.Prime] (k : ℕ) {E : Type*} [AddCommGroup E]
    [Module ℤ_[p] E] (v : E) :
    (p : ℤ_[p]) ^ k • v = (p ^ k) • v := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- Every finite additive abelian `p`-group `A` of cardinality `p ^ k` is annihilated by `p ^ k`. -/
theorem exists_pow_nsmul_eq_zero_of_isAddPGroup {p : ℕ} [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃ k : ℕ, Nat.card A = p ^ k ∧ ∀ a : A, (p ^ k) • a = 0 := by
  obtain ⟨k, hk⟩ := (IsAddPGroup.iff_card (p := p) (G := A)).mp hA
  refine ⟨k, hk, fun a ↦ ?_⟩
  let _ : Fintype A := Fintype.ofFinite A
  rw [← hk, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- **Nakayama cokernel reduction from `ℤ_[p]` to `ZMod (p ^ K)`**: if `(p ^ k) • a = 0` for all
`a : A` and `k + 1 ≤ K`, then `matrixCoker M` over `ℤ_[p]` is additively isomorphic to `A` if and
only if `matrixCoker (M.map (PadicInt.toZModPow K))` over `ZMod (p ^ K)` is additively isomorphic
to `A`. -/
theorem nonempty_matrixCoker_padicInt_addEquiv_iff {p : ℕ} [Fact p.Prime] {n m k K : ℕ}
    (M : Matrix (Fin n) (Fin m) ℤ_[p]) {A : Type*} [AddCommGroup A]
    (hk : ∀ a : A, (p ^ k) • a = 0) (hK : k + 1 ≤ K) :
    Nonempty (matrixCoker M ≃+ A) ↔
      Nonempty (matrixCoker (M.map (PadicInt.toZModPow K)) ≃+ A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    have hpow_k : ∀ z : Fin n → ℤ_[p], (p : ℤ_[p]) ^ k • z ∈ LinearMap.range M.mulVecLin :=
      fun z ↦ by
        rw [padic_pow_smul_eq_nsmul]
        let q : matrixCoker M := Submodule.Quotient.mk z
        have hmk : (p ^ k) • q = 0 :=
          (AddEquiv.map_eq_zero_iff e).mp (by rw [map_nsmul, hk])
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk
    have hpow_K : ∀ z : Fin n → ℤ_[p], (p : ℤ_[p]) ^ K • z ∈ LinearMap.range M.mulVecLin :=
      fun z ↦ by
        have hK_eq : K = (K - k) + k := by omega
        rw [hK_eq, pow_add, mul_smul]
        exact Submodule.smul_mem _ _ (hpow_k z)
    exact ⟨(matrixCokerPadicEquivZModPowOfPowMem M hpow_K).symm.trans e⟩
  · rintro ⟨e⟩
    let L : Submodule ℤ_[p] (Fin n → ℤ_[p]) := LinearMap.range M.mulVecLin
    let Pk : Submodule ℤ_[p] (Fin n → ℤ_[p]) :=
      (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p])).map
        (LinearMap.lsmul ℤ_[p] (Fin n → ℤ_[p]) ((p : ℤ_[p]) ^ k))
    let Q : Submodule ℤ_[p] ((Fin n → ℤ_[p]) ⧸ L) := Pk.map L.mkQ
    have hQ_fg : Q.FG := (Module.Finite.fg_top.map _).map _
    have hQ_smul : Q ≤ Ideal.span {(p : ℤ_[p])} • Q := by
      rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩
      simp only [LinearMap.lsmul_apply]
      have hmod :
          piToZModPowAddHom p n K ((p : ℤ_[p]) ^ k • v) ∈
            LinearMap.range (M.map (PadicInt.toZModPow K)).mulVecLin := by
        rw [padic_pow_smul_eq_nsmul, map_nsmul]
        let q : matrixCoker (M.map (PadicInt.toZModPow K)) :=
          Submodule.Quotient.mk (piToZModPowAddHom p n K v)
        have hmk : (p ^ k) • q = 0 :=
          (AddEquiv.map_eq_zero_iff e).mp (by rw [map_nsmul, hk])
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk
      obtain ⟨u, z, hsub⟩ := (piToZModPowAddHom_mem_range_iff M ((p : ℤ_[p]) ^ k • v)).mp hmod
      let w : Fin n → ℤ_[p] := (p : ℤ_[p]) ^ (K - (k + 1)) • z
      have hK_split : (p : ℤ_[p]) ^ K • z = (p : ℤ_[p]) • ((p : ℤ_[p]) ^ k • w) := by
        dsimp only [w]
        rw [smul_smul, smul_smul, mul_assoc, ← pow_add, ← pow_succ']
        congr 2; omega
      have hv_eq : (p : ℤ_[p]) ^ k • v = M.mulVecLin u + (p : ℤ_[p]) • ((p : ℤ_[p]) ^ k • w) :=
        sub_eq_iff_eq_add'.mp (hK_split ▸ hsub)
      rw [hv_eq, map_add, L.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (LinearMap.mem_range_self _ u), zero_add, map_smul]
      refine Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) ?_
      exact ⟨(p : ℤ_[p]) ^ k • w, ⟨w, trivial, rfl⟩, rfl⟩
    have hp_not_unit : ¬ IsUnit (p : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff]
      exact PadicInt.norm_p_lt_one.ne
    have hjac : Ideal.span {(p : ℤ_[p])} ≤ Ring.jacobson ℤ_[p] := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_le, Set.singleton_subset_iff,
        SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hp_not_unit
    have hQ_bot : Q = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ Q hQ_fg hQ_smul hjac
    have hpow_K : ∀ z : Fin n → ℤ_[p], (p : ℤ_[p]) ^ K • z ∈ LinearMap.range M.mulVecLin :=
      fun z ↦ by
        have hz_mem : L.mkQ ((p : ℤ_[p]) ^ k • z) ∈ Q :=
          ⟨(p : ℤ_[p]) ^ k • z, ⟨z, trivial, rfl⟩, rfl⟩
        rw [hQ_bot, Submodule.mem_bot, L.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz_mem
        have hK_eq : K = (K - k) + k := by omega
        rw [hK_eq, pow_add, mul_smul]
        exact Submodule.smul_mem _ _ hz_mem
    exact ⟨(matrixCokerPadicEquivZModPowOfPowMem M hpow_K).trans e⟩

/-- For any finite additive abelian `p`-group `A`, the event
`{M : Matrix (Fin n) (Fin m) ℤ_[p] | Nonempty (matrixCoker M ≃+ A)}` is measurable. -/
theorem measurableSet_nonempty_matrixCoker_padicInt_addEquiv (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    MeasurableSet {M : Matrix (Fin n) (Fin m) ℤ_[p] | Nonempty (matrixCoker M ≃+ A)} := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, _, hk⟩ := exists_pow_nsmul_eq_zero_of_isAddPGroup A hA
  let K := k + 1
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hpre :
      {M : Matrix (Fin n) (Fin m) ℤ_[p] | Nonempty (matrixCoker M ≃+ A)} =
        (fun M : Matrix (Fin n) (Fin m) ℤ_[p] ↦ M.map (PadicInt.toZModPow K)) ⁻¹'
          {B : Matrix (Fin n) (Fin m) (ZMod (p ^ K)) | Nonempty (matrixCoker B ≃+ A)} := by
    ext M
    exact nonempty_matrixCoker_padicInt_addEquiv_iff M hk (le_refl K)
  rw [hpre]
  exact (measurable_matrix_map (CohenLenstra.measurable_toZModPow p K) n m)
    (Set.toFinite _).measurableSet

end NakayamaReduction

/-! ### 3. Evaluation of `residueCard`, `cokerDimDiff`, and local weights on `ZMod (p ^ K)` -/

section ZModPrimePowEvaluation

/-- Every additive equivalence between `ZMod N`-modules (`N ≠ 0`) is `ZMod N`-linear, yielding a
canonical bijection `(B₁ ≃ₗ[ZMod N] B₂) ≃ (B₁ ≃+ B₂)`. -/
def zmodLinearEquivEquivAddEquiv (N : ℕ) [NeZero N] (B₁ B₂ : Type*) [AddCommGroup B₁]
    [Module (ZMod N) B₁] [AddCommGroup B₂] [Module (ZMod N) B₂] :
    (B₁ ≃ₗ[ZMod N] B₂) ≃ (B₁ ≃+ B₂) where
  toFun e := e.toAddEquiv
  invFun f :=
    { f with
      map_smul' := fun r b ↦ by
        change f (r • b) = r • f b
        have hrb : r • b = r.val • b := by
          conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
        have hrfb : r • f b = r.val • f b := by
          conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
        rw [hrb, map_nsmul, hrfb] }
  left_inv e := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Forward application of `zmodLinearEquivEquivAddEquiv` forgets `ZMod N`-linearity. -/
@[simp, grind =]
theorem zmodLinearEquivEquivAddEquiv_apply (N : ℕ) [NeZero N] {B₁ B₂ : Type*} [AddCommGroup B₁]
    [Module (ZMod N) B₁] [AddCommGroup B₂] [Module (ZMod N) B₂] (e : B₁ ≃ₗ[ZMod N] B₂) :
    zmodLinearEquivEquivAddEquiv N B₁ B₂ e = e.toAddEquiv := (rfl)

@[instance_reducible]
private def zmodModuleOfNsmulEqZero {N : ℕ} (hN1 : 1 < N) {A : Type*} [AddCommGroup A]
    (hN : ∀ a : A, N • a = 0) : Module (ZMod N) A := by
  have : NeZero N := ⟨by omega⟩
  have hmod_smul : ∀ (m : ℕ) (a : A), (m % N) • a = m • a := fun m a ↦ by
    conv_rhs => rw [← Nat.div_add_mod m N, add_nsmul, mul_comm, mul_nsmul', hN, smul_zero, zero_add]
  exact
    { smul := fun r a ↦ r.val • a
      one_smul := fun a ↦ by change (1 : ZMod N).val • a = a; rw [ZMod.val_one'' hN1.ne', one_smul]
      mul_smul := fun r s a ↦ by
        change (r * s).val • a = r.val • (s.val • a)
        rw [ZMod.val_mul, hmod_smul, mul_nsmul']
      smul_zero := fun r ↦ nsmul_zero r.val
      smul_add := fun r a b ↦ nsmul_add a b r.val
      add_smul := fun r s a ↦ by
        change (r + s).val • a = r.val • a + s.val • a
        rw [ZMod.val_add, hmod_smul, add_nsmul]
      zero_smul := fun a ↦ by change (0 : ZMod N).val • a = 0; rw [ZMod.val_zero, zero_smul] }

private lemma maximalIdeal_zmod_prime_pow (p K : ℕ) [Fact p.Prime] [NeZero K] :
    IsLocalRing.maximalIdeal (ZMod (p ^ K)) =
      Ideal.span ({(p : ZMod (p ^ K))} : Set (ZMod (p ^ K))) := by
  have hp : p.Prime := Fact.out
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr NeZero.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  exact (IsLocalRing.eq_maximalIdeal
    (ZMod.isMaximal_span_of_prime hp (dvd_pow_self p (by omega)))).symm

/-- For every prime `p` and `K ≥ 1`, the residue field cardinality `residueCard (ZMod (p ^ K))`
equals `p`. -/
theorem residueCard_zmod_prime_pow (p K : ℕ) [Fact p.Prime] [NeZero K] :
    residueCard (ZMod (p ^ K)) = p := by
  have hp : p.Prime := Fact.out
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr NeZero.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hdvd : p ∣ p ^ K := dvd_pow_self p (by omega)
  have hmax :
      IsLocalRing.maximalIdeal (ZMod (p ^ K)) =
        RingHom.ker (ZMod.castHom hdvd (ZMod p)) := by
    rw [maximalIdeal_zmod_prime_pow, ZMod.ker_castHom_eq_span hdvd]
  let e₁ : IsLocalRing.ResidueField (ZMod (p ^ K)) ≃+*
      (ZMod (p ^ K) ⧸ RingHom.ker (ZMod.castHom hdvd (ZMod p))) :=
    Ideal.quotEquivOfEq hmax
  let e₂ : (ZMod (p ^ K) ⧸ RingHom.ker (ZMod.castHom hdvd (ZMod p))) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective hdvd)
  rw [residueCard_def, Nat.card_congr (e₁.trans e₂).toEquiv, Nat.card_zmod]

private def pTorsionZModPrimePowSuccEquiv (p k : ℕ) [Fact p.Prime] :
    ZMod p ≃ {z : ZMod (p ^ (k + 1)) // (p : ZMod (p ^ (k + 1))) * z = 0} where
  toFun c :=
    ⟨((p ^ k * c.val : ℕ) : ZMod (p ^ (k + 1))), by
      rw [← Nat.cast_mul, show p * (p ^ k * c.val) = p ^ (k + 1) * c.val by ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
  invFun z := ((z.1.val / p ^ k : ℕ) : ZMod p)
  left_inv c := by
    have hp : p.Prime := Fact.out
    have hc_lt : c.val < p := ZMod.val_lt c
    have hlt : p ^ k * c.val < p ^ (k + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hc_lt (pow_pos hp.pos k)
    have hval : (((p ^ k * c.val : ℕ) : ZMod (p ^ (k + 1)))).val = p ^ k * c.val :=
      ZMod.val_natCast_of_lt hlt
    simp only [hval, Nat.mul_div_right _ (pow_pos hp.pos k), ZMod.natCast_zmod_val]
  right_inv z := by
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
    refine Subtype.ext ?_
    have hz0 : ((p * z.1.val : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact z.2
    have hdvd_succ : p ^ (k + 1) ∣ p * z.1.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp hz0
    have hdvd_mul : p * p ^ k ∣ p * z.1.val := by rwa [← pow_succ']
    have hdvd : p ^ k ∣ z.1.val := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd_mul
    have hq_lt : z.1.val / p ^ k < p := by
      have hz_lt : z.1.val < p ^ k * p := by rw [← pow_succ]; exact ZMod.val_lt z.1
      exact Nat.div_lt_of_lt_mul hz_lt
    have hval_q : (((z.1.val / p ^ k : ℕ) : ZMod p)).val = z.1.val / p ^ k :=
      ZMod.val_natCast_of_lt hq_lt
    simp only [hval_q, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

/-- **Vanishing of `cokerDimDiff` over `ZMod (p ^ (k + 1))`**: if `B` is a finite
`ZMod (p ^ (k + 1))`-module annihilated by `p ^ k`, then `cokerDimDiff (ZMod (p ^ (k + 1))) B = 0`
(its minimal generator count and minimal relation count coincide). -/
theorem cokerDimDiff_zmod_prime_pow_succ_eq_zero (p k : ℕ) [Fact p.Prime]
    (B : Type*) [AddCommGroup B] [Module (ZMod (p ^ (k + 1))) B] [Finite B]
    (hk : ∀ b : B, (p ^ k) • b = 0) :
    cokerDimDiff (ZMod (p ^ (k + 1))) B = 0 := by
  have hp : p.Prime := Fact.out
  let R := ZMod (p ^ (k + 1))
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  let r := minGenCount R B
  obtain ⟨ψ, hψ⟩ := exists_surjective_fin_fun_of_finite R B
  have hrel : minRelCount R B = minGenCount R (LinearMap.ker ψ) :=
    minRelCount_eq_minGenCount_ker R hψ
  let N := LinearMap.ker ψ
  let κ := IsLocalRing.ResidueField R
  have : Finite κ := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let _ : Fintype κ := Fintype.ofFinite κ
  let π : N →ₗ[R] (κ ⊗[R] N) := TensorProduct.mk R κ N 1
  have hπ : Function.Surjective π :=
    TensorProduct.mk_surjective R N κ IsLocalRing.residue_surjective
  have : Finite (κ ⊗[R] N) := Finite.of_surjective π hπ
  let _ : Fintype (κ ⊗[R] N) := Fintype.ofFinite (κ ⊗[R] N)
  let mulP : N →ₗ[R] N := LinearMap.lsmul R N (p : R)
  have hker_π : LinearMap.ker π = LinearMap.range mulP := by
    let π' : N →ₗ[R] ((R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] N) :=
      TensorProduct.mk R (R ⧸ IsLocalRing.maximalIdeal R) N 1
    let eQ := TensorProduct.quotTensorEquivQuotSMul (↥N) (IsLocalRing.maximalIdeal R)
    have hker_max : LinearMap.ker π = IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
      change LinearMap.ker π' = _
      ext x
      rw [LinearMap.mem_ker]
      have hx : eQ (π' x) = Submodule.Quotient.mk x :=
        TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (IsLocalRing.maximalIdeal R) x
      rw [← LinearEquiv.map_eq_zero_iff eQ, hx, Submodule.Quotient.mk_eq_zero]
    rw [hker_max, show IsLocalRing.maximalIdeal R = Ideal.span ({(p : R)} : Set R) from
      maximalIdeal_zmod_prime_pow p (k + 1)]
    refine le_antisymm ?_ ?_
    · rw [Submodule.smul_le]
      intro c hc y _
      rw [Ideal.mem_span_singleton] at hc
      obtain ⟨s, rfl⟩ := hc
      exact ⟨s • y, by change (p : R) • (s • y) = ((p : R) * s) • y; rw [mul_smul]⟩
    · rintro _ ⟨y, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) trivial
  have hcard1 : Nat.card N = Nat.card (κ ⊗[R] N) * Nat.card (LinearMap.range mulP) := by
    rw [← hker_π, Submodule.card_eq_card_quotient_mul_card (LinearMap.ker π),
      Nat.card_congr (π.quotKerEquivOfSurjective hπ).toEquiv, mul_comm]
  have hcard2 : Nat.card N = Nat.card (LinearMap.range mulP) * Nat.card (LinearMap.ker mulP) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker mulP),
      Nat.card_congr mulP.quotKerEquivRange.toEquiv, mul_comm]
  have hrange_pos : 0 < Nat.card (LinearMap.range mulP) := Nat.card_pos
  have hcard_eq : Nat.card (κ ⊗[R] N) = Nat.card (LinearMap.ker mulP) :=
    Nat.mul_right_cancel hrange_pos (by rw [← hcard1, hcard2, mul_comm])
  have hcard_ten : Nat.card (κ ⊗[R] N) = p ^ minGenCount R N := by
    let b := Module.Free.chooseBasis κ (κ ⊗[R] N)
    have : Finite (Module.Free.ChooseBasisIndex κ (κ ⊗[R] N)) :=
      Finite.of_injective b b.linearIndependent.injective
    let _ : Fintype (Module.Free.ChooseBasisIndex κ (κ ⊗[R] N)) := Fintype.ofFinite _
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Module.Free.ChooseBasisIndex κ (κ ⊗[R] N)),
      ← Module.finrank_eq_card_basis b, ← residueCard_def,
      residueCard_zmod_prime_pow p (k + 1), minGenCount_def R (↥N)]
  have hp_tor_mem : ∀ v : Fin r → R, (∀ i, (p : R) * v i = 0) → v ∈ N := fun v hv ↦ by
    have hv_pow : v = (p ^ k) • fun i ↦ ((v i).val / p ^ k : R) := by
      ext i
      have h_eq := (pTorsionZModPrimePowSuccEquiv p k).right_inv ⟨v i, hv i⟩
      have h_val : v i = ((p ^ k * ((v i).val / p ^ k : ℕ) : ℕ) : R) := by
        have hq_lt : (v i).val / p ^ k < p := by
          have hz_lt : (v i).val < p ^ k * p := by
            rw [← pow_succ]; exact ZMod.val_lt (v i)
          exact Nat.div_lt_of_lt_mul hz_lt
        have hval_q : ((((v i).val / p ^ k : ℕ) : ZMod p)).val = (v i).val / p ^ k :=
          ZMod.val_natCast_of_lt hq_lt
        have := congr_arg Subtype.val h_eq
        dsimp only [pTorsionZModPrimePowSuccEquiv] at this
        rw [hval_q] at this
        exact this.symm
      rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, ← Nat.cast_mul]
      exact h_val
    rw [LinearMap.mem_ker, hv_pow, map_nsmul, hk]
  let eKer : (Fin r → ZMod p) ≃ LinearMap.ker mulP :=
    { toFun := fun c ↦
        ⟨⟨fun i ↦ (pTorsionZModPrimePowSuccEquiv p k (c i)).1,
            hp_tor_mem _ fun i ↦ (pTorsionZModPrimePowSuccEquiv p k (c i)).2⟩,
          Subtype.ext <| funext fun i ↦ (pTorsionZModPrimePowSuccEquiv p k (c i)).2⟩
      invFun := fun x i ↦
        (pTorsionZModPrimePowSuccEquiv p k).symm
          ⟨x.1.1 i, congr_fun (congr_arg Subtype.val (LinearMap.mem_ker.mp x.2)) i⟩
      left_inv := fun c ↦ funext fun i ↦ by
        exact (pTorsionZModPrimePowSuccEquiv p k).symm_apply_apply (c i)
      right_inv := fun x ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦
        congr_arg Subtype.val ((pTorsionZModPrimePowSuccEquiv p k).apply_symm_apply _) }
  have hcard_ker_mulP : Nat.card (LinearMap.ker mulP) = p ^ r := by
    rw [← Nat.card_congr eKer, Nat.card_pi]
    simp
  have hpow_eq : p ^ minGenCount R N = p ^ r := by
    rw [← hcard_ten, hcard_eq, hcard_ker_mulP]
  have hmin_eq : minGenCount R N = r := Nat.pow_right_injective hp.two_le hpow_eq
  rw [cokerDimDiff_def, hrel, hmin_eq]
  change (r : ℤ) - (r : ℤ) = 0
  omega

/-- Normalizing constant `c_u = ∏_{i = u + 1}^∞ (1 - p^{-i})` for the generalized
Friedman–Washington distribution over `ℤ_[p]`. -/
noncomputable def cohenLenstraPadicConst (p u : ℕ) : ℝ :=
  ∏' i : ℕ, (1 - ((p : ℝ) ^ (u + 1 + i))⁻¹)

/-- Definitional unfolding of `cohenLenstraPadicConst`. -/
theorem cohenLenstraPadicConst_def (p u : ℕ) :
    cohenLenstraPadicConst p u = ∏' i : ℕ, (1 - ((p : ℝ) ^ (u + 1 + i))⁻¹) := (rfl)

/-- At `u = 0`, `cohenLenstraPadicConst p 0` coincides with
`NumberTheory.CohenLenstra.cohenLenstraConst p`. -/
@[simp, grind =]
theorem cohenLenstraPadicConst_zero (p : ℕ) :
    cohenLenstraPadicConst p 0 = NumberTheory.CohenLenstra.cohenLenstraConst p := by
  rw [cohenLenstraPadicConst_def, NumberTheory.CohenLenstra.cohenLenstraConst_def]
  congr 1; ext i; rw [show 0 + 1 + i = i + 1 by omega]

/-- Generalized Cohen–Lenstra weight `c_u / (|A|^u |Aut(A)|)` for a finite additive abelian group
`A` and aspect-ratio offset `u : ℕ` at prime `p` (`[Finite A]` guards against `Nat.card = 0` on
infinite groups). -/
@[nolint unusedArguments]
noncomputable def cohenLenstraPadicWeight (p u : ℕ) (A : Type*) [AddCommGroup A] [Finite A] : ℝ :=
  cohenLenstraPadicConst p u / ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃+ A) : ℝ))

/-- Definitional unfolding of `cohenLenstraPadicWeight`. -/
theorem cohenLenstraPadicWeight_def (p u : ℕ) (A : Type*) [AddCommGroup A] [Finite A] :
    cohenLenstraPadicWeight p u A =
      cohenLenstraPadicConst p u / ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃+ A) : ℝ)) := (rfl)

/-- At `u = 0`, `cohenLenstraPadicWeight p 0 A` coincides with
`NumberTheory.CohenLenstra.cohenLenstraWeight p A`. -/
@[simp, grind =]
theorem cohenLenstraPadicWeight_zero (p : ℕ) (A : Type*) [AddCommGroup A] [Finite A] :
    cohenLenstraPadicWeight p 0 A = NumberTheory.CohenLenstra.cohenLenstraWeight p A := by
  rw [cohenLenstraPadicWeight_def, cohenLenstraPadicConst_zero,
    NumberTheory.CohenLenstra.cohenLenstraWeight_def, pow_zero, one_mul, div_eq_mul_inv]

/-- `cohenLenstraPadicWeight` is invariant under additive group isomorphisms. -/
theorem cohenLenstraPadicWeight_congr {p u : ℕ} {A B : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup B] [Finite B] (e : A ≃+ B) :
    cohenLenstraPadicWeight p u A = cohenLenstraPadicWeight p u B := by
  have heqv : (A ≃+ A) ≃ (B ≃+ B) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp }
  simp only [cohenLenstraPadicWeight_def, Nat.card_congr e.toEquiv, Nat.card_congr heqv]

/-- Over `ZMod (p ^ (k + 1))`, for any finite module `B` annihilated by `p ^ k`,
`cohenLenstraLocalWeight (ZMod (p ^ (k + 1))) u B` equals `cohenLenstraPadicWeight p u B`. -/
theorem cohenLenstraLocalWeight_zmod_prime_pow_succ (p k u : ℕ) [Fact p.Prime]
    (B : Type*) [AddCommGroup B] [Module (ZMod (p ^ (k + 1))) B] [Finite B]
    (hk : ∀ b : B, (p ^ k) • b = 0) :
    cohenLenstraLocalWeight (ZMod (p ^ (k + 1))) u B = cohenLenstraPadicWeight p u B := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  rw [cohenLenstraLocalWeight_def, cokerDimDiff_zmod_prime_pow_succ_eq_zero p k B hk,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, residueCard_zmod_prime_pow p (k + 1),
    Nat.card_congr (zmodLinearEquivEquivAddEquiv (p ^ (k + 1)) B B),
    show ((0 : ℤ) + (u : ℤ) + 1).toNat = u + 1 by omega,
    cohenLenstraPadicWeight_def, cohenLenstraPadicConst_def, div_eq_inv_mul]
  congr 1; congr 1; ext i; rw [inv_pow]

/-- At `u = 0`, `cohenLenstraLocalWeight (ZMod (p ^ (k + 1))) 0 B` equals
`NumberTheory.CohenLenstra.cohenLenstraWeight p B` for any finite module `B` annihilated by
`p ^ k`. -/
theorem cohenLenstraLocalWeight_zmod_prime_pow_succ_zero (p k : ℕ) [Fact p.Prime]
    (B : Type*) [AddCommGroup B] [Module (ZMod (p ^ (k + 1))) B] [Finite B]
    (hk : ∀ b : B, (p ^ k) • b = 0) :
    cohenLenstraLocalWeight (ZMod (p ^ (k + 1))) 0 B =
      NumberTheory.CohenLenstra.cohenLenstraWeight p B := by
  rw [cohenLenstraLocalWeight_zmod_prime_pow_succ p k 0 B hk, cohenLenstraPadicWeight_zero]

/-- Complete algebraic reduction package for any finite additive abelian `p`-group `A`: produces an
exponent `k : ℕ` and a finite `ZMod (p ^ (k + 1))`-module `B` whose local Cohen–Lenstra weight
equals `cohenLenstraPadicWeight p u A` and whose isomorphism class captures
`Nonempty (matrixCoker M ≃+ A)` via reduction modulo `p ^ (k + 1)`. -/
theorem exists_zmodPow_module_reduction_of_isAddPGroup (p u : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃ (k : ℕ) (B : Type) (_ : AddCommGroup B) (_ : Module (ZMod (p ^ (k + 1))) B) (_ : Finite B),
      cohenLenstraLocalWeight (ZMod (p ^ (k + 1))) u B = cohenLenstraPadicWeight p u A ∧
      ∀ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ_[p]),
        Nonempty (matrixCoker M ≃+ A) ↔
          modClass (ZMod (p ^ (k + 1)))
            (matrixCoker (M.map (PadicInt.toZModPow (k + 1)))) =
            modClass (ZMod (p ^ (k + 1))) B := by
  have hp : p.Prime := Fact.out
  obtain ⟨⟨k, lam⟩, ⟨eA⟩, _⟩ := AddCommGroup.existsUnique_partition_nonempty_addEquiv hp A hA
  let B : Type := AddCommGroup.partitionAbelianPGroup p lam
  have hcardB : Nat.card B = p ^ k := AddCommGroup.natCard_partitionAbelianPGroup hp lam
  have hkB : ∀ b : B, (p ^ k) • b = 0 := fun b ↦ by
    let _ : Fintype B := Fintype.ofFinite B
    rw [← hcardB, Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have hkB_succ : ∀ b : B, (p ^ (k + 1)) • b = 0 := fun b ↦ by
    rw [pow_succ', mul_nsmul', hkB, smul_zero]
  have hkA : ∀ a : A, (p ^ k) • a = 0 := fun a ↦ by
    apply eA.injective
    rw [map_zero, map_nsmul, hkB]
  have hp_pow_gt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  let modB : Module (ZMod (p ^ (k + 1))) B := zmodModuleOfNsmulEqZero hp_pow_gt hkB_succ
  refine ⟨k, B, inferInstance, modB, inferInstance, ?_, ?_⟩
  · rw [cohenLenstraLocalWeight_zmod_prime_pow_succ p k u B hkB,
      cohenLenstraPadicWeight_congr eA.symm]
  · intro n m M
    rw [nonempty_matrixCoker_padicInt_addEquiv_iff M hkA (le_refl (k + 1)), modClass_eq_iff]
    refine ⟨fun ⟨e⟩ ↦ ⟨(zmodLinearEquivEquivAddEquiv (p ^ (k + 1)) _ B).symm (e.trans eA)⟩,
      fun ⟨e⟩ ↦ ⟨e.toAddEquiv.trans eA.symm⟩⟩

end ZModPrimePowEvaluation

/-! ### 4. Friedman–Washington asymptotics, `ℤ_[p]` ergodic theorem, and non-concentration -/

section PadicMainTheorems

/-- **Generalized Friedman–Washington theorem**: for any prime `p`, aspect-ratio offset `u : ℕ`,
and finite additive abelian `p`-group `A`, as `n → ∞` the probability that a Haar-uniform
`n × (n + u)` matrix over `ℤ_[p]` has cokernel additively isomorphic to `A` converges to
`cohenLenstraPadicWeight p u A = c_u / (|A|^u |Aut(A)|)`. -/
theorem tendsto_padicUniform_coker_u (p u : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    Tendsto
      (fun n : ℕ ↦
        ((infMatrixMeasure (padicHaarProbMeasure p)).map (infCornerMatrix n (n + u))).real
          {M | Nonempty (matrixCoker M ≃+ A)})
      atTop (𝓝 (cohenLenstraPadicWeight p u A)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, B, _, modB, _, hw, hiff⟩ := exists_zmodPow_module_reduction_of_isAddPGroup p u A hA
  let R := ZMod (p ^ (k + 1))
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  rw [← hw]
  refine (tendsto_uniform_coker_apply_modClass R u B).congr fun n ↦ ?_
  have hm_coker :
      Measurable (fun C : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker C)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hm_map : Measurable (fun M : Matrix (Fin n) (Fin (n + u)) ℤ_[p] ↦
      M.map (PadicInt.toZModPow (k + 1))) :=
    measurable_matrix_map (CohenLenstra.measurable_toZModPow p (k + 1)) n (n + u)
  rw [← infMatrixMeasure_padicHaar_corner_map_toZModPow p n (n + u) (k + 1),
    map_measureReal_apply hm_coker (measurableSet_singleton _),
    map_measureReal_apply hm_map (Set.toFinite _).measurableSet]
  congr 1; ext M
  exact (hiff M).symm

/-- **Friedman–Washington theorem**: for any prime `p` and finite additive abelian `p`-group `A`,
as `n → ∞` the probability that a Haar-uniform `n × n` matrix over `ℤ_[p]` has cokernel additively
isomorphic to `A` converges to `NumberTheory.CohenLenstra.cohenLenstraWeight p A`. -/
theorem tendsto_padicUniform_coker (p : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    Tendsto
      (fun n : ℕ ↦
        ((infMatrixMeasure (padicHaarProbMeasure p)).map (infCornerMatrix n n)).real
          {M | Nonempty (matrixCoker M ≃+ A)})
      atTop (𝓝 (NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := by
  simpa [cohenLenstraPadicWeight_zero] using tendsto_padicUniform_coker_u p 0 A hA

/-- **Almost-sure ergodic theorem for Haar-uniform infinite random matrices over `ℤ_[p]`**: for
any prime `p`, aspect-ratio offset `u : ℕ`, and finite additive abelian `p`-group `A`, almost
surely under `infMatrixMeasure (padicHaarProbMeasure p)` the empirical frequency of `1 ≤ i ≤ N`
for which the top-left `i × (i + u)` corner has cokernel additively isomorphic to `A` converges to
`cohenLenstraPadicWeight p u A`. -/
theorem ae_tendsto_cesaro_padicUniform_coker_indicator (p u : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∀ᵐ M ∂infMatrixMeasure (padicHaarProbMeasure p),
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)}.indicator
            (1 : Matrix (Fin i) (Fin (i + u)) ℤ_[p] → ℝ) (infCornerMatrix i (i + u) M))
        atTop (𝓝 (cohenLenstraPadicWeight p u A)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, B, _, modB, _, hw, hiff⟩ := exists_zmodPow_module_reduction_of_isAddPGroup p u A hA
  let R := ZMod (p ^ (k + 1))
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  let Φ : InfMatrix ℤ_[p] → InfMatrix R := fun M ij ↦ PadicInt.toZModPow (k + 1) (M ij)
  have hΦ : Measurable Φ := measurable_infMatrix_map (CohenLenstra.measurable_toZModPow p (k + 1))
  have haeR := ae_tendsto_cesaro_cokerCornerProcess_indicator R u B
  rw [← infMatrixMeasure_padicHaar_map_toZModPow p (k + 1)] at haeR
  filter_upwards [ae_of_ae_map hΦ.aemeasurable haeR] with M hM
  rw [← hw]
  refine hM.congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcorner :
      (infCornerMatrix i (i + u) M).map (PadicInt.toZModPow (k + 1)) =
        infCornerMatrix i (i + u) (Φ M) := by
    ext r c; rfl
  have hmem :
      Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃+ A) ↔
        cokerCornerProcess R u (Φ M) i = modClass R B := by
    rw [hiff (infCornerMatrix i (i + u) M), hcorner, cokerCornerProcess_def]
  by_cases hi : Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃+ A)
  · have hc_mem :
        cokerCornerProcess R u (Φ M) i ∈ {c : FinModIsoClass R | c = modClass R B} :=
      hmem.mp hi
    have hB_mem :
        infCornerMatrix i (i + u) M ∈
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)} := hi
    rw [Set.indicator_of_mem hc_mem, Set.indicator_of_mem hB_mem, Pi.one_apply, Pi.one_apply]
  · have hc_nmem :
        cokerCornerProcess R u (Φ M) i ∉ {c : FinModIsoClass R | c = modClass R B} :=
      fun hc ↦ hi (hmem.mpr hc)
    have hB_nmem :
        infCornerMatrix i (i + u) M ∉
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)} := hi
    rw [Set.indicator_of_notMem hc_nmem, Set.indicator_of_notMem hB_nmem]

/-- Square-corner (`u = 0`) specialization of `ae_tendsto_cesaro_padicUniform_coker_indicator`,
converging almost surely to `NumberTheory.CohenLenstra.cohenLenstraWeight p A`. -/
theorem ae_tendsto_cesaro_padicUniform_coker_zero_indicator (p : ℕ) [Fact p.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∀ᵐ M ∂infMatrixMeasure (padicHaarProbMeasure p),
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin i) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)}.indicator
            (1 : Matrix (Fin i) (Fin i) ℤ_[p] → ℝ) (infCornerMatrix i i M))
        atTop (𝓝 (NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := by
  simpa [cohenLenstraPadicWeight_zero] using
    ae_tendsto_cesaro_padicUniform_coker_indicator p 0 A hA

/-- Non-concentration of a measure `ξ` on `ℤ_[p]` on any coset of the maximal ideal `p ℤ_[p]`,
stated equivalently via its mod-`p` pushforward on `ZMod p`. -/
def NotSupportedOnPadicMaximalCoset {p : ℕ} [Fact p.Prime] (ξ : Measure ℤ_[p]) : Prop :=
  ∀ c : ZMod p, (ξ.map PadicInt.toZMod) {c} < 1

/-- Unfolding characterization of `NotSupportedOnPadicMaximalCoset`. -/
@[simp, grind =]
theorem notSupportedOnPadicMaximalCoset_iff {p : ℕ} [Fact p.Prime] (ξ : Measure ℤ_[p]) :
    NotSupportedOnPadicMaximalCoset ξ ↔ ∀ c : ZMod p, (ξ.map PadicInt.toZMod) {c} < 1 :=
  (Iff.rfl)

/-- Definitional unfolding of `NotSupportedOnPadicMaximalCoset`. -/
theorem notSupportedOnPadicMaximalCoset_def {p : ℕ} [Fact p.Prime] (ξ : Measure ℤ_[p]) :
    NotSupportedOnPadicMaximalCoset ξ ↔ ∀ c : ZMod p, (ξ.map PadicInt.toZMod) {c} < 1 :=
  (Iff.rfl)

/-- Equivalence between `NotSupportedOnPadicMaximalCoset ξ` and non-concentration on every coset of
`IsLocalRing.maximalIdeal ℤ_[p]`. -/
theorem notSupportedOnPadicMaximalCoset_iff_maximalIdeal_coset {p : ℕ} [Fact p.Prime]
    (ξ : Measure ℤ_[p]) :
    NotSupportedOnPadicMaximalCoset ξ ↔
      ∀ x : ℤ_[p], ξ ((x + ·) '' (IsLocalRing.maximalIdeal ℤ_[p] : Set ℤ_[p])) < 1 := by
  have hmax : ∀ z : ℤ_[p], z ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ PadicInt.toZMod z = 0 := fun z ↦ by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.not_isUnit_iff_dvd,
      PadicInt.toZMod_eq_zero_iff_dvd]
  have hcoset : ∀ x : ℤ_[p],
      (x + ·) '' (IsLocalRing.maximalIdeal ℤ_[p] : Set ℤ_[p]) =
        PadicInt.toZMod ⁻¹' {PadicInt.toZMod x} := fun x ↦ by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [map_add, (hmax z).mp hz, add_zero]
    · refine ⟨y - x, ?_, add_sub_cancel x y⟩
      rw [hmax, map_sub, hy, sub_self]
  refine ⟨fun h x ↦ ?_, fun h c ↦ ?_⟩
  · rw [hcoset x, ← Measure.map_apply (measurable_toZMod p) (measurableSet_singleton _)]
    exact h (PadicInt.toZMod x)
  · have hc : PadicInt.toZMod (c.val : ℤ_[p]) = c := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [Measure.map_apply (measurable_toZMod p) (measurableSet_singleton c), ← hc, ← hcoset]
    exact h (c.val : ℤ_[p])

/-- `padicHaarProbMeasure p` satisfies `NotSupportedOnPadicMaximalCoset`. -/
theorem notSupportedOnPadicMaximalCoset_padicHaarProbMeasure (p : ℕ) [Fact p.Prime] :
    NotSupportedOnPadicMaximalCoset (padicHaarProbMeasure p) := by
  have hp : p.Prime := Fact.out
  intro c
  have hdvd : p ∣ p ^ 1 := dvd_pow_self p one_ne_zero
  let e : ZMod (p ^ 1) ≃ ZMod p :=
    { toFun := ZMod.castHom hdvd (ZMod p)
      invFun := fun y ↦ (y.val : ZMod (p ^ 1))
      left_inv := fun x ↦ by
        have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
        have hx_lt : x.val < p := by simpa [pow_one] using ZMod.val_lt x
        have hcast : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        dsimp only
        rw [hcast, ZMod.val_natCast_of_lt hx_lt, ZMod.natCast_zmod_val]
      right_inv := fun y ↦ by simp }
  have hcomp : PadicInt.toZMod (p := p) = e ∘ PadicInt.toZModPow 1 := by
    funext x
    change PadicInt.toZMod x = ZMod.cast (PadicInt.toZModPow 1 x)
    exact (PadicInt.cast_toZModPow_eq_toZMod one_ne_zero x).symm
  have hm_e : Measurable e := fun _ _ ↦ trivial
  rw [hcomp, ← Measure.map_map hm_e (CohenLenstra.measurable_toZModPow p 1),
    padicHaarProbMeasure_map_toZModPow p 1, uniformFinMeasure_map_equiv e,
    uniformFinMeasure_singleton, ZMod.card]
  exact ENNReal.inv_lt_one.mpr (by exact_mod_cast hp.one_lt)

/-- **Mod-`p ^ K` pushforward of `NotSupportedOnPadicMaximalCoset`**: if a probability measure `ξ`
on `ℤ_[p]` satisfies `NotSupportedOnPadicMaximalCoset ξ`, then for every `K ≥ 1` its mod-`p ^ K`
pushforward `ξ.map (PadicInt.toZModPow K)` satisfies `NotSupportedOnAddSubgroupCoset` on
`ZMod (p ^ K)`. -/
theorem notSupportedOnAddSubgroupCoset_map_toZModPow_of_padicMaximalCoset
    {p : ℕ} [Fact p.Prime] {ξ : Measure ℤ_[p]} (hξ : NotSupportedOnPadicMaximalCoset ξ)
    {K : ℕ} (hK : 1 ≤ K) :
    NotSupportedOnAddSubgroupCoset (ξ.map (PadicInt.toZModPow K)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hdvd : p ∣ p ^ K := dvd_pow_self p (by omega)
  let π : ZMod (p ^ K) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  rw [notSupportedOnAddSubgroupCoset_def]
  intro H hH c
  have hH_ker : ∀ x ∈ H, π x = 0 := fun x hx ↦ by
    by_contra hx0
    have hndvd : ¬ (p ∣ x.val) := by
      intro hd
      apply hx0
      rw [← ZMod.natCast_zmod_val x, map_natCast]
      exact (ZMod.natCast_eq_zero_iff x.val p).mpr hd
    have hcop : (x.val).Coprime (p ^ K) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right K
    have hunit : IsUnit x := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
      exact hcop
    obtain ⟨u, rfl⟩ := hunit
    have h1_mem : (1 : ZMod (p ^ K)) ∈ H := by
      have hmul : ((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) * (u : ZMod (p ^ K)) = 1 :=
        Units.inv_mul u
      rw [← ZMod.natCast_zmod_val ((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)),
        ← smul_eq_mul, Nat.cast_smul_eq_nsmul] at hmul
      rw [← hmul]
      exact H.nsmul_mem hx _
    refine hH (eq_top_iff.mpr fun y _ ↦ ?_)
    have hy : y = y.val • (1 : ZMod (p ^ K)) := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ K)), smul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hy]
    exact H.nsmul_mem h1_mem y.val
  have hsub : (c + ·) '' (H : Set (ZMod (p ^ K))) ⊆ π ⁻¹' {π c} := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, hH_ker x hx, add_zero]
  have hm_π : Measurable π := fun _ _ ↦ trivial
  have hcomp : π ∘ PadicInt.toZModPow K = PadicInt.toZMod := by
    funext w
    change ZMod.cast (PadicInt.toZModPow K w) = PadicInt.toZMod w
    exact PadicInt.cast_toZModPow_eq_toZMod (by omega) w
  calc (ξ.map (PadicInt.toZModPow K)) ((c + ·) '' (H : Set (ZMod (p ^ K))))
      ≤ (ξ.map (PadicInt.toZModPow K)) (π ⁻¹' {π c}) := measure_mono hsub
    _ = ((ξ.map (PadicInt.toZModPow K)).map π) {π c} :=
        (Measure.map_apply hm_π (measurableSet_singleton _)).symm
    _ = (ξ.map (π ∘ PadicInt.toZModPow K)) {π c} :=
        congr_arg (· {π c}) (Measure.map_map hm_π (CohenLenstra.measurable_toZModPow p K))
    _ = (ξ.map PadicInt.toZMod) {π c} := by rw [hcomp]
    _ < 1 := hξ (π c)

/-- **Asymptotic cokernel universality for i.i.d. random matrices over `ℤ_[p]`**: for any prime `p`,
aspect-ratio offset `u : ℕ`, Borel probability measure `ξ` on `ℤ_[p]` satisfying
`NotSupportedOnPadicMaximalCoset ξ`, and finite additive abelian `p`-group `A`, as `n → ∞` the
probability that an `n × (n + u)` i.i.d. `ξ`-random matrix over `ℤ_[p]` has cokernel additively
isomorphic to `A` converges to `cohenLenstraPadicWeight p u A`. -/
theorem tendsto_padicIid_coker_u (p u : ℕ) [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (hξ : NotSupportedOnPadicMaximalCoset ξ)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    Tendsto
      (fun n : ℕ ↦
        ((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))).real
          {M | Nonempty (matrixCoker M ≃+ A)})
      atTop (𝓝 (cohenLenstraPadicWeight p u A)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, B, _, modB, _, hw, hiff⟩ := exists_zmodPow_module_reduction_of_isAddPGroup p u A hA
  let R := ZMod (p ^ (k + 1))
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  let ξR : Measure R := ξ.map (PadicInt.toZModPow (k + 1))
  have : IsProbabilityMeasure ξR :=
    (Measure.isProbabilityMeasure_map_iff
      (CohenLenstra.measurable_toZModPow p (k + 1)).aemeasurable).mpr inferInstance
  have hξR : NotSupportedOnIdealOrUnitSubringCoset ξR :=
    notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring
      (notSupportedOnAddSubgroupCoset_map_toZModPow_of_padicMaximalCoset hξ (Nat.le_add_left 1 k))
  rw [← hw]
  refine (tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight R ξR hξR u B).congr fun n ↦ ?_
  have hm_map : Measurable (fun M : Matrix (Fin n) (Fin (n + u)) ℤ_[p] ↦
      M.map (PadicInt.toZModPow (k + 1))) :=
    measurable_matrix_map (CohenLenstra.measurable_toZModPow p (k + 1)) n (n + u)
  rw [← infMatrixMeasure_corner_map_toZModPow ξ n (n + u) (k + 1),
    map_measureReal_apply hm_map (Set.toFinite _).measurableSet]
  congr 1; ext M
  change Nonempty (matrixCoker (M.map (PadicInt.toZModPow (k + 1))) ≃ₗ[R] B) ↔
    Nonempty (matrixCoker M ≃+ A)
  rw [← modClass_eq_iff]
  exact (hiff M).symm

/-- Square-matrix (`u = 0`) specialization of `tendsto_padicIid_coker_u`, converging to
`NumberTheory.CohenLenstra.cohenLenstraWeight p A`. -/
theorem tendsto_padicIid_coker (p : ℕ) [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (hξ : NotSupportedOnPadicMaximalCoset ξ)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    Tendsto
      (fun n : ℕ ↦
        ((infMatrixMeasure ξ).map (infCornerMatrix n n)).real
          {M | Nonempty (matrixCoker M ≃+ A)})
      atTop (𝓝 (NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := by
  simpa [cohenLenstraPadicWeight_zero] using tendsto_padicIid_coker_u p 0 ξ hξ A hA

/-- **Almost-sure Cesàro ergodic universality for infinite i.i.d. random matrices over `ℤ_[p]`**:
for any prime `p`, aspect-ratio offset `u : ℕ`, Borel probability measure `ξ` on `ℤ_[p]` satisfying
`NotSupportedOnPadicMaximalCoset ξ`, and finite additive abelian `p`-group `A`, almost surely under
`infMatrixMeasure ξ` the empirical frequency of `1 ≤ i ≤ N` for which `infCornerMatrix i (i + u) M`
has cokernel additively isomorphic to `A` converges to `cohenLenstraPadicWeight p u A`. -/
theorem ae_tendsto_cesaro_padicIid_coker_indicator (p u : ℕ) [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (hξ : NotSupportedOnPadicMaximalCoset ξ)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)}.indicator
            (1 : Matrix (Fin i) (Fin (i + u)) ℤ_[p] → ℝ) (infCornerMatrix i (i + u) M))
        atTop (𝓝 (cohenLenstraPadicWeight p u A)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, B, _, modB, _, hw, hiff⟩ := exists_zmodPow_module_reduction_of_isAddPGroup p u A hA
  let R := ZMod (p ^ (k + 1))
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  let ξR : Measure R := ξ.map (PadicInt.toZModPow (k + 1))
  have : IsProbabilityMeasure ξR :=
    (Measure.isProbabilityMeasure_map_iff
      (CohenLenstra.measurable_toZModPow p (k + 1)).aemeasurable).mpr inferInstance
  have hξR : NotSupportedOnIdealOrUnitSubringCoset ξR :=
    notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring
      (notSupportedOnAddSubgroupCoset_map_toZModPow_of_padicMaximalCoset hξ (Nat.le_add_left 1 k))
  let Φ : InfMatrix ℤ_[p] → InfMatrix R := fun M ij ↦ PadicInt.toZModPow (k + 1) (M ij)
  have hΦ : Measurable Φ := measurable_infMatrix_map (CohenLenstra.measurable_toZModPow p (k + 1))
  have haeR := ae_tendsto_cesaro_iid_cokerCornerProcess_modClass R ξR hξR u B
  rw [← infMatrixMeasure_map_toZModPow ξ (k + 1)] at haeR
  filter_upwards [ae_of_ae_map hΦ.aemeasurable haeR] with M hM
  rw [← hw]
  refine hM.congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcorner :
      (infCornerMatrix i (i + u) M).map (PadicInt.toZModPow (k + 1)) =
        infCornerMatrix i (i + u) (Φ M) := by
    ext r c; rfl
  have hmem :
      Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃+ A) ↔
        cokerCornerProcess R u (Φ M) i = modClass R B := by
    rw [hiff (infCornerMatrix i (i + u) M), hcorner, cokerCornerProcess_def]
  by_cases hi : Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃+ A)
  · have hc_mem :
        cokerCornerProcess R u (Φ M) i ∈ ({modClass R B} : Set (FinModIsoClass R)) :=
      Set.mem_singleton_iff.mpr (hmem.mp hi)
    have hB_mem :
        infCornerMatrix i (i + u) M ∈
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)} := hi
    rw [Set.indicator_of_mem hc_mem, Set.indicator_of_mem hB_mem, Pi.one_apply, Pi.one_apply]
  · have hc_nmem :
        cokerCornerProcess R u (Φ M) i ∉ ({modClass R B} : Set (FinModIsoClass R)) :=
      mt Set.mem_singleton_iff.mp fun hc ↦ hi (hmem.mpr hc)
    have hB_nmem :
        infCornerMatrix i (i + u) M ∉
          {B : Matrix (Fin i) (Fin (i + u)) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)} := hi
    rw [Set.indicator_of_notMem hc_nmem, Set.indicator_of_notMem hB_nmem]

/-- Square-corner (`u = 0`) specialization of `ae_tendsto_cesaro_padicIid_coker_indicator`,
converging almost surely to `NumberTheory.CohenLenstra.cohenLenstraWeight p A`. -/
theorem ae_tendsto_cesaro_padicIid_coker_zero_indicator (p : ℕ) [Fact p.Prime] (ξ : Measure ℤ_[p])
    [IsProbabilityMeasure ξ] (hξ : NotSupportedOnPadicMaximalCoset ξ)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin i) ℤ_[p] | Nonempty (matrixCoker B ≃+ A)}.indicator
            (1 : Matrix (Fin i) (Fin i) ℤ_[p] → ℝ) (infCornerMatrix i i M))
        atTop (𝓝 (NumberTheory.CohenLenstra.cohenLenstraWeight p A)) := by
  simpa [cohenLenstraPadicWeight_zero] using
    ae_tendsto_cesaro_padicIid_coker_indicator p 0 ξ hξ A hA

/-- Discrete `{0, 1}`-valued Bernoulli probability measure `(1 / 2) • (δ_0 + δ_1)` on `ℤ_[p]`,
witnessing a non-Haar Borel probability law satisfying `NotSupportedOnPadicMaximalCoset`. -/
noncomputable def padicBernoulliMeasure (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℤ_[p]) + Measure.dirac (1 : ℤ_[p]))

/-- Definitional unfolding of `padicBernoulliMeasure`. -/
theorem padicBernoulliMeasure_def (p : ℕ) [Fact p.Prime] :
    padicBernoulliMeasure p =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℤ_[p]) + Measure.dirac (1 : ℤ_[p])) := (rfl)

instance instIsProbabilityMeasurePadicBernoulliMeasure (p : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (padicBernoulliMeasure p) where
  measure_univ := by
    rw [padicBernoulliMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem trivial, Set.indicator_of_mem trivial, Pi.one_apply, Pi.one_apply,
      smul_eq_mul, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `padicBernoulliMeasure p` is not concentrated on any coset of the maximal ideal `p ℤ_[p]`. -/
theorem notSupportedOnPadicMaximalCoset_padicBernoulliMeasure (p : ℕ) [Fact p.Prime] :
    NotSupportedOnPadicMaximalCoset (padicBernoulliMeasure p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h01 : (0 : ZMod p) ≠ 1 := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    exact zero_ne_one
  intro c
  rw [Measure.map_apply (measurable_toZMod p) (measurableSet_singleton c),
    padicBernoulliMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ ((measurable_toZMod p) (measurableSet_singleton c)),
    Measure.dirac_apply' _ ((measurable_toZMod p) (measurableSet_singleton c)), smul_eq_mul]
  by_cases hc0 : (0 : ℤ_[p]) ∈ PadicInt.toZMod ⁻¹' {c}
  · have hc0' : c = 0 := by simpa using hc0.symm
    have hc1 : (1 : ℤ_[p]) ∉ PadicInt.toZMod ⁻¹' {c} := by
      simp [hc0', h01.symm]
    rw [Set.indicator_of_mem hc0, Set.indicator_of_notMem hc1, Pi.one_apply]
    simp [ENNReal.inv_lt_one]
  · rw [Set.indicator_of_notMem hc0, zero_add]
    by_cases hc1 : (1 : ℤ_[p]) ∈ PadicInt.toZMod ⁻¹' {c}
    · rw [Set.indicator_of_mem hc1, Pi.one_apply]; simp [ENNReal.inv_lt_one]
    · rw [Set.indicator_of_notMem hc1]; simp

/-- `padicBernoulliMeasure p` is strictly distinct from `padicHaarProbMeasure p`. -/
theorem padicBernoulliMeasure_ne_padicHaarProbMeasure (p : ℕ) [Fact p.Prime] :
    padicBernoulliMeasure p ≠ padicHaarProbMeasure p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro heq
  have hsub : ({(0 : ℤ_[p])} : Set ℤ_[p]) ⊆ PadicInt.toZModPow 2 ⁻¹' {0} := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp
  have hhaar_le : padicHaarProbMeasure p {(0 : ℤ_[p])} ≤ ((p ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    calc padicHaarProbMeasure p {(0 : ℤ_[p])}
        ≤ padicHaarProbMeasure p (PadicInt.toZModPow 2 ⁻¹' {0}) := measure_mono hsub
      _ = ((padicHaarProbMeasure p).map (PadicInt.toZModPow 2)) {0} :=
          (Measure.map_apply (CohenLenstra.measurable_toZModPow p 2)
            (measurableSet_singleton 0)).symm
      _ = (uniformFinMeasure (ZMod (p ^ 2))) {0} := by rw [padicHaarProbMeasure_map_toZModPow]
      _ = ((p ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by rw [uniformFinMeasure_singleton, ZMod.card]
  have hbern : padicBernoulliMeasure p {(0 : ℤ_[p])} = (2 : ℝ≥0∞)⁻¹ := by
    rw [padicBernoulliMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem rfl, Set.indicator_of_notMem one_ne_zero,
      Pi.one_apply, add_zero, smul_eq_mul, mul_one]
  rw [← heq, hbern] at hhaar_le
  have hp2 : (2 : ℝ≥0∞) < ((p ^ 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 < p ^ 2 by nlinarith [hp.two_le])
  exact not_lt_of_ge hhaar_le (ENNReal.inv_lt_inv.mpr hp2)

end PadicMainTheorems

end Papers.arxiv_2609_10894
