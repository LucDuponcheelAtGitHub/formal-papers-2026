module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.InformationTheory.Coding.Basic

import PaperLib.Combinatorics.SimpleGraph.MatrixProductFactorization.CayleyGraph
import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Harmonic Translation Framework and Quantum Capacity Definitions

Core definitions and foundational identities for `arXiv:2603.22336v1`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:
1. Finite-field trace additive character `traceChar`, computational basis `compKet`, Fourier basis
   `fourierVec`, and unitary QFT `qftV` on `EuclideanSpace ℂ (Fin n → F)`.
2. Diagonal phase operators `phaseOp` (`Z^ω`), bit-flip shift operators `bitOp` (`X^a`), and
   mixed Pauli operators `pauliOp` (`X^a Z^b`).
3. Fourier-support codes `fourierSupportCode` (`C(S)`), computational-support codes
   `compSupportCode`, and orthogonal projectors (paired with canonical uniform Hamming balls
   `TauCeti.hammingBall (0 : Fin n → F) t`).
4. Operational error detection `Detects` and CPTP Kraus recovery `Corrects`, dual-isolated codes
   `IsDualIsolated`, structured Cayley graphs `cayleyNoiseGraph` (`Γ_Ω`), phase capacities
   `maxPhaseCapacity` / `maxUniformPhaseCapacity`, and affine supports `IsAffineSupport`.

## Main declarations
* `traceChar`, `traceChar_isPrimitive`, `sum_traceChar_dotProduct`
* `compKet`, `fourierNormFactor`, `fourierVec`, `fourierBasis`, `qftV`
* `phaseOp`, `bitOp`, `pauliOp`
* `fourierSupportCode`, `compSupportCode`
* `Detects`, `IsCPTP`, `RecoversChannel`, `Corrects`, `IsDualIsolated`
* `noiseDiffSet`, `cayleyNoiseGraph`, `maxPhaseCapacity`, `maxUniformPhaseCapacity`
* `IsAffineSupport`
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Pointwise

/-! ### 1. Finite-field trace character and orthogonality -/

section TraceChar

private lemma ringChar_neZero_of_finite (F : Type*) [Field F] [Finite F] :
    NeZero (ringChar F) :=
  ⟨CharP.ringChar_ne_zero_of_finite F⟩

/-- Canonical additive character `ψ(a) = exp (2 * π * I * (Tr_{F/F_p}(a)).val / p)` of a finite
field `F` of characteristic `p = ringChar F`, matching Section 2.1 of `arXiv:2603.22336v1`. -/
noncomputable def traceChar (F : Type*) [Field F] [Finite F] : AddChar F ℂ where
  toFun a :=
    WeylHeisenberg.rootOfUnity (@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F _) a)
  map_zero_eq_one' := by
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
    rw [map_zero, WeylHeisenberg.rootOfUnity_zero]
  map_add_eq_mul' a b := by
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
    have : NeZero (ringChar F) := ringChar_neZero_of_finite F
    rw [map_add, WeylHeisenberg.rootOfUnity_add]

theorem traceChar_def (F : Type*) [Field F] [Finite F] (a : F) :
    traceChar F a =
      WeylHeisenberg.rootOfUnity (@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F _) a) :=
  by unfold traceChar; rfl

@[simp]
theorem traceChar_neg (F : Type*) [Field F] [Finite F] (a : F) :
    traceChar F (-a) = (traceChar F a)⁻¹ := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  have : NeZero (ringChar F) := ringChar_neZero_of_finite F
  rw [traceChar_def, traceChar_def, map_neg, WeylHeisenberg.rootOfUnity_neg]

@[simp]
theorem traceChar_star (F : Type*) [Field F] [Finite F] (a : F) :
    star (traceChar F a) = traceChar F (-a) := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  have : NeZero (ringChar F) := ringChar_neZero_of_finite F
  rw [traceChar_def, traceChar_def, map_neg, WeylHeisenberg.rootOfUnity_star]

theorem traceChar_mul_star (F : Type*) [Field F] [Finite F] (a : F) :
    traceChar F a * star (traceChar F a) = 1 := by
  rw [traceChar_star, traceChar_neg, mul_inv_cancel₀]
  rw [traceChar_def, WeylHeisenberg.rootOfUnity_def]
  exact Complex.exp_ne_zero _

theorem star_mul_traceChar (F : Type*) [Field F] [Finite F] (a : F) :
    star (traceChar F a) * traceChar F a = 1 := by
  rw [mul_comm, traceChar_mul_star]

theorem norm_traceChar (F : Type*) [Field F] [Finite F] (a : F) :
    ‖traceChar F a‖ = 1 := by
  rw [traceChar_def, WeylHeisenberg.rootOfUnity_def]
  have hre :
      (2 * (Real.pi : ℂ) * Complex.I *
        ((@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F _) a).val : ℂ) /
        ((ringChar F : ℕ) : ℂ)).re = 0 := by
    have h1 :
        (2 * (Real.pi : ℂ) * Complex.I *
          ((@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F _) a).val : ℂ) /
          ((ringChar F : ℕ) : ℂ)) =
          ((2 * Real.pi *
            ((@Algebra.trace (ZMod (ringChar F)) F _ _ (ZMod.algebra F _) a).val : ℝ) /
            ((ringChar F : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- `traceChar F` is a primitive additive character on `F`. -/
theorem traceChar_isPrimitive (F : Type*) [Field F] [Finite F] :
    (traceChar F).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  have : NeZero (ringChar F) := ringChar_neZero_of_finite F
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [one_mul] at hb
  refine AddChar.ne_one_iff.mpr ⟨b, fun h1 => hb ?_⟩
  rw [traceChar_def, WeylHeisenberg.rootOfUnity_eq_one_iff] at h1
  exact h1

/-- Orthogonal character sum over `Fin n → F` via `TauCeti.AddChar.sum_apply_dotProduct`. -/
theorem sum_traceChar_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (v : Fin n → F) :
    ∑ z : Fin n → F, traceChar F (v ⬝ᵥ z) =
      if v = 0 then ((Fintype.card F : ℂ) ^ n) else 0 := by
  classical
  simpa [Fintype.card_fun, Fintype.card_fin] using
    AddChar.sum_apply_dotProduct (ι := Fin n) (R := F) (S := ℂ) (traceChar_isPrimitive F) v

private lemma traceChar_zmod_aux (p r : ℕ) [Fact p.Prime] (hrc : r = p) (a : ZMod p) :
    ∀ (_hrp : Fact r.Prime) (alg : Algebra (ZMod r) (ZMod p)),
      WeylHeisenberg.rootOfUnity (@Algebra.trace (ZMod r) (ZMod p) _ _ alg a) =
        WeylHeisenberg.rootOfUnity a := by
  subst hrc
  intro _hrp alg
  have htr : @Algebra.trace (ZMod r) (ZMod r) _ _ alg a = a := by
    have hsum := @FiniteField.algebraMap_trace_eq_sum_pow (ZMod r) (ZMod r) _ _ _ alg a
    have hrk : @Module.finrank (ZMod r) (ZMod r) _ _ alg.toModule = 1 := by
      have hcard := @Module.card_eq_pow_finrank (ZMod r) (ZMod r) _ _ alg.toModule _ _
      rw [ZMod.card r] at hcard
      have hp1 : 1 < r := Nat.Prime.one_lt Fact.out
      exact (Nat.pow_right_injective hp1 (by simpa [pow_one] using hcard)).symm
    rw [hrk, Finset.sum_range_one, pow_zero, pow_one] at hsum
    have halg : @algebraMap (ZMod r) (ZMod r) _ _ alg = RingHom.id (ZMod r) :=
      Subsingleton.elim _ _
    simpa [halg] using hsum
  rw [htr]

@[simp]
theorem traceChar_zmod {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    traceChar (ZMod p) a = WeylHeisenberg.rootOfUnity a := by
  rw [traceChar_def]
  have hrc : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hrp : Fact (ringChar (ZMod p)).Prime := ⟨by rw [hrc]; exact Fact.out⟩
  have hcp : CharP (ZMod p) (ringChar (ZMod p)) := ringChar.charP (ZMod p)
  exact traceChar_zmod_aux p (ringChar (ZMod p)) hrc a hrp
    (@ZMod.algebra (ZMod p) _ (ringChar (ZMod p)) hcp)

theorem traceChar_zmod_two (a : ZMod 2) :
    traceChar (ZMod 2) a = if a = 0 then 1 else -1 := by
  rw [traceChar_zmod]
  by_cases ha : a = 0
  · subst ha; simp [WeylHeisenberg.rootOfUnity_zero]
  · have ha1 : a = 1 := by revert a ha; decide
    subst ha1
    have hval : (1 : ZMod 2).val = 1 := rfl
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, WeylHeisenberg.rootOfUnity_def, hval]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

end TraceChar

/-! ### 2. Computational basis, Fourier basis, and QFT -/

section BasesAndQFT

/-- The computational basis vector `|x⟩` in `EuclideanSpace ℂ (Fin n → F)`. -/
noncomputable def compKet {F : Type*} [Fintype F] {n : ℕ} (x : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) :=
  EuclideanSpace.basisFun (Fin n → F) ℂ x

theorem compKet_def {F : Type*} [Fintype F] {n : ℕ} (x : Fin n → F) :
    compKet x = EuclideanSpace.basisFun (Fin n → F) ℂ x := by
  unfold compKet; rfl

@[simp]
theorem compKet_apply {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) :
    compKet x y = if y = x then 1 else 0 := by
  rw [compKet_def, EuclideanSpace.basisFun_apply]
  change (Pi.single x (1 : ℂ) : (Fin n → F) → ℂ) y = if y = x then 1 else 0
  simp [Pi.single_apply]

@[simp]
theorem inner_compKet_left {F : Type*} [Fintype F] {n : ℕ} (x : Fin n → F)
    (ψ : EuclideanSpace ℂ (Fin n → F)) :
    ⟪compKet x, ψ⟫_ℂ = ψ x := by
  rw [compKet_def, EuclideanSpace.basisFun_inner]

theorem inner_compKet {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) :
    ⟪compKet x, compKet y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_compKet_left, compKet_apply, eq_comm]

@[simp]
theorem norm_compKet {F : Type*} [Fintype F] {n : ℕ} (x : Fin n → F) : ‖compKet x‖ = 1 := by
  rw [compKet_def]
  exact (EuclideanSpace.basisFun (Fin n → F) ℂ).orthonormal.norm_eq_one x

theorem orthonormal_compKet {F : Type*} [Fintype F] {n : ℕ} :
    Orthonormal ℂ (compKet (F := F) (n := n)) := by
  have h : compKet (F := F) (n := n) = EuclideanSpace.basisFun (Fin n → F) ℂ := by
    ext x y; rw [compKet_def]
  rw [h]
  exact (EuclideanSpace.basisFun (Fin n → F) ℂ).orthonormal

/-- Fourier normalization factor `q^(-n/2) = (√(|F|^n))⁻¹` in `ℂ`. -/
noncomputable def fourierNormFactor (F : Type*) [Fintype F] (n : ℕ) : ℂ :=
  ((Real.sqrt ((Fintype.card F : ℝ) ^ n) : ℝ) : ℂ)⁻¹

theorem fourierNormFactor_def (F : Type*) [Fintype F] (n : ℕ) :
    fourierNormFactor F n = ((Real.sqrt ((Fintype.card F : ℝ) ^ n) : ℝ) : ℂ)⁻¹ := by
  unfold fourierNormFactor; rfl

theorem fourierNormFactor_sq {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    fourierNormFactor F n * fourierNormFactor F n = ((Fintype.card F : ℂ) ^ n)⁻¹ := by
  have hpos : 0 < (Fintype.card F : ℝ) ^ n := by
    have := Fintype.card_pos (α := F); positivity
  have hsq : Real.sqrt ((Fintype.card F : ℝ) ^ n) * Real.sqrt ((Fintype.card F : ℝ) ^ n) =
      (Fintype.card F : ℝ) ^ n := Real.mul_self_sqrt hpos.le
  rw [fourierNormFactor_def, ← mul_inv]
  congr 1
  exact_mod_cast hsq

@[simp]
theorem star_fourierNormFactor (F : Type*) [Fintype F] (n : ℕ) :
    star (fourierNormFactor F n) = fourierNormFactor F n := by
  rw [fourierNormFactor_def]
  simp

private lemma euclideanSpace_sum_apply {α ι : Type*} {n : ℕ} (S : Finset ι)
    (g : ι → EuclideanSpace ℂ (Fin n → α)) (y : Fin n → α) :
    (∑ i ∈ S, g i) y = ∑ i ∈ S, g i y := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma norm_sq_eq_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  change ‖v‖ ^ 2 = ((‖v‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

section FieldFintype

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The Fourier basis vector `|s⟩_F = q^(-n/2) ∑_{x ∈ V} ψ(s · x) |x⟩` in
`EuclideanSpace ℂ (Fin n → F)` (Eq. (2) of `arXiv:2603.22336v1`). -/
noncomputable def fourierVec (s : Fin n → F) : EuclideanSpace ℂ (Fin n → F) :=
  fourierNormFactor F n • ∑ x : Fin n → F, traceChar F (s ⬝ᵥ x) • compKet x

theorem fourierVec_def (s : Fin n → F) :
    fourierVec s = fourierNormFactor F n • ∑ x : Fin n → F, traceChar F (s ⬝ᵥ x) • compKet x := by
  unfold fourierVec; rfl

@[simp]
theorem fourierVec_apply (s x : Fin n → F) :
    fourierVec s x = fourierNormFactor F n * traceChar F (s ⬝ᵥ x) := by
  classical
  rw [fourierVec_def, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, compKet_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem inner_compKet_fourierVec (x s : Fin n → F) :
    ⟪compKet x, fourierVec s⟫_ℂ = fourierNormFactor F n * traceChar F (s ⬝ᵥ x) := by
  rw [inner_compKet_left, fourierVec_apply]

@[simp]
theorem inner_fourierVec [DecidableEq F] (s₁ s₂ : Fin n → F) :
    ⟪fourierVec s₁, fourierVec s₂⟫_ℂ = if s₁ = s₂ then 1 else 0 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ x : Fin n → F,
      inner ℂ (fourierVec s₁ x) (fourierVec s₂ x) =
      (fourierNormFactor F n * fourierNormFactor F n) * traceChar F ((s₂ - s₁) ⬝ᵥ x) := fun x => by
    rw [fourierVec_apply, fourierVec_apply]
    change fourierNormFactor F n * traceChar F (s₂ ⬝ᵥ x) *
      star (fourierNormFactor F n * traceChar F (s₁ ⬝ᵥ x)) = _
    rw [star_mul', star_fourierNormFactor, traceChar_star, sub_dotProduct,
      sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_traceChar_dotProduct, fourierNormFactor_sq]
  by_cases h12 : s₁ = s₂
  · subst h12; simp
  · have hsub : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    simp [h12, hsub]

theorem orthonormal_fourierVec : Orthonormal ℂ (fourierVec (F := F) (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro s₁ s₂
  simp

@[simp]
theorem norm_fourierVec (s : Fin n → F) : ‖fourierVec s‖ = 1 :=
  orthonormal_fourierVec.norm_eq_one s

private noncomputable def qftLM :
    EuclideanSpace ℂ (Fin n → F) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → F) where
  toFun ψ := ∑ x : Fin n → F, ψ x • fourierVec x
  map_add' ψ₁ ψ₂ := by
    simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp_rw [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma qftLM_apply (ψ : EuclideanSpace ℂ (Fin n → F)) :
    qftLM ψ = ∑ x : Fin n → F, ψ x • fourierVec x := rfl

private noncomputable def qftLI :
    EuclideanSpace ℂ (Fin n → F) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → F) where
  toLinearMap := qftLM
  norm_map' ψ := by
    classical
    change ‖qftLM ψ‖ = ‖ψ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner, norm_sq_eq_re_inner]
    congr 1
    rw [qftLM_apply, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_fourierVec]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    change starRingEnd ℂ (ψ x) * ψ x = ψ x * starRingEnd ℂ (ψ x)
    ring

private noncomputable def qftInvLM :
    EuclideanSpace ℂ (Fin n → F) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → F) where
  toFun φ := WithLp.toLp 2 (fun x => ⟪fourierVec x, φ⟫_ℂ)
  map_add' φ₁ φ₂ := by ext x; simp [inner_add_right]
  map_smul' c φ := by ext x; simp [inner_smul_right]

private lemma qftInvLM_apply_coord (φ : EuclideanSpace ℂ (Fin n → F)) (x : Fin n → F) :
    qftInvLM φ x = ⟪fourierVec x, φ⟫_ℂ := rfl

/-- The Quantum Fourier Transform `ℱ_V : ℂ^V → ℂ^V` sending `|x⟩ ↦ |x⟩_F` as a unitary
`LinearIsometryEquiv` (Definition in Section 2.1 of `arXiv:2603.22336v1`). -/
noncomputable def qftV :
    EuclideanSpace ℂ (Fin n → F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  LinearIsometryEquiv.ofLinearIsometry qftLI qftInvLM
    (by
      classical
      ext φ y
      change (qftLM (qftInvLM φ)) y = φ y
      rw [qftLM_apply, euclideanSpace_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, qftInvLM_apply_coord, fourierVec_apply,
        PiLp.inner_apply]
      have h1 :
          ∑ x : Fin n → F,
              (∑ z : Fin n → F, inner ℂ (fourierNormFactor F n * traceChar F (x ⬝ᵥ z)) (φ z)) *
              (fourierNormFactor F n * traceChar F (x ⬝ᵥ y)) =
            ∑ z : Fin n → F, φ z * ((fourierNormFactor F n * fourierNormFactor F n) *
              ∑ x : Fin n → F, traceChar F ((y - z) ⬝ᵥ x)) := by
        calc
          _ = ∑ x : Fin n → F, ∑ z : Fin n → F,
                (φ z * star (fourierNormFactor F n * traceChar F (x ⬝ᵥ z))) *
                  (fourierNormFactor F n * traceChar F (x ⬝ᵥ y)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => rfl
          _ = ∑ z : Fin n → F, ∑ x : Fin n → F,
                (φ z * star (fourierNormFactor F n * traceChar F (x ⬝ᵥ z))) *
                  (fourierNormFactor F n * traceChar F (x ⬝ᵥ y)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [star_mul', star_fourierNormFactor, traceChar_star, dotProduct_comm x z,
                dotProduct_comm x y, sub_dotProduct, sub_eq_add_neg, AddChar.map_add_eq_mul]
              ring
      rw [h1]
      simp_rw [sum_traceChar_dotProduct, fourierNormFactor_sq]
      have hz : ∀ z : Fin n → F,
          φ z * (((Fintype.card F : ℂ) ^ n)⁻¹ *
            if y - z = 0 then (Fintype.card F : ℂ) ^ n else 0) =
          if z = y then φ y else 0 := fun z => by
        by_cases hzy : z = y
        · subst hzy; simp
        · have hsub : y - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzy)
          simp [hzy, hsub]
      simp_rw [hz, Finset.sum_ite_eq', Finset.mem_univ, ite_true])
    (by
      classical
      ext ψ x
      change qftInvLM (qftLM ψ) x = ψ x
      rw [qftInvLM_apply_coord, qftLM_apply]
      simp [inner_sum, inner_smul_right])

theorem qftV_apply (ψ : EuclideanSpace ℂ (Fin n → F)) :
    qftV ψ = ∑ x : Fin n → F, ψ x • fourierVec x := by
  unfold qftV qftLI qftLM; rfl

@[simp]
theorem qftV_symm_apply_coord (φ : EuclideanSpace ℂ (Fin n → F)) (x : Fin n → F) :
    qftV.symm φ x = ⟪fourierVec x, φ⟫_ℂ := by
  unfold qftV qftInvLM; rfl

@[simp]
theorem qftV_compKet (x : Fin n → F) : qftV (compKet x) = fourierVec x := by
  classical
  rw [qftV_apply]
  simp [compKet_apply]

@[simp]
theorem qftV_symm_fourierVec (x : Fin n → F) : qftV.symm (fourierVec x) = compKet x := by
  rw [← qftV_compKet x, LinearIsometryEquiv.symm_apply_apply]

/-- The Fourier orthonormal basis `{|s⟩_F}_{s ∈ V}` of `EuclideanSpace ℂ (Fin n → F)`. -/
noncomputable def fourierBasis :
    OrthonormalBasis (Fin n → F) ℂ (EuclideanSpace ℂ (Fin n → F)) :=
  (EuclideanSpace.basisFun (Fin n → F) ℂ).map qftV

@[simp]
theorem fourierBasis_apply (s : Fin n → F) :
    fourierBasis s = fourierVec s := by
  unfold fourierBasis
  rw [OrthonormalBasis.map_apply, ← compKet_def, qftV_compKet]

theorem qftV_adjoint_eq_symm :
    qftV (F := F) (n := n).toLinearIsometry.toContinuousLinearMap.adjoint =
      qftV.symm.toLinearIsometry.toContinuousLinearMap := by
  ext u : 1
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
  have h := qftV.inner_map_map (qftV.symm u) v
  rw [qftV.apply_symm_apply] at h
  exact h

end FieldFintype

end BasesAndQFT

/-! ### 3. Diagonal phase operators, bit-flip shifts, and Pauli operators -/

section PauliOperators

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

private noncomputable def phaseOpLM (ω : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → F) where
  toFun ψ := WithLp.toLp 2 (fun x => traceChar F (ω ⬝ᵥ x) * ψ x)
  map_add' ψ₁ ψ₂ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]

/-- Diagonal phase-flip error operator `Z^ω |x⟩ = ψ(ω · x) |x⟩` on `EuclideanSpace ℂ (Fin n → F)`.
-/
noncomputable def phaseOp (ω : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  (phaseOpLM ω).toContinuousLinearMap

@[simp]
theorem phaseOp_apply (ω : Fin n → F) (ψ : EuclideanSpace ℂ (Fin n → F)) (x : Fin n → F) :
    phaseOp ω ψ x = traceChar F (ω ⬝ᵥ x) * ψ x := by
  unfold phaseOp phaseOpLM; rfl

@[simp]
theorem phaseOp_compKet (ω x : Fin n → F) :
    phaseOp ω (compKet x) = traceChar F (ω ⬝ᵥ x) • compKet x := by
  classical
  ext y
  rw [phaseOp_apply, PiLp.smul_apply, smul_eq_mul, compKet_apply]
  split_ifs with h <;> simp [h]

@[simp]
theorem phaseOp_zero : phaseOp (0 : Fin n → F) = ContinuousLinearMap.id ℂ _ := by
  ext ψ x; simp

@[simp]
theorem phaseOp_comp_phaseOp (ω₁ ω₂ : Fin n → F) :
    (phaseOp ω₁).comp (phaseOp ω₂) = phaseOp (ω₁ + ω₂) := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, phaseOp_apply, add_dotProduct,
    AddChar.map_add_eq_mul]
  ring

@[simp]
theorem phaseOp_adjoint (ω : Fin n → F) :
    (phaseOp ω).adjoint = phaseOp (-ω) := by
  ext u : 1
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, phaseOp_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  change traceChar F (ω ⬝ᵥ x) * v x * star (u x) =
    v x * star (traceChar F (-ω ⬝ᵥ x) * u x)
  rw [star_mul', traceChar_star, neg_dotProduct, neg_neg]
  ring

private noncomputable def bitOpLM (a : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → F) where
  toFun ψ := WithLp.toLp 2 (fun x => ψ (x - a))
  map_add' ψ₁ ψ₂ := by ext x; simp
  map_smul' c ψ := by ext x; simp

/-- Bit-flip translation operator `X^a |x⟩ = |x + a⟩` on `EuclideanSpace ℂ (Fin n → F)`. -/
noncomputable def bitOp (a : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  (bitOpLM a).toContinuousLinearMap

@[simp]
theorem bitOp_apply (a : Fin n → F) (ψ : EuclideanSpace ℂ (Fin n → F)) (x : Fin n → F) :
    bitOp a ψ x = ψ (x - a) := by
  unfold bitOp bitOpLM; rfl

@[simp]
theorem bitOp_compKet (a x : Fin n → F) :
    bitOp a (compKet x) = compKet (x + a) := by
  classical
  ext y
  rw [bitOp_apply, compKet_apply, compKet_apply]
  simp [sub_eq_iff_eq_add]

@[simp]
theorem bitOp_zero : bitOp (0 : Fin n → F) = ContinuousLinearMap.id ℂ _ := by
  ext ψ x; simp

@[simp]
theorem bitOp_comp_bitOp (a₁ a₂ : Fin n → F) :
    (bitOp a₁).comp (bitOp a₂) = bitOp (a₁ + a₂) := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, bitOp_apply, sub_sub]

@[simp]
theorem bitOp_adjoint (a : Fin n → F) :
    (bitOp a).adjoint = bitOp (-a) := by
  ext u : 1
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, bitOp_apply]
  refine (Fintype.sum_bijective (· + a) (AddGroup.addRight_bijective a) _ _ fun x => ?_).symm
  simp

@[simp]
theorem bitOp_fourierVec (a s : Fin n → F) :
    bitOp a (fourierVec s) = traceChar F (-(s ⬝ᵥ a)) • fourierVec s := by
  ext x
  rw [bitOp_apply, PiLp.smul_apply, smul_eq_mul, fourierVec_apply, fourierVec_apply,
    dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- Mixed Pauli error operator `X^a Z^b` on `EuclideanSpace ℂ (Fin n → F)`. -/
noncomputable def pauliOp (a b : Fin n → F) :
    EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  (bitOp a).comp (phaseOp b)

theorem pauliOp_def (a b : Fin n → F) :
    pauliOp a b = (bitOp a).comp (phaseOp b) := by
  unfold pauliOp; rfl

@[simp]
theorem pauliOp_apply (a b : Fin n → F) (ψ : EuclideanSpace ℂ (Fin n → F)) :
    pauliOp a b ψ = bitOp a (phaseOp b ψ) := by
  unfold pauliOp; rfl

theorem phaseOp_comp_bitOp (b a : Fin n → F) :
    (phaseOp b).comp (bitOp a) = traceChar F (b ⬝ᵥ a) • pauliOp a b := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul, pauliOp_apply, phaseOp_apply, bitOp_apply]
  have hdot : b ⬝ᵥ x = b ⬝ᵥ a + b ⬝ᵥ (x - a) := by
    rw [← dotProduct_add, add_sub_cancel]
  rw [hdot, AddChar.map_add_eq_mul]
  ring

@[simp]
theorem pauliOp_adjoint (a b : Fin n → F) :
    (pauliOp a b).adjoint = traceChar F (b ⬝ᵥ a) • pauliOp (-a) (-b) := by
  rw [pauliOp_def, ContinuousLinearMap.adjoint_comp, phaseOp_adjoint, bitOp_adjoint,
    phaseOp_comp_bitOp, neg_dotProduct, dotProduct_neg, neg_neg]

/-- `phaseOp ω` translates Fourier basis vectors by `ω`: `Z^ω |s⟩_F = |s + ω⟩_F`
(Lemma 2.2 of `arXiv:2603.22336v1`). -/
@[simp]
theorem phaseOp_fourierVec (ω s : Fin n → F) :
    phaseOp ω (fourierVec s) = fourierVec (s + ω) := by
  ext x
  rw [phaseOp_apply, fourierVec_apply, fourierVec_apply, add_dotProduct, dotProduct_comm ω x,
    AddChar.map_add_eq_mul]
  ring

/-- Inverse QFT conjugation of `phaseOp ω` gives `bitOp ω` (`ℱ_V† Z^ω ℱ_V = T^ω`), whereas forward
conjugation `ℱ_V Z^ω ℱ_V†` gives `bitOp (-ω)` (cf. Eq. (5) of `arXiv:2603.22336v1`). -/
theorem qftV_symm_conj_phaseOp (ω : Fin n → F) :
    qftV (F := F) (n := n).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((phaseOp ω).comp qftV.toLinearIsometry.toContinuousLinearMap) = bitOp ω := by
  refine ContinuousLinearMap.coe_inj.mp ((EuclideanSpace.basisFun (Fin n → F) ℂ).toBasis.ext ?_)
  intro s
  change qftV.symm (phaseOp ω (qftV (compKet s))) = bitOp ω (compKet s)
  rw [qftV_compKet, phaseOp_fourierVec, qftV_symm_fourierVec, bitOp_compKet]

theorem qftV_conj_phaseOp (ω : Fin n → F) :
    qftV (F := F) (n := n).toLinearIsometry.toContinuousLinearMap.comp
      ((phaseOp ω).comp qftV.symm.toLinearIsometry.toContinuousLinearMap) = bitOp (-ω) := by
  refine ContinuousLinearMap.coe_inj.mp (fourierBasis.toBasis.ext ?_)
  intro s
  change qftV (phaseOp ω (qftV.symm (fourierBasis s))) = bitOp (-ω) (fourierBasis s)
  rw [fourierBasis_apply, qftV_symm_fourierVec, phaseOp_compKet, map_smul, qftV_compKet,
    bitOp_fourierVec, dotProduct_neg, neg_neg, dotProduct_comm]

end PauliOperators

/-! ### 4. Codes, Knill–Laflamme relations, Cayley graphs, and capacities -/

section CodesAndCapacities

/-- The Fourier-support quantum code `C(S) = span_ℂ {|s⟩_F : s ∈ S}` inside
`EuclideanSpace ℂ (Fin n → F)` (Section 2.3 of `arXiv:2603.22336v1`). -/
noncomputable def fourierSupportCode {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) : Submodule ℂ (EuclideanSpace ℂ (Fin n → F)) :=
  Submodule.span ℂ (fourierVec '' (S : Set (Fin n → F)))

theorem fourierSupportCode_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) :
    fourierSupportCode S = Submodule.span ℂ (fourierVec '' (S : Set (Fin n → F))) := by
  unfold fourierSupportCode; rfl

theorem fourierVec_mem_fourierSupportCode {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S : Finset (Fin n → F)} {s : Fin n → F} (hs : s ∈ S) :
    fourierVec s ∈ fourierSupportCode S :=
  Submodule.subset_span ⟨s, hs, rfl⟩

/-- Computational-basis support subspace `span_ℂ {|x⟩ : x ∈ S}` in `EuclideanSpace ℂ (Fin n → F)`.
-/
noncomputable def compSupportCode {F : Type*} [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) : Submodule ℂ (EuclideanSpace ℂ (Fin n → F)) :=
  Submodule.span ℂ (compKet '' (S : Set (Fin n → F)))

theorem compSupportCode_def {F : Type*} [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) :
    compSupportCode S = Submodule.span ℂ (compKet '' (S : Set (Fin n → F))) := by
  unfold compSupportCode; rfl

theorem compKet_mem_compSupportCode {F : Type*} [Fintype F] {n : ℕ}
    {S : Finset (Fin n → F)} {x : Fin n → F} (hx : x ∈ S) :
    compKet x ∈ compSupportCode S := by
  rw [compSupportCode_def]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Operational quantum error detection for a subspace `C ⊆ H` and error family `E`:
every error operator `E a` maps orthogonal code states to orthogonal projections on `C` and induces
a uniform diagonal expectation across unit code states. -/
def Detects {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) : Prop :=
  ∀ a : ι,
    (∀ u ∈ C, ∀ v ∈ C, ⟪u, v⟫_ℂ = 0 → ⟪u, E a v⟫_ℂ = 0) ∧
    (∀ u ∈ C, ∀ v ∈ C, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, E a u⟫_ℂ = ⟪v, E a v⟫_ℂ)

theorem detects_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) :
    Detects C E ↔
      ∀ a : ι,
        (∀ u ∈ C, ∀ v ∈ C, ⟪u, v⟫_ℂ = 0 → ⟪u, E a v⟫_ℂ = 0) ∧
        (∀ u ∈ C, ∀ v ∈ C, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, E a u⟫_ℂ = ⟪v, E a v⟫_ℂ) := by
  unfold Detects; rfl

/-- Completeness (trace preservation) of a finite family of Kraus operators `R : κ → H →L[ℂ] H`. -/
def IsCPTP {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype κ] (R : κ → H →L[ℂ] H) : Prop :=
  ∑ k : κ, (R k).adjoint.comp (R k) = ContinuousLinearMap.id ℂ H

theorem isCPTP_def {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype κ] (R : κ → H →L[ℂ] H) :
    IsCPTP R ↔ ∑ k : κ, (R k).adjoint.comp (R k) = ContinuousLinearMap.id ℂ H := by
  unfold IsCPTP; rfl

/-- Exact operator-sum recovery of the error channel `ρ ↦ ∑ a, (E a) ρ (E a)†` on states `ρ`
supported on `C`, up to scalar factor `c ≥ 0` (exact `c = 1` when `E` is trace-preserving). -/
def RecoversChannel {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [Fintype ι] [Fintype κ]
    (R : κ → H →L[ℂ] H) (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ ρ : H →L[ℂ] H, C.starProjection.comp ρ = ρ → ρ.comp C.starProjection = ρ →
    ∑ k : κ, ∑ a : ι, (R k).comp ((E a).comp (ρ.comp ((E a).adjoint.comp (R k).adjoint))) =
      (c : ℂ) • ρ

theorem recoversChannel_def {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [Fintype ι] [Fintype κ]
    (R : κ → H →L[ℂ] H) (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) (c : ℝ) :
    RecoversChannel R C E c ↔
      0 ≤ c ∧ ∀ ρ : H →L[ℂ] H, C.starProjection.comp ρ = ρ → ρ.comp C.starProjection = ρ →
        ∑ k : κ, ∑ a : ι, (R k).comp ((E a).comp (ρ.comp ((E a).adjoint.comp (R k).adjoint))) =
          (c : ℂ) • ρ := by
  unfold RecoversChannel; rfl

/-- Exact quantum error correction: existence of a finite CPTP recovery channel `R` satisfying
`RecoversChannel R C E c`. -/
def Corrects {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [Fintype ι]
    (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) : Prop :=
  ∃ (m : ℕ) (R : Fin m → H →L[ℂ] H) (c : ℝ), IsCPTP R ∧ RecoversChannel R C E c

theorem corrects_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] [Fintype ι]
    (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) :
    Corrects C E ↔
      ∃ (m : ℕ) (R : Fin m → H →L[ℂ] H) (c : ℝ), IsCPTP R ∧ RecoversChannel R C E c := by
  unfold Corrects; rfl

/-- Indexed family of phase-flip error operators `{Z^ω : ω ∈ Ω}`. -/
noncomputable def phaseErrorFamily {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (Ω : Finset (Fin n → F)) :
    Ω → EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  fun ω => phaseOp ω.1

@[simp]
theorem phaseErrorFamily_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (Ω : Finset (Fin n → F)) (ω : Ω) :
    phaseErrorFamily Ω ω = phaseOp ω.1 := by
  unfold phaseErrorFamily; rfl

/-- Indexed family of mixed Pauli error operators `{X^a Z^b : a ∈ Ω_X, b ∈ Ω_Z}`. -/
noncomputable def mixedErrorFamily {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (Ω_X Ω_Z : Finset (Fin n → F)) :
    Ω_X × Ω_Z → EuclideanSpace ℂ (Fin n → F) →L[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  fun p => pauliOp p.1.1 p.2.1

@[simp]
theorem mixedErrorFamily_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (Ω_X Ω_Z : Finset (Fin n → F)) (p : Ω_X × Ω_Z) :
    mixedErrorFamily Ω_X Ω_Z p = pauliOp p.1.1 p.2.1 := by
  unfold mixedErrorFamily; rfl

/-- Dual-isolated quantum code with computational support `S_X` and Fourier support `S_Z`
(Section 6.1 of `arXiv:2603.22336v1`). -/
def IsDualIsolated {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
    (S_X S_Z : Finset (Fin n → F)) : Prop :=
  C ≤ compSupportCode S_X ∧ C ≤ fourierSupportCode S_Z

theorem isDualIsolated_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → F)))
    (S_X S_Z : Finset (Fin n → F)) :
    IsDualIsolated C S_X S_Z ↔ C ≤ compSupportCode S_X ∧ C ≤ fourierSupportCode S_Z := by
  unfold IsDualIsolated; rfl

/-- The noise difference set `D_Ω = (Ω - Ω) \ {0}` in `Fin n → F`. -/
def noiseDiffSet {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F)) :
    Set (Fin n → F) :=
  ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) \ {0}

theorem noiseDiffSet_def {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F)) :
    noiseDiffSet Ω = ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) \ {0} := by
  unfold noiseDiffSet; rfl

@[simp]
theorem mem_noiseDiffSet_iff {F : Type*} [Field F] {n : ℕ}
    {Ω : Finset (Fin n → F)} {d : Fin n → F} :
    d ∈ noiseDiffSet Ω ↔ d ≠ 0 ∧ ∃ ω₁ ∈ Ω, ∃ ω₂ ∈ Ω, ω₁ - ω₂ = d := by
  simp only [noiseDiffSet_def, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_sub,
    Finset.mem_coe, and_comm]

/-- Additive Cayley graph `Γ_Ω = Cay(V, D_Ω)` on `V = Fin n → F` (Section 5.2 of
`arXiv:2603.22336v1`). -/
def cayleyNoiseGraph {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F)) :
    SimpleGraph (Fin n → F) :=
  SimpleGraph.addCayley (noiseDiffSet Ω)

theorem cayleyNoiseGraph_def {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F)) :
    cayleyNoiseGraph Ω = SimpleGraph.addCayley (noiseDiffSet Ω) := by
  unfold cayleyNoiseGraph; rfl

theorem neg_noiseDiffSet {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F)) :
    -(noiseDiffSet Ω) = noiseDiffSet Ω := by
  ext d
  simp only [Set.mem_neg, mem_noiseDiffSet_iff, neg_ne_zero]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ω₁, h₁, ω₂, h₂, hd⟩
    refine ⟨ω₂, h₂, ω₁, h₁, ?_⟩
    calc ω₂ - ω₁ = -(ω₁ - ω₂) := (neg_sub ω₁ ω₂).symm
      _ = -(-d) := by rw [hd]
      _ = d := neg_neg d
  · rintro ⟨ω₁, h₁, ω₂, h₂, rfl⟩
    exact ⟨ω₂, h₂, ω₁, h₁, (neg_sub ω₁ ω₂).symm⟩

@[simp]
theorem cayleyNoiseGraph_adj {F : Type*} [Field F] {n : ℕ} (Ω : Finset (Fin n → F))
    (x y : Fin n → F) :
    (cayleyNoiseGraph Ω).Adj x y ↔ x ≠ y ∧ x - y ∈ noiseDiffSet Ω := by
  have hsym : y - x ∈ noiseDiffSet Ω ↔ x - y ∈ noiseDiffSet Ω := by
    have hmem : y - x ∈ noiseDiffSet Ω ↔ -(y - x) ∈ -(noiseDiffSet Ω) := by simp
    rw [hmem, neg_sub, neg_noiseDiffSet]
  simp only [cayleyNoiseGraph_def, SimpleGraph.addCayley_adj, neg_add_eq_sub, hsym, or_self]

/-- Maximal logical dimension `K_max(Ω)` of a nonempty Fourier-support code correcting
`phaseErrorFamily Ω`. -/
noncomputable def maxPhaseCapacity (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset (Fin n → F) =>
    S.Nonempty ∧ Corrects (fourierSupportCode S) (phaseErrorFamily Ω)).sup Finset.card

theorem maxPhaseCapacity_def (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F))
    [DecidablePred fun S : Finset (Fin n → F) =>
      S.Nonempty ∧ Corrects (fourierSupportCode S) (phaseErrorFamily Ω)] :
    maxPhaseCapacity F n Ω =
      (Finset.univ.filter fun S : Finset (Fin n → F) =>
        S.Nonempty ∧ Corrects (fourierSupportCode S) (phaseErrorFamily Ω)).sup Finset.card := by
  unfold maxPhaseCapacity; congr

/-- Maximal logical dimension `K_max(n, t)` under uniform `t`-local phase noise. -/
noncomputable def maxUniformPhaseCapacity (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) : ℕ :=
  maxPhaseCapacity F n (TauCeti.hammingBall (0 : Fin n → F) t)

theorem maxUniformPhaseCapacity_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n t : ℕ) :
    maxUniformPhaseCapacity F n t =
      maxPhaseCapacity F n (TauCeti.hammingBall (0 : Fin n → F) t) := by
  unfold maxUniformPhaseCapacity; rfl

/-- An affine spectral support `S = v + U` for a vector `v : Fin n → F` and a linear subspace
`U : TauCeti.LinearCode F (Fin n)` (Section 4.1 of `arXiv:2603.22336v1`). -/
def IsAffineSupport {F : Type*} [Field F] {n : ℕ} (S : Finset (Fin n → F)) : Prop :=
  ∃ (v : Fin n → F) (U : TauCeti.LinearCode F (Fin n)),
    (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u}

theorem isAffineSupport_def {F : Type*} [Field F] {n : ℕ} (S : Finset (Fin n → F)) :
    IsAffineSupport S ↔
      ∃ (v : Fin n → F) (U : TauCeti.LinearCode F (Fin n)),
        (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u} := by
  unfold IsAffineSupport; rfl

end CodesAndCapacities

end Papers.arxiv_2603_22336
