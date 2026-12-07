module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_16800.HomotopyEnergy

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Flattened SE Parameter Space, Smoothness, and Gradient & Hessian Perturbation Bounds

This module formalizes the flattened Euclidean parameter space $\mathbb{R}^{3nD}$, $C^\infty$
smoothness of SE states, energies, and homotopy energies, and uniform Euclidean gradient and
Hessian perturbation bounds from Appendix A.3 of Hadjidimoulas, Patel, and Kyrillidis
(`arXiv:2607.16800v2`).

## Source correspondence (`IP-PDT_new.tex`)

* Appendix A.3 (`2915-3067`, , –
  ): `FlatSEParams`, `flatSECircuit`, `flatSEState`, `flatSEEnergy`,
  `flatHomotopyEnergy`, `contDiff_flatSEEnergy`, `contDiff_flatHomotopyEnergy`, `flatSEGrad`,
  `flatSEHess`, `norm_fderiv_flatSEState_single_le`, `norm_flatSEGrad_add_sub_le`,
  `norm_flatSEHess_add_sub_le`, `norm_flatSEGrad_diff_lipschitz`,
  `flatSEEnergy_conj_twoLayerUnitary`, `norm_flatSEGrad_twoLayerUnitary_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2607_16800

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "U2" => Matrix.unitaryGroup (Fin 2) ℂ
local notation "UGroup" n => Matrix.unitaryGroup (Fin n → Fin 2) ℂ
local notation "toECLM" => Matrix.toEuclideanCLM (𝕜 := ℂ)
local notation "esingle" => EuclideanSpace.single

/-! ### 4. Flattened SE Parameter Space, Smoothness, Gradient & Hessian Perturbation Bounds -/
/-- Flattened Euclidean parameter space $\mathbb{R}^{3nD}$ of a depth-$D$ $n$-qubit SE circuit. -/
abbrev FlatSEParams (n D : ℕ) : Type := EuclideanSpace ℝ (Fin D × Fin n × Fin 3)
/-- Reshapes a flattened vector in `FlatSEParams n D` into layerwise `Fin D → LayerParams n`. -/
def unflattenSEParams {n D : ℕ} (θ : FlatSEParams n D) : Fin D → LayerParams n :=
  fun d q i ↦ θ.ofLp (d, q, i)
lemma unflattenSEParams_def {n D : ℕ} (θ : FlatSEParams n D) :
    unflattenSEParams θ = fun d q i ↦ θ.ofLp (d, q, i) := rfl
@[simp] lemma unflattenSEParams_apply {n D : ℕ} (θ : FlatSEParams n D) (d : Fin D) (q : Fin n)
    (i : Fin 3) : unflattenSEParams θ d q i = θ.ofLp (d, q, i) := rfl
/-- Flattens layerwise `Fin D → LayerParams n` parameters into `FlatSEParams n D`. -/
def flattenSEParams {n D : ℕ} (θ : Fin D → LayerParams n) : FlatSEParams n D :=
  WithLp.toLp 2 (fun p ↦ θ p.1 p.2.1 p.2.2)
lemma flattenSEParams_def {n D : ℕ} (θ : Fin D → LayerParams n) :
    flattenSEParams θ = WithLp.toLp 2 (fun p ↦ θ p.1 p.2.1 p.2.2) := rfl
@[simp] lemma flattenSEParams_apply {n D : ℕ} (θ : Fin D → LayerParams n) (d : Fin D) (q : Fin n)
    (i : Fin 3) : (flattenSEParams θ).ofLp (d, q, i) = θ d q i := rfl
@[simp] lemma unflattenSEParams_flattenSEParams {n D : ℕ} (θ : Fin D → LayerParams n) :
    unflattenSEParams (flattenSEParams θ) = θ := rfl
@[simp] lemma flattenSEParams_unflattenSEParams {n D : ℕ} (θ : FlatSEParams n D) :
    flattenSEParams (unflattenSEParams θ) = θ := by ext ⟨d, q, i⟩; rfl
/-- Depth-$D$ single-entangler circuit unitary parameterized on `FlatSEParams n D`. -/
noncomputable def flatSECircuit {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    NQuBitMatrix n := seCircuit U_ent D (unflattenSEParams θ)
lemma flatSECircuit_def {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSECircuit U_ent D θ = seCircuit U_ent D (unflattenSEParams θ) := rfl
/-- Prepared $n$-qubit state $|\boldsymbol{\psi}_D(\boldsymbol{\theta})\rangle$ on
`FlatSEParams n D`. -/
noncomputable def flatSEState {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    NQuBitState n := seState U_ent D (unflattenSEParams θ)
lemma flatSEState_def {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEState U_ent D θ = seState U_ent D (unflattenSEParams θ) := rfl
lemma flatSEState_eq_applyMat {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEState U_ent D θ = applyMat (flatSECircuit U_ent D θ) (ketZero n) := rfl
/-- Depth-$D$ SE VQE energy functional $E_D(\boldsymbol{\theta})$ on `FlatSEParams n D`. -/
noncomputable def flatSEEnergy {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    ℝ := seEnergy H U_ent D (unflattenSEParams θ)
lemma flatSEEnergy_def {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEEnergy H U_ent D θ = seEnergy H U_ent D (unflattenSEParams θ) := rfl
lemma flatSEEnergy_eq_re_inner {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEEnergy H U_ent D θ =
      (⟪flatSEState U_ent D θ, toECLM H (flatSEState U_ent D θ)⟫_ℂ).re := by
  rw [flatSEEnergy_def, seEnergy_def, vqeEnergy_def, vqeStateEnergy_def,
    QuantumInformation.expectationValue_apply, ← Matrix.toEuclideanCLM_apply]; rfl
lemma flatSEEnergy_add_ham {n : ℕ} (H₁ H₂ U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEEnergy (H₁ + H₂) U_ent D θ = flatSEEnergy H₁ U_ent D θ + flatSEEnergy H₂ U_ent D θ := by
  rw [flatSEEnergy_def, flatSEEnergy_def, flatSEEnergy_def, seEnergy_def, seEnergy_def,
    seEnergy_def, vqeEnergy_def, vqeEnergy_def, vqeEnergy_def, vqeStateEnergy_def,
    vqeStateEnergy_def, vqeStateEnergy_def, map_add, QuantumInformation.expectationValue_add]
/-- Joint homotopy energy $F(\boldsymbol{\theta}, \lambda)$ on `FlatSEParams n D × ℝ`. -/
noncomputable def flatHomotopyEnergy {n : ℕ} (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (p : FlatSEParams n D × ℝ) : ℝ := homotopyEnergy H G (flatSECircuit U_ent D p.1) p.2
lemma flatHomotopyEnergy_def {n : ℕ} (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (p : FlatSEParams n D × ℝ) :
    flatHomotopyEnergy H U_ent G D p = homotopyEnergy H G (flatSECircuit U_ent D p.1) p.2 := rfl
lemma flatHomotopyEnergy_zero {n : ℕ} (H U_ent G : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatHomotopyEnergy H U_ent G D (θ, 0) = flatSEEnergy H U_ent D θ := by
  rw [flatHomotopyEnergy_def, homotopyEnergy_zero, flatSEEnergy_def, seEnergy_def,
    flatSECircuit_def]
lemma norm_flatSEState {n : ℕ} {U_ent : NQuBitMatrix n} (hU : U_ent ∈ UGroup n) (D : ℕ)
    (θ : FlatSEParams n D) : ‖flatSEState U_ent D θ‖ = 1 :=
  (isNormalizedState_applyMat_of_mem_unitaryGroup (seCircuit_mem_unitaryGroup hU D
    (unflattenSEParams θ)) (isNormalizedState_ketZero n)).norm_eq_one
private lemma tensorProdMat_eq_list_prod {n : ℕ} (U : Fin n → Mat2) :
    tensorProdMat U = ((List.finRange n).map fun q ↦ embedSingleQubit q (U q)).prod := by
  suffices ∀ l : List (Fin n), l.Nodup → (l.map fun q ↦ embedSingleQubit q (U q)).prod =
      tensorProdMat (fun q ↦ if q ∈ l then U q else 1) by
    rw [this (List.finRange n) (List.nodup_finRange n)]; congr 1; funext q; simp
  intro l; induction l with
  | nil => intro _; simp [tensorProdMat_one]
  | cons q t ih =>
    intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons, ih hnd.2,
      embedSingleQubit_def, tensorProdMat_mul]; congr 1; funext i; by_cases hi : i = q
    · subst hi; simp [hnd.1]
    · simp [hi]
private lemma hasDerivAt_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
private lemma hasDerivAt_fderiv_ray {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
  (hf.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_ray x v)
    (by simp)
private lemma hasDerivAt_fderiv2_ray {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) (x u v : E) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • u) v) (fderiv ℝ (fderiv ℝ f) x u v) 0 :=
  (((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero x).hasFDerivAt).comp_hasDerivAt_of_eq 0 (hasDerivAt_ray x u) (by simp))
private lemma fderiv_mul_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → NQuBitMatrix n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x v : E) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  have h := ((hasDerivAt_fderiv_ray hf x v).mul
    (hasDerivAt_fderiv_ray hg x v)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hasDerivAt_fderiv_ray (hf.mul hg) x v).unique (h.congr_deriv (by simp))
private lemma fderiv_fderiv_mul_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → NQuBitMatrix n} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v * g x + fderiv ℝ f x v * fderiv ℝ g x u +
        fderiv ℝ f x u * fderiv ℝ g x v + f x * fderiv ℝ (fderiv ℝ g) x u v := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h1 := hasDerivAt_fderiv2_ray (hf.mul hg) x u v; simp_rw [fderiv_mul_apply hf1 hg1] at h1
  have h2 := (((hasDerivAt_fderiv2_ray hf x u v).mul (hasDerivAt_fderiv_ray hg1 x u)).add
    ((hasDerivAt_fderiv_ray hf1 x u).mul (hasDerivAt_fderiv2_ray hg x u v))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h3 := h1.unique h2; simp only [zero_smul, add_zero] at h3; rw [h3]; abel
private structure UnitaryDerivs {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (f : EuclideanSpace ℝ ι → NQuBitMatrix n) : Prop where
  smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) f
  unitary : ∀ x, f x ∈ UGroup n
  d1_zero : ∀ x j, j ∉ S → fderiv ℝ f x (esingle j 1) = 0
  d1_le : ∀ x j, ‖fderiv ℝ f x (esingle j 1)‖ ≤ 1 / 2
  d2_zero : ∀ x k j, k ∉ S ∨ j ∉ S → fderiv ℝ (fderiv ℝ f) x (esingle k 1) (esingle j 1) = 0
  d2_le : ∀ x k j, ‖fderiv ℝ (fderiv ℝ f) x (esingle k 1) (esingle j 1)‖ ≤ 1 / 4
private lemma UnitaryDerivs.mono {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Set ι}
    {f : EuclideanSpace ℝ ι → NQuBitMatrix n} (hST : S ⊆ T) (h : UnitaryDerivs S f) :
    UnitaryDerivs T f :=
  ⟨h.smooth, h.unitary, fun x j hj ↦ h.d1_zero x j (hj ∘ @hST _), h.d1_le,
    fun x k j hkj ↦ h.d2_zero x k j (hkj.imp (· ∘ @hST _) (· ∘ @hST _)), h.d2_le⟩
private lemma UnitaryDerivs.congr {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ι}
    {f g : EuclideanSpace ℝ ι → NQuBitMatrix n} (h : UnitaryDerivs S f) (heq : ∀ x, f x = g x) :
    UnitaryDerivs S g := funext heq ▸ h
private lemma UnitaryDerivs.const {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : NQuBitMatrix n} (hU : U ∈ UGroup n) : UnitaryDerivs (∅ : Set ι) (fun _ ↦ U) :=
  ⟨contDiff_const, fun _ ↦ hU, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp⟩
private lemma UnitaryDerivs.singleRot {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idx : ι) (q : Fin n) {P : Mat2} (hP : P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2))
    {s : ℝ} (hs : |s| = 1) :
    UnitaryDerivs {idx} (fun x ↦ embedSingleQubit q (pauliRot P (s * x.ofLp idx))) := by
  let f : EuclideanSpace ℝ ι → NQuBitMatrix n :=
    fun x ↦ embedSingleQubit q (pauliRot P (s * x.ofLp idx))
  let A : NQuBitMatrix n := embedSingleQubit q (-(s / 2 : ℝ) • (Complex.I • P))
  have hsm : ContDiff ℝ ⊤ f := (embedCLM q).contDiff.comp
    (contDiff_pauliRot P (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff))
  have hA : ‖A‖ = 1 / 2 := by rw [norm_embedSingleQubit, norm_smul, norm_smul, Complex.norm_I,
    one_mul, (pauli_props hP).2.2, Real.norm_eq_abs, abs_neg, abs_div, hs,
    abs_of_nonneg (by positivity), mul_one]
  have hun : ∀ x, f x ∈ UGroup n := fun x ↦ mem_unitaryGroup_of_mem_localSU2Subgroup
    (mem_localSU2Subgroup_iff.2 ⟨_, fun i ↦ by
      by_cases hi : i = q
      · subst hi; rw [Function.update_self]; rcases hP with rfl | rfl | rfl
        · exact rotX_mem_specialUnitaryGroup _
        · exact rotY_mem_specialUnitaryGroup _
        · exact rotZ_mem_specialUnitaryGroup _
      · rw [Function.update_of_ne hi]; exact OneMemClass.one_mem _, rfl⟩)
  have hd0 : ∀ x j, j ≠ idx → fderiv ℝ f x (esingle j 1) = 0 := fun x j hj ↦
    (hasDerivAt_fderiv_ray (hsm.of_le le_top) x (esingle j 1)).unique
      ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [f, hj.symm]))
  have hdi : ∀ x, fderiv ℝ f x (esingle idx 1) = f x * A := fun x ↦
    (hasDerivAt_fderiv_ray (hsm.of_le le_top) x (esingle idx 1)).unique <| by
      rw [show (fun t : ℝ ↦ f (x + t • esingle idx 1)) =
        fun t ↦ f x * embedSingleQubit q (pauliRot P (s * t)) from funext fun t ↦ by
          simp [f, mul_add, pauliRot_add (pauli_props hP).2.1, embedSingleQubit_mul]]
      exact ((hasDerivAt_const 0 (f x)).mul ((embedCLM q).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_pauliRot_scale P s))).congr_deriv (by simp [A])
  have hd20 : ∀ x k j, k ≠ idx ∨ j ≠ idx →
      fderiv ℝ (fderiv ℝ f) x (esingle k 1) (esingle j 1) = 0 :=
    fun x k j hkj ↦
      (hasDerivAt_fderiv2_ray (hsm.of_le le_top) x (esingle k 1) (esingle j 1)).unique <| by
        rcases hkj with hk | hj
        · by_cases hj' : j = idx
          · subst hj'; simp_rw [hdi]; exact (hasDerivAt_const 0 (f x * A)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun t ↦ by simp [f, hk.symm])
          · simp_rw [hd0 _ j hj']; exact hasDerivAt_const 0 0
        · simp_rw [hd0 _ j hj]; exact hasDerivAt_const 0 0
  have hd2i : ∀ x, fderiv ℝ (fderiv ℝ f) x (esingle idx 1) (esingle idx 1) = f x * A * A :=
    fun x ↦ by
      have h1 := hasDerivAt_fderiv2_ray (hsm.of_le le_top) x (esingle idx 1) (esingle idx 1)
      simp_rw [hdi] at h1
      exact h1.unique (((hasDerivAt_fderiv_ray (hsm.of_le le_top) x (esingle idx 1)).mul
        (hasDerivAt_const 0 A)).congr_deriv (by rw [mul_zero, add_zero, hdi]))
  refine ⟨hsm, hun, hd0, fun x j ↦ ?_, hd20, fun x k j ↦ ?_⟩
  · by_cases hj : j = idx
    · subst hj; rw [hdi, norm_unitary_mul (hun x), hA]
    · rw [hd0 x j hj]; simp
  · by_cases h : k = idx ∧ j = idx
    · rcases h with ⟨rfl, rfl⟩; rw [hd2i, mul_assoc, norm_unitary_mul (hun x)]
      exact (norm_mul_le A A).trans_eq (by rw [hA]; norm_num)
    · rw [hd20 x k j (not_and_or.mp h)]; simp
private lemma UnitaryDerivs.mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {S₁ S₂ : Set ι}
    {f g : EuclideanSpace ℝ ι → NQuBitMatrix n} (hdisj : Disjoint S₁ S₂) (hf : UnitaryDerivs S₁ f)
    (hg : UnitaryDerivs S₂ g) : UnitaryDerivs (S₁ ∪ S₂) (fun x ↦ f x * g x) := by
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le le_top
  have hg1 : ContDiff ℝ 1 g := hg.smooth.of_le le_top
  have hf2 : ContDiff ℝ 2 f := hf.smooth.of_le le_top
  have hg2 : ContDiff ℝ 2 g := hg.smooth.of_le le_top
  refine ⟨hf.smooth.mul hg.smooth, fun x ↦ Submonoid.mul_mem _ (hf.unitary x) (hg.unitary x),
    fun x j hj ↦ ?_, fun x j ↦ ?_, fun x k j hkj ↦ ?_, fun x k j ↦ ?_⟩
  · rw [fderiv_mul_apply hf1 hg1, hf.d1_zero x j (hj ∘ Or.inl), hg.d1_zero x j (hj ∘ Or.inr)]; simp
  · rw [fderiv_mul_apply hf1 hg1]; by_cases h1 : j ∈ S₁
    · rw [hg.d1_zero x j (Set.disjoint_left.mp hdisj h1), mul_zero, add_zero,
        norm_mul_unitary _ (hg.unitary x)]; exact hf.d1_le x j
    · rw [hf.d1_zero x j h1, zero_mul, zero_add, norm_unitary_mul (hf.unitary x)]
      exact hg.d1_le x j
  · rw [fderiv_fderiv_mul_apply hf2 hg2]; rcases hkj with hk | hj
    · rw [hf.d2_zero x k j (Or.inl (hk ∘ Or.inl)), hg.d1_zero x k (hk ∘ Or.inr),
        hf.d1_zero x k (hk ∘ Or.inl), hg.d2_zero x k j (Or.inl (hk ∘ Or.inr))]; simp
    · rw [hf.d2_zero x k j (Or.inr (hj ∘ Or.inl)), hf.d1_zero x j (hj ∘ Or.inl),
        hg.d1_zero x j (hj ∘ Or.inr), hg.d2_zero x k j (Or.inr (hj ∘ Or.inr))]; simp
  · rw [fderiv_fderiv_mul_apply hf2 hg2]; by_cases hk : k ∈ S₁ <;> by_cases hj : j ∈ S₁
    · have hk2 := Set.disjoint_left.mp hdisj hk; have hj2 := Set.disjoint_left.mp hdisj hj
      rw [hg.d1_zero x k hk2, hg.d1_zero x j hj2, hg.d2_zero x k j (Or.inl hk2)]
      simp only [mul_zero, add_zero, norm_mul_unitary _ (hg.unitary x)]; exact hf.d2_le x k j
    · have hk2 := Set.disjoint_left.mp hdisj hk
      rw [hf.d2_zero x k j (Or.inr hj), hf.d1_zero x j hj, hg.d1_zero x k hk2,
        hg.d2_zero x k j (Or.inl hk2)]; simp only [zero_mul, mul_zero, zero_add, add_zero]
      exact (norm_mul_le _ _).trans ((mul_le_mul (hf.d1_le x k) (hg.d1_le x j)
        (norm_nonneg _) (by positivity)).trans_eq (by norm_num))
    · have hj2 := Set.disjoint_left.mp hdisj hj
      rw [hf.d2_zero x k j (Or.inl hk), hf.d1_zero x k hk, hg.d1_zero x j hj2,
        hg.d2_zero x k j (Or.inr hj2)]; simp only [zero_mul, mul_zero, zero_add, add_zero]
      exact (norm_mul_le _ _).trans ((mul_le_mul (hf.d1_le x j) (hg.d1_le x k)
        (norm_nonneg _) (by positivity)).trans_eq (by norm_num))
    · rw [hf.d2_zero x k j (Or.inl hk), hf.d1_zero x j hj, hf.d1_zero x k hk]
      simp only [zero_mul, zero_add, norm_unitary_mul (hf.unitary x)]; exact hg.d2_le x k j
private lemma unitaryDerivs_seLayer {n D : ℕ} (k : ℕ) (d : Fin D) :
    UnitaryDerivs {p : Fin D × Fin n × Fin 3 | p.1 = d}
      (fun θ : FlatSEParams n D ↦ seLayer k (unflattenSEParams θ d)) := by
  have hwire : ∀ q : Fin n, UnitaryDerivs {p : Fin D × Fin n × Fin 3 | p.1 = d ∧ p.2.1 = q}
      (fun θ ↦ embedSingleQubit q (seWire k (unflattenSEParams θ d q))) := fun q ↦ by
    let mk := fun (P : Mat2) (hP : P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2)) (i : Fin 3)
      (s : ℝ) (hs : |s| = 1) ↦
        UnitaryDerivs.singleRot (ι := Fin D × Fin n × Fin 3) (d, q, i) q hP hs
    simp_rw [seWire_def]; split_ifs
    · exact ((((mk pauliX (by simp) 2 (-1) (by norm_num)).mul (by simp)
        (mk pauliZ (by simp) 1 (-1) (by norm_num))).mul (by simp)
        (mk pauliY (by simp) 0 (-1) (by norm_num))).mono
        fun p hp ↦ by rcases hp with (rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩).congr
        fun θ ↦ by simp [rotInv_def, rotX_def, rotY_def, rotZ_def, embedSingleQubit_mul]
    · exact ((((mk pauliY (by simp) 0 1 (by norm_num)).mul (by simp)
        (mk pauliZ (by simp) 1 1 (by norm_num))).mul (by simp)
        (mk pauliX (by simp) 2 1 (by norm_num))).mono
        fun p hp ↦ by rcases hp with (rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩).congr
        fun θ ↦ by simp [rotFwd_def, rotX_def, rotY_def, rotZ_def, embedSingleQubit_mul]
  have hlist : ∀ l : List (Fin n), l.Nodup → UnitaryDerivs {p | p.1 = d ∧ p.2.1 ∈ l}
      (fun θ : FlatSEParams n D ↦
        (l.map fun q ↦ embedSingleQubit q (seWire k (unflattenSEParams θ d q))).prod) := fun l ↦ by
    induction l with
    | nil => intro _; exact (UnitaryDerivs.const (OneMemClass.one_mem _)).mono (Set.empty_subset _)
    | cons q t ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      have hdisj : Disjoint {p : Fin D × Fin n × Fin 3 | p.1 = d ∧ p.2.1 = q}
          {p | p.1 = d ∧ p.2.1 ∈ t} :=
        Set.disjoint_left.mpr fun p (h1 : p.1 = d ∧ p.2.1 = q) (h2 : p.1 = d ∧ p.2.1 ∈ t) ↦
          hnd.1 (h1.2 ▸ h2.2)
      refine ((hwire q).mul hdisj (ih hnd.2)).mono fun p hp ↦ ?_
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, by simp [h2]⟩
  have hsub : {p : Fin D × Fin n × Fin 3 | p.1 = d ∧ p.2.1 ∈ List.finRange n} ⊆ {p | p.1 = d} :=
    fun _ ⟨h1, _⟩ ↦ h1
  exact ((hlist (List.finRange n) (List.nodup_finRange n)).mono hsub).congr
    fun θ ↦ by rw [seLayer_eq_tensor_seWire, tensorProdMat_eq_list_prod]
theorem contDiff_flatSECircuit {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (flatSECircuit U_ent D) := by
  have hrec : ∀ (D' : ℕ) (f : FlatSEParams n D → Fin D' → LayerParams n),
      (∀ k d, ContDiff ℝ m (fun x ↦ seLayer k (f x d))) →
      ContDiff ℝ m (fun x ↦ seCircuit U_ent D' (f x)) := fun D' ↦ by
    induction D' with
    | zero => intro _ _; exact contDiff_const
    | succ D' ih =>
      intro f hf; cases D' with
      | zero =>
        have heq : (fun x ↦ U_ent * seLayer 0 (f x 0)) = (fun x ↦ seCircuit U_ent 1 (f x)) :=
          funext fun x ↦ by rw [seCircuit_one, seLayer_def]; simp
        exact heq ▸ contDiff_const.mul (hf 0 0)
      | succ k => exact (hf (k + 1) (Fin.last (k + 1))).mul (ih _ fun j d ↦ hf j d.castSucc)
  exact hrec D unflattenSEParams fun k d ↦ (unitaryDerivs_seLayer k d).smooth.of_le le_top
theorem contDiff_flatSEState {n : ℕ} (U_ent : NQuBitMatrix n) (D : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (flatSEState U_ent D) := by
  rw [show flatSEState U_ent D = fun θ ↦ evalKetCLM n (flatSECircuit U_ent D θ) from
    funext fun θ ↦ by rw [flatSEState_eq_applyMat, applyMat_eq_toEuclideanCLM]; rfl]
  exact (evalKetCLM n).contDiff.comp (contDiff_flatSECircuit U_ent D m)
private lemma contDiff_vqeEnergy_clm {n : ℕ} (H : NQuBitMatrix n) (m : WithTop ℕ∞) :
    ContDiff ℝ m (vqeEnergy H) := by
  let ψ : NQuBitMatrix n →L[ℝ] NQuBitState n := evalKetCLM n
  let Hψ : NQuBitMatrix n →L[ℝ] NQuBitState n := ((toECLM H).restrictScalars ℝ).comp ψ
  have h := (Complex.reCLM.contDiff (n := m)).comp
    ((ψ.contDiff (n := m)).inner ℂ (Hψ.contDiff (n := m)))
  have heq : (⇑Complex.reCLM ∘ fun U ↦ ⟪ψ U, Hψ U⟫_ℂ) = vqeEnergy H := funext fun U ↦ by
    rw [vqeEnergy_def, vqeStateEnergy_def, QuantumInformation.expectationValue_apply,
      ← Matrix.toEuclideanCLM_apply, applyMat_eq_toEuclideanCLM]; rfl
  exact heq ▸ h
theorem contDiff_flatSEEnergy {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (flatSEEnergy H U_ent D) :=
  (contDiff_vqeEnergy_clm H m).comp (contDiff_flatSECircuit U_ent D m)
theorem contDiff_flatHomotopyEnergy {n : ℕ} (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (flatHomotopyEnergy H U_ent G D) := by
  let genCLM : ℝ →L[ℝ] NQuBitMatrix n := (ContinuousLinearMap.id ℝ ℝ).smulRight (-(Complex.I • G))
  have h0 := ((NormedSpace.contDiff_exp ℝ (A := NQuBitMatrix n)).of_le (le_top : m ≤ ⊤)).comp
    (genCLM.contDiff.comp (contDiff_snd (E := FlatSEParams n D) (F := ℝ)))
  have heq : (NormedSpace.exp ∘ ⇑genCLM ∘ Prod.snd) =
      (fun p : FlatSEParams n D × ℝ ↦ NormedSpace.exp (-(Complex.I * (p.2 : ℂ)) • G)) :=
    funext fun p ↦ by dsimp [genCLM]; congr 1; ext i j; simp [Complex.real_smul]; ring
  exact (contDiff_vqeEnergy_clm H m).comp
    ((heq ▸ h0).mul ((contDiff_flatSECircuit U_ent D m).comp contDiff_fst))
/-- Euclidean Riesz gradient $\nabla E_D(\boldsymbol{\theta}) \in \mathbb{R}^{3nD}$ of
`flatSEEnergy`. -/
noncomputable def flatSEGrad {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    FlatSEParams n D :=
  (InnerProductSpace.toDual ℝ (FlatSEParams n D)).symm (fderiv ℝ (flatSEEnergy H U_ent D) θ)
lemma flatSEGrad_def {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEGrad H U_ent D θ =
      (InnerProductSpace.toDual ℝ (FlatSEParams n D)).symm (fderiv ℝ (flatSEEnergy H U_ent D) θ) :=
  rfl
lemma inner_flatSEGrad {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ v : FlatSEParams n D) :
    ⟪flatSEGrad H U_ent D θ, v⟫_ℝ = fderiv ℝ (flatSEEnergy H U_ent D) θ v := by
  rw [flatSEGrad_def, InnerProductSpace.toDual_symm_apply]
/-- Symmetric Euclidean Hessian operator $\nabla^2 E_D(\boldsymbol{\theta})$ of `flatSEEnergy`. -/
noncomputable def flatSEHess {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    FlatSEParams n D →L[ℝ] FlatSEParams n D := fderiv ℝ (flatSEGrad H U_ent D) θ
lemma flatSEHess_def {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEHess H U_ent D θ = fderiv ℝ (flatSEGrad H U_ent D) θ := rfl
private noncomputable def toDualSymmCLM (n D : ℕ) :
    StrongDual ℝ (FlatSEParams n D) →L[ℝ] FlatSEParams n D :=
  (InnerProductSpace.toDual ℝ (FlatSEParams n D)).symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem contDiff_flatSEGrad {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (flatSEGrad H U_ent D) :=
  (toDualSymmCLM n D).contDiff.comp ((contDiff_flatSEEnergy H U_ent D (m + 1)).fderiv_right le_rfl)
theorem isSymmetric_flatSEHess {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ)
    (θ u v : FlatSEParams n D) :
    ⟪flatSEHess H U_ent D θ u, v⟫_ℝ = ⟪u, flatSEHess H U_ent D θ v⟫_ℝ := by
  have hd := ((contDiff_flatSEEnergy H U_ent D 2).fderiv_right
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hfd : fderiv ℝ (flatSEGrad H U_ent D) θ =
      (toDualSymmCLM n D).comp (fderiv ℝ (fderiv ℝ (flatSEEnergy H U_ent D)) θ) := by
    change fderiv ℝ ((toDualSymmCLM n D) ∘ fderiv ℝ (flatSEEnergy H U_ent D)) θ = _
    rw [fderiv_comp θ (toDualSymmCLM n D).differentiableAt (hd θ), ContinuousLinearMap.fderiv]
  rw [flatSEHess_def, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ _).symm _, v⟫_ℝ = ⟪u, (InnerProductSpace.toDual ℝ _).symm _⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    ((contDiff_flatSEEnergy H U_ent D 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]
lemma flatSEGrad_add_ham {n : ℕ} (H₁ H₂ U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEGrad (H₁ + H₂) U_ent D θ = flatSEGrad H₁ U_ent D θ + flatSEGrad H₂ U_ent D θ := by
  apply ext_inner_right ℝ; intro v; rw [inner_add_left, inner_flatSEGrad, inner_flatSEGrad,
    inner_flatSEGrad]
  have hd1 := ((contDiff_flatSEEnergy H₁ U_ent D 1).differentiable one_ne_zero θ).hasFDerivAt
  have hd2 := ((contDiff_flatSEEnergy H₂ U_ent D 1).differentiable one_ne_zero θ).hasFDerivAt
  rw [((hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ flatSEEnergy_add_ham H₁ H₂ U_ent D x)).fderiv]; rfl
lemma flatSEHess_add_ham {n : ℕ} (H₁ H₂ U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    flatSEHess (H₁ + H₂) U_ent D θ = flatSEHess H₁ U_ent D θ + flatSEHess H₂ U_ent D θ := by
  have hd1 := ((contDiff_flatSEGrad H₁ U_ent D 1).differentiable one_ne_zero θ).hasFDerivAt
  have hd2 := ((contDiff_flatSEGrad H₂ U_ent D 1).differentiable one_ne_zero θ).hasFDerivAt
  rw [flatSEHess_def, flatSEHess_def, flatSEHess_def, ((hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ flatSEGrad_add_ham H₁ H₂ U_ent D x)).fderiv]
private lemma unitaryDerivs_flatSECircuit {n D : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ UGroup n) : UnitaryDerivs Set.univ (flatSECircuit U_ent D) := by
  have hrec : ∀ (D' : ℕ) (emb : Fin D' ↪ Fin D), UnitaryDerivs {p | p.1 ∈ Set.range emb}
      (fun θ : FlatSEParams n D ↦ seCircuit U_ent D' (fun d' ↦ unflattenSEParams θ (emb d'))) :=
    fun D' ↦ by
      induction D' with
      | zero =>
        intro _; exact (UnitaryDerivs.const (OneMemClass.one_mem _)).mono (Set.empty_subset _)
      | succ D' ih =>
        intro emb; cases D' with
        | zero =>
          refine (((UnitaryDerivs.const hU).mul (disjoint_bot_left (a := _))
            (unitaryDerivs_seLayer (D := D) 0 (emb 0))).mono fun p hp ↦ ?_).congr
            fun θ ↦ by rw [seCircuit_one, seLayer_def]; simp
          rcases hp with h | (h0 : p.1 = emb 0)
          · cases h
          · exact ⟨0, h0.symm⟩
        | succ m =>
          let emb' : Fin (m + 1) ↪ Fin D := Fin.castSuccEmb.trans emb
          have hd : Disjoint {p : Fin D × Fin n × Fin 3 | p.1 = emb (Fin.last (m + 1))}
              {p | p.1 ∈ Set.range emb'} := Set.disjoint_left.mpr fun p h1 ⟨d', h2⟩ ↦
            Fin.castSucc_ne_last d' (emb.injective (h2.trans h1))
          refine (((unitaryDerivs_seLayer (m + 1) (emb (Fin.last (m + 1)))).mul hd
            (ih emb')).mono fun p hp ↦ ?_).congr fun _ ↦ rfl
          rcases hp with (h1 : p.1 = emb (Fin.last (m + 1))) | ⟨d', h2⟩
          · exact ⟨Fin.last (m + 1), h1.symm⟩
          · exact ⟨d'.castSucc, h2⟩
  exact (hrec D (Function.Embedding.refl _)).mono (Set.subset_univ _)
theorem norm_fderiv_flatSEState_single_le {n D : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) (j : Fin D × Fin n × Fin 3) :
    ‖fderiv ℝ (flatSEState U_ent D) θ (esingle j 1)‖ ≤ 1 / 2 := by
  have hc := unitaryDerivs_flatSECircuit (D := D) hU
  rw [(hasDerivAt_fderiv_ray (contDiff_flatSEState U_ent D 1) θ (esingle j 1)).unique
    ((evalKetCLM n).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_fderiv_ray (hc.smooth.of_le le_top) θ (esingle j 1)))]
  have hb := (toECLM (fderiv ℝ (flatSECircuit U_ent D) θ (esingle j 1))).le_opNorm (ketZero n)
  rw [(isNormalizedState_ketZero n).norm_eq_one, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hb
  exact hb.trans (hc.d1_le θ j)
theorem fderiv_flatSEEnergy_apply {n D : ℕ} {H : NQuBitMatrix n} (hH : H.IsHermitian)
    (U_ent : NQuBitMatrix n) (θ v : FlatSEParams n D) :
    fderiv ℝ (flatSEEnergy H U_ent D) θ v =
      2 * (⟪fderiv ℝ (flatSEState U_ent D) θ v, toECLM H (flatSEState U_ent D θ)⟫_ℂ).re := by
  let Hclm : NQuBitState n →L[ℝ] NQuBitState n := (toECLM H).restrictScalars ℝ
  have hψ := hasDerivAt_fderiv_ray (contDiff_flatSEState U_ent D 1) θ v
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hψ.inner ℂ (Hclm.hasFDerivAt.comp_hasDerivAt 0 hψ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (flatSEEnergy_eq_re_inner H U_ent D (θ + t • v)).symm)
  rw [(hasDerivAt_fderiv_ray (contDiff_flatSEEnergy H U_ent D 1) θ v).unique h]
  simp only [Function.comp_apply, Complex.reCLM_apply, map_add, zero_smul, add_zero]
  have hs : ⟪flatSEState U_ent D θ, Hclm (fderiv ℝ (flatSEState U_ent D) θ v)⟫_ℂ =
      ⟪Hclm (flatSEState U_ent D θ), fderiv ℝ (flatSEState U_ent D) θ v⟫_ℂ :=
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) _ _).symm
  have hr : (⟪Hclm (flatSEState U_ent D θ), fderiv ℝ (flatSEState U_ent D) θ v⟫_ℂ).re =
      (⟪fderiv ℝ (flatSEState U_ent D) θ v, Hclm (flatSEState U_ent D θ)⟫_ℂ).re := by
    rw [← inner_conj_symm]; exact Complex.conj_re _
  rw [hs, hr]; dsimp [Hclm]; ring
theorem abs_fderiv_flatSEEnergy_single_le {n D : ℕ} {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D)
    (j : Fin D × Fin n × Fin 3) :
    |fderiv ℝ (flatSEEnergy H U_ent D) θ (esingle j 1)| ≤ ‖H‖ := by
  rw [fderiv_flatSEEnergy_apply hH, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hHψ : ‖toECLM H (flatSEState U_ent D θ)‖ ≤ ‖H‖ := by
    have h := (toECLM H).le_opNorm (flatSEState U_ent D θ)
    rwa [Matrix.l2_opNorm_toEuclideanCLM, norm_flatSEState hU, mul_one] at h
  linarith [(Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul (norm_fderiv_flatSEState_single_le hU θ j) hHψ (norm_nonneg _) (by positivity)))]
private lemma card_flatSEIdx (n D : ℕ) :
    ((Finset.univ : Finset (Fin D × Fin n × Fin 3)).card : ℝ) = 3 * n * D := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]; push_cast; ring
theorem norm_flatSEGrad_le {n D : ℕ} {ΔH U_ent : NQuBitMatrix n} (hΔH : ΔH.IsHermitian)
    (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) :
    ‖flatSEGrad ΔH U_ent D θ‖ ≤ Real.sqrt (3 * n * D : ℝ) * ‖ΔH‖ := by
  have hsq : ‖flatSEGrad ΔH U_ent D θ‖ ^ 2 ≤ (Real.sqrt (3 * n * D : ℝ) * ‖ΔH‖) ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin D × Fin n × Fin 3) ℝ).sum_sq_norm_inner_right]
    have ht : ∀ j, ‖⟪EuclideanSpace.basisFun _ ℝ j, flatSEGrad ΔH U_ent D θ⟫_ℝ‖ ^ 2 =
        |fderiv ℝ (flatSEEnergy ΔH U_ent D) θ (esingle j 1)| ^ 2 := fun j ↦ by
      rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_flatSEGrad, Real.norm_eq_abs]
    simp_rw [ht]; refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _)
      (abs_fderiv_flatSEEnergy_single_le hΔH hU θ j) 2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_flatSEIdx, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (flatSEGrad ΔH U_ent D θ),
    mul_nonneg (Real.sqrt_nonneg (3 * n * D : ℝ)) (norm_nonneg ΔH)]
theorem norm_flatSEGrad_add_sub_le {n D : ℕ} (H : NQuBitMatrix n) {ΔH U_ent : NQuBitMatrix n}
    (hΔH : ΔH.IsHermitian) (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) :
    ‖flatSEGrad (H + ΔH) U_ent D θ - flatSEGrad H U_ent D θ‖ ≤
      Real.sqrt (3 * n * D : ℝ) * ‖ΔH‖ := by
  rw [flatSEGrad_add_ham, add_sub_cancel_left]; exact norm_flatSEGrad_le hΔH hU θ
theorem norm_fderiv_fderiv_flatSEState_single_le {n D : ℕ} {U_ent : NQuBitMatrix n}
    (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) (k j : Fin D × Fin n × Fin 3) :
    ‖fderiv ℝ (fderiv ℝ (flatSEState U_ent D)) θ (esingle k 1) (esingle j 1)‖ ≤ 1 / 4 := by
  have hc := unitaryDerivs_flatSECircuit (D := D) hU
  have hd1 : ∀ x, fderiv ℝ (flatSEState U_ent D) x (esingle j 1) =
      evalKetCLM n (fderiv ℝ (flatSECircuit U_ent D) x (esingle j 1)) := fun x ↦
    (hasDerivAt_fderiv_ray (contDiff_flatSEState U_ent D 1) x (esingle j 1)).unique
      ((evalKetCLM n).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_fderiv_ray (hc.smooth.of_le le_top) x (esingle j 1)))
  have h1 := hasDerivAt_fderiv2_ray (contDiff_flatSEState U_ent D 2) θ (esingle k 1) (esingle j 1)
  simp_rw [hd1] at h1
  rw [h1.unique ((evalKetCLM n).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_fderiv2_ray (hc.smooth.of_le le_top) θ (esingle k 1) (esingle j 1)))]
  have hb := (toECLM (fderiv ℝ (fderiv ℝ (flatSECircuit U_ent D)) θ (esingle k 1)
    (esingle j 1))).le_opNorm (ketZero n)
  rw [(isNormalizedState_ketZero n).norm_eq_one, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hb
  exact hb.trans (hc.d2_le θ k j)
theorem inner_flatSEHess_apply {n D : ℕ} {H : NQuBitMatrix n} (hH : H.IsHermitian)
    (U_ent : NQuBitMatrix n) (θ u v : FlatSEParams n D) :
    ⟪u, flatSEHess H U_ent D θ v⟫_ℝ =
      2 * (⟪fderiv ℝ (fderiv ℝ (flatSEState U_ent D)) θ u v, toECLM H (flatSEState U_ent D θ)⟫_ℂ +
        ⟪fderiv ℝ (flatSEState U_ent D) θ v,
          toECLM H (fderiv ℝ (flatSEState U_ent D) θ u)⟫_ℂ).re := by
  rw [← isSymmetric_flatSEHess H U_ent D θ u v]
  let Hclm : NQuBitState n →L[ℝ] NQuBitState n := (toECLM H).restrictScalars ℝ
  have hlhs := ((hasDerivAt_fderiv_ray (contDiff_flatSEGrad H U_ent D 1) θ u).inner ℝ
    (hasDerivAt_const 0 v)).congr_deriv (by rw [inner_zero_right, zero_add, ← flatSEHess_def])
  have hd2 := hasDerivAt_fderiv2_ray (contDiff_flatSEState U_ent D 2) θ u v
  have hd1 := Hclm.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_fderiv_ray (contDiff_flatSEState U_ent D 1) θ u)
  have hrhs : HasDerivAt (fun t : ℝ ↦ ⟪flatSEGrad H U_ent D (θ + t • u), v⟫_ℝ) _ (0 : ℝ) :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd2.inner ℂ hd1)).const_mul
      2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [inner_flatSEGrad, fderiv_flatSEEnergy_apply hH]; rfl)
  rw [hlhs.unique hrhs]
  simp only [Function.comp_apply, Complex.reCLM_apply, map_add, zero_smul, add_zero]
  dsimp [Hclm]; ring
theorem abs_inner_flatSEHess_single_le {n D : ℕ} {ΔH U_ent : NQuBitMatrix n}
    (hΔH : ΔH.IsHermitian) (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D)
    (k j : Fin D × Fin n × Fin 3) :
    |⟪esingle k 1, flatSEHess ΔH U_ent D θ (esingle j 1)⟫_ℝ| ≤ ‖ΔH‖ := by
  rw [inner_flatSEHess_apply hΔH, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have h1 : ‖⟪fderiv ℝ (fderiv ℝ (flatSEState U_ent D)) θ (esingle k 1) (esingle j 1),
      toECLM ΔH (flatSEState U_ent D θ)⟫_ℂ‖ ≤ (1 / 4) * ‖ΔH‖ := by
    have hψ := (toECLM ΔH).le_opNorm (flatSEState U_ent D θ)
    rw [Matrix.l2_opNorm_toEuclideanCLM, norm_flatSEState hU, mul_one] at hψ
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (norm_fderiv_fderiv_flatSEState_single_le hU θ k j) hψ (norm_nonneg _) (by positivity))
  have h2 : ‖⟪fderiv ℝ (flatSEState U_ent D) θ (esingle j 1),
      toECLM ΔH (fderiv ℝ (flatSEState U_ent D) θ (esingle k 1))⟫_ℂ‖ ≤ (1 / 4) * ‖ΔH‖ := by
    have hd : ‖toECLM ΔH (fderiv ℝ (flatSEState U_ent D) θ (esingle k 1))‖ ≤ ‖ΔH‖ * (1 / 2) := by
      have h0 := (toECLM ΔH).le_opNorm (fderiv ℝ (flatSEState U_ent D) θ (esingle k 1))
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left
        (norm_fderiv_flatSEState_single_le hU θ k) (norm_nonneg _))
    exact (norm_inner_le_norm _ _).trans <| (mul_le_mul (norm_fderiv_flatSEState_single_le hU θ j)
      hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [(Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add h1 h2))]
private lemma eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v = ∑ idx : ι, v.ofLp idx • esingle idx 1 := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun ι ℝ).sum_repr v).symm

theorem norm_flatSEHess_le {n D : ℕ} {ΔH U_ent : NQuBitMatrix n} (hΔH : ΔH.IsHermitian)
    (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) :
    ‖flatSEHess ΔH U_ent D θ‖ ≤ (3 * n * D : ℝ) * ‖ΔH‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg ΔH))
    fun v ↦ ?_
  have hk : ∀ k : Fin D × Fin n × Fin 3,
      ⟪esingle k 1, flatSEHess ΔH U_ent D θ v⟫_ℝ ^ 2 ≤
        ‖v‖ ^ 2 * ((3 * n * D : ℝ) * ‖ΔH‖ ^ 2) := fun k ↦ by
    have hl : ⟪esingle k 1, flatSEHess ΔH U_ent D θ v⟫_ℝ =
        ∑ j, v.ofLp j * ⟪esingle k 1, flatSEHess ΔH U_ent D θ (esingle j 1)⟫_ℝ := by
      conv_lhs => rw [eq_sum_single v, map_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right]
    have hr : ∑ j, ⟪esingle k 1, flatSEHess ΔH U_ent D θ (esingle j 1)⟫_ℝ ^ 2 ≤
        (3 * n * D : ℝ) * ‖ΔH‖ ^ 2 := (Finset.sum_le_sum fun j _ ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_inner_flatSEHess_single_le hΔH hU θ k j) 2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_flatSEIdx])
    have hv : ∑ j, v.ofLp j ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hl]; exact (Finset.sum_mul_sq_le_sq_mul_sq .univ _ _).trans
      (by rw [hv]; exact mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  have hsq : ‖flatSEHess ΔH U_ent D θ v‖ ^ 2 ≤ ((3 * n * D : ℝ) * ‖ΔH‖ * ‖v‖) ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin D × Fin n × Fin 3) ℝ).sum_sq_norm_inner_right]
    simp_rw [EuclideanSpace.basisFun_apply, Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_flatSEIdx]; ring)
  nlinarith [norm_nonneg (flatSEHess ΔH U_ent D θ v),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * n * D) (norm_nonneg ΔH)) (norm_nonneg v)]
theorem norm_flatSEHess_add_sub_le {n D : ℕ} (H : NQuBitMatrix n) {ΔH U_ent : NQuBitMatrix n}
    (hΔH : ΔH.IsHermitian) (hU : U_ent ∈ UGroup n) (θ : FlatSEParams n D) :
    ‖flatSEHess (H + ΔH) U_ent D θ - flatSEHess H U_ent D θ‖ ≤ (3 * n * D : ℝ) * ‖ΔH‖ := by
  rw [flatSEHess_add_ham, add_sub_cancel_left]; exact norm_flatSEHess_le hΔH hU θ
theorem norm_flatSEGrad_diff_lipschitz {n D : ℕ} (H : NQuBitMatrix n) {ΔH U_ent : NQuBitMatrix n}
    (hΔH : ΔH.IsHermitian) (hU : U_ent ∈ UGroup n) (θ₁ θ₂ : FlatSEParams n D) :
    ‖(flatSEGrad (H + ΔH) U_ent D θ₁ - flatSEGrad H U_ent D θ₁) -
        (flatSEGrad (H + ΔH) U_ent D θ₂ - flatSEGrad H U_ent D θ₂)‖ ≤
      (3 * n * D : ℝ) * ‖ΔH‖ * ‖θ₁ - θ₂‖ := by
  simp_rw [flatSEGrad_add_ham, add_sub_cancel_left]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (f := flatSEGrad ΔH U_ent D)
    (fun θ _ ↦ (contDiff_flatSEGrad ΔH U_ent D 1).differentiable one_ne_zero θ)
    (fun θ _ ↦ by simpa [flatSEHess_def] using norm_flatSEHess_le hΔH hU θ)
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
theorem flatSEEnergy_conj_twoLayerUnitary {n : ℕ} (H U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref : LayerParams n) (φ : TwoLayerFlatParams n) (θ : FlatSEParams n D) :
    flatSEEnergy ((twoLayerUnitary D θ_ref φ).conjTranspose * H * twoLayerUnitary D θ_ref φ)
        U_ent D θ =
      seEnergy H U_ent (D + 2) (jitterExpand θ_ref (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2
        (unflattenSEParams θ)) := by
  rw [flatSEEnergy_def, seEnergy_def, vqeEnergy_def, ← vqeStateEnergy_applyMat, ← applyMat_mul,
    seEnergy_def, vqeEnergy_def, seCircuit_jitterExpand U_ent hD, flattenTwoLayer_unflattenTwoLayer]
theorem norm_flatSEGrad_twoLayerUnitary_sub_le {n : ℕ} {H U_ent : NQuBitMatrix n}
    (hH : H.IsHermitian) (hU : U_ent ∈ UGroup n) {D : ℕ} (θ_ref : LayerParams n)
    {φ : TwoLayerFlatParams n} (hφ : ∀ q, qubitPerturbL1 φ q < Real.pi) (θ : FlatSEParams n D) :
    ‖flatSEGrad ((twoLayerUnitary D θ_ref φ).conjTranspose * H * twoLayerUnitary D θ_ref φ)
        U_ent D θ - flatSEGrad H U_ent D θ‖ ≤
      Real.sqrt (3 * n * D : ℝ) * (2 * ‖twoLayerGenerator D θ_ref φ‖ * ‖H‖) := by
  let Ht := (twoLayerUnitary D θ_ref φ).conjTranspose * H * twoLayerUnitary D θ_ref φ
  have hHt : Ht.IsHermitian := by
    change Ht.conjTranspose = Ht; dsimp [Ht]; rw [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hg := norm_flatSEGrad_add_sub_le H (hHt.sub hH) hU θ
  rw [show H + (Ht - H) = Ht by abel] at hg
  have hdH : ‖Ht - H‖ ≤ 2 * ‖twoLayerGenerator D θ_ref φ‖ * ‖H‖ := by
    have hc : (NormedSpace.exp (-Complex.I • twoLayerGenerator D θ_ref φ)).conjTranspose =
        NormedSpace.exp (Complex.I • twoLayerGenerator D θ_ref φ) := by
      simpa using conj_exp_neg_I (isHermitian_twoLayerGenerator D θ_ref φ) 1
    dsimp [Ht]; rw [← exp_neg_I_smul_twoLayerGenerator D θ_ref hφ, hc]
    exact norm_exp_conj_sub_le (isHermitian_twoLayerGenerator D θ_ref φ) H
  exact hg.trans (mul_le_mul_of_nonneg_left hdH (Real.sqrt_nonneg _))

end Papers.arxiv_2607_16800
