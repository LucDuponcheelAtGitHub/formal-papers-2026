module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.LiouvilleManifold

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Liouville Half-Plane Symmetric Tensor Basis and Slice ODE Calculus

This module formalizes the symmetric tensor basis, coordinate PDE calculus, covariant derivative
symmetrization identities, and slice ODE integrators on `M' = halfPlaneOpen = {(u, v) ∈ ℝ² | u > 0}`
supporting Section 7 (lines 1552–1575) of `ReebCosy.tex` (`arXiv:2607.17407v2`):

1. **Coordinate frame & symmetric tensor basis**: `halfPlanePt`, `tangentSpace_eq_coordVec`,
   `oneForm_eq_halfPlaneCoord`, `halfPlaneSymmTensor`, `halfPlaneSymmTensor1/2/3`, and unique
   coordinate representations `exists_unique_halfPlaneSymmTensor{1,2,3}`.
2. **Coordinate partial calculus & slice ODE solvers**: `partialU`/`partialV` product/power rules,
   constancy lemmas, `eq_div_u_sq_of_partialU_add_two_div_u` (`∂_u S + (2/u) S = 0`),
   `eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u` (`∂_u S + (3/(2u)) S = 0`), and
   `partialV_slice_one`.
3. **Symmetric covariant derivative & obstruction formulas**: `evalForms_covDeriv_{U,V}_symm`,
   `evalForms_foulingObstruction_halfPlaneBasis`, and `evalForms_R_symm`.

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 7 infrastructure
  supporting Section 7 (lines 1552–1575); obstruction characterizations and tensor solutions
  live in `LiouvilleFouling.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti TopologicalSpace VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "𝔛M'" => Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯
local notation "Ω¹M'" => SmoothForm I2 halfPlaneOpen ℝ 1
local notation "𝒯M'" => ContravariantTensor I2 halfPlaneOpen

/-! ### Section 7.3: Coordinate basis, symmetric tensors, and slice ODE helpers -/

section HalfPlaneCalculusAndBasis

/-- Constructor for points `(u, v) ∈ M'` (`u > 0`). -/
def halfPlanePt (u v : ℝ) (hu : 0 < u) : halfPlaneOpen :=
  ⟨!₂[u, v], (mem_halfPlaneOpen_iff _).mpr hu⟩

@[simp] theorem halfPlanePt_zero (u v : ℝ) (hu : 0 < u) :
    (halfPlanePt u v hu).1 0 = u := by rfl

@[simp] theorem halfPlanePt_one (u v : ℝ) (hu : 0 < u) :
    (halfPlanePt u v hu).1 1 = v := by rfl

private theorem halfPlanePt_self (p : halfPlaneOpen) :
    halfPlanePt (p.1 0) (p.1 1) ((mem_halfPlaneOpen_iff p.1).mp p.2) = p := by
  apply Subtype.ext; apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i; fin_cases i <;> rfl

theorem tangentSpace_eq_coordVec (p : halfPlaneOpen) (v : TangentSpace I2 p) :
    v = v.ofLp 0 • coordVecU p + v.ofLp 1 • coordVecV p := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i
  change v.ofLp i = v.ofLp 0 * (coordVecU p).ofLp i + v.ofLp 1 * (coordVecV p).ofLp i
  fin_cases i <;> simp

/-- Coordinate expansion of a cotangent vector at `p ∈ M'` in the basis `(du|_p, dv|_p)`. -/
theorem covector_eq_halfPlaneCoord (p : halfPlaneOpen) (ξ : TangentSpace I2 p →L[ℝ] ℝ) :
    ξ = ξ (coordVecU p) • degreeOneEquiv coordFormU p +
      ξ (coordVecV p) • degreeOneEquiv coordFormV p := by
  apply ContinuousLinearMap.ext; intro v
  conv_lhs => rw [tangentSpace_eq_coordVec p v]
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
    degreeOneEquiv_coordFormU, degreeOneEquiv_coordFormV]
  simp only [smul_eq_mul]; ring

/-- Coordinate expansion `θ = θ(∂_u) du + θ(∂_v) dv` of a smooth `1`-form on `M'`. -/
theorem oneForm_eq_halfPlaneCoord (θ : Ω¹M') :
    θ = evalVectorField θ coordVecU • coordFormU +
      evalVectorField θ coordVecV • coordFormV := by
  apply degreeOneEquiv.injective; ext p v
  rw [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap]
  conv_lhs => rw [covector_eq_halfPlaneCoord p (degreeOneEquiv θ p)]
  simp [evalVectorField_apply]

/-- Coordinate basis `1`-form selector (`false ↦ du`, `true ↦ dv`) on `M'`. -/
def halfPlaneBasisForm (b : Bool) : Ω¹M' := if b then coordFormV else coordFormU

@[simp] theorem halfPlaneBasisForm_false : halfPlaneBasisForm false = coordFormU := by rfl
@[simp] theorem halfPlaneBasisForm_true : halfPlaneBasisForm true = coordFormV := by rfl

/-- Constant smooth scalar function `c` on `M'`. -/
def constHalfPlane (c : ℝ) : C^∞⟮I2, halfPlaneOpen; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩

theorem constHalfPlane_def (c : ℝ) :
    constHalfPlane c = ⟨fun _ ↦ c, contMDiff_const⟩ := by rfl

@[simp] theorem constHalfPlane_apply (c : ℝ) (p : halfPlaneOpen) :
    constHalfPlane c p = c := by rfl

/-- Smooth reciprocal coordinate `u⁻¹` on `M'`. -/
def invCoordU : C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  ⟨fun p ↦ (coordU p)⁻¹, coordU.contMDiff.inv₀ fun p ↦ by
    rw [coordU_apply]; exact ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'⟩

@[simp] theorem invCoordU_apply (p : halfPlaneOpen) : invCoordU p = (p.1 0)⁻¹ := by
  rw [invCoordU]; exact congrArg Inv.inv (coordU_apply p)

/-- Smooth inverse square `u⁻²` on `M'`. -/
def invCoordUSq : C^∞⟮I2, halfPlaneOpen; ℝ⟯ := invCoordU * invCoordU

@[simp] theorem invCoordUSq_apply (p : halfPlaneOpen) : invCoordUSq p = (p.1 0 ^ 2)⁻¹ := by
  rw [invCoordUSq, ContMDiffMap.coe_mul, Pi.mul_apply, invCoordU_apply]; ring

/-- Number of `true` entries in `b : Fin k → Bool`, as an element of `Fin (k + 1)`. -/
def halfPlaneCountTrue : {k : ℕ} → (Fin k → Bool) → Fin (k + 1)
  | 0, _ => 0
  | _ + 1, b =>
    if b 0 then (halfPlaneCountTrue (Fin.tail b)).succ
    else (halfPlaneCountTrue (Fin.tail b)).castSucc

theorem halfPlaneCountTrue_eq_card :
    ∀ {k : ℕ} (b : Fin k → Bool),
      (halfPlaneCountTrue b).1 = (Finset.univ.filter fun j ↦ b j = true).card
  | 0, _ => by simp [halfPlaneCountTrue]
  | k + 1, b => by
    have ih := halfPlaneCountTrue_eq_card (Fin.tail b)
    let S := Finset.univ.filter fun i : Fin k ↦ Fin.tail b i = true
    have hf : Finset.univ.filter (fun j : Fin (k + 1) ↦ b j = true) =
        if b 0 = true then insert 0 (S.map (Fin.succEmb k)) else S.map (Fin.succEmb k) := by
      ext j; cases j using Fin.cases with
      | zero => by_cases h0 : b 0 = true <;> simp [S, h0]
      | succ i =>
        have hi : i ∈ S ↔ b i.succ = true := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        by_cases h0 : b 0 = true <;> simp [h0, hi]
    rw [hf]
    by_cases h0 : b 0 = true
    · have h0n : (0 : Fin (k + 1)) ∉ S.map (Fin.succEmb k) := by simp
      simp [halfPlaneCountTrue, h0, Finset.card_map, ih, Finset.card_insert_of_notMem h0n, S]
    · simp [halfPlaneCountTrue, h0, Finset.card_map, ih, S]

private def halfPlaneBasisMonomial {k : ℕ} (s : Finset (Fin k)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ (E2 →L[ℝ] ℝ)) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    fun j ↦ ContinuousLinearMap.apply ℝ ℝ (if j ∈ s then (!₂[(0 : ℝ), 1] : E2) else !₂[1, 0])

private theorem halfPlaneBasisMonomial_apply {k : ℕ} (s : Finset (Fin k))
    (ξ : Fin k → (E2 →L[ℝ] ℝ)) :
    halfPlaneBasisMonomial s ξ =
      ∏ j : Fin k, if j ∈ s then ξ j !₂[(0 : ℝ), 1] else ξ j !₂[1, 0] := by
  rw [halfPlaneBasisMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j ∈ s <;> simp [hj]

/-- Symmetric `(k, 0)`-tensor field on `M'` whose basis value on a `k`-tuple with `m` copies of
`dv` and `k - m` copies of `du` is `c m`. -/
def halfPlaneSymmTensor {k : ℕ} (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) : 𝒯M' k where
  toFun p := ∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p •
      halfPlaneBasisMonomial s
  contMDiff_eval α := by
    let ξp : halfPlaneOpen → Fin k → (E2 →L[ℝ] ℝ) := fun p i ↦ degreeOneEquiv (α i) p
    have hsum : (fun p : halfPlaneOpen ↦ (∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p •
          halfPlaneBasisMonomial s) (ξp p)) =
        fun p ↦ ∑ s : Finset (Fin k),
          c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p *
            ∏ j : Fin k, (if j ∈ s then evalVectorField (α j) coordVecV
              else evalVectorField (α j) coordVecU) p := funext fun p ↦ by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, halfPlaneBasisMonomial_apply]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte, ξp, evalVectorField_apply]
      · exact congrArg (degreeOneEquiv (α j) p) (coordVecV_eq p).symm
      · exact congrArg (degreeOneEquiv (α j) p) (coordVecU_eq p).symm
    change ContMDiff I2 𝓘(ℝ, ℝ) ∞ (fun p : halfPlaneOpen ↦ (∑ s : Finset (Fin k),
      c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p •
        halfPlaneBasisMonomial s) (ξp p))
    rw [hsum]
    refine ContMDiff.sum fun s _ ↦
      (c ⟨s.card, Nat.lt_succ_of_le
        (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩).contMDiff.mul
        (ContMDiff.prod fun j _ ↦ ?_)
    by_cases hj : j ∈ s <;> simp [hj, ContMDiffMap.contMDiff]

theorem halfPlaneSymmTensor_apply {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen)
    (ξ : Fin k → TangentSpace I2 p →L[ℝ] ℝ) :
    halfPlaneSymmTensor c p ξ =
      ∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p *
          ∏ j : Fin k, if j ∈ s then ξ j (coordVecV p) else ξ j (coordVecU p) := by
  let ξE : Fin k → (E2 →L[ℝ] ℝ) := ξ
  change (∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ p •
      halfPlaneBasisMonomial s) ξE = _
  rw [_root_.sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, halfPlaneBasisMonomial_apply]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte]
  · exact congrArg (ξE j) (coordVecV_eq p).symm
  · exact congrArg (ξE j) (coordVecU_eq p).symm

/-- Every `halfPlaneSymmTensor c` is symmetric. -/
theorem isSymmetric_halfPlaneSymmTensor {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    (halfPlaneSymmTensor c).IsSymmetric := by
  rw [isSymmetric_iff]; intro p σ ξ; rw [halfPlaneSymmTensor_apply, halfPlaneSymmTensor_apply]
  refine (Finset.sum_bij (fun s _ ↦ s.map σ.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun s _ ↦ ⟨s.map σ.toEmbedding, Finset.mem_univ _, by ext j; simp⟩) fun s _ ↦ ?_).symm
  congr 1
  · simp [Finset.card_map]
  · refine (Equiv.prod_comp σ fun j ↦
        if j ∈ s then ξ j (coordVecV p) else ξ j (coordVecU p)).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hmem : σ j ∈ s ↔ j ∈ s.map σ.symm.toEmbedding := by simp
    by_cases hj : j ∈ s.map σ.symm.toEmbedding
    · simp only [hj, ↓reduceIte, hmem.mpr hj]; rfl
    · simp only [hj, ↓reduceIte, mt hmem.mp hj]; rfl

theorem evalForms_halfPlaneSymmTensor_basis {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (b : Fin k → Bool) :
    evalForms (halfPlaneSymmTensor c) (fun j ↦ halfPlaneBasisForm (b j)) =
      c (halfPlaneCountTrue b) := by
  let s₀ : Finset (Fin k) := Finset.univ.filter fun j ↦ b j = true
  ext p; rw [evalForms_apply, halfPlaneSymmTensor_apply]
  have hterm : ∀ s : Finset (Fin k),
      (∏ j : Fin k, if j ∈ s then degreeOneEquiv (halfPlaneBasisForm (b j)) p (coordVecV p)
        else degreeOneEquiv (halfPlaneBasisForm (b j)) p (coordVecU p)) =
        if s = s₀ then 1 else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← evalVectorField_apply, ← evalVectorField_apply]
      cases hbj : b j <;> simp [s₀, hbj]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      obtain ⟨j, hj⟩ : ∃ j : Fin k, ¬ (j ∈ s ↔ j ∈ s₀) := by
        by_contra h; push Not at h; exact hs (Finset.ext h)
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [← evalVectorField_apply, ← evalVectorField_apply]
      cases hbj : b j <;> simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hbj,
        Bool.false_eq_true, iff_false, iff_true, not_not] at hj ⊢ <;>
        simp [hj]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 2; exact Fin.ext (halfPlaneCountTrue_eq_card b).symm

theorem evalForms_eq_of_eq_on_halfPlaneBasis {k : ℕ} {S T : 𝒯M' k}
    (h : ∀ b : Fin k → Bool,
      evalForms S (fun j ↦ halfPlaneBasisForm (b j)) =
        evalForms T (fun j ↦ halfPlaneBasisForm (b j))) :
    S = T := by
  rw [ext_evalForms]
  suffices hrec : ∀ n ≤ k, ∀ α : Fin k → Ω¹M',
      (∀ j : Fin k, n ≤ j.val → ∃ b : Bool, α j = halfPlaneBasisForm b) →
      evalForms S α = evalForms T α from
    fun α ↦ hrec k le_rfl α fun j hj ↦ absurd j.isLt (by omega)
  intro n; induction n with
  | zero =>
    intro _ α hα; choose b hb using fun j ↦ hα j (Nat.zero_le _)
    rw [show α = fun j ↦ halfPlaneBasisForm (b j) from funext hb]; exact h b
  | succ m ih =>
    intro hm α hα; let j₀ : Fin k := ⟨m, hm⟩
    have hs : ∀ U : 𝒯M' k, evalForms U α =
        evalVectorField (α j₀) coordVecU * evalForms U (Function.update α j₀ coordFormU) +
          evalVectorField (α j₀) coordVecV * evalForms U (Function.update α j₀ coordFormV) :=
      fun U ↦ by
        conv_lhs => rw [← Function.update_eq_self j₀ α, oneForm_eq_halfPlaneCoord (α j₀)]
        rw [evalForms_update_add, evalForms_update_smul_contMDiffMap,
          evalForms_update_smul_contMDiffMap]
    have hstep : ∀ b₀ : Bool, ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ (halfPlaneBasisForm b₀) j =
          halfPlaneBasisForm b := fun b₀ j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨b₀, by simp⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    have hstep0 := hstep false
    have hstep1 := hstep true
    simp only [halfPlaneBasisForm_false] at hstep0
    simp only [halfPlaneBasisForm_true] at hstep1
    rw [hs S, hs T, ih (by omega) _ hstep0, ih (by omega) _ hstep1]

private theorem card_filter_canonBool {k : ℕ} (m : Fin (k + 1)) :
    (Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true)).card = m.val := by
  have h : Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true) =
      Finset.attachFin (Finset.range m.val) fun _ hx ↦
        (Finset.mem_range.mp hx).trans_le (Nat.le_of_lt_succ m.isLt) := by
    ext j; simp [Finset.mem_attachFin]
  rw [h, Finset.card_attachFin, Finset.card_range]

/-- Every symmetric `(k, 0)`-tensor field on `M'` equals `halfPlaneSymmTensor c` for its
canonical basis coefficients `c`. -/
theorem eq_halfPlaneSymmTensor_of_isSymmetric {k : ℕ} {T : 𝒯M' k} (hT : T.IsSymmetric) :
    T = halfPlaneSymmTensor fun m : Fin (k + 1) ↦
      evalForms T (fun j : Fin k ↦ halfPlaneBasisForm (decide (j.val < m.val))) := by
  apply evalForms_eq_of_eq_on_halfPlaneBasis; intro b; rw [evalForms_halfPlaneSymmTensor_basis]
  let s : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  let m : Fin (k + 1) := halfPlaneCountTrue b
  let t : Finset (Fin k) := Finset.univ.filter (fun j ↦ j.val < m.val)
  have ht_card : t.card = s.card := by
    simpa [t, m, halfPlaneCountTrue_eq_card] using card_filter_canonBool m
  have e₁ : {j : Fin k // j ∈ t} ≃ {j : Fin k // j ∈ s} :=
    Fintype.equivOfCardEq (by simp [ht_card])
  have e₂ : {j : Fin k // j ∉ t} ≃ {j : Fin k // j ∉ s} :=
    Fintype.equivOfCardEq (by
      have hc : ∀ u : Finset (Fin k), Fintype.card {j : Fin k // j ∉ u} = uᶜ.card := fun u ↦ by
        rw [Fintype.card_subtype]; congr 1; ext j; simp
      rw [hc t, hc s, Finset.card_compl, Finset.card_compl, Fintype.card_fin, ht_card])
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  have hσ : (fun j ↦ halfPlaneBasisForm (b j)) ∘ σ =
      fun j : Fin k ↦ halfPlaneBasisForm (decide (j.val < m.val)) := by
    funext j; change halfPlaneBasisForm (b (σ j)) = _
    by_cases hj : j ∈ t
    · have hj' : j.val < m.val := by simpa [t] using hj
      have hmem : σ j ∈ s := by
        have hsum : (Equiv.sumCompl (· ∈ t)).symm j = Sum.inl ⟨j, hj⟩ :=
          (Equiv.sumCompl (· ∈ t)).injective (by simp)
        simp [σ, hsum]
      simp [hj', show b (σ j) = true from by simpa [s] using hmem]
    · have hj' : ¬ j.val < m.val := by simpa [t] using hj
      have hnmem : σ j ∉ s := by
        have hsum : (Equiv.sumCompl (· ∈ t)).symm j = Sum.inr ⟨j, hj⟩ :=
          (Equiv.sumCompl (· ∈ t)).injective (by simp)
        simpa [σ, hsum] using (e₂ ⟨j, hj⟩).2
      have hdu : b (σ j) = false := Bool.eq_false_iff.mpr fun hbj ↦ hnmem (by simp [s, hbj])
      simp [hj', hdu]
  rw [← (isSymmetric_iff_evalForms T).mp hT σ (fun j ↦ halfPlaneBasisForm (b j)), hσ]

theorem halfPlaneSymmTensor_eq_iff {k : ℕ} {T : 𝒯M' k} (hT : T.IsSymmetric)
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    T = halfPlaneSymmTensor c ↔
      ∀ m : Fin (k + 1),
        c m = evalForms T (fun j : Fin k ↦ halfPlaneBasisForm (decide (j.val < m.val))) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [evalForms_halfPlaneSymmTensor_basis]
    congr 1; apply Fin.ext; rw [halfPlaneCountTrue_eq_card]; exact (card_filter_canonBool m).symm
  · rw [eq_halfPlaneSymmTensor_of_isSymmetric hT]; congr 1; funext m; exact (h m).symm

/-- Symmetric `(2, 0)`-tensor field on `M'` with components `(A₁, B₁, C₁)`. -/
def halfPlaneSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) : 𝒯M' 2 :=
  halfPlaneSymmTensor ![A₁, B₁, C₁]

/-- Symmetric `(3, 0)`-tensor field on `M'` with components `(A₂, B₂, C₂, D₂)`. -/
def halfPlaneSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) : 𝒯M' 3 :=
  halfPlaneSymmTensor ![A₂, B₂, C₂, D₂]

/-- Symmetric `(4, 0)`-tensor field on `M'` with components `(A₃, B₃, C₃, D₃, F₃)`. -/
def halfPlaneSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) : 𝒯M' 4 :=
  halfPlaneSymmTensor ![A₃, B₃, C₃, D₃, F₃]

theorem halfPlaneSymmTensor1_def (A₁ B₁ C₁ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    halfPlaneSymmTensor1 A₁ B₁ C₁ = halfPlaneSymmTensor ![A₁, B₁, C₁] := by rfl
theorem halfPlaneSymmTensor2_def (A₂ B₂ C₂ D₂ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    halfPlaneSymmTensor2 A₂ B₂ C₂ D₂ = halfPlaneSymmTensor ![A₂, B₂, C₂, D₂] := by rfl
theorem halfPlaneSymmTensor3_def (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    halfPlaneSymmTensor3 A₃ B₃ C₃ D₃ F₃ = halfPlaneSymmTensor ![A₃, B₃, C₃, D₃, F₃] := by rfl

theorem isSymmetric_halfPlaneSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    (halfPlaneSymmTensor1 A₁ B₁ C₁).IsSymmetric := isSymmetric_halfPlaneSymmTensor _
theorem isSymmetric_halfPlaneSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    (halfPlaneSymmTensor2 A₂ B₂ C₂ D₂).IsSymmetric := isSymmetric_halfPlaneSymmTensor _
theorem isSymmetric_halfPlaneSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    (halfPlaneSymmTensor3 A₃ B₃ C₃ D₃ F₃).IsSymmetric := isSymmetric_halfPlaneSymmTensor _

/-- Unique coordinate representation of an arbitrary symmetric `(2, 0)`-tensor field on `M'`. -/
theorem exists_unique_halfPlaneSymmTensor1 {T₁ : 𝒯M' 2} (hT₁ : T₁.IsSymmetric) :
    ∃! p : C^∞⟮I2, halfPlaneOpen; ℝ⟯ × C^∞⟮I2, halfPlaneOpen; ℝ⟯ ×
        C^∞⟮I2, halfPlaneOpen; ℝ⟯,
      T₁ = halfPlaneSymmTensor1 p.1 p.2.1 p.2.2 := by
  refine ⟨(evalForms T₁ ![coordFormU, coordFormU], evalForms T₁ ![coordFormV, coordFormU],
      evalForms T₁ ![coordFormV, coordFormV]), ?_, ?_⟩
  · dsimp only; rw [halfPlaneSymmTensor1_def, halfPlaneSymmTensor_eq_iff hT₁]
    intro m; fin_cases m <;> exact congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C⟩ hABC; rw [halfPlaneSymmTensor1_def, halfPlaneSymmTensor_eq_iff hT₁] at hABC
    refine Prod.ext ((hABC 0).trans ?_) (Prod.ext ((hABC 1).trans ?_) ((hABC 2).trans ?_)) <;>
      exact congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)

/-- Unique coordinate representation of an arbitrary symmetric `(3, 0)`-tensor field on `M'`. -/
theorem exists_unique_halfPlaneSymmTensor2 {T₂ : 𝒯M' 3} (hT₂ : T₂.IsSymmetric) :
    ∃! p : C^∞⟮I2, halfPlaneOpen; ℝ⟯ × C^∞⟮I2, halfPlaneOpen; ℝ⟯ ×
        C^∞⟮I2, halfPlaneOpen; ℝ⟯ × C^∞⟮I2, halfPlaneOpen; ℝ⟯,
      T₂ = halfPlaneSymmTensor2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(evalForms T₂ ![coordFormU, coordFormU, coordFormU],
      evalForms T₂ ![coordFormV, coordFormU, coordFormU],
      evalForms T₂ ![coordFormV, coordFormV, coordFormU],
      evalForms T₂ ![coordFormV, coordFormV, coordFormV]), ?_, ?_⟩
  · dsimp only; rw [halfPlaneSymmTensor2_def, halfPlaneSymmTensor_eq_iff hT₂]
    intro m; fin_cases m <;> exact congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D⟩ hABCD
    rw [halfPlaneSymmTensor2_def, halfPlaneSymmTensor_eq_iff hT₂] at hABCD
    refine Prod.ext ((hABCD 0).trans ?_) (Prod.ext ((hABCD 1).trans ?_)
        (Prod.ext ((hABCD 2).trans ?_) ((hABCD 3).trans ?_))) <;>
      exact congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)

/-- Unique coordinate representation of an arbitrary symmetric `(4, 0)`-tensor field on `M'`. -/
theorem exists_unique_halfPlaneSymmTensor3 {T₃ : 𝒯M' 4} (hT₃ : T₃.IsSymmetric) :
    ∃! p : C^∞⟮I2, halfPlaneOpen; ℝ⟯ × C^∞⟮I2, halfPlaneOpen; ℝ⟯ ×
        C^∞⟮I2, halfPlaneOpen; ℝ⟯ × C^∞⟮I2, halfPlaneOpen; ℝ⟯ ×
        C^∞⟮I2, halfPlaneOpen; ℝ⟯,
      T₃ = halfPlaneSymmTensor3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  refine ⟨(evalForms T₃ ![coordFormU, coordFormU, coordFormU, coordFormU],
      evalForms T₃ ![coordFormV, coordFormU, coordFormU, coordFormU],
      evalForms T₃ ![coordFormV, coordFormV, coordFormU, coordFormU],
      evalForms T₃ ![coordFormV, coordFormV, coordFormV, coordFormU],
      evalForms T₃ ![coordFormV, coordFormV, coordFormV, coordFormV]), ?_, ?_⟩
  · dsimp only; rw [halfPlaneSymmTensor3_def, halfPlaneSymmTensor_eq_iff hT₃]
    intro m; fin_cases m <;> exact congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D, F⟩ hABCDF
    rw [halfPlaneSymmTensor3_def, halfPlaneSymmTensor_eq_iff hT₃] at hABCDF
    refine Prod.ext ((hABCDF 0).trans ?_) (Prod.ext ((hABCDF 1).trans ?_)
        (Prod.ext ((hABCDF 2).trans ?_) (Prod.ext ((hABCDF 3).trans ?_) ((hABCDF 4).trans ?_)))) <;>
      exact congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)

/-! #### Coordinate calculus and slice ODE lemmas on `M'` -/

private theorem partialU_of_hasFDerivAt {F : E2 → ℝ} {F' : E2 →L[ℝ] ℝ} {p : halfPlaneOpen}
    (hF : HasFDerivAt F F' p.1) : partialU (F ∘ Subtype.val) p = F' !₂[1, 0] := by
  rw [partialU_eq, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, hF.fderiv]
  change F' (coordVecU p : E2) = F' !₂[1, 0]; rw [coordVecU_eq]

private theorem partialV_of_hasFDerivAt {F : E2 → ℝ} {F' : E2 →L[ℝ] ℝ} {p : halfPlaneOpen}
    (hF : HasFDerivAt F F' p.1) : partialV (F ∘ Subtype.val) p = F' !₂[0, 1] := by
  rw [partialV_eq, mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, hF.fderiv]
  change F' (coordVecV p : E2) = F' !₂[0, 1]; rw [coordVecV_eq]

private theorem partialU_vecDer (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    vectorFieldDerivation coordVecU f p = partialU f p := by
  rw [vectorFieldDerivation_apply_apply, partialU_eq]

private theorem partialV_vecDer (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    vectorFieldDerivation coordVecV f p = partialV f p := by
  rw [vectorFieldDerivation_apply_apply, partialV_eq]

@[simp] theorem partialU_const (c : ℝ) (p : halfPlaneOpen) : partialU (fun _ ↦ c) p = 0 := by
  rw [partialU_eq, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
@[simp] theorem partialV_const (c : ℝ) (p : halfPlaneOpen) : partialV (fun _ ↦ c) p = 0 := by
  rw [partialV_eq, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
theorem partialU_zero_map (p : halfPlaneOpen) :
    partialU (0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯) p = 0 := partialU_const 0 p
theorem partialV_zero_map (p : halfPlaneOpen) :
    partialV (0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯) p = 0 := partialV_const 0 p
@[simp] theorem partialU_constHalfPlane (c : ℝ) (p : halfPlaneOpen) :
    partialU (constHalfPlane c) p = 0 := partialU_const c p
@[simp] theorem partialV_constHalfPlane (c : ℝ) (p : halfPlaneOpen) :
    partialV (constHalfPlane c) p = 0 := partialV_const c p

@[simp] theorem partialU_coordU (p : halfPlaneOpen) : partialU coordU p = 1 := by
  have h : (coordU : halfPlaneOpen → ℝ) = (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) ∘ Subtype.val :=
    funext coordU_apply
  rw [h, partialU_of_hasFDerivAt (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt]; simp

@[simp] theorem partialU_coordV (p : halfPlaneOpen) : partialU coordV p = 0 := by
  have h : (coordV : halfPlaneOpen → ℝ) = (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) ∘ Subtype.val :=
    funext coordV_apply
  rw [h, partialU_of_hasFDerivAt (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt]; simp

@[simp] theorem partialV_coordU (p : halfPlaneOpen) : partialV coordU p = 0 := by
  have h : (coordU : halfPlaneOpen → ℝ) = (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) ∘ Subtype.val :=
    funext coordU_apply
  rw [h, partialV_of_hasFDerivAt (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt]; simp

@[simp] theorem partialV_coordV (p : halfPlaneOpen) : partialV coordV p = 1 := by
  have h : (coordV : halfPlaneOpen → ℝ) = (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) ∘ Subtype.val :=
    funext coordV_apply
  rw [h, partialV_of_hasFDerivAt (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt]; simp

theorem partialU_add_map (f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialU (⇑(f + g)) p = partialU f p + partialU g p := by
  rw [← partialU_vecDer, map_add, ContMDiffMap.coe_add, Pi.add_apply, partialU_vecDer,
    partialU_vecDer]

theorem partialV_add_map (f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialV (⇑(f + g)) p = partialV f p + partialV g p := by
  rw [← partialV_vecDer, map_add, ContMDiffMap.coe_add, Pi.add_apply, partialV_vecDer,
    partialV_vecDer]

theorem partialU_smul_map (c : ℝ) (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialU (⇑(c • f)) p = c * partialU f p := by
  rw [← partialU_vecDer, (vectorFieldDerivation coordVecU).map_smul, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, partialU_vecDer]

theorem partialV_smul_map (c : ℝ) (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialV (⇑(c • f)) p = c * partialV f p := by
  rw [← partialV_vecDer, (vectorFieldDerivation coordVecV).map_smul, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, partialV_vecDer]

private theorem partialU_mul_fn {f g : halfPlaneOpen → ℝ} {p : halfPlaneOpen}
    (hf : MDifferentiableAt I2 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt I2 𝓘(ℝ, ℝ) g p) :
    partialU (fun y ↦ f y * g y) p = f p * partialU g p + g p * partialU f p := by
  simp only [partialU_eq, mvfderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

private theorem partialV_mul_fn {f g : halfPlaneOpen → ℝ} {p : halfPlaneOpen}
    (hf : MDifferentiableAt I2 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt I2 𝓘(ℝ, ℝ) g p) :
    partialV (fun y ↦ f y * g y) p = f p * partialV g p + g p * partialV f p := by
  simp only [partialV_eq, mvfderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

theorem partialU_mul_map (f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialU (⇑(f * g)) p = f p * partialU g p + g p * partialU f p :=
  partialU_mul_fn (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp))

theorem partialV_mul_map (f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (p : halfPlaneOpen) :
    partialV (⇑(f * g)) p = f p * partialV g p + g p * partialV f p :=
  partialV_mul_fn (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp))

theorem partialU_pow_map (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    ∀ (n : ℕ) (p : halfPlaneOpen),
      partialU (⇑(f ^ (n + 1))) p = ((n + 1 : ℕ) : ℝ) * f p ^ n * partialU f p
  | 0, p => by simp
  | n + 1, p => by
    rw [pow_succ', partialU_mul_map, partialU_pow_map f n p, ContMDiffMap.coe_pow, Pi.pow_apply]
    push_cast; ring

theorem partialV_pow_map (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    ∀ (n : ℕ) (p : halfPlaneOpen),
      partialV (⇑(f ^ (n + 1))) p = ((n + 1 : ℕ) : ℝ) * f p ^ n * partialV f p
  | 0, p => by simp
  | n + 1, p => by
    rw [pow_succ', partialV_mul_map, partialV_pow_map f n p, ContMDiffMap.coe_pow, Pi.pow_apply]
    push_cast; ring

@[simp] theorem partialU_invCoordU (p : halfPlaneOpen) :
    partialU invCoordU p = -(p.1 0 ^ 2)⁻¹ := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  have h1 : invCoordU * coordU = 1 := by ext y; simp [((mem_halfPlaneOpen_iff y.1).mp y.2).ne']
  have hd : partialU (⇑(invCoordU * coordU)) p = 0 := by rw [h1]; exact partialU_const 1 p
  rw [partialU_mul_map, partialU_coordU, coordU_apply, invCoordU_apply, mul_one] at hd
  have h : p.1 0 * partialU invCoordU p = -(p.1 0)⁻¹ := by linarith
  calc partialU invCoordU p = (p.1 0)⁻¹ * (p.1 0 * partialU invCoordU p) := by field_simp [hp]
    _ = -(p.1 0 ^ 2)⁻¹ := by rw [h]; field_simp [hp]

@[simp] theorem partialV_invCoordU (p : halfPlaneOpen) : partialV invCoordU p = 0 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  have h1 : invCoordU * coordU = 1 := by ext y; simp [((mem_halfPlaneOpen_iff y.1).mp y.2).ne']
  have hd : partialV (⇑(invCoordU * coordU)) p = 0 := by rw [h1]; exact partialV_const 1 p
  rw [partialV_mul_map, partialV_coordU, coordU_apply, mul_zero, zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_left hp

@[simp] theorem partialU_invCoordUSq (p : halfPlaneOpen) :
    partialU invCoordUSq p = -2 / p.1 0 ^ 3 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [invCoordUSq, partialU_mul_map, partialU_invCoordU, invCoordU_apply]; field_simp [hp]; ring

@[simp] theorem partialV_invCoordUSq (p : halfPlaneOpen) : partialV invCoordUSq p = 0 := by
  rw [invCoordUSq, partialV_mul_map, partialV_invCoordU]; ring

theorem hasDerivAt_u_slice {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    {v : ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ if ht : 0 < t then f (halfPlanePt t v ht) else 0)
      (partialU f (halfPlanePt u v hu)) u := by
  let q := halfPlanePt u v hu
  let γ : ℝ → halfPlaneOpen := fun t ↦ if ht : 0 < t then halfPlanePt t v ht else q
  have hγ_eq : γ u = q := dite_eq_left hu
  have hsub : Subtype.val ∘ γ =ᶠ[𝓝 u] fun t : ℝ ↦ !₂[t, v] := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    simp only [Function.comp_apply, γ, mem_Ioi.mp ht, ↓reduceDIte, halfPlanePt]
  have hline := ((((hasDerivAt_id u).smul_const (!₂[(1 : ℝ), 0] : E2)).add_const
    !₂[0, v]).hasFDerivAt).congr_of_eventuallyEq (f₁ := fun t : ℝ ↦ (!₂[t, v] : E2))
    (Eventually.of_forall fun t ↦ by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; fin_cases i <;> simp)
  have hγ_d : MDifferentiableAt 𝓘(ℝ, ℝ) I2 γ u :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := I2) (J := 𝓘(ℝ, ℝ))
      (f := γ)).mp <| (hline.hasMFDerivAt.congr_of_eventuallyEq hsub).mdifferentiableAt
  have hγ_mf : mfderiv 𝓘(ℝ, ℝ) I2 γ u 1 = coordVecU q := by
    have hsub_u : (Subtype.val ∘ γ) u = !₂[u, v] := by simp only [Function.comp_apply, hγ_eq]; rfl
    have hmf := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ))
      (f := γ) (x := u) (1 : ℝ)
    rw [hsub.mfderiv_eq, mfderiv_eq_fderiv, hline.fderiv] at hmf
    let v1 : TangentSpace 𝓘(ℝ, ℝ) u := (1 : ℝ)
    let rhs := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (!₂[u, v] : E2)).symm
      ((ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • (!₂[(1 : ℝ), 0] : E2)))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u v1))
    have hheq : HEq (mfderiv 𝓘(ℝ, ℝ) I2 γ u 1) rhs := by
      refine (heq_of_eq hmf.symm).trans (TauCeti.heq_tangentSpaceCast (I := I2) hsub_u.symm rhs)
    have heq_same : (mfderiv 𝓘(ℝ, ℝ) I2 γ u 1 : E2) = (rhs : E2) := eq_of_heq hheq
    have hrhs : (rhs : E2) = !₂[(1 : ℝ), 0] := by
      dsimp only [rhs]
      rw [NormedSpace.fromTangentSpace_symm_apply, ContinuousLinearMap.toSpanSingleton_apply,
        NormedSpace.fromTangentSpace_apply u v1, one_smul, one_smul]
    exact (heq_same.trans hrhs).trans (coordVecU_eq q).symm
  have hcomp := ((hf (γ u)).hasMFDerivAt.comp u hγ_d.hasMFDerivAt).hasFDerivAt
  have hderiv : HasDerivAt (f ∘ γ) (partialU f q) u := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    change (mfderiv I2 𝓘(ℝ, ℝ) f (γ u)) (mfderiv 𝓘(ℝ, ℝ) I2 γ u 1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (partialU f q)) 1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      hγ_mf, hγ_eq, ← mvfderiv_apply_eq_mfderiv_apply, ← partialU_eq]
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
  simp only [Function.comp_apply, γ, mem_Ioi.mp ht, ↓reduceDIte]

theorem hasDerivAt_v_slice {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    {u : ℝ} (hu : 0 < u) (v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (halfPlanePt u t hu)) (partialV f (halfPlanePt u v hu)) v := by
  let q := halfPlanePt u v hu
  let γ : ℝ → halfPlaneOpen := fun t ↦ halfPlanePt u t hu
  have hsub : Subtype.val ∘ γ = fun t : ℝ ↦ (!₂[u, t] : E2) := rfl
  have hline := ((((hasDerivAt_id v).smul_const (!₂[(0 : ℝ), 1] : E2)).add_const
    !₂[u, 0]).hasFDerivAt).congr_of_eventuallyEq (f₁ := fun t : ℝ ↦ (!₂[u, t] : E2))
    (Eventually.of_forall fun t ↦ by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; fin_cases i <;> simp)
  have hγ_d : MDifferentiableAt 𝓘(ℝ, ℝ) I2 γ v :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := I2) (J := 𝓘(ℝ, ℝ))
      (f := γ)).mp <| hsub.symm ▸ hline.hasMFDerivAt.mdifferentiableAt
  have hγ_mf : mfderiv 𝓘(ℝ, ℝ) I2 γ v 1 = coordVecV q := by
    have hmf := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ))
      (f := γ) (x := v) (1 : ℝ)
    rw [hsub, mfderiv_eq_fderiv, hline.fderiv] at hmf
    let v1 : TangentSpace 𝓘(ℝ, ℝ) v := (1 : ℝ)
    let rhs := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (!₂[u, v] : E2)).symm
      ((ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ) • (!₂[(0 : ℝ), 1] : E2)))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) v v1))
    have hrhs : (rhs : E2) = !₂[(0 : ℝ), 1] := by
      dsimp only [rhs]
      rw [NormedSpace.fromTangentSpace_symm_apply, ContinuousLinearMap.toSpanSingleton_apply,
        NormedSpace.fromTangentSpace_apply v v1, one_smul, one_smul]
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I2 γ v 1 : E2) = !₂[(0 : ℝ), 1] :=
      (show (mfderiv 𝓘(ℝ, ℝ) I2 γ v 1 : E2) = (rhs : E2) from hmf.symm).trans hrhs
    exact h1.trans (coordVecV_eq q).symm
  have hcomp := ((hf q).hasMFDerivAt.comp v hγ_d.hasMFDerivAt).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  change (mfderiv I2 𝓘(ℝ, ℝ) f q) (mfderiv 𝓘(ℝ, ℝ) I2 γ v 1) =
    (ContinuousLinearMap.toSpanSingleton ℝ (partialV f q)) 1
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    hγ_mf, ← mvfderiv_apply_eq_mfderiv_apply, ← partialV_eq]

theorem eq_of_partialU_eq_zero {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    (h0 : ∀ p : halfPlaneOpen, partialU f p = 0) {p₁ p₂ : halfPlaneOpen}
    (hv : p₁.1 1 = p₂.1 1) : f p₁ = f p₂ := by
  let g : ℝ → ℝ := fun t ↦ if ht : 0 < t then f (halfPlanePt t (p₁.1 1) ht) else 0
  have hd : DifferentiableOn ℝ g (Ioi 0) := fun t ht ↦
    (hasDerivAt_u_slice hf ht).differentiableAt.differentiableWithinAt
  have hder : Set.EqOn (deriv g) (deriv fun _ ↦ g (p₂.1 0)) (Ioi 0) := fun t ht ↦ by
    rw [(hasDerivAt_u_slice hf ht).deriv, h0, deriv_const']
  have h1 := isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi hd (differentiableOn_const _) hder
    ((mem_halfPlaneOpen_iff p₂.1).mp p₂.2) rfl ((mem_halfPlaneOpen_iff p₁.1).mp p₁.2)
  have hp1 : g (p₁.1 0) = f p₁ := by
    dsimp [g]; rw [dite_eq_left ((mem_halfPlaneOpen_iff p₁.1).mp p₁.2), halfPlanePt_self]
  have hp2 : g (p₂.1 0) = f p₂ := by
    dsimp [g]; rw [dite_eq_left ((mem_halfPlaneOpen_iff p₂.1).mp p₂.2)]
    congr 1; apply Subtype.ext; apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i; fin_cases i <;> simp [halfPlanePt, hv]
  exact hp1.symm.trans (h1.trans hp2)

theorem partialU_eq_zero_iff {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f) :
    (∀ p : halfPlaneOpen, partialU f p = 0) ↔
      ∀ p : halfPlaneOpen, f p = f (halfPlanePt 1 (p.1 1) one_pos) := by
  refine ⟨fun h0 p ↦ eq_of_partialU_eq_zero hf h0 rfl, fun hconst p ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ if ht : 0 < t then f (halfPlanePt t (p.1 1) ht) else 0
  have hu : 0 < p.1 0 := (mem_halfPlaneOpen_iff p.1).mp p.2
  have hg_ev : g =ᶠ[𝓝 (p.1 0)] fun _ ↦ f (halfPlanePt 1 (p.1 1) one_pos) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    dsimp [g]; rw [dite_eq_left (mem_Ioi.mp ht), hconst (halfPlanePt t (p.1 1) ht)]; rfl
  have hd := (hasDerivAt_const (p.1 0) (f (halfPlanePt 1 (p.1 1) one_pos))).congr_of_eventuallyEq
    hg_ev
  rw [← halfPlanePt_self p]
  exact (hd.unique (hasDerivAt_u_slice hf hu)).symm

theorem eq_of_partialV_eq_zero {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    (h0 : ∀ p : halfPlaneOpen, partialV f p = 0) {p₁ p₂ : halfPlaneOpen}
    (hu : p₁.1 0 = p₂.1 0) : f p₁ = f p₂ := by
  have hp1 : 0 < p₁.1 0 := (mem_halfPlaneOpen_iff p₁.1).mp p₁.2
  let g : ℝ → ℝ := fun t ↦ f (halfPlanePt (p₁.1 0) t hp1)
  have hd : Differentiable ℝ g := fun t ↦ (hasDerivAt_v_slice hf hp1 t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hd
    (fun t ↦ ((hasDerivAt_v_slice hf hp1 t).deriv).trans (h0 _)) (p₁.1 1) (p₂.1 1)
  have heq1 : g (p₁.1 1) = f p₁ := by dsimp [g]; rw [halfPlanePt_self]
  have heq2 : g (p₂.1 1) = f p₂ := by
    dsimp [g]; congr 1; apply Subtype.ext; apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i; fin_cases i <;> simp [halfPlanePt, hu]
  exact heq1.symm.trans (hconst.trans heq2)

theorem partialV_eq_zero_iff {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f) :
    (∀ p : halfPlaneOpen, partialV f p = 0) ↔
      ∀ p : halfPlaneOpen,
        f p = f (halfPlanePt (p.1 0) 0 ((mem_halfPlaneOpen_iff p.1).mp p.2)) := by
  refine ⟨fun h0 p ↦ eq_of_partialV_eq_zero hf h0 rfl, fun hconst p ↦ ?_⟩
  have hu : 0 < p.1 0 := (mem_halfPlaneOpen_iff p.1).mp p.2
  have hg_ev : (fun t : ℝ ↦ f (halfPlanePt (p.1 0) t hu)) =
      fun _ ↦ f (halfPlanePt (p.1 0) 0 hu) := funext fun t ↦ hconst (halfPlanePt (p.1 0) t hu)
  have hd := (hasDerivAt_const (p.1 1) (f (halfPlanePt (p.1 0) 0 hu))).congr_of_eventuallyEq
    (Eventually.of_forall (congrFun hg_ev))
  rw [← halfPlanePt_self p]
  exact (hd.unique (hasDerivAt_v_slice hf hu (p.1 1))).symm

/-- Integrating factor lemma for `∂_u S + (2 / u) S = 0` on `M'`: `S(u, v) = S(1, v) / u²`. -/
theorem eq_div_u_sq_of_partialU_add_two_div_u {f : halfPlaneOpen → ℝ}
    (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    (hode : ∀ p : halfPlaneOpen, partialU f p + (2 / p.1 0) * f p = 0) (p : halfPlaneOpen) :
    f p = f (halfPlanePt 1 (p.1 1) one_pos) / p.1 0 ^ 2 := by
  let g : halfPlaneOpen → ℝ := fun y ↦ y.1 0 ^ 2 * f y
  have hsq : ContMDiff I2 𝓘(ℝ, ℝ) ∞ (fun y : halfPlaneOpen ↦ y.1 0 ^ 2) :=
    (coordU ^ 2).contMDiff.congr fun y ↦ by simp [coordU_apply]
  have hg_md : MDifferentiable I2 𝓘(ℝ, ℝ) g := fun y ↦ (hsq.mdifferentiableAt (by simp)).mul (hf y)
  have hdu (y : halfPlaneOpen) : partialU (fun z : halfPlaneOpen ↦ z.1 0 ^ 2) y = 2 * y.1 0 := by
    have hfun : (fun z : halfPlaneOpen ↦ z.1 0 ^ 2) = ⇑(coordU ^ 2) :=
      funext fun z ↦ by simp [coordU_apply]
    simpa [hfun, coordU_apply] using partialU_pow_map coordU 1 y
  have hg_u (y : halfPlaneOpen) : partialU g y = 0 := by
    rw [show g = fun z ↦ z.1 0 ^ 2 * f z from rfl,
      partialU_mul_fn (hsq.mdifferentiableAt (by simp)) (hf y), hdu y]
    have hy : 0 < y.1 0 := (mem_halfPlaneOpen_iff y.1).mp y.2
    calc y.1 0 ^ 2 * partialU f y + f y * (2 * y.1 0)
        = y.1 0 ^ 2 * (partialU f y + (2 / y.1 0) * f y) := by field_simp [hy.ne']
      _ = 0 := by rw [hode y, mul_zero]
  have heq := eq_of_partialU_eq_zero hg_md hg_u (p₁ := p) (p₂ := halfPlanePt 1 (p.1 1) one_pos) rfl
  simp only [g, halfPlanePt_zero, one_pow, one_mul] at heq
  exact (eq_div_iff (pow_ne_zero 2 ((mem_halfPlaneOpen_iff p.1).mp p.2).ne')).mpr
    (by rw [mul_comm]; exact heq)

/-- Integrating factor lemma for `∂_u S + (3 / (2 u)) S = 0` on `M'`:
`S(u, v) = S(1, v) / (u * √u)`. -/
theorem eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u {f : halfPlaneOpen → ℝ}
    (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    (hode : ∀ p : halfPlaneOpen, partialU f p + (3 / (2 * p.1 0)) * f p = 0)
    (p : halfPlaneOpen) :
    f p = f (halfPlanePt 1 (p.1 1) one_pos) / (p.1 0 * Real.sqrt (p.1 0)) := by
  let w : halfPlaneOpen → ℝ := fun y ↦ y.1 0 * Real.sqrt (y.1 0)
  let g : halfPlaneOpen → ℝ := fun y ↦ w y * f y
  have hw_fderiv (y : halfPlaneOpen) : HasFDerivAt (fun x : E2 ↦ x 0 * Real.sqrt (x 0))
      (((3 / 2 : ℝ) * Real.sqrt (y.1 0)) • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) y.1 := by
    have hy : 0 < y.1 0 := (mem_halfPlaneOpen_iff y.1).mp y.2
    have hmul := (hasDerivAt_id (y.1 0)).mul (Real.hasDerivAt_sqrt hy.ne')
    have hder : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt t) ((3 / 2 : ℝ) * Real.sqrt (y.1 0))
        (y.1 0) := by
      refine hmul.congr_deriv ?_
      have hsq : Real.sqrt (y.1 0) * Real.sqrt (y.1 0) = y.1 0 := Real.mul_self_sqrt hy.le
      have hrt_ne : Real.sqrt (y.1 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hy
      calc 1 * Real.sqrt (y.1 0) + y.1 0 * (1 / (2 * Real.sqrt (y.1 0)))
          = Real.sqrt (y.1 0) + (Real.sqrt (y.1 0) * Real.sqrt (y.1 0)) *
              (1 / (2 * Real.sqrt (y.1 0))) := by rw [one_mul, hsq]
        _ = (3 / 2 : ℝ) * Real.sqrt (y.1 0) := by field_simp [hrt_ne]; ring
    have hcomp := hder.hasFDerivAt.comp y.1 (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt
    refine hcomp.congr_fderiv ?_; ext v; simp; ring
  have hw_md (y : halfPlaneOpen) : MDifferentiableAt I2 𝓘(ℝ, ℝ) w y :=
    ((hw_fderiv y).hasMFDerivAt.comp y
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y).hasMFDerivAt).mdifferentiableAt
  have hg_md : MDifferentiable I2 𝓘(ℝ, ℝ) g := fun y ↦ (hw_md y).mul (hf y)
  have hwu (y : halfPlaneOpen) : partialU w y = (3 / 2 : ℝ) * Real.sqrt (y.1 0) := by
    change partialU ((fun x : E2 ↦ x 0 * Real.sqrt (x 0)) ∘ Subtype.val) y = _
    simpa using partialU_of_hasFDerivAt (hw_fderiv y)
  have hg_u (y : halfPlaneOpen) : partialU g y = 0 := by
    rw [show g = fun z ↦ w z * f z from rfl, partialU_mul_fn (hw_md y) (hf y), hwu y]
    have hy : 0 < y.1 0 := (mem_halfPlaneOpen_iff y.1).mp y.2
    have hrt_ne : Real.sqrt (y.1 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hy
    calc (y.1 0 * Real.sqrt (y.1 0)) * partialU f y + f y * ((3 / 2 : ℝ) * Real.sqrt (y.1 0))
        = (y.1 0 * Real.sqrt (y.1 0)) * (partialU f y + (3 / (2 * y.1 0)) * f y) := by
          field_simp [hy.ne', hrt_ne]
      _ = 0 := by rw [hode y, mul_zero]
  have heq := eq_of_partialU_eq_zero hg_md hg_u (p₁ := p) (p₂ := halfPlanePt 1 (p.1 1) one_pos) rfl
  simp only [g, w, halfPlanePt_zero, Real.sqrt_one, mul_one, one_mul] at heq
  have hp_pos : 0 < p.1 0 := (mem_halfPlaneOpen_iff p.1).mp p.2
  exact (eq_div_iff (mul_ne_zero hp_pos.ne' (Real.sqrt_ne_zero'.mpr hp_pos))).mpr
    (by rw [mul_comm]; exact heq)

theorem partialV_slice_one {f : halfPlaneOpen → ℝ} (hf : MDifferentiable I2 𝓘(ℝ, ℝ) f)
    {w : halfPlaneOpen → ℝ} (hw : ∀ y : halfPlaneOpen,
      w y = w (halfPlanePt (y.1 0) 0 ((mem_halfPlaneOpen_iff y.1).mp y.2)))
    (heq : ∀ y : halfPlaneOpen, w y * f y = f (halfPlanePt 1 (y.1 1) one_pos))
    (p : halfPlaneOpen) :
    w p * partialV f p = partialV f (halfPlanePt 1 (p.1 1) one_pos) := by
  have hp_pos : 0 < p.1 0 := (mem_halfPlaneOpen_iff p.1).mp p.2
  have hleft : HasDerivAt
      (fun t : ℝ ↦ w (halfPlanePt (p.1 0) t hp_pos) * f (halfPlanePt (p.1 0) t hp_pos))
      (w (halfPlanePt (p.1 0) (p.1 1) hp_pos) * partialV f (halfPlanePt (p.1 0) (p.1 1) hp_pos))
      (p.1 1) := by
    have hv := (hasDerivAt_v_slice hf hp_pos (p.1 1)).const_mul
      (w (halfPlanePt (p.1 0) 0 hp_pos))
    refine (hv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only
      rw [hw (halfPlanePt (p.1 0) t hp_pos)]
      simp only [halfPlanePt_zero]
    · rw [hw (halfPlanePt (p.1 0) (p.1 1) hp_pos)]
      simp only [halfPlanePt_zero]
  have hcongr : (fun t : ℝ ↦ w (halfPlanePt (p.1 0) t hp_pos) * f (halfPlanePt (p.1 0) t hp_pos)) =
      fun t : ℝ ↦ f (halfPlanePt 1 t one_pos) := funext fun t ↦ heq (halfPlanePt (p.1 0) t hp_pos)
  have huniq := (hleft.congr_of_eventuallyEq (Eventually.of_forall (congrFun hcongr.symm))).unique
    (hasDerivAt_v_slice hf one_pos (p.1 1))
  rwa [halfPlanePt_self] at huniq

end HalfPlaneCalculusAndBasis

/-! ### Section 7.4: Covariant derivatives, `R_{T₃} = 0`, `R_{T₂} = 0`, `T₁`, and `T₀` -/

section ObstructionEquationsAndSolutions

private theorem evalForms_covDerivTensor_coordVecU {k : ℕ} (T : 𝒯M' k) (b : Fin k → Bool)
    (p : halfPlaneOpen) :
    evalForms (covDerivTensor halfPlaneMetric coordVecU T)
        (fun j ↦ halfPlaneBasisForm (b j)) p =
      partialU (evalForms T (fun j ↦ halfPlaneBasisForm (b j))) p +
        ((k : ℝ) / (2 * p.1 0)) *
          evalForms T (fun j ↦ halfPlaneBasisForm (b j)) p := by
  rw [evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, partialU_vecDer]
  have hterm (i : Fin k) :
      evalForms T (Function.update (fun j ↦ halfPlaneBasisForm (b j)) i
          (covDerivOneForm halfPlaneMetric coordVecU (halfPlaneBasisForm (b i)))) p =
        -(2 * p.1 0)⁻¹ * evalForms T (fun j ↦ halfPlaneBasisForm (b j)) p := by
    have hcov : covDerivOneForm halfPlaneMetric coordVecU (halfPlaneBasisForm (b i)) =
        (-invTwoU) • halfPlaneBasisForm (b i) := by
      cases hbi : b i
      · simp [covDerivOneForm_coordVecU_coordFormU]
      · simp [covDerivOneForm_coordVecU_coordFormV]
    rw [hcov, evalForms_update_smul_contMDiffMap, Function.update_eq_self, ContMDiffMap.coe_mul,
      Pi.mul_apply, ContMDiffMap.coe_neg, Pi.neg_apply, invTwoU_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  field_simp [hp]; ring

private theorem evalForms_covDerivTensor_coordVecV {k : ℕ} (T : 𝒯M' k) (b : Fin k → Bool)
    (p : halfPlaneOpen) :
    evalForms (covDerivTensor halfPlaneMetric coordVecV T)
        (fun j ↦ halfPlaneBasisForm (b j)) p =
      partialV (evalForms T (fun j ↦ halfPlaneBasisForm (b j))) p -
        ∑ i : Fin k, (if b i then -(2 * p.1 0)⁻¹ else (2 * p.1 0)⁻¹) *
          evalForms T (fun j ↦ halfPlaneBasisForm (Function.update b i (!b i) j)) p := by
  rw [evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, partialV_vecDer]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : (fun j ↦ halfPlaneBasisForm (Function.update b i (!b i) j)) =
      Function.update (fun j ↦ halfPlaneBasisForm (b j)) i (halfPlaneBasisForm (!b i)) := by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hupd]
  cases hbi : b i
  · simp only [halfPlaneBasisForm_false, covDerivOneForm_coordVecV_coordFormU, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false]
    rw [evalForms_update_smul_contMDiffMap]
    simp [invTwoU_apply]
  · simp only [halfPlaneBasisForm_true, covDerivOneForm_coordVecV_coordFormV, ↓reduceIte,
      Bool.not_true]
    rw [evalForms_update_smul_contMDiffMap]
    simp [invTwoU_apply]

/-- Safely index a tuple `c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯` by `n : ℕ`, returning `0`
when `n` is out of range. -/
def halfPlaneCGet {k : ℕ} (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (n : ℕ) :
    C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  if h : n < k + 1 then c ⟨n, h⟩ else 0

@[simp] theorem halfPlaneCGet_lt {k : ℕ} (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    {n : ℕ} (hn : n < k + 1) : halfPlaneCGet c n = c ⟨n, hn⟩ := by simp [halfPlaneCGet, hn]
@[simp] theorem halfPlaneCGet_ge {k : ℕ} (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    {n : ℕ} (hn : k + 1 ≤ n) : halfPlaneCGet c n = 0 := by
  rw [halfPlaneCGet]; split_ifs <;> [omega; rfl]

@[simp] theorem halfPlaneCountTrue_zero (b : Fin 0 → Bool) : halfPlaneCountTrue b = 0 := by
  simp [halfPlaneCountTrue]

@[simp] theorem halfPlaneCountTrue_succ_true {k : ℕ} {b : Fin (k + 1) → Bool}
    (h : b 0 = true) : halfPlaneCountTrue b = (halfPlaneCountTrue (Fin.tail b)).succ := by
  rw [halfPlaneCountTrue]; simp [h]

@[simp] theorem halfPlaneCountTrue_succ_false {k : ℕ} {b : Fin (k + 1) → Bool}
    (h : b 0 = false) : halfPlaneCountTrue b = (halfPlaneCountTrue (Fin.tail b)).castSucc := by
  rw [halfPlaneCountTrue]; simp [h]

theorem evalForms_covDeriv_U_symm {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (b : Fin k → Bool) (p : halfPlaneOpen) :
    evalForms (covDerivTensor halfPlaneMetric coordVecU (halfPlaneSymmTensor c))
        (fun j ↦ halfPlaneBasisForm (b j)) p =
      partialU (halfPlaneCGet c (halfPlaneCountTrue b).1) p +
        ((k : ℝ) / (2 * p.1 0)) * halfPlaneCGet c (halfPlaneCountTrue b).1 p := by
  rw [evalForms_covDerivTensor_coordVecU, evalForms_halfPlaneSymmTensor_basis,
    halfPlaneCGet_lt c (halfPlaneCountTrue b).isLt]

theorem evalForms_covDeriv_V_symm {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (b : Fin k → Bool) (p : halfPlaneOpen) :
    evalForms (covDerivTensor halfPlaneMetric coordVecV (halfPlaneSymmTensor c))
        (fun j ↦ halfPlaneBasisForm (b j)) p =
      partialV (halfPlaneCGet c (halfPlaneCountTrue b).1) p -
        (((k - (halfPlaneCountTrue b).1 : ℕ) : ℝ) * (2 * p.1 0)⁻¹ *
          halfPlaneCGet c ((halfPlaneCountTrue b).1 + 1) p) +
        (((halfPlaneCountTrue b).1 : ℝ) * (2 * p.1 0)⁻¹ *
          halfPlaneCGet c ((halfPlaneCountTrue b).1 - 1) p) := by
  let s : Finset (Fin k) := Finset.univ.filter fun j ↦ b j = true
  have hm : s.card = (halfPlaneCountTrue b).1 := (halfPlaneCountTrue_eq_card b).symm
  have hcm : sᶜ.card = k - (halfPlaneCountTrue b).1 := by
    rw [Finset.card_compl, Fintype.card_fin, hm]
  rw [evalForms_covDerivTensor_coordVecV, evalForms_halfPlaneSymmTensor_basis,
    halfPlaneCGet_lt c (halfPlaneCountTrue b).isLt]
  simp_rw [evalForms_halfPlaneSymmTensor_basis]
  have hsplit : ∑ i : Fin k, (if b i then -(2 * p.1 0)⁻¹ else (2 * p.1 0)⁻¹) *
        c (halfPlaneCountTrue (Function.update b i (!b i))) p =
      (∑ i ∈ s, -(2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p) +
        (∑ i ∈ sᶜ, (2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ b i = true)]
    have hf2 : Finset.univ.filter (fun i : Fin k ↦ ¬ b i = true) = sᶜ := by ext i; simp [s]
    rw [show Finset.univ.filter (fun i : Fin k ↦ b i = true) = s from rfl, hf2]; congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hbi : b i = false := Bool.eq_false_iff.mpr fun h ↦
        Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hbi]
  have hs1 : ∑ i ∈ s, -(2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p =
      -(((halfPlaneCountTrue b).1 : ℝ) * (2 * p.1 0)⁻¹ *
        halfPlaneCGet c ((halfPlaneCountTrue b).1 - 1) p) := by
    have hconst : ∑ i ∈ s, -(2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p =
        ∑ _i ∈ s, -(2 * p.1 0)⁻¹ * halfPlaneCGet c ((halfPlaneCountTrue b).1 - 1) p := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have heq : Finset.univ.filter (fun j ↦ Function.update b i (!b i) j = true) = s.erase i := by
        ext j; by_cases hji : j = i
        · subst hji; simp [(Finset.mem_filter.mp hi).2]
        · simp [s, hji]
      have hct : halfPlaneCountTrue (Function.update b i (!b i)) =
          ⟨(halfPlaneCountTrue b).1 - 1, by omega⟩ := by
        apply Fin.ext; rw [halfPlaneCountTrue_eq_card, heq, Finset.card_erase_of_mem hi, hm]
      rw [hct, halfPlaneCGet_lt c (by omega)]
    rw [hconst, Finset.sum_const, hm, nsmul_eq_mul]; ring
  have hs2 : ∑ i ∈ sᶜ, (2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p =
      ((k - (halfPlaneCountTrue b).1 : ℕ) : ℝ) * (2 * p.1 0)⁻¹ *
        halfPlaneCGet c ((halfPlaneCountTrue b).1 + 1) p := by
    have hconst : ∑ i ∈ sᶜ, (2 * p.1 0)⁻¹ * c (halfPlaneCountTrue (Function.update b i (!b i))) p =
        ∑ _i ∈ sᶜ, (2 * p.1 0)⁻¹ * halfPlaneCGet c ((halfPlaneCountTrue b).1 + 1) p := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ s := by simpa using hi
      have hbi : b i = false := Bool.eq_false_iff.mpr fun h ↦
        hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hlt : (halfPlaneCountTrue b).1 < k := by
        have hlt_s : s.card < (Finset.univ : Finset (Fin k)).card :=
          Finset.card_lt_card ⟨Finset.subset_univ s, fun hsub ↦ hni (hsub (Finset.mem_univ i))⟩
        rwa [hm, Finset.card_univ, Fintype.card_fin] at hlt_s
      have heq : Finset.univ.filter (fun j ↦ Function.update b i (!b i) j = true) =
          insert i s := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hbi]
        · simp [s, hji]
      have hct : halfPlaneCountTrue (Function.update b i (!b i)) =
          ⟨(halfPlaneCountTrue b).1 + 1, Nat.succ_lt_succ hlt⟩ := by
        apply Fin.ext; rw [halfPlaneCountTrue_eq_card, heq, Finset.card_insert_of_notMem hni, hm]
      rw [hct, halfPlaneCGet_lt c (Nat.succ_lt_succ hlt)]
    rw [hconst, Finset.sum_const, hcm, nsmul_eq_mul]; ring
  rw [hsplit, hs1, hs2]; ring

private theorem sharpOneForm_halfPlaneBasisForm (b : Bool) :
    sharpOneForm halfPlaneMetric (halfPlaneBasisForm b) =
      ((4 : ℝ) • invTwoU) • (if b then coordVecV else coordVecU) := by
  ext p; have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, invTwoU_apply, smul_eq_mul]
  cases b
  · simp only [halfPlaneBasisForm_false, Bool.false_eq_true, ↓reduceIte]
    rw [sharpOneForm_coordFormU_apply]
    congr 1; field_simp [hp]; ring
  · simp only [halfPlaneBasisForm_true, ↓reduceIte]
    rw [sharpOneForm_coordFormV_apply]
    congr 1; field_simp [hp]; ring

theorem evalForms_foulingObstruction_halfPlaneBasis {k : ℕ} (T : 𝒯M' (k + 1))
    (b : Fin (k + 2) → Bool) (p : halfPlaneOpen) :
    evalForms (foulingObstruction halfPlaneMetric T) (fun j ↦ halfPlaneBasisForm (b j)) p =
      (2 / p.1 0) * ((∑ i : Fin (k + 1),
        evalForms (covDerivTensor halfPlaneMetric (if b i.succ then coordVecV else coordVecU) T)
          (fun j ↦ halfPlaneBasisForm (Function.update (Fin.tail b) i (b 0) j)) p) -
        evalForms (covDerivTensor halfPlaneMetric (if b 0 then coordVecV else coordVecU) T)
          (fun j ↦ halfPlaneBasisForm (Fin.tail b j)) p) := by
  have hcov_b : ∀ (b₀ : Bool) (β : Fin (k + 1) → Bool),
      evalForms (covDerivTensor halfPlaneMetric
          (sharpOneForm halfPlaneMetric (halfPlaneBasisForm b₀)) T)
        (fun j ↦ halfPlaneBasisForm (β j)) p =
        (2 / p.1 0) * evalForms (covDerivTensor halfPlaneMetric
            (if b₀ then coordVecV else coordVecU) T)
          (fun j ↦ halfPlaneBasisForm (β j)) p := fun b₀ β ↦ by
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    rw [sharpOneForm_halfPlaneBasisForm, covDerivTensor_smul_left, evalForms_smul_contMDiffMap,
      ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, invTwoU_apply,
      smul_eq_mul]
    congr 1; field_simp [hp]; ring
  rw [evalForms_foulingObstruction, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, show (Fin.tail fun j ↦ halfPlaneBasisForm (b j)) =
      fun j ↦ halfPlaneBasisForm (Fin.tail b j) from rfl, hcov_b (b 0) (Fin.tail b)]
  have hsum : ∑ i : Fin (k + 1),
      evalForms (covDerivTensor halfPlaneMetric
          (sharpOneForm halfPlaneMetric (halfPlaneBasisForm (b i.succ))) T)
        (Function.update (fun j ↦ halfPlaneBasisForm (Fin.tail b j)) i
          (halfPlaneBasisForm (b 0))) p =
      ∑ i : Fin (k + 1), (2 / p.1 0) * evalForms (covDerivTensor halfPlaneMetric
          (if b i.succ then coordVecV else coordVecU) T)
        (fun j ↦ halfPlaneBasisForm (Function.update (Fin.tail b) i (b 0) j)) p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd : Function.update (fun j ↦ halfPlaneBasisForm (Fin.tail b j)) i
          (halfPlaneBasisForm (b 0)) =
        fun j ↦ halfPlaneBasisForm (Function.update (Fin.tail b) i (b 0) j) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rw [hupd, hcov_b (b i.succ)]
  rw [hsum, ← Finset.mul_sum, mul_sub]

theorem evalForms_R_symm {k : ℕ}
    (c : Fin (k + 2) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (b : Fin (k + 2) → Bool) (p : halfPlaneOpen) :
    evalForms (foulingObstruction halfPlaneMetric (halfPlaneSymmTensor c))
        (fun j ↦ halfPlaneBasisForm (b j)) p =
      (2 / p.1 0) * ((∑ i : Fin (k + 1),
        if b i.succ then
          partialV (halfPlaneCGet c
              (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1) p -
            (((k + 1 - (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1 : ℕ) : ℝ) *
              (2 * p.1 0)⁻¹ * halfPlaneCGet c
                ((halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1 + 1) p) +
            ((halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1 : ℝ) * (2 * p.1 0)⁻¹ *
              halfPlaneCGet c
                ((halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1 - 1) p
        else
          partialU (halfPlaneCGet c
              (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1) p +
            (((k + 1 : ℕ) : ℝ) / (2 * p.1 0)) *
              halfPlaneCGet c (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1 p) -
        (if b 0 then
          partialV (halfPlaneCGet c (halfPlaneCountTrue (Fin.tail b)).1) p -
            (((k + 1 - (halfPlaneCountTrue (Fin.tail b)).1 : ℕ) : ℝ) * (2 * p.1 0)⁻¹ *
              halfPlaneCGet c ((halfPlaneCountTrue (Fin.tail b)).1 + 1) p) +
            ((halfPlaneCountTrue (Fin.tail b)).1 : ℝ) * (2 * p.1 0)⁻¹ *
              halfPlaneCGet c ((halfPlaneCountTrue (Fin.tail b)).1 - 1) p
        else
          partialU (halfPlaneCGet c (halfPlaneCountTrue (Fin.tail b)).1) p +
            (((k + 1 : ℕ) : ℝ) / (2 * p.1 0)) *
              halfPlaneCGet c (halfPlaneCountTrue (Fin.tail b)).1 p)) := by
  rw [evalForms_foulingObstruction_halfPlaneBasis]; congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hbi : b i.succ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalForms_covDeriv_U_symm]
    · simp only [↓reduceIte]
      rw [evalForms_covDeriv_V_symm]
  · cases hb0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalForms_covDeriv_U_symm]
    · simp only [↓reduceIte]
      rw [evalForms_covDeriv_V_symm]

end ObstructionEquationsAndSolutions

end Papers.arxiv_2607_17407
