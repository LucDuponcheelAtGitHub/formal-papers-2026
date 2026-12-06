module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Tian,
"UCP Extension in Dimension Three", arXiv:2609.38539v1,
https://arxiv.org/abs/2609.38539. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2609_38539.ReducedMap

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Stinespring

/-!
# Stinespring Dilation Block-Projection Commutation

This module proves Step 1 (`ucp.tex:615-721`)
of Lemma 2.3 in James Tian, *UCP Extension in Dimension Three* (`arXiv:2609.38539v1`, Section 2):
for any UCP extension $\Psi : M_{3r}(A) \to M_{3r}(B)$ of $\widehat{\phi} : R(S) \to M_{3r}(B)$,
representing $B$ faithfully on $H_0$ and taking a Stinespring dilation $(\rho, W, L)$ of $\Psi$ on
$H = H_0^r \oplus H_0^r \oplus H_0^r$, the three diagonal block projections $P_1, P_2, P_3$
intertwine $W$ ($\rho(P_j) W = W P_j$), hence $\Psi(P_j) = P_j$ and $P_j \in \mathrm{MD}(\Psi)$ for
$j = 1, 2, 3$. All declarations live inside `namespace Papers.arxiv_2609_38539`.

## Main declarations

- `blockProj_map_and_mem_md`: proves $\Psi(P_j) = P_j$ and $P_j \in \mathrm{MD}(\Psi)$ for each
  diagonal block projection $P_j = E_{jj} \otimes I_r$ ($j \in \{0, 1, 2\}$).

## Source correspondence

Cites `ucp.tex` (`arXiv:2609.38539v1`):
- Step 1 of Lemma 2.3 (`ucp.tex:615-721`): `blockProj_map_and_mem_md`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra CStarMatrix OperatorSubsystem
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

/-! ### Hilbert-space matrix operators and Stinespring block commutation -/

section StinespringBlockCommutation

private lemma clm_mul_apply {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (S T : L →L[ℂ] L) (v : L) : (S * T) v = S (T v) := rfl

private noncomputable def matrixToOp {m : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀]
    (M : CStarMatrix (Fin m) (Fin m) (H₀ →L[ℂ] H₀)) :
    PiLp 2 (fun _ : Fin m ↦ H₀) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H₀) :=
  let f : PiLp 2 (fun _ : Fin m ↦ H₀) →ₗ[ℂ] PiLp 2 (fun _ : Fin m ↦ H₀) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin m → H₀)).symm fun i ↦ ∑ j : Fin m, M i j (x j)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by
        simp only [WithLp.equiv_symm_apply, PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
        simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, map_smul, Finset.smul_sum,
          RingHom.id_apply] }
  f.mkContinuous (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) fun x ↦ by
    have hrow (i : Fin m) : ‖∑ j : Fin m, M i j (x j)‖ ≤ (∑ j : Fin m, ‖M i j‖) * ‖x‖ :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ (M i j).le_opNorm (x j) |>.trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))).trans
        (by rw [← Finset.sum_mul])
    have hsq : ‖f x‖ ^ 2 ≤ ((∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin m, ‖(f x) i‖ ^ 2
          = ∑ i : Fin m, ‖∑ j : Fin m, M i j (x j)‖ ^ 2 := rfl
        _ ≤ ∑ i : Fin m, ((∑ j : Fin m, ‖M i j‖) * ‖x‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              (sq_le_sq₀ (norm_nonneg _)
                (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))).mpr
                (hrow i)
        _ ≤ (∑ i : Fin m, (∑ j : Fin m, ‖M i j‖) * ‖x‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun i : Fin m ↦ (∑ j : Fin m, ‖M i j‖) * ‖x‖) fun i _ ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
        _ = ((∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖x‖) ^ 2 := by rw [← Finset.sum_mul]
    have hnonneg : 0 ≤ (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖x‖ :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (M i j))
        (norm_nonneg x)
    nlinarith [norm_nonneg (f x), hnonneg]

private lemma matrixToOp_apply {m : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀]
    (M : CStarMatrix (Fin m) (Fin m) (H₀ →L[ℂ] H₀))
    (x : PiLp 2 (fun _ : Fin m ↦ H₀)) (i : Fin m) :
    matrixToOp M x i = ∑ j : Fin m, M i j (x j) := rfl

private noncomputable def matrixToOpStarAlgHom (m : ℕ) (H₀ : Type*) [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] :
    CStarMatrix (Fin m) (Fin m) (H₀ →L[ℂ] H₀) →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin m ↦ H₀) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H₀)) where
  toFun := matrixToOp
  map_one' := by
    ext x i
    rw [matrixToOp_apply, one_apply_eq_self, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_mul' M N := by
    ext x i
    rw [clm_mul_apply, matrixToOp_apply, matrixToOp_apply]
    simp_rw [matrixToOp_apply, CStarMatrix.mul_apply, _root_.sum_apply, clm_mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (map_sum (M i k) (fun j ↦ N k j (x.ofLp j)) Finset.univ).symm
  map_zero' := by
    ext x i
    simp [matrixToOp_apply]
  map_add' M N := by
    ext x i
    simp [matrixToOp_apply, Finset.sum_add_distrib]
  commutes' c := by
    ext x i
    rw [matrixToOp_apply, Algebra.algebraMap_eq_smul_one, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.eq_adjoint_iff _ _ |>.mpr fun x y ↦ ?_
    simp only [PiLp.inner_apply, matrixToOp_apply, CStarMatrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_left (M i j) (y.ofLp j) (x.ofLp i)

private lemma matrixToOpStarAlgHom_injective {m : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] :
    Function.Injective (matrixToOpStarAlgHom m H₀) := by
  intro M N h
  ext i j ξ
  have happ := congrArg (fun T ↦ T (PiLp.single 2 j ξ) i) h
  have hsingle (L : CStarMatrix (Fin m) (Fin m) (H₀ →L[ℂ] H₀)) :
      matrixToOp L (PiLp.single 2 j ξ) i = L i j ξ := by
    rw [matrixToOp_apply, Finset.sum_eq_single j]
    · change L i j ((Pi.single j ξ : Fin m → H₀) j) = L i j ξ
      simp
    · intro k _ hk
      change L i k ((Pi.single j ξ : Fin m → H₀) k) = 0
      rw [Pi.single_eq_of_ne hk, map_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  change matrixToOp M (PiLp.single 2 j ξ) i = matrixToOp N (PiLp.single 2 j ξ) i at happ
  rw [hsingle M, hsingle N] at happ
  exact happ

private noncomputable def mapStarAlgHom {m : ℕ} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (ρ : B →⋆ₐ[ℂ] C) :
    CStarMatrix (Fin m) (Fin m) B →⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) C where
  toFun M := M.map ρ
  map_one' := by
    ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]; split_ifs <;> simp
  map_mul' M N := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  map_star' M := by ext i j; simp [CStarMatrix.star_apply, map_star]
  commutes' c := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
    by_cases hij : i = j <;> simp [hij, AlgHomClass.commutes]

private lemma mapStarAlgHom_injective {m : ℕ} {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    {ρ : B →⋆ₐ[ℂ] C} (hρ : Function.Injective ρ) :
    Function.Injective (mapStarAlgHom (m := m) ρ) := fun _ _ h ↦
  CStarMatrix.ext fun i j ↦ hρ (CStarMatrix.ext_iff.mpr h i j)

private lemma ofReal_norm_sq_eq_inner {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (v : L) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
  simp

private lemma apply_eq_zero_of_nonneg_of_inner_eq_zero {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {T : L →L[ℂ] L} (hT : 0 ≤ T) {v : L}
    (hinner : ⟪v, T v⟫_ℂ = 0) : T v = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have hnorm : ‖R v‖ ^ 2 = 0 := by
    have h1 : ((‖R v‖ ^ 2 : ℝ) : ℂ) = ⟪R v, R v⟫_ℂ := ofReal_norm_sq_eq_inner (R v)
    have h2 : ⟪R v, R v⟫_ℂ = ⟪v, (star R * R) v⟫_ℂ := by
      rw [clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h2, hinner] at h1
    exact_mod_cast h1
  have hRv : R v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [clm_mul_apply, hRv, map_zero]

private lemma eq_comp_adjoint_of_isometry_of_norm_eq {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {W : H →L[ℂ] L} (hW : W.adjoint.comp W = 1) {v : L}
    (hnorm : ‖W.adjoint v‖ = ‖v‖) :
    v = W (W.adjoint v) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hid : ((‖v - W (W.adjoint v)‖ ^ 2 : ℝ) : ℂ) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) - ((‖W.adjoint v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ofReal_norm_sq_eq_inner, inner_sub_left, inner_sub_right]
    have hc1 : ⟪W (W.adjoint v), v⟫_ℂ = ⟪W.adjoint v, W.adjoint v⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right W (W.adjoint v) v).symm
    have hc2 : ⟪v, W (W.adjoint v)⟫_ℂ = ⟪W.adjoint v, W.adjoint v⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left W (W.adjoint v) v).symm
    have hc3 : ⟪W (W.adjoint v), W (W.adjoint v)⟫_ℂ = ⟪W.adjoint v, W.adjoint v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hw1 : W.adjoint (W (W.adjoint v)) = W.adjoint v := by
        simpa using DFunLike.congr_fun hW (W.adjoint v)
      exact congrArg (fun z ↦ ⟪W.adjoint v, z⟫_ℂ) hw1
    rw [hc1, hc2, hc3]; ring
  rw [hnorm, sub_self] at hid
  exact_mod_cast hid

private lemma proj_apply_eq_of_norm_eq {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {P : L →L[ℂ] L}
    (hPsa : P.adjoint = P) (hPidem : P * P = P) {w : L}
    (hnorm : ‖P w‖ = ‖w‖) :
    P w = w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hid : ((‖P w - w‖ ^ 2 : ℝ) : ℂ) =
      ((‖w‖ ^ 2 : ℝ) : ℂ) - ((‖P w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ofReal_norm_sq_eq_inner, inner_sub_left, inner_sub_right]
    have hc1 : ⟪P w, w⟫_ℂ = ⟪P w, P w⟫_ℂ := by
      have h1 : ⟪P w, w⟫_ℂ = ⟪w, P.adjoint w⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      have h2 : ⟪P w, P w⟫_ℂ = ⟪w, P.adjoint (P w)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      rw [h1, h2, hPsa]
      have hpp : P (P w) = P w := DFunLike.congr_fun hPidem w
      rw [hpp]
    have hc2 : ⟪w, P w⟫_ℂ = ⟪P w, P w⟫_ℂ := by
      rw [← inner_conj_symm, hc1, inner_conj_symm]
    rw [hc1, hc2]; ring
  rw [hnorm, sub_self] at hid
  exact_mod_cast hid

private lemma nonneg_smul_of_isStarProjection {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {P : A} (hP : IsStarProjection P) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (c : ℂ) • P := by
  let R : A := (Real.sqrt c : ℂ) • P
  have hsq : star R * R = (c : ℂ) • P := by
    dsimp [R]
    simp only [star_smul, smul_mul_smul_comm,
      hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    rw [star_trivial, Real.mul_self_sqrt hc]
  rw [← hsq]
  exact star_mul_self_nonneg R

private noncomputable def composeStarAlgHomCP {A B C : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ι : B →⋆ₐ[ℂ] C) (Ψ : A →CP B) : A →CP C where
  toLinearMap := ι.toAlgHom.toLinearMap.comp Ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map (ι.toAlgHom.toLinearMap.comp Ψ.toLinearMap) =
        CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom (M.map Ψ) := by ext p q; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ ι.toNonUnitalStarAlgHom)
      (Ψ.map_cstarMatrix_nonneg' k M hM)

private lemma range_blockProj_zero_of_dilation {A H L : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (S : OperatorSubsystem A)
    (ρ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →⋆ₐ[ℂ]
      (L →L[ℂ] L))
    (W : H →L[ℂ] L) (hW_iso : W.adjoint.comp W = 1)
    (Q : Fin 3 → (H →L[ℂ] H))
    (hQ_mul : ∀ k l : Fin 3, Q k * Q l = if k = l then Q k else 0)
    (hWD : ∀ η : H, W.adjoint (ρ (reducedDiag S) (W η)) =
      (Q 0 + (2 : ℂ) • Q 1 + (3 : ℂ) • Q 2) η)
    (η : H) (hQ0 : Q 0 η = η) :
    ρ (reducedBlockProj S 0) (W η) = W η := by
  let P : Fin 3 → CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    fun k ↦ reducedBlockProj S k
  have hP_proj : ∀ k : Fin 3, IsStarProjection (P k) :=
    fun k ↦ isStarProjection_reducedBlockProj S k
  have hP_idem (k : Fin 3) : P k * P k = P k := (hP_proj k).isIdempotentElem.eq
  have hP_sum : P 0 + P 1 + P 2 = 1 := by
    have hs := sum_reducedBlockProj S
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hmulP : ∀ a b : Fin 3, a ≠ b → ∀ v : L, ρ (P a) (ρ (P b) v) = 0 := fun a b hab v ↦ by
    have h0 : P a * P b = 0 := by
      dsimp [P]; rw [reducedBlockProj_mul]; simp [hab]
    rw [← clm_mul_apply, ← map_mul, h0, map_zero, _root_.zero_apply]
  have hQ1 : Q 1 η = 0 := by
    rw [← hQ0, ← clm_mul_apply, hQ_mul 1 0]; simp
  have hQ2 : Q 2 η = 0 := by
    rw [← hQ0, ← clm_mul_apply, hQ_mul 2 0]; simp
  have hWDη : W.adjoint (ρ (reducedDiag S) (W η)) = η := by
    rw [hWD]; simp [hQ0, hQ1, hQ2]
  have hT0_nonneg : 0 ≤ ρ (reducedDiag S) - 1 := by
    have hA_nonneg : 0 ≤ reducedDiag S - 1 := by
      have hdiff : reducedDiag S - 1 = P 1 + (2 : ℂ) • P 2 := by
        rw [reducedDiag_eq_sum_reducedBlockProj S, ← hP_sum]
        abel_nf; module
      rw [hdiff]
      exact add_nonneg (hP_proj 1).nonneg
        (nonneg_smul_of_isStarProjection (hP_proj 2) (by norm_num))
    simpa using map_nonneg ρ.toNonUnitalStarAlgHom hA_nonneg
  have hinner0 : ⟪W η, (ρ (reducedDiag S) - 1) (W η)⟫_ℂ = 0 := by
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_right, hWDη,
      ← ContinuousLinearMap.adjoint_inner_right,
      show W.adjoint (W η) = η by simpa using DFunLike.congr_fun hW_iso η, sub_self]
  have hρDη : ρ (reducedDiag S) (W η) = W η :=
    sub_eq_zero.mp (apply_eq_zero_of_nonneg_of_inner_eq_zero hT0_nonneg hinner0)
  have hsum1 : ρ (P 0) (W η) + ρ (P 1) (W η) + ρ (P 2) (W η) = W η := by
    simpa [map_add, map_one] using congrArg (fun T ↦ T (W η)) (congrArg ρ hP_sum)
  have hsumD : ρ (P 0) (W η) + (2 : ℂ) • ρ (P 1) (W η) + (3 : ℂ) • ρ (P 2) (W η) = W η := by
    simpa [map_add, map_smul, hρDη] using
      (congrArg (fun T ↦ T (W η)) (congrArg ρ (reducedDiag_eq_sum_reducedBlockProj S))).symm
  have h12 : ρ (P 1) (W η) + (2 : ℂ) • ρ (P 2) (W η) = 0 := by
    calc ρ (P 1) (W η) + (2 : ℂ) • ρ (P 2) (W η)
        = (ρ (P 0) (W η) + (2 : ℂ) • ρ (P 1) (W η) + (3 : ℂ) • ρ (P 2) (W η)) -
            (ρ (P 0) (W η) + ρ (P 1) (W η) + ρ (P 2) (W η)) := by module
      _ = W η - W η := by rw [hsumD, hsum1]
      _ = 0 := sub_self _
  have hP1_0 : ρ (P 1) (W η) = 0 := by
    have h := congrArg (ρ (P 1)) h12
    rw [map_add, map_smul, hmulP 1 2 (by decide), smul_zero, add_zero,
      ← clm_mul_apply, ← map_mul, hP_idem 1, map_zero] at h
    exact h
  have hP2_0 : ρ (P 2) (W η) = 0 := by
    have h := congrArg (ρ (P 2)) h12
    rw [map_add, map_smul, hmulP 2 1 (by decide), zero_add,
      ← clm_mul_apply, ← map_mul, hP_idem 2, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  rw [hP1_0, hP2_0, add_zero, add_zero] at hsum1
  exact hsum1

private lemma range_blockProj_two_of_dilation {A H L : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (S : OperatorSubsystem A)
    (ρ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →⋆ₐ[ℂ]
      (L →L[ℂ] L))
    (W : H →L[ℂ] L) (hW_iso : W.adjoint.comp W = 1)
    (Q : Fin 3 → (H →L[ℂ] H))
    (hQ_mul : ∀ k l : Fin 3, Q k * Q l = if k = l then Q k else 0)
    (hWD : ∀ η : H, W.adjoint (ρ (reducedDiag S) (W η)) =
      (Q 0 + (2 : ℂ) • Q 1 + (3 : ℂ) • Q 2) η)
    (η : H) (hQ2 : Q 2 η = η) :
    ρ (reducedBlockProj S 2) (W η) = W η := by
  let P : Fin 3 → CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    fun k ↦ reducedBlockProj S k
  have hP_proj : ∀ k : Fin 3, IsStarProjection (P k) :=
    fun k ↦ isStarProjection_reducedBlockProj S k
  have hP_idem (k : Fin 3) : P k * P k = P k := (hP_proj k).isIdempotentElem.eq
  have hP_sum : P 0 + P 1 + P 2 = 1 := by
    have hs := sum_reducedBlockProj S
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hmulP : ∀ a b : Fin 3, a ≠ b → ∀ v : L, ρ (P a) (ρ (P b) v) = 0 := fun a b hab v ↦ by
    have h0 : P a * P b = 0 := by
      dsimp [P]; rw [reducedBlockProj_mul]; simp [hab]
    rw [← clm_mul_apply, ← map_mul, h0, map_zero, _root_.zero_apply]
  have hQ0 : Q 0 η = 0 := by
    rw [← hQ2, ← clm_mul_apply, hQ_mul 0 2]; simp
  have hQ1 : Q 1 η = 0 := by
    rw [← hQ2, ← clm_mul_apply, hQ_mul 1 2]; simp
  have hWDη : W.adjoint (ρ (reducedDiag S) (W η)) = (3 : ℂ) • η := by
    rw [hWD]; simp [hQ0, hQ1, hQ2]
  have hT2_nonneg : 0 ≤ (3 : ℂ) • (1 : L →L[ℂ] L) - ρ (reducedDiag S) := by
    have hA_nonneg :
        0 ≤ (3 : ℂ) •
          (1 : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A) -
          reducedDiag S := by
      have hdiff :
          (3 : ℂ) •
            (1 : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A) -
            reducedDiag S = (2 : ℂ) • P 0 + P 1 := by
        rw [reducedDiag_eq_sum_reducedBlockProj S, ← hP_sum]
        abel_nf; module
      rw [hdiff]
      exact add_nonneg (nonneg_smul_of_isStarProjection (hP_proj 0) (by norm_num))
        (hP_proj 1).nonneg
    simpa using map_nonneg ρ.toNonUnitalStarAlgHom hA_nonneg
  have hinner2 : ⟪W η, ((3 : ℂ) • (1 : L →L[ℂ] L) - ρ (reducedDiag S)) (W η)⟫_ℂ = 0 := by
    rw [_root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_right,
      show W.adjoint (W η) = η by simpa using DFunLike.congr_fun hW_iso η,
      ← ContinuousLinearMap.adjoint_inner_right, hWDη, inner_smul_right, sub_self]
  have hρDη : ρ (reducedDiag S) (W η) = (3 : ℂ) • W η :=
    (sub_eq_zero.mp (apply_eq_zero_of_nonneg_of_inner_eq_zero hT2_nonneg hinner2)).symm
  have hsum1 : ρ (P 0) (W η) + ρ (P 1) (W η) + ρ (P 2) (W η) = W η := by
    simpa [map_add, map_one] using congrArg (fun T ↦ T (W η)) (congrArg ρ hP_sum)
  have hsumD : ρ (P 0) (W η) + (2 : ℂ) • ρ (P 1) (W η) + (3 : ℂ) • ρ (P 2) (W η) =
      (3 : ℂ) • W η := by
    simpa [map_add, map_smul, hρDη] using
      (congrArg (fun T ↦ T (W η)) (congrArg ρ (reducedDiag_eq_sum_reducedBlockProj S))).symm
  have h01 : (2 : ℂ) • ρ (P 0) (W η) + ρ (P 1) (W η) = 0 := by
    calc (2 : ℂ) • ρ (P 0) (W η) + ρ (P 1) (W η)
        = (3 : ℂ) • (ρ (P 0) (W η) + ρ (P 1) (W η) + ρ (P 2) (W η)) -
            (ρ (P 0) (W η) + (2 : ℂ) • ρ (P 1) (W η) + (3 : ℂ) • ρ (P 2) (W η)) := by module
      _ = (3 : ℂ) • W η - (3 : ℂ) • W η := by rw [hsum1, hsumD]
      _ = 0 := sub_self _
  have hP0_0 : ρ (P 0) (W η) = 0 := by
    have h := congrArg (ρ (P 0)) h01
    rw [map_add, map_smul, hmulP 0 1 (by decide), add_zero,
      ← clm_mul_apply, ← map_mul, hP_idem 0, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  have hP1_0 : ρ (P 1) (W η) = 0 := by
    have h := congrArg (ρ (P 1)) h01
    rw [map_add, map_smul, hmulP 1 0 (by decide), smul_zero, zero_add,
      ← clm_mul_apply, ← map_mul, hP_idem 1, map_zero] at h
    exact h
  rw [hP0_0, hP1_0, zero_add, zero_add] at hsum1
  exact hsum1

-- Block-matrix multiplication and Hilbert-space norm-equality arguments over 3×3 block matrices.
private lemma range_blockProj_one_of_dilation {A B H L : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    (ιH : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B →⋆ₐ[ℂ]
      (H →L[ℂ] H))
    (ρ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →⋆ₐ[ℂ]
      (L →L[ℂ] L))
    (W : H →L[ℂ] L) (hW_iso : W.adjoint.comp W = 1)
    (hWK : ∀ η : H, W.adjoint (ρ (reducedBlock S) (W η)) = ιH (reducedBlockMap S φ) η)
    (hrange0 : ∀ η : H,
      ιH (reducedBlockProjOf (reductionRank S) B 0) η = η → ρ (reducedBlockProj S 0) (W η) = W η)
    (hrange2 : ∀ η : H,
      ιH (reducedBlockProjOf (reductionRank S) B 2) η = η → ρ (reducedBlockProj S 2) (W η) = W η)
    (ξ : H) (hQ1 : ιH (reducedBlockProjOf (reductionRank S) B 1) ξ = ξ) :
    ρ (reducedBlockProj S 1) (W ξ) = W ξ := by
  have : NeZero (reductionRank S) := ⟨by have := one_le_reductionRank S; omega⟩
  let P : Fin 3 → CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    fun k ↦ reducedBlockProj S k
  let Q : Fin 3 → (H →L[ℂ] H) := fun k ↦ ιH (reducedBlockProjOf (reductionRank S) B k)
  have hP_proj : ∀ k : Fin 3, IsStarProjection (P k) :=
    fun k ↦ isStarProjection_reducedBlockProj S k
  have hP_idem (k : Fin 3) : P k * P k = P k := (hP_proj k).isIdempotentElem.eq
  have hmulP : ∀ a b : Fin 3, a ≠ b → ∀ v : L, ρ (P a) (ρ (P b) v) = 0 := fun a b hab v ↦ by
    have h0 : P a * P b = 0 := by
      dsimp [P]; rw [reducedBlockProj_mul]; simp [hab]
    rw [← clm_mul_apply, ← map_mul, h0, map_zero, _root_.zero_apply]
  let eA := blockThreeEquiv (reductionRank S) A
  let eB := blockThreeEquiv (reductionRank S) B
  have hP_def (k : Fin 3) : P k = eA (singleBlock k k 1) :=
    reducedBlockProj_eq_reducedBlockProjOf S k
  have hQ_def (k : Fin 3) : reducedBlockProjOf (reductionRank S) B k = eB (singleBlock k k 1) :=
    rfl
  let UA : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    eA (singleBlock 0 2 1)
  let ZA : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    eA (singleBlock 1 2 (scalarStarAlgHom (Fin (reductionRank S)) A
      (cyclicShift (reductionRank S))))
  let UB : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B :=
    eB (singleBlock 0 2 1)
  let ZB : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B :=
    eB (singleBlock 1 2 (scalarStarAlgHom (Fin (reductionRank S)) B
      (cyclicShift (reductionRank S))))
  let UH : H →L[ℂ] H := ιH UB
  let ZH : H →L[ℂ] H := ιH ZB
  have hKP2 : reducedBlock S * P 2 = UA + ZA := by
    have hblk : eA.symm (reducedBlock S) * singleBlock 2 2 1 =
        singleBlock 0 2 1 + singleBlock 1 2
          (scalarStarAlgHom (Fin (reductionRank S)) A (cyclicShift (reductionRank S))) := by
      ext i j
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single 2]
      · rw [CStarMatrix.add_apply, singleBlock_apply, singleBlock_apply, singleBlock_apply]
        fin_cases i <;> fin_cases j <;> simp [eA, reducedBlockRaw_apply]
      · intro c _ hc
        have h1 : singleBlock 2 2
            (1 : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) A) c j = 0 := by
          rw [singleBlock_apply]; simp [Ne.symm hc]
        rw [h1, mul_zero]
      · intro h2; exact absurd (Finset.mem_univ (2 : Fin 3)) h2
    have h1 := congrArg eA hblk
    rw [map_mul, eA.apply_symm_apply, map_add] at h1
    rw [hP_def 2]
    exact h1
  have hKφP2 : reducedBlockMap S φ * reducedBlockProjOf (reductionRank S) B 2 = UB + ZB := by
    have hblk : eB.symm (reducedBlockMap S φ) * singleBlock 2 2 1 =
        singleBlock 0 2 1 + singleBlock 1 2
          (scalarStarAlgHom (Fin (reductionRank S)) B (cyclicShift (reductionRank S))) := by
      ext i j
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single 2]
      · rw [CStarMatrix.add_apply, singleBlock_apply, singleBlock_apply, singleBlock_apply]
        rw [blockThreeEquiv_symm_reducedBlockMap S hφ1]
        fin_cases i <;> fin_cases j <;> simp
      · intro c _ hc
        have h1 : singleBlock 2 2
            (1 : CStarMatrix (Fin (reductionRank S)) (Fin (reductionRank S)) B) c j = 0 := by
          rw [singleBlock_apply]; simp [Ne.symm hc]
        rw [h1, mul_zero]
      · intro h2; exact absurd (Finset.mem_univ (2 : Fin 3)) h2
    have h1 := congrArg eB hblk
    rw [map_mul, eB.apply_symm_apply, map_add] at h1
    rw [hQ_def 2]
    exact h1
  have hUA_star_UA : star UA * UA = P 2 := by
    rw [hP_def 2]; dsimp [UA]
    rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
  have hZA_star_ZA : star ZA * ZA = P 2 := by
    rw [hP_def 2]; dsimp [ZA]
    rw [← map_star, ← map_mul, singleBlock_star_mul_same,
      ← map_star, ← map_mul, star_cyclicShift_mul_self, map_one]
  have hUA_star_ZA : star UA * ZA = 0 := by
    dsimp [UA, ZA]
    rw [← map_star, ← map_mul, star_singleBlock, singleBlock_mul]; simp
  have hP1_UA : P 1 * UA = 0 := by
    rw [hP_def 1]; dsimp [UA]
    rw [← map_mul, singleBlock_mul]; simp
  have hP1_ZA : P 1 * ZA = ZA := by
    rw [hP_def 1]; dsimp [ZA]
    rw [← map_mul, singleBlock_mul]; simp
  have hUB_star_UB : star UB * UB = reducedBlockProjOf (reductionRank S) B 2 := by
    rw [hQ_def 2]; dsimp [UB]
    rw [← map_star, ← map_mul, singleBlock_star_mul_same, star_one, mul_one]
  have hZB_star_ZB : star ZB * ZB = reducedBlockProjOf (reductionRank S) B 2 := by
    rw [hQ_def 2]; dsimp [ZB]
    rw [← map_star, ← map_mul, singleBlock_star_mul_same,
      ← map_star, ← map_mul, star_cyclicShift_mul_self, map_one]
  have hZB_mul_star : ZB * star ZB = reducedBlockProjOf (reductionRank S) B 1 := by
    rw [hQ_def 1]; dsimp [ZB]
    rw [← map_star, ← map_mul, singleBlock_mul_star_same,
      ← map_star, ← map_mul, cyclicShift_mul_star_self, map_one]
  have hUB_star_ZB : star UB * ZB = 0 := by
    dsimp [UB, ZB]
    rw [← map_star, ← map_mul, star_singleBlock, singleBlock_mul]; simp
  have hQ0_UB : reducedBlockProjOf (reductionRank S) B 0 * UB = UB := by
    rw [hQ_def 0]; dsimp [UB]
    rw [← map_mul, singleBlock_mul]; simp
  have hW_apply (x : H) : W.adjoint (W x) = x := by
    simpa using DFunLike.congr_fun hW_iso x
  have hstep2 : ∀ η : H, Q 2 η = η → ρ (P 1) (W (ZH η)) = W (ZH η) := by
    intro η hQ2
    have hρP2 : ρ (P 2) (W η) = W η := hrange2 η hQ2
    have hρK_W : ρ (reducedBlock S) (W η) = ρ UA (W η) + ρ ZA (W η) := by
      calc ρ (reducedBlock S) (W η)
          = ρ (reducedBlock S) (ρ (P 2) (W η)) := by rw [hρP2]
        _ = ρ (reducedBlock S * P 2) (W η) := by rw [← clm_mul_apply, ← map_mul]
        _ = ρ UA (W η) + ρ ZA (W η) := by rw [hKP2, map_add, _root_.add_apply]
    have horth_L : ⟪ρ UA (W η), ρ ZA (W η)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hUA_star_ZA, map_zero,
        _root_.zero_apply, inner_zero_right]
    have hnorm_UA : ⟪ρ UA (W η), ρ UA (W η)⟫_ℂ = ⟪W η, W η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hUA_star_UA, hρP2]
    have hnorm_ZA : ⟪ρ ZA (W η), ρ ZA (W η)⟫_ℂ = ⟪W η, W η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hZA_star_ZA, hρP2]
    have hnorm_Wη : ⟪W η, W η⟫_ℂ = ⟪η, η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hW_apply η]
    have hsq_L : ((‖ρ (reducedBlock S) (W η)‖ ^ 2 : ℝ) : ℂ) = 2 * ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ofReal_norm_sq_eq_inner]
      rw [hρK_W, inner_add_left, inner_add_right, inner_add_right, horth_L,
        ← inner_conj_symm (ρ ZA (W η)) (ρ UA (W η)), horth_L, map_zero,
        hnorm_UA, hnorm_ZA, hnorm_Wη]
      ring
    have hWadj_K : W.adjoint (ρ (reducedBlock S) (W η)) = UH η + ZH η := by
      rw [hWK η]
      conv_lhs => rw [← hQ2]
      change ιH (reducedBlockMap S φ) (ιH (reducedBlockProjOf (reductionRank S) B 2) η) = _
      rw [← clm_mul_apply, ← map_mul, hKφP2, map_add, _root_.add_apply]
    have horth_H : ⟪UH η, ZH η⟫_ℂ = 0 := by
      change ⟪ιH UB η, ιH ZB η⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hUB_star_ZB, map_zero,
        _root_.zero_apply, inner_zero_right]
    have hnorm_UH : ⟪UH η, UH η⟫_ℂ = ⟪η, η⟫_ℂ := by
      change ⟪ιH UB η, ιH UB η⟫_ℂ = ⟪η, η⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hUB_star_UB]
      exact congrArg (fun z ↦ ⟪η, z⟫_ℂ) hQ2
    have hnorm_ZH : ⟪ZH η, ZH η⟫_ℂ = ⟪η, η⟫_ℂ := by
      change ⟪ιH ZB η, ιH ZB η⟫_ℂ = ⟪η, η⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← clm_mul_apply, ← map_mul, hZB_star_ZB]
      exact congrArg (fun z ↦ ⟪η, z⟫_ℂ) hQ2
    have hsq_H : ((‖W.adjoint (ρ (reducedBlock S) (W η))‖ ^ 2 : ℝ) : ℂ) =
        2 * ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ofReal_norm_sq_eq_inner]
      rw [hWadj_K, inner_add_left, inner_add_right, inner_add_right, horth_H,
        ← inner_conj_symm (ZH η) (UH η), horth_H, map_zero, hnorm_UH, hnorm_ZH]
      ring
    have hnorm_eq_K : ‖W.adjoint (ρ (reducedBlock S) (W η))‖ = ‖ρ (reducedBlock S) (W η)‖ := by
      have hsqR : ‖W.adjoint (ρ (reducedBlock S) (W η))‖ ^ 2 =
          ‖ρ (reducedBlock S) (W η)‖ ^ 2 := by
        exact_mod_cast hsq_H.trans hsq_L.symm
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR
    have hW_comm_K : ρ (reducedBlock S) (W η) = W (UH η) + W (ZH η) := by
      calc ρ (reducedBlock S) (W η)
          = W (W.adjoint (ρ (reducedBlock S) (W η))) :=
            eq_comp_adjoint_of_isometry_of_norm_eq hW_iso hnorm_eq_K
        _ = W (UH η + ZH η) := by rw [hWadj_K]
        _ = W (UH η) + W (ZH η) := map_add W _ _
    have heq_29 : ρ UA (W η) + ρ ZA (W η) = W (UH η) + W (ZH η) :=
      hρK_W.symm.trans hW_comm_K
    have hQ0_UH : Q 0 (UH η) = UH η := by
      change ιH (reducedBlockProjOf (reductionRank S) B 0) (ιH UB η) = ιH UB η
      rw [← clm_mul_apply, ← map_mul, hQ0_UB]
    have hρP1_WUH : ρ (P 1) (W (UH η)) = 0 := by
      rw [← hrange0 (UH η) hQ0_UH, hmulP 1 0 (by decide)]
    have hρZA_eq : ρ ZA (W η) = ρ (P 1) (W (ZH η)) := by
      have h := congrArg (ρ (P 1)) heq_29
      rw [map_add, ← clm_mul_apply, ← map_mul, hP1_UA, map_zero,
        _root_.zero_apply, zero_add,
        ← clm_mul_apply, ← map_mul, hP1_ZA,
        map_add, hρP1_WUH, zero_add] at h
      exact h
    have hnorm_WZH : ⟪W (ZH η), W (ZH η)⟫_ℂ = ⟪η, η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hW_apply (ZH η), hnorm_ZH]
    have hnorm_eq_Z : ‖ρ (P 1) (W (ZH η))‖ = ‖W (ZH η)‖ := by
      rw [← hρZA_eq]
      have hsqR : ‖ρ ZA (W η)‖ ^ 2 = ‖W (ZH η)‖ ^ 2 := by
        have hc : ((‖ρ ZA (W η)‖ ^ 2 : ℝ) : ℂ) = ((‖W (ZH η)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [ofReal_norm_sq_eq_inner]
          exact hnorm_ZA.trans (hnorm_Wη.trans hnorm_WZH.symm)
        exact_mod_cast hc
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR
    have hP1_sa : (ρ (P 1)).adjoint = ρ (P 1) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, (hP_proj 1).isSelfAdjoint.star_eq]
    have hP1_idem : ρ (P 1) * ρ (P 1) = ρ (P 1) := by
      rw [← map_mul, (hP_proj 1).isIdempotentElem.eq]
    exact proj_apply_eq_of_norm_eq hP1_sa hP1_idem hnorm_eq_Z
  let η : H := ιH (star ZB) ξ
  have hQ2η : Q 2 η = η := by
    change ιH (reducedBlockProjOf (reductionRank S) B 2) (ιH (star ZB) ξ) = ιH (star ZB) ξ
    rw [← clm_mul_apply, ← map_mul, ← hZB_star_ZB, mul_assoc, hZB_mul_star]
    have hQ1_ZB : reducedBlockProjOf (reductionRank S) B 1 * ZB = ZB := by
      rw [hQ_def 1]; dsimp [ZB]
      rw [← map_mul, singleBlock_mul]; simp
    have hstar_ZB : star ZB * reducedBlockProjOf (reductionRank S) B 1 = star ZB := by
      have hs := congrArg star hQ1_ZB
      rw [star_mul,
        (isStarProjection_reducedBlockProjOf (reductionRank S) B 1).isSelfAdjoint.star_eq] at hs
      exact hs
    rw [hstar_ZB]
  have hZHη : ZH η = ξ := by
    change ιH ZB (ιH (star ZB) ξ) = ξ
    rw [← clm_mul_apply, ← map_mul, hZB_mul_star]
    exact hQ1
  rw [← hZHη]
  exact hstep2 η hQ2η

private lemma blockProj_map_and_mem_md_of_dilation {A B H L : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ1 : Ψ 1 = 1)
    (ιH : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B →⋆ₐ[ℂ]
      (H →L[ℂ] H))
    (hιH_inj : Function.Injective ιH)
    (ρ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →⋆ₐ[ℂ]
      (L →L[ℂ] L))
    (W : H →L[ℂ] L) (hW_iso : W.adjoint.comp W = 1)
    (hW_rep : ∀ X x, W.adjoint (ρ X (W x)) = ιH (Ψ X) x)
    (hWD : ∀ η : H, W.adjoint (ρ (reducedDiag S) (W η)) =
      (ιH (reducedBlockProjOf (reductionRank S) B 0) +
        (2 : ℂ) • ιH (reducedBlockProjOf (reductionRank S) B 1) +
        (3 : ℂ) • ιH (reducedBlockProjOf (reductionRank S) B 2)) η)
    (hWK : ∀ η : H, W.adjoint (ρ (reducedBlock S) (W η)) = ιH (reducedBlockMap S φ) η)
    (j : Fin 3) :
    Ψ (reducedBlockProj S j) = reducedBlockProjOf (reductionRank S) B j ∧
      reducedBlockProj S j ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
  let P : Fin 3 → CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A :=
    fun k ↦ reducedBlockProj S k
  let Q : Fin 3 → (H →L[ℂ] H) := fun k ↦ ιH (reducedBlockProjOf (reductionRank S) B k)
  have hQ_mul : ∀ k l : Fin 3, Q k * Q l = if k = l then Q k else 0 := fun k l ↦ by
    change ιH (reducedBlockProjOf (reductionRank S) B k) *
      ιH (reducedBlockProjOf (reductionRank S) B l) = _
    rw [← map_mul, reducedBlockProjOf_mul]
    by_cases hkl : k = l
    · subst hkl; simp [Q]
    · simp [hkl]
  have hQ_sum : Q 0 + Q 1 + Q 2 = 1 := by
    have hs := congrArg ιH (sum_reducedBlockProjOf (reductionRank S) B)
    rw [Fin.sum_univ_three, map_add, map_add, map_one] at hs
    exact hs
  have hmulP : ∀ a b : Fin 3, a ≠ b → ∀ v : L, ρ (P a) (ρ (P b) v) = 0 := fun a b hab v ↦ by
    have h0 : P a * P b = 0 := by
      dsimp [P]; rw [reducedBlockProj_mul]; simp [hab]
    rw [← clm_mul_apply, ← map_mul, h0, map_zero, _root_.zero_apply]
  have hrange0 : ∀ η : H, Q 0 η = η → ρ (P 0) (W η) = W η :=
    range_blockProj_zero_of_dilation S ρ W hW_iso Q hQ_mul hWD
  have hrange2 : ∀ η : H, Q 2 η = η → ρ (P 2) (W η) = W η :=
    range_blockProj_two_of_dilation S ρ W hW_iso Q hQ_mul hWD
  have hrange1 : ∀ ξ : H, Q 1 ξ = ξ → ρ (P 1) (W ξ) = W ξ :=
    range_blockProj_one_of_dilation S hφ1 ιH ρ W hW_iso hWK hrange0 hrange2
  have hrange_all : ∀ (k : Fin 3) (η : H), Q k η = η → ρ (P k) (W η) = W η := by
    intro k η hQk
    fin_cases k
    · exact hrange0 η hQk
    · exact hrange1 η hQk
    · exact hrange2 η hQk
  have hcomm : ∀ x : H, ρ (P j) (W x) = W (Q j x) := by
    intro x
    have hx_decomp : x = Q 0 x + Q 1 x + Q 2 x := by
      simpa [_root_.add_apply, one_apply_eq_self] using (DFunLike.congr_fun hQ_sum x).symm
    have hQ_idem (k : Fin 3) : Q k (Q k x) = Q k x := by
      rw [← clm_mul_apply, hQ_mul k k]; simp
    have hterm (k : Fin 3) : ρ (P j) (W (Q k x)) = if j = k then W (Q j x) else 0 := by
      rw [← hrange_all k (Q k x) (hQ_idem k)]
      by_cases hjk : j = k
      · subst hjk
        simp [hrange_all j (Q j x) (hQ_idem j)]
      · simp [hjk, hmulP j k hjk]
    calc ρ (P j) (W x)
        = ρ (P j) (W (Q 0 x + Q 1 x + Q 2 x)) := by conv_lhs => rw [hx_decomp]
      _ = ρ (P j) (W (Q 0 x)) + ρ (P j) (W (Q 1 x)) + ρ (P j) (W (Q 2 x)) := by
          simp only [map_add]
      _ = W (Q j x) := by
          rw [hterm 0, hterm 1, hterm 2]
          fin_cases j <;> simp
  have hΨ_Pj : Ψ (P j) = reducedBlockProjOf (reductionRank S) B j := by
    apply hιH_inj
    ext x
    change ιH (Ψ (P j)) x = Q j x
    rw [← hW_rep (P j) x, hcomm x,
      show W.adjoint (W (Q j x)) = Q j x by simpa using DFunLike.congr_fun hW_iso (Q j x)]
  refine ⟨hΨ_Pj, Ψ.mem_cstarMultiplicativeDomain_of_isStarProjection hΨ1
    (isStarProjection_reducedBlockProj S j) ?_⟩
  rw [hΨ_Pj]
  exact isStarProjection_reducedBlockProjOf (reductionRank S) B j

private lemma blockProj_map_and_mem_md_rep {A B H₀ : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (ρB : B →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (hρB_inj : Function.Injective ρB)
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ)) (j : Fin 3) :
    Ψ (reducedBlockProj S j) = reducedBlockProjOf (reductionRank S) B j ∧
      reducedBlockProj S j ∈ Ψ.cstarMultiplicativeDomain hΨ.1 := by
  let H := PiLp 2 (fun _ : Fin (3 * (reductionRank S)) ↦ H₀)
  let ιH : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B →⋆ₐ[ℂ]
      (H →L[ℂ] H) :=
    (matrixToOpStarAlgHom (3 * (reductionRank S)) H₀).comp (mapStarAlgHom ρB)
  have hιH_inj : Function.Injective ιH :=
    matrixToOpStarAlgHom_injective.comp (mapStarAlgHom_injective hρB_inj)
  let ΨH : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      (H →L[ℂ] H) :=
    composeStarAlgHomCP ιH Ψ
  have hΨH1 : ΨH 1 = 1 := by
    change ιH (Ψ 1) = 1; rw [hΨ.1, map_one]
  let D := ΨH.stinespringDilation
  refine blockProj_map_and_mem_md_of_dilation S hφ1 hΨ.1 ιH hιH_inj D.rep D.op
    (D.op_adjoint_comp_self.trans hΨH1)
    (fun X x ↦ D.op_adjoint_apply_rep_op X x) ?_ ?_ j
  · intro η
    rw [D.op_adjoint_apply_rep_op]
    change ιH (Ψ (reducedDiag S)) η = _
    have hD_eq := hΨ.2 ⟨reducedDiag S, reducedDiag_mem_reducedSystem S⟩
    rw [hD_eq, reducedMap_reducedDiag S hφ1,
      reducedDiagOf_eq_sum_reducedBlockProjOf (reductionRank S) B,
      map_add, map_add, map_smul, map_smul]
  · intro η
    rw [D.op_adjoint_apply_rep_op]
    change ιH (Ψ (reducedBlock S)) η = _
    rw [hΨ.2 ⟨reducedBlock S, reducedBlock_mem_reducedSystem S⟩, reducedMap_reducedBlock]

/-- Stinespring block-projection commutation and multiplicative-domain
membership of the diagonal block projections $P_0, P_1, P_2$ for any UCP extension
$\Psi : M_{3r}(A) \to M_{3r}(B)$ of $\widehat{\phi}$. -/
theorem blockProj_map_and_mem_md {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : OperatorSubsystem A) {φ : S →ₗ[ℂ] B} (hφ1 : φ 1 = 1)
    {Ψ : CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) A →CP
      CStarMatrix (Fin (3 * (reductionRank S))) (Fin (3 * (reductionRank S))) B}
    (hΨ : Ψ ∈ ucpExtensionSet (reducedSystem S) (reducedMap S φ)) (j : Fin 3) :
    Ψ (reducedBlockProj S j) = reducedBlockProjOf (reductionRank S) B j ∧
      reducedBlockProj S j ∈ Ψ.cstarMultiplicativeDomain hΨ.1 :=
  blockProj_map_and_mem_md_rep
    (CStarAlgebra.unitalGelfandNaimarkRep B)
    (CStarAlgebra.injective_unitalGelfandNaimarkRep B)
    S hφ1 hΨ j

end StinespringBlockCommutation

end Papers.arxiv_2609_38539

end
