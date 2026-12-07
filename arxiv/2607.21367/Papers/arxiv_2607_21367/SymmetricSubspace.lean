module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinshi Fu, Li Gao, Sang-Jun Park, "A
   solution to 2-copy distillability of Werner states", arXiv:2607.21367 (v3),
   https://arxiv.org/abs/2607.21367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_21367.Defs

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.LinearAlgebra.Matrix.TakagiFactorization
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Symmetric Subspace Estimates and the $S(2)$-Norm of the Tensor Antisymmetric Projection

This module formalizes Section 2 of *A solution to 2-copy distillability of Werner states*
(`arXiv:2607.21367v3`) by Jinshi Fu, Li Gao, and Sang-Jun Park:
* Symmetric Schmidt decomposition (`exists_orthonormal_schmidt_of_mem_symmSubspace`): every vector
  $\psi \in E \vee E$ in the symmetric tensor square of an $n$-dimensional complex inner product
  space $E$ admits an orthonormal basis $\{v_i\}_{i=0}^{n-1}$ and nonnegative antitone singular
  values $s_0 \ge \dots \ge s_{n-1} \ge 0$ with $\psi = \sum_i s_i (v_i \otimes v_i)$, derived via
  Autonne–Takagi factorization (`Matrix.IsSymm.eq_sum_takagi_vecMulVec`).
* Four-matrix copy-flip trace identities (`inner_flip13_vecKet_tmul` and
  `inner_flip24_vecKet_tmul`) together with the auxiliary maximally-entangled and Kronecker-flip
  trace formulas (`inner_omegaKet_map_id_toEuclideanLin` and `trace_kronecker_mul_flipMatrix`).
* Symmetric-subspace antisymmetric projection bound
  (`norm_projA13_A24_sq_le_half_of_mem_subspaceSymm`): for every subspace
  $\mathcal{H} \subseteq \mathbb{C}^d \otimes \mathbb{C}^d$ of dimension at most $2$ and every
  $\psi \in \mathcal{H} \vee \mathcal{H}$,
  $\|(\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi\|^2 \le \frac{1}{2}\|\psi\|^2$
  via the four-factor Schatten–Hölder inequality.
* General bipartite Schmidt decomposition (`bipartiteCoeffMatrix`, `schmidtCoeff`,
  `exists_orthonormal_schmidt_decomposition`) and the Johnston–Kribs bounded-Schmidt-rank overlap
  bound (`norm_inner_sq_le_sum_sq_schmidt_of_hasSchmidtRankAtMost`).
* Exact $S(2)$-norm estimate and maximizer witness
  (`re_inner_projA13_A24_le_half_of_hasSchmidtRankAtMost_two`, `psi0Witness`,
  `isGreatest_re_inner_projA13_A24`).

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2607_21367

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

private lemma piLp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

/-! ### 1. Symmetric Schmidt Decomposition via Autonne–Takagi Factorization -/

private lemma flipOp_congrIsometry {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (f : E₁ ≃ₗᵢ[ℂ] E₂) (z : E₁ ⊗[ℂ] E₁) :
    flipOp E₂ (TensorProduct.congrIsometry f f z) =
      TensorProduct.congrIsometry f f (flipOp E₁ z) :=
  z.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by
    rw [map_add, map_add, map_add, map_add, hu, hv])

private lemma exists_orthonormalBasis_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    {u : Fin n → E} (hu : Orthonormal ℂ u) :
    ∃ v : OrthonormalBasis (Fin n) ℂ E, ∀ i, v i = u i := by
  have hdom : Orthonormal ℂ ((Set.univ : Set (Fin n)).domRestrict u) :=
    hu.comp Subtype.val Subtype.val_injective
  obtain ⟨v, hv⟩ := hdom.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  exact ⟨v, fun i ↦ hv i (Set.mem_univ i)⟩

/-- Every symmetric vector $\psi \in E \vee E$ in the symmetric tensor square of an $n$-dimensional
complex inner product space $E$ decomposes as $\psi = \sum_i s_i (v_i \otimes v_i)$ for an
orthonormal basis $v$ of $E$ and nonnegative antitone coefficients
$s : \mathrm{Fin}\, n \to \mathbb{R}$. -/
theorem exists_orthonormal_schmidt_of_mem_symmSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    {ψ : E ⊗[ℂ] E} (hψ : ψ ∈ symmSubspace E) :
    ∃ (s : Fin n → ℝ) (v : OrthonormalBasis (Fin n) ℂ E),
      (∀ i, 0 ≤ s i) ∧ Antitone s ∧
      ψ = ∑ i : Fin n, (s i : ℂ) • (v i ⊗ₜ[ℂ] v i) := by
  let e : OrthonormalBasis (Fin n) ℂ E := (stdOrthonormalBasis ℂ E).reindex (finCongr hn)
  let Φ : (E ⊗[ℂ] E) ≃ₗᵢ[ℂ] (LocalH n ⊗[ℂ] LocalH n) :=
    TensorProduct.congrIsometry e.repr e.repr
  have hΦ_symm : Φ ψ ∈ symmSubspace (LocalH n) := by
    rw [mem_symmSubspace_iff, flipOp_congrIsometry, mem_symmSubspace_iff.mp hψ]
  let X : Matrix (Fin n) (Fin n) ℂ := (vecKetEquiv n).symm (Φ ψ)
  have hvecX : vecKet X = Φ ψ := (vecKetEquiv n).apply_symm_apply (Φ ψ)
  have hX_symm : X.IsSymm := vecKet_mem_symmSubspace_iff.mp (hvecX.symm ▸ hΦ_symm)
  obtain ⟨u, s, hs_nonneg, hs_anti, hu_orth, hX_eq⟩ :=
    PaperLib.Matrix.IsSymm.eq_sum_takagi_vecMulVec hX_symm
  let u_lp : Fin n → LocalH n := fun i ↦ WithLp.toLp 2 (u i)
  have hu_lp_orth : Orthonormal ℂ u_lp := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply, ← hu_orth i j]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [u_lp, RCLike.inner_apply, RCLike.star_def, mul_comm]
  obtain ⟨w, hw⟩ := exists_orthonormalBasis_of_orthonormal
    (by simp [finrank_euclideanSpace] : Module.finrank ℂ (LocalH n) = n) hu_lp_orth
  let v : OrthonormalBasis (Fin n) ℂ E := w.map e.repr.symm
  refine ⟨s, v, hs_nonneg, hs_anti, Φ.injective ?_⟩
  rw [← hvecX, hX_eq, ← vecKetEquiv_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, vecKetEquiv_apply, vecKet_vecMulVec]
  congr 1; simp [Φ, v, hw i, u_lp]

/-! ### 2. Four-Matrix Copy-Flip Trace Identities -/

/-- Auxiliary maximally-entangled trace identity
$\langle \Omega_d, (Z \otimes I_d) \Omega_d \rangle = \mathrm{Tr}(Z)$. -/
theorem inner_omegaKet_map_id_toEuclideanLin {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    ⟪omegaKet d, TensorProduct.map Z.toEuclideanLin LinearMap.id (omegaKet d)⟫_ℂ = Z.trace := by
  rw [← vecKet_one d, ← vecKet_mul_left Z 1, inner_vecKet_eq_trace, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- Auxiliary Kronecker-flip trace identity $\mathrm{Tr}((P \otimes Q) F_d) = \mathrm{Tr}(P Q)$. -/
theorem trace_kronecker_mul_flipMatrix {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ((P ⊗ₖ Q) * flipMatrix d).trace = (P * Q).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, flipMatrix_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : Fin d, ∑ q : Fin d × Fin d,
          (P ⊗ₖ Q) (i, j) q * (if q.swap = (i, j) then 1 else 0)
      = ∑ j : Fin d, (P ⊗ₖ Q) (i, j) (j, i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (j, i)]
        · simp
        · intro q _ hq
          simp [show q.swap ≠ (i, j) from fun h ↦ hq (by simpa using congrArg Prod.swap h)]
        · simp
    _ = ∑ j : Fin d, P i j * Q j i := Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma twoCopyToEuclidean13_24_flip13Op {d : ℕ} (ψ : TwoCopyH d)
    (p : (Fin d × Fin d) × (Fin d × Fin d)) :
    twoCopyToEuclidean13_24 d (flip13Op d ψ) p =
      twoCopyToEuclidean13_24 d ψ (p.1.swap, p.2) := by
  refine ψ.inductionOn (fun u v ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  refine u.inductionOn (fun x₁ x₂ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.add_tmul, map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  refine v.inductionOn (fun x₃ x₄ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.tmul_add, map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  rcases p with ⟨⟨i₁, i₃⟩, ⟨i₂, i₄⟩⟩
  simp only [flip13Op_tmul, twoCopyToEuclidean13_24_tmul, bipartiteEquiv_tmul_apply, Prod.swap]
  ring

private lemma twoCopyToEuclidean13_24_flip24Op {d : ℕ} (ψ : TwoCopyH d)
    (p : (Fin d × Fin d) × (Fin d × Fin d)) :
    twoCopyToEuclidean13_24 d (flip24Op d ψ) p =
      twoCopyToEuclidean13_24 d ψ (p.1, p.2.swap) := by
  refine ψ.inductionOn (fun u v ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  refine u.inductionOn (fun x₁ x₂ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.add_tmul, map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  refine v.inductionOn (fun x₃ x₄ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.tmul_add, map_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, ha, hb])
  rcases p with ⟨⟨i₁, i₃⟩, ⟨i₂, i₄⟩⟩
  simp only [flip24Op_tmul, twoCopyToEuclidean13_24_tmul, bipartiteEquiv_tmul_apply, Prod.swap]
  ring

private lemma sum_four_swap {α : Type*} [AddCommMonoid α] {d : ℕ}
    (f g : Fin d → Fin d → Fin d → Fin d → α)
    (hfg : ∀ i₁ i₂ i₃ i₄, f i₁ i₂ i₃ i₄ = g i₁ i₂ i₃ i₄) :
    (∑ i₁, ∑ i₃, ∑ i₂, ∑ i₄, f i₁ i₂ i₃ i₄) = ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₁, g i₁ i₂ i₃ i₄ := by
  calc ∑ i₁, ∑ i₃, ∑ i₂, ∑ i₄, f i₁ i₂ i₃ i₄
      = ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, g i₁ i₂ i₃ i₄ :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦
            Finset.sum_congr rfl fun i₄ _ ↦ hfg i₁ i₂ i₃ i₄)
    _ = ∑ i₂, ∑ i₁, ∑ i₃, ∑ i₄, g i₁ i₂ i₃ i₄ := Finset.sum_comm
    _ = ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₁, g i₁ i₂ i₃ i₄ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

/-- Four-matrix trace identity for the subsystem-$(1,3)$ flip operator:
$\langle \mathrm{vec}\, X_1 \otimes \mathrm{vec}\, X_2,
  F^{(13)}(\mathrm{vec}\, Y_1 \otimes \mathrm{vec}\, Y_2)\rangle
= \mathrm{Tr}(X_1^* Y_2 X_2^* Y_1)$. -/
theorem inner_flip13_vecKet_tmul {d : ℕ} (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ) :
    ⟪vecKet X₁ ⊗ₜ[ℂ] vecKet X₂, flip13Op d (vecKet Y₁ ⊗ₜ[ℂ] vecKet Y₂)⟫_ℂ =
      (X₁ᴴ * Y₂ * X₂ᴴ * Y₁).trace := by
  rw [← (twoCopyToEuclidean13_24 d).inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [twoCopyToEuclidean13_24_flip13Op, twoCopyToEuclidean13_24_tmul,
    bipartiteEquiv_vecKet_apply, RCLike.inner_apply, map_mul, Prod.swap,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  simp_rw [Finset.sum_mul]
  exact sum_four_swap _ _ fun _ _ _ _ ↦ by ring

/-- Four-matrix trace identity for the subsystem-$(2,4)$ flip operator:
$\langle \mathrm{vec}\, X_1 \otimes \mathrm{vec}\, X_2,
  F^{(24)}(\mathrm{vec}\, Y_1 \otimes \mathrm{vec}\, Y_2)\rangle
= \mathrm{Tr}(X_1^* Y_1 X_2^* Y_2)$. -/
theorem inner_flip24_vecKet_tmul {d : ℕ} (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ) :
    ⟪vecKet X₁ ⊗ₜ[ℂ] vecKet X₂, flip24Op d (vecKet Y₁ ⊗ₜ[ℂ] vecKet Y₂)⟫_ℂ =
      (X₁ᴴ * Y₁ * X₂ᴴ * Y₂).trace := by
  rw [← (twoCopyToEuclidean13_24 d).inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [twoCopyToEuclidean13_24_flip24Op, twoCopyToEuclidean13_24_tmul,
    bipartiteEquiv_vecKet_apply, RCLike.inner_apply, map_mul, Prod.swap,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  simp_rw [Finset.sum_mul]
  exact sum_four_swap _ _ fun _ _ _ _ ↦ by ring

/-! ### 3. Antisymmetric Projection Estimate on Rank-$\le 2$ Symmetric Subspaces -/

/-- For any vector $\psi \in (\mathbb{C}^d \otimes \mathbb{C}^d) \vee
(\mathbb{C}^d \otimes \mathbb{C}^d)$ symmetric under copy exchange $(1,2) \leftrightarrow (3,4)$,
$\|(\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi\|^2 =
\frac{1}{2}(\|\psi\|^2 - \mathrm{Re}\langle \psi, F^{(24)} \psi \rangle)$. -/
theorem norm_projA13_A24_sq_eq_half_sub_re_flip24Op {d : ℕ} {ψ : TwoCopyH d}
    (hψ : ψ ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d)) :
    ‖projA13_A24 d ψ‖ ^ 2 = (1 / 2 : ℝ) * (‖ψ‖ ^ 2 - (⟪ψ, flip24Op d ψ⟫_ℂ).re) := by
  have h1234 : flip13Op d (flip24Op d ψ) = ψ := by
    simpa [flipOp_twoCopyH_eq_flip13Op_comp_flip24Op] using mem_symmSubspace_iff.mp hψ
  have h13_24 : flip13Op d ψ = flip24Op d ψ := flip13Op_eq_flip24Op_of_mem_symmSubspace hψ
  rw [norm_projA13_A24_sq_eq_re_inner, projA13_A24_eq_quarter]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, h13_24, h1234, inner_smul_right, inner_add_right,
    inner_sub_right]
  have hself : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, hself]; ring

private lemma schattenNorm_four_pow_four_eq_re_trace {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.schattenNorm 4 V ^ 4 = (((Vᴴ * V) * (Vᴴ * V)).trace).re := by
  let T := V.toEuclideanLin
  let G := LinearMap.adjoint T ∘ₗ T
  let b := T.rightSingularBasis
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card (Fin d)), (T.singularValues i) ^ (4 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.singularValues_nonneg i) 4
  have hpow : Matrix.schattenNorm 4 V ^ 4 =
      ∑ i : Fin (Fintype.card (Fin d)), (T.singularValues i) ^ 4 := by
    rw [Matrix.schattenNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]; norm_num
  have hG : (Vᴴ * V).toEuclideanLin = G := by
    dsimp only [G, T]; rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact Matrix.toLpLin_mul_same (p := 2) Vᴴ V
  have hG2 : ((Vᴴ * V) * (Vᴴ * V)).toEuclideanLin = G ∘ₗ G := by
    rw [← hG]; exact Matrix.toLpLin_mul_same (p := 2) (Vᴴ * V) (Vᴴ * V)
  have htr : ((Vᴴ * V) * (Vᴴ * V)).trace = ∑ i, ⟪b i, (G ∘ₗ G) (b i)⟫_ℂ := by
    have h1 : ((Vᴴ * V) * (Vᴴ * V)).trace = LinearMap.trace ℂ (LocalH d) (G ∘ₗ G) := by
      rw [← hG2, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact (Matrix.trace_toLin_eq ((Vᴴ * V) * (Vᴴ * V))
        (EuclideanSpace.basisFun (Fin d) ℂ).toBasis).symm
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ b.toBasis (G ∘ₗ G), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hb_eig (i : Fin (Module.finrank ℂ (LocalH d))) :
      (G ∘ₗ G) (b i) = ((T.singularValues i ^ 4 : ℝ) : ℂ) • b i := by
    have h1 : G (b i) = ((T.singularValues i ^ 2 : ℝ) : ℂ) • b i :=
      T.adjoint_comp_self_rightSingularBasis i
    rw [LinearMap.comp_apply, h1, map_smul, h1, smul_smul, ← Complex.ofReal_mul]
    congr 2; ring
  rw [hpow, htr]
  have hsum_eq : (∑ i, ⟪b i, (G ∘ₗ G) (b i)⟫_ℂ).re =
      ∑ i : Fin (Module.finrank ℂ (LocalH d)), T.singularValues i ^ 4 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb_eig i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsum_eq]
  exact Fintype.sum_equiv
    (finCongr (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)).symm) _ _ fun _ ↦ by simp

private lemma norm_trace_four_mul_le_schattenNorm_four {d : ℕ}
    (P Q R S : Matrix (Fin d) (Fin d) ℂ) :
    ‖(P * Q * R * S).trace‖ ≤
      Matrix.schattenNorm 4 P * Matrix.schattenNorm 4 Q *
        Matrix.schattenNorm 4 R * Matrix.schattenNorm 4 S := by
  have htr : ‖(P * Q * R * S).trace‖ ≤ Matrix.schattenNorm 1 ((P * Q) * (R * S)) := by
    simpa only [Matrix.mul_assoc] using Matrix.norm_trace_le_schattenNorm_one ((P * Q) * (R * S))
  have h12 := Matrix.schattenNorm_mul_le (p := 2) (q := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (P * Q) (R * S)
  have hPQ := Matrix.schattenNorm_mul_le (p := 4) (q := 4) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) P Q
  have hRS := Matrix.schattenNorm_mul_le (p := 4) (q := 4) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) R S
  calc ‖(P * Q * R * S).trace‖
      ≤ Matrix.schattenNorm 2 (P * Q) * Matrix.schattenNorm 2 (R * S) := htr.trans h12
    _ ≤ (Matrix.schattenNorm 4 P * Matrix.schattenNorm 4 Q) *
          (Matrix.schattenNorm 4 R * Matrix.schattenNorm 4 S) :=
        mul_le_mul hPQ hRS (Matrix.schattenNorm_nonneg _ _)
          (mul_nonneg (Matrix.schattenNorm_nonneg _ _) (Matrix.schattenNorm_nonneg _ _))
    _ = _ := by ring

private lemma neg_re_trace_alternating_le_schattenNorm_four {d : ℕ}
    (V₁ V₂ : Matrix (Fin d) (Fin d) ℂ) :
    -(Matrix.schattenNorm 4 V₁ ^ 2 * Matrix.schattenNorm 4 V₂ ^ 2) ≤
      ((V₁ᴴ * V₂ * V₁ᴴ * V₂).trace).re := by
  have hbound : ‖(V₁ᴴ * V₂ * V₁ᴴ * V₂).trace‖ ≤
      Matrix.schattenNorm 4 V₁ ^ 2 * Matrix.schattenNorm 4 V₂ ^ 2 := by
    calc ‖(V₁ᴴ * V₂ * V₁ᴴ * V₂).trace‖
        ≤ Matrix.schattenNorm 4 V₁ᴴ * Matrix.schattenNorm 4 V₂ *
            Matrix.schattenNorm 4 V₁ᴴ * Matrix.schattenNorm 4 V₂ :=
          norm_trace_four_mul_le_schattenNorm_four V₁ᴴ V₂ V₁ᴴ V₂
      _ = Matrix.schattenNorm 4 V₁ ^ 2 * Matrix.schattenNorm 4 V₂ ^ 2 := by
          rw [Matrix.schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 4) V₁]; ring
  linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (V₁ᴴ * V₂ * V₁ᴴ * V₂).trace)]

/-- For any subspace $\mathcal{H} \subseteq \mathbb{C}^d \otimes \mathbb{C}^d$ with
$\dim \mathcal{H} \le 2$ and any symmetric vector $\psi \in \mathcal{H} \vee \mathcal{H}$,
$\|(\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi\|^2 \le \frac{1}{2}\|\psi\|^2$.
-/
theorem norm_projA13_A24_sq_le_half_of_mem_subspaceSymm {d : ℕ}
    {ℋ : Submodule ℂ (LocalH d ⊗[ℂ] LocalH d)} (hℋ : Module.finrank ℂ ℋ ≤ 2)
    {ψ : TwoCopyH d} (hψ : ψ ∈ subspaceSymm ℋ) :
    ‖projA13_A24 d ψ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
  have hsymm : ψ ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d) := subspaceSymm_le_symmSubspace ℋ hψ
  rw [norm_projA13_A24_sq_eq_half_sub_re_flip24Op hsymm]
  suffices hre_nonneg : 0 ≤ (⟪ψ, flip24Op d ψ⟫_ℂ).re by linarith
  rcases hψ with ⟨ψ₀, hψ₀, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℂ ℋ = n := ⟨_, rfl⟩
  have hn_le : n ≤ 2 := hn ▸ hℋ
  obtain ⟨s, v₀, hs_nonneg, -, hψ₀_eq⟩ := exists_orthonormal_schmidt_of_mem_symmSubspace hn hψ₀
  let V : Fin n → Matrix (Fin d) (Fin d) ℂ :=
    fun i ↦ (vecKetEquiv d).symm ((v₀ i : LocalH d ⊗[ℂ] LocalH d))
  have hvecV (i : Fin n) : vecKet (V i) = (v₀ i : LocalH d ⊗[ℂ] LocalH d) :=
    (vecKetEquiv d).apply_symm_apply _
  have hψ_eq : TensorProduct.mapIncl ℋ ℋ ψ₀ =
      ∑ i : Fin n, (s i : ℂ) • (vecKet (V i) ⊗ₜ[ℂ] vecKet (V i)) := by
    rw [hψ₀_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
      ← hvecV i]
  rw [hψ_eq, map_sum, sum_inner]
  simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_flip24_vecKet_tmul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.re_ofReal_mul]
  clear hn hψ₀_eq hvecV hψ_eq
  interval_cases n
  · simp
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hdiag : (((V 0)ᴴ * V 0 * (V 0)ᴴ * V 0).trace).re = Matrix.schattenNorm 4 (V 0) ^ 4 := by
      rw [schattenNorm_four_pow_four_eq_re_trace, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hdiag]
    exact mul_nonneg (mul_self_nonneg (s 0)) (pow_nonneg (Matrix.schattenNorm_nonneg 4 (V 0)) 4)
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (((V 0)ᴴ * V 0 * (V 0)ᴴ * V 0).trace).re = Matrix.schattenNorm 4 (V 0) ^ 4 := by
      rw [schattenNorm_four_pow_four_eq_re_trace, Matrix.mul_assoc, Matrix.mul_assoc]
    have h11 : (((V 1)ᴴ * V 1 * (V 1)ᴴ * V 1).trace).re = Matrix.schattenNorm 4 (V 1) ^ 4 := by
      rw [schattenNorm_four_pow_four_eq_re_trace, Matrix.mul_assoc, Matrix.mul_assoc]
    have hm01 := mul_le_mul_of_nonneg_left
      (neg_re_trace_alternating_le_schattenNorm_four (V 0) (V 1))
      (mul_nonneg (hs_nonneg 0) (hs_nonneg 1))
    have hm10 := mul_le_mul_of_nonneg_left
      (neg_re_trace_alternating_le_schattenNorm_four (V 1) (V 0))
      (mul_nonneg (hs_nonneg 1) (hs_nonneg 0))
    rw [h00, h11]
    nlinarith [sq_nonneg
      (s 0 * Matrix.schattenNorm 4 (V 0) ^ 2 - s 1 * Matrix.schattenNorm 4 (V 1) ^ 2)]

/-! ### 4. General Bipartite Schmidt Decomposition and Johnston–Kribs Overlap Bound -/

/-- Matrix of bipartite coordinates $M_{ij} = \langle b_E(i) \otimes b_F(j), \varphi \rangle$ of
$\varphi \in E \otimes F$ with respect to finite orthonormal bases $b_E$ of $E$ and $b_F$ of $F$. -/
noncomputable def bipartiteCoeffMatrix {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bE : OrthonormalBasis ι ℂ E) (bF : OrthonormalBasis κ ℂ F) (φ : E ⊗[ℂ] F) : Matrix ι κ ℂ :=
  Matrix.of fun i j ↦ ⟪bE i ⊗ₜ[ℂ] bF j, φ⟫_ℂ
theorem bipartiteCoeffMatrix_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bE : OrthonormalBasis ι ℂ E) (bF : OrthonormalBasis κ ℂ F) (φ : E ⊗[ℂ] F) :
    bipartiteCoeffMatrix bE bF φ = Matrix.of fun i j ↦ ⟪bE i ⊗ₜ[ℂ] bF j, φ⟫_ℂ := rfl
@[simp, grind =] theorem bipartiteCoeffMatrix_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (bE : OrthonormalBasis ι ℂ E)
    (bF : OrthonormalBasis κ ℂ F) (φ : E ⊗[ℂ] F) (i : ι) (j : κ) :
    bipartiteCoeffMatrix bE bF φ i j = ⟪bE i ⊗ₜ[ℂ] bF j, φ⟫_ℂ := rfl

private def conjVec {α : Type*} (z : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (star z.ofLp)
@[simp] private lemma conjVec_apply {α : Type*} (z : EuclideanSpace ℂ α) (a : α) :
    conjVec z a = star (z a) := rfl
@[simp] private lemma conjVec_ofLp {α : Type*} (z : EuclideanSpace ℂ α) (a : α) :
    (conjVec z).ofLp a = star (z.ofLp a) := rfl
@[simp] private lemma conjVec_add {α : Type*} (x y : EuclideanSpace ℂ α) :
    conjVec (x + y) = conjVec x + conjVec y := by ext a; simp [PiLp.add_apply]
@[simp] private lemma conjVec_smul {α : Type*} (c : ℂ) (x : EuclideanSpace ℂ α) :
    conjVec (c • x) = star c • conjVec x := by ext a; simp [PiLp.smul_apply]
@[simp] private lemma conjVec_conjVec {α : Type*} (z : EuclideanSpace ℂ α) :
    conjVec (conjVec z) = z := by ext a; simp
private lemma norm_conjVec {α : Type*} [Fintype α] (z : EuclideanSpace ℂ α) :
    ‖conjVec z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma inner_toEuclideanLin_bipartiteCoeffMatrix {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (bE : OrthonormalBasis ι ℂ E) (bF : OrthonormalBasis κ ℂ F) (φ : E ⊗[ℂ] F)
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    ⟪x, (bipartiteCoeffMatrix bE bF φ).toEuclideanLin y⟫_ℂ =
      ⟪bE.repr.symm x ⊗ₜ[ℂ] bF.repr.symm (conjVec y), φ⟫_ℂ := by
  have hx : bE.repr.symm x = ∑ i : ι, x i • bE i := by
    simpa using (bE.sum_repr (bE.repr.symm x)).symm
  have hy : bF.repr.symm (conjVec y) = ∑ j : κ, star (y j) • bF j := by
    simpa using (bF.sum_repr (bF.repr.symm (conjVec y))).symm
  rw [hx, hy, PiLp.inner_apply, TensorProduct.sum_tmul, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, sum_inner]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    bipartiteCoeffMatrix_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    inner_smul_left, inner_smul_left]
  simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

private noncomputable def conjTransposeBasisEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (bF₁ : OrthonormalBasis κ₁ ℂ F) (bF₂ : OrthonormalBasis κ₂ ℂ F) :
    EuclideanSpace ℂ κ₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ₁ where
  toFun y := conjVec (bF₁.repr (bF₂.repr.symm (conjVec y)))
  invFun x := conjVec (bF₂.repr (bF₁.repr.symm (conjVec x)))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp
  norm_map' y := by
    change ‖conjVec _‖ = ‖y‖
    rw [norm_conjVec, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_conjVec]

/-- The $i$-th decreasing Schmidt coefficient of $\varphi \in E \otimes F$, defined as the $i$-th
singular value of its bipartite coefficient matrix. -/
noncomputable def schmidtCoeff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (φ : E ⊗[ℂ] F) (i : ℕ) : ℝ :=
  (bipartiteCoeffMatrix (stdOrthonormalBasis ℂ E) (stdOrthonormalBasis ℂ F)
    φ).toEuclideanLin.singularValues i
theorem schmidtCoeff_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (φ : E ⊗[ℂ] F) (i : ℕ) :
    schmidtCoeff φ i =
      (bipartiteCoeffMatrix (stdOrthonormalBasis ℂ E) (stdOrthonormalBasis ℂ F)
        φ).toEuclideanLin.singularValues i := rfl

/-- Basis-independence of Schmidt coefficients: the singular values of
`bipartiteCoeffMatrix bE bF φ` coincide with `schmidtCoeff φ` for any finite orthonormal bases
`bE` of `E` and `bF` of `F`. -/
theorem singularValues_bipartiteCoeffMatrix_eq_schmidtCoeff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (bE : OrthonormalBasis ι ℂ E) (bF : OrthonormalBasis κ ℂ F)
    (φ : E ⊗[ℂ] F) (i : ℕ) :
    (bipartiteCoeffMatrix bE bF φ).toEuclideanLin.singularValues i = schmidtCoeff φ i := by
  classical
  let bE₀ := stdOrthonormalBasis ℂ E; let bF₀ := stdOrthonormalBasis ℂ F
  let UE : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    bE₀.repr.symm.trans bE.repr
  let WF : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ F)) :=
    conjTransposeBasisEquiv bF₀ bF
  have hrel : (bipartiteCoeffMatrix bE bF φ).toEuclideanLin =
      (UE : _ →ₗ[ℂ] _) ∘ₗ (bipartiteCoeffMatrix bE₀ bF₀ φ).toEuclideanLin ∘ₗ (WF : _ →ₗ[ℂ] _) := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      inner_toEuclideanLin_bipartiteCoeffMatrix bE bF φ x y]
    change ⟪bE.repr.symm x ⊗ₜ[ℂ] bF.repr.symm (conjVec y), φ⟫_ℂ =
      ⟪x, UE ((bipartiteCoeffMatrix bE₀ bF₀ φ).toEuclideanLin (WF y))⟫_ℂ
    have hUE_adj : ⟪x, UE ((bipartiteCoeffMatrix bE₀ bF₀ φ).toEuclideanLin (WF y))⟫_ℂ =
        ⟪UE.symm x, (bipartiteCoeffMatrix bE₀ bF₀ φ).toEuclideanLin (WF y)⟫_ℂ := by
      conv_lhs => rw [← UE.apply_symm_apply x]
      exact UE.inner_map_map _ _
    rw [hUE_adj, inner_toEuclideanLin_bipartiteCoeffMatrix bE₀ bF₀ φ (UE.symm x) (WF y)]
    have hx_eq : bE₀.repr.symm (UE.symm x) = bE.repr.symm x := by simp [UE]
    have hy_eq : bF₀.repr.symm (conjVec (WF y)) = bF.repr.symm (conjVec y) := by
      change bF₀.repr.symm (conjVec (conjVec (bF₀.repr (bF.repr.symm (conjVec y))))) = _
      rw [conjVec_conjVec, LinearIsometryEquiv.symm_apply_apply]
    rw [hx_eq, hy_eq]
  rw [hrel, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv, schmidtCoeff_def]

theorem schmidtCoeff_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (φ : E ⊗[ℂ] F) (i : ℕ) : 0 ≤ schmidtCoeff φ i :=
  LinearMap.singularValues_nonneg _ i
theorem schmidtCoeff_antitone {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (φ : E ⊗[ℂ] F) : Antitone (schmidtCoeff φ) :=
  LinearMap.singularValues_antitone _
theorem schmidtCoeff_of_min_finrank_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (φ : E ⊗[ℂ] F) {i : ℕ}
    (hi : min (Module.finrank ℂ E) (Module.finrank ℂ F) ≤ i) :
    schmidtCoeff φ i = 0 := by
  rw [schmidtCoeff_def]
  rcases min_cases (Module.finrank ℂ E) (Module.finrank ℂ F) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hi
    exact LinearMap.singularValues_of_finrank_le_right _
      (by simpa [finrank_euclideanSpace] using hi)
  · rw [hmin] at hi
    exact LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace] using hi)

/-- Uniqueness of sorted Schmidt coefficients: if $\varphi = \sum_{i < n} s_i (v_i \otimes w_i)$
for orthonormal bases $v$ of $E$ and $w$ of $F$ with $s \ge 0$ antitone, then
$\mathrm{schmidtCoeff}\,\varphi\,i = s_i$. -/
theorem schmidtCoeff_eq_of_orthonormalBasis_sum {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℂ E) (w : OrthonormalBasis (Fin n) ℂ F)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hanti : Antitone s) {φ : E ⊗[ℂ] F}
    (hφ : φ = ∑ i : Fin n, (s i : ℂ) • (v i ⊗ₜ[ℂ] w i)) (i : Fin n) :
    schmidtCoeff φ i = s i := by
  rw [← singularValues_bipartiteCoeffMatrix_eq_schmidtCoeff v w φ i]
  have hmat : bipartiteCoeffMatrix v w φ = Matrix.diagonal (fun k : Fin n ↦ (s k : ℂ)) := by
    ext r c; rw [bipartiteCoeffMatrix_apply, hφ, inner_sum]
    simp_rw [inner_smul_right, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp v.orthonormal, orthonormal_iff_ite.mp w.orthonormal]
    by_cases hrc : r = c
    · subst hrc; rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr.symm]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hrc]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hrk : r = k
      · subst hrk; simp [Ne.symm hrc]
      · simp [hrk]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (bipartiteCoeffMatrix v w φ) s hs hanti 1 1 (by simp [hmat]) i

private lemma exists_orthonormalBasis_extending_prefix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {m p : ℕ} (hm : Module.finrank ℂ E = m)
    (hpm : p ≤ m) {u₀ : Fin p → E} (hu₀ : Orthonormal ℂ u₀) :
    ∃ v : OrthonormalBasis (Fin m) ℂ E, ∀ k : Fin p, v (Fin.castLE hpm k) = u₀ k := by
  let s : Set (Fin m) := {i : Fin m | (i : ℕ) < p}
  let f : Fin m → E := fun i ↦ if hi : (i : ℕ) < p then u₀ ⟨i, hi⟩ else 0
  have hdom : s.domRestrict f = u₀ ∘ fun i : s ↦ ⟨i.1.1, i.2⟩ := by
    ext i; dsimp only [Set.domRestrict, Function.comp_apply, f]
    split_ifs with hi
    · rfl
    · exact absurd i.2 hi
  have horth : Orthonormal ℂ (s.domRestrict f) := by
    rw [hdom]; exact hu₀.comp _ fun _ _ hab ↦ by simpa [Subtype.ext_iff, Fin.ext_iff] using hab
  obtain ⟨v, hv⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  refine ⟨v, fun k ↦ ?_⟩
  rw [hv (Fin.castLE hpm k) k.2]; dsimp only [f, Fin.val_castLE]
  split_ifs with hi
  · rfl
  · exact absurd k.2 hi

/-- General bipartite Schmidt decomposition: for any $\varphi \in E \otimes F$ with
$\dim E = m$ and $\dim F = n$, there exist orthonormal bases $v$ of $E$ and $w$ of $F$ such that
$\varphi = \sum_{i < \min(m, n)} \mathrm{schmidtCoeff}(\varphi, i)\, (v_i \otimes w_i)$. -/
theorem exists_orthonormal_schmidt_decomposition {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {m n : ℕ}
    (hm : Module.finrank ℂ E = m) (hn : Module.finrank ℂ F = n) (φ : E ⊗[ℂ] F) :
    ∃ (v : OrthonormalBasis (Fin m) ℂ E) (w : OrthonormalBasis (Fin n) ℂ F),
      φ = ∑ i : Fin (min m n), (schmidtCoeff φ i : ℂ) •
        (v (Fin.castLE (Nat.min_le_left m n) i) ⊗ₜ[ℂ]
          w (Fin.castLE (Nat.min_le_right m n) i)) := by
  let bE : OrthonormalBasis (Fin m) ℂ E := (stdOrthonormalBasis ℂ E).reindex (finCongr hm)
  let bF : OrthonormalBasis (Fin n) ℂ F := (stdOrthonormalBasis ℂ F).reindex (finCongr hn)
  let M : Matrix (Fin m) (Fin n) ℂ := bipartiteCoeffMatrix bE bF φ
  let T : LocalH n →ₗ[ℂ] LocalH m := M.toEuclideanLin
  obtain ⟨v₀, w₀, hv₀, hw₀, hT_eq⟩ := T.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hq : min m n = min (Module.finrank ℂ (LocalH n)) (Module.finrank ℂ (LocalH m)) := by
    simp [finrank_euclideanSpace, Nat.min_comm]
  let eq_idx : Fin (min m n) ≃
      Fin (min (Module.finrank ℂ (LocalH n)) (Module.finrank ℂ (LocalH m))) := finCongr hq
  let u₀ : Fin (min m n) → E := fun k ↦ bE.repr.symm (w₀ (eq_idx k))
  let z₀_lp : Fin (min m n) → LocalH n := fun k ↦ conjVec (v₀ (eq_idx k))
  let z₀ : Fin (min m n) → F := fun k ↦ bF.repr.symm (z₀_lp k)
  have hu₀_orth : Orthonormal ℂ u₀ :=
    (hw₀.comp eq_idx eq_idx.injective).comp_linearIsometryEquiv bE.repr.symm
  have hz₀_lp_orth : Orthonormal ℂ z₀_lp := by
    rw [orthonormal_iff_ite]; intro i j
    have hvij := orthonormal_iff_ite.mp hv₀ (eq_idx i) (eq_idx j)
    have hconj : ⟪z₀_lp i, z₀_lp j⟫_ℂ = star ⟪v₀ (eq_idx i), v₀ (eq_idx j)⟫_ℂ := by
      simp only [z₀_lp, PiLp.inner_apply, conjVec_apply, RCLike.inner_apply, RCLike.star_def,
        star_sum, star_mul']
    simp only [hconj, hvij, eq_idx.injective.eq_iff]; split_ifs <;> simp
  have hz₀_orth : Orthonormal ℂ z₀ := hz₀_lp_orth.comp_linearIsometryEquiv bF.repr.symm
  obtain ⟨v, hv⟩ := exists_orthonormalBasis_extending_prefix hm (Nat.min_le_left m n) hu₀_orth
  obtain ⟨w, hw⟩ := exists_orthonormalBasis_extending_prefix hn (Nat.min_le_right m n) hz₀_orth
  refine ⟨v, w, ?_⟩
  apply (bE.tensorProduct bF).repr.injective; ext ⟨r, c⟩
  simp only [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.tensorProduct_apply]
  have hlhs : ⟪bE r ⊗ₜ[ℂ] bF c, φ⟫_ℂ = ⟪basisKet r, T (basisKet c)⟫_ℂ := by
    rw [inner_basisKet_left]
    simp [T, M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, basisKet_apply]
  rw [hlhs, hT_eq, inner_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, TensorProduct.inner_tmul]
  rw [← eq_idx.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsing : T.singularValues (eq_idx k) = schmidtCoeff φ k := by
    simpa [T, M, eq_idx] using singularValues_bipartiteCoeffMatrix_eq_schmidtCoeff bE bF φ k
  rw [hsing, hv k, hw k]
  have hbE_repr : bE.repr (bE r) = basisKet r := by
    ext i; rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp bE.orthonormal,
      basisKet_apply, eq_comm]
  have hbF_repr : bF.repr (bF c) = basisKet c := by
    ext j; rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp bF.orthonormal,
      basisKet_apply, eq_comm]
  have h1 : ⟪bE r, u₀ k⟫_ℂ = ⟪basisKet r, w₀ (eq_idx k)⟫_ℂ := by
    rw [← bE.repr.inner_map_map (bE r) (u₀ k), hbE_repr]; simp [u₀]
  have h2 : ⟪bF c, z₀ k⟫_ℂ = ⟪v₀ (eq_idx k), basisKet c⟫_ℂ := by
    rw [← bF.repr.inner_map_map (bF c) (z₀ k), hbF_repr]
    simp only [z₀, LinearIsometryEquiv.apply_symm_apply, inner_basisKet_left, z₀_lp, conjVec_apply]
    rw [← inner_conj_symm, inner_basisKet_left]; rfl
  rw [h1, h2]; ac_rfl

/-- If $\eta \in E \otimes F$ has Schmidt rank at most $r$, then all Schmidt coefficients of index
$i \ge r$ vanish. -/
theorem schmidtCoeff_eq_zero_of_hasSchmidtRankAtMost {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {r : ℕ} {η : E ⊗[ℂ] F}
    (hsr : HasSchmidtRankAtMost r η) {i : ℕ} (hi : r ≤ i) :
    schmidtCoeff η i = 0 := by
  classical
  rcases hsr with ⟨a, b, rfl⟩
  let bE := stdOrthonormalBasis ℂ E
  let bF := stdOrthonormalBasis ℂ F
  let T := (bipartiteCoeffMatrix bE bF (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)).toEuclideanLin
  rw [schmidtCoeff_def, T.singularValues_eq_zero_iff_le_finrank_range]
  let S : Finset (EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) :=
    Finset.univ.image fun k : Fin r ↦ bE.repr (a k)
  have hrange : LinearMap.range T ≤ Submodule.span ℂ (↑S : Set _) := by
    rintro _ ⟨y, rfl⟩
    have hTy : T y = ∑ k : Fin r,
        (∑ j : Fin (Module.finrank ℂ F), ⟪bF j, b k⟫_ℂ * y j) • bE.repr (a k) := by
      ext p; rw [piLp_sum_apply]
      simp only [T, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        bipartiteCoeffMatrix_apply, inner_sum, TensorProduct.inner_tmul, Finset.sum_mul,
        PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hTy]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact (Submodule.finrank_mono hrange).trans
    ((finrank_span_finset_le_card S).trans (Finset.card_image_le.trans (by simp [hi])))

private lemma orthonormal_tmul_pair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {ι : Type*}
    {u : ι → E} {w : ι → F} (hu : Orthonormal ℂ u) (hw : Orthonormal ℂ w) :
    Orthonormal ℂ (fun i : ι ↦ u i ⊗ₜ[ℂ] w i) := by
  classical
  rw [orthonormal_iff_ite]; intro i j
  rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp hu i j, orthonormal_iff_ite.mp hw i j]
  split_ifs <;> simp

private lemma norm_sq_sum_real_smul_orthonormal {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {ι : Type*} (s : Finset ι) {e : ι → G}
    (he : Orthonormal ℂ e) (c : ι → ℝ) :
    ‖∑ i ∈ s, (c i : ℂ) • e i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    orthonormal_iff_ite.mp he]
  have hsum : ∑ i ∈ s, ∑ j ∈ s,
      (c i : ℂ) * ((c j : ℂ) * if i = j then 1 else 0) =
      ∑ i ∈ s, ((c i ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [hji.symm]
    · intro his; exact False.elim (his hi)
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

/-- **Johnston–Kribs bounded-Schmidt-rank overlap bound**: for any $\varphi, \eta \in E \otimes F$
with $\|\eta\| = 1$ and $\mathrm{SR}(\eta) \le r$,
$|\langle \eta, \varphi \rangle|^2 \le \sum_{i < r} \mathrm{schmidtCoeff}(\varphi, i)^2$. -/
theorem norm_inner_sq_le_sum_sq_schmidt_of_hasSchmidtRankAtMost {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (r : ℕ) (φ : E ⊗[ℂ] F) {η : E ⊗[ℂ] F} (hη : ‖η‖ = 1) (hsr : HasSchmidtRankAtMost r η) :
    ‖⟪η, φ⟫_ℂ‖ ^ 2 ≤ ∑ i : Fin r, (schmidtCoeff φ i) ^ 2 := by
  set c : ℂ := ⟪η, φ⟫_ℂ
  by_cases hc0 : c = 0
  · rw [hc0, norm_zero, sq, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set m := Module.finrank ℂ E; set n := Module.finrank ℂ F; set p := min m n
  obtain ⟨vη, wη, hη_eq⟩ := exists_orthonormal_schmidt_decomposition
    (rfl : Module.finrank ℂ E = m) (rfl : Module.finrank ℂ F = n) η
  set k := min r p
  have hkp : k ≤ p := Nat.min_le_right r p
  have hkr : k ≤ r := Nat.min_le_left r p
  have hkm : k ≤ m := hkp.trans (Nat.min_le_left m n)
  have hkn : k ≤ n := hkp.trans (Nat.min_le_right m n)
  let u : Fin k → E := fun i ↦ vη (Fin.castLE hkm i)
  let z : Fin k → F := fun i ↦ wη (Fin.castLE hkn i)
  have hη_trunc : η = ∑ i : Fin k, (schmidtCoeff η i : ℂ) • (u i ⊗ₜ[ℂ] z i) := by
    conv_lhs => rw [hη_eq]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hkp
    let eq_p : Fin p ≃ Fin (k + q) := finCongr hq
    rw [← eq_p.symm.sum_comp, Fin.sum_univ_add]
    have htail : ∑ j : Fin q,
        (schmidtCoeff η (eq_p.symm (Fin.natAdd k j)) : ℂ) •
          (vη (Fin.castLE (Nat.min_le_left m n) (eq_p.symm (Fin.natAdd k j))) ⊗ₜ[ℂ]
            wη (Fin.castLE (Nat.min_le_right m n) (eq_p.symm (Fin.natAdd k j)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hge : r ≤ (eq_p.symm (Fin.natAdd k j) : ℕ) := by
        have : k + (j : ℕ) < p := by omega
        have hk_eq : k = r := by omega
        simp [eq_p, hk_eq]
      rw [schmidtCoeff_eq_zero_of_hasSchmidtRankAtMost hsr hge, Complex.ofReal_zero, zero_smul]
    rw [htail, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (eq_p.symm (Fin.castAdd q i) : ℕ) = (i : ℕ) := by simp [eq_p]
    rw [hval, show Fin.castLE (Nat.min_le_left m n) (eq_p.symm (Fin.castAdd q i)) =
      Fin.castLE hkm i from Fin.ext hval,
      show Fin.castLE (Nat.min_le_right m n) (eq_p.symm (Fin.castAdd q i)) =
      Fin.castLE hkn i from Fin.ext hval]
  have hu_orth : Orthonormal ℂ u := vη.orthonormal.comp _ (Fin.castLE_injective hkm)
  have hz_orth : Orthonormal ℂ z := wη.orthonormal.comp _ (Fin.castLE_injective hkn)
  have hsum_τ_sq : ∑ i : Fin k, (schmidtCoeff η i) ^ 2 = 1 := by
    have h1 := norm_sq_sum_real_smul_orthonormal Finset.univ (orthonormal_tmul_pair hu_orth hz_orth)
      (fun i : Fin k ↦ schmidtCoeff η i)
    rw [← hη_trunc, hη, one_pow] at h1; exact h1.symm
  let A : LocalH n →ₗ[ℂ] LocalH m := (bipartiteCoeffMatrix vη wη φ).toEuclideanLin
  let e_m : Fin k → LocalH m := fun i ↦ basisKet (Fin.castLE hkm i)
  let e_n : Fin k → LocalH n := fun i ↦ basisKet (Fin.castLE hkn i)
  have he_m : Orthonormal ℂ e_m := (orthonormal_basisKet m).comp _ (Fin.castLE_injective hkm)
  have he_n : Orthonormal ℂ e_n := (orthonormal_basisKet n).comp _ (Fin.castLE_injective hkn)
  have hpair (i : Fin k) : ⟪u i ⊗ₜ[ℂ] z i, φ⟫_ℂ = ⟪e_m i, A (e_n i)⟫_ℂ := by
    rw [show e_m i = basisKet (Fin.castLE hkm i) from rfl, inner_basisKet_left]
    simp [A, e_n, u, z, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, basisKet_apply]
  have hinner_eq : c = ∑ i : Fin k, (schmidtCoeff η i : ℂ) * ⟪e_m i, A (e_n i)⟫_ℂ := by
    change ⟪η, φ⟫_ℂ = _; conv_lhs => rw [hη_trunc]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, Complex.conj_ofReal, hpair i]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let θ : ℂ := star c / (‖c‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by simp [θ, div_self hc_pos.ne']
  have hθc : (θ * c).re = ‖c‖ := by
    have hsc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcC : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hmul : θ * c = (‖c‖ : ℂ) := by
      rw [show θ = star c / (‖c‖ : ℂ) from rfl, div_mul_eq_mul_div, hsc]
      push_cast; rw [sq, mul_div_cancel_right₀ _ hcC]
    rw [hmul, Complex.ofReal_re]
  have hre_sum : ‖c‖ = ∑ i : Fin k, schmidtCoeff η i * (⟪e_m i, (θ • A) (e_n i)⟫_ℂ).re := by
    rw [← hθc, hinner_eq, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right,
      show θ * ((schmidtCoeff η i : ℂ) * ⟪e_m i, A (e_n i)⟫_ℂ) =
        (schmidtCoeff η i : ℂ) * (θ * ⟪e_m i, A (e_n i)⟫_ℂ) by ring, Complex.re_ofReal_mul]
  have hky := LinearMap.sum_antitone_mul_re_inner_le_sum_mul_singularValues (θ • A) e_m e_n
    he_m he_n (w := schmidtCoeff η)
    (fun i _ ↦ schmidtCoeff_antitone η (Nat.le_succ i)) (schmidtCoeff_nonneg η (k - 1))
  have hsing_θ (i : Fin k) : (θ • A).singularValues i = schmidtCoeff φ i := by
    rw [LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, hθ_norm, one_mul]
    exact singularValues_bipartiteCoeffMatrix_eq_schmidtCoeff vη wη φ i
  have hnorm_le : ‖c‖ ≤ ∑ i : Fin k, schmidtCoeff η i * schmidtCoeff φ i := by
    rw [hre_sum]; exact hky.trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hsing_θ i])
  calc ‖c‖ ^ 2
      ≤ (∑ i : Fin k, schmidtCoeff η i * schmidtCoeff φ i) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg c) hnorm_le 2
    _ ≤ (∑ i : Fin k, (schmidtCoeff η i) ^ 2) * (∑ i : Fin k, (schmidtCoeff φ i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = ∑ i : Fin k, (schmidtCoeff φ i) ^ 2 := by rw [hsum_τ_sq, one_mul]
    _ ≤ ∑ i : Fin r, (schmidtCoeff φ i) ^ 2 := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hkr
        let eq_r : Fin r ≃ Fin (k + q) := finCongr hq
        rw [← eq_r.symm.sum_comp, Fin.sum_univ_add]
        have hhead : ∑ i : Fin k, (schmidtCoeff φ (eq_r.symm (Fin.castAdd q i))) ^ 2 =
            ∑ i : Fin k, (schmidtCoeff φ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [eq_r]
        rw [hhead]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 5. Exact $S(2)$-Norm of $\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}$ and
Maximizer Witness -/

/-- **Main symmetric–antisymmetric $S(2)$-norm inequality**: for every $d : \mathbb{N}$ and every
unit vector $\psi \in (\mathbb{C}^d)^{\otimes 2} \otimes (\mathbb{C}^d)^{\otimes 2}$ of Schmidt
rank at most $2$,
$\mathrm{Re}\langle \psi, (\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi \rangle
\le \frac{1}{2}$. -/
theorem re_inner_projA13_A24_le_half_of_hasSchmidtRankAtMost_two {d : ℕ} {ψ : TwoCopyH d}
    (hnorm : ‖ψ‖ = 1) (hsr : HasSchmidtRankAtMost 2 ψ) :
    (⟪ψ, projA13_A24 d ψ⟫_ℂ).re ≤ 1 / 2 := by
  classical
  set φ := projA13_A24 d ψ
  rw [← norm_projA13_A24_sq_eq_re_inner]
  by_cases hφ0 : φ = 0
  · simp [φ, hφ0]
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  let φ' : TwoCopyH d := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hφ'_norm : ‖φ'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hφ_pos.ne']
  have hφ'_proj : projA13_A24 d φ' = φ' := by simp only [φ', φ, map_smul, projA13_A24_apply_self]
  have hφ'_symm : φ' ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d) :=
    hφ'_proj ▸ projA13_A24_mem_symmSubspace φ'
  have hinner_ψφ : ⟪ψ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪ψ, projA13_A24 d ψ⟫_ℂ
        = ⟪projA13_A24 d ψ, projA13_A24 d ψ⟫_ℂ := by
          rw [isSymmetric_projA13_A24 d ψ (projA13_A24 d ψ), projA13_A24_apply_self]
      _ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [φ, Complex.ofReal_pow]
  have hnorm_φ_eq : ‖φ‖ ^ 2 = ‖⟪ψ, φ'⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪ψ, φ'⟫_ℂ = (‖φ‖ : ℂ) := by
      rw [show φ' = ((‖φ‖⁻¹ : ℝ) : ℂ) • φ from rfl, inner_smul_right, hinner_ψφ,
        ← Complex.ofReal_mul, sq, inv_mul_cancel_left₀ hφ_pos.ne']
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le]
  have hjk := norm_inner_sq_le_sum_sq_schmidt_of_hasSchmidtRankAtMost 2 φ' hnorm hsr
  have hfinrank : Module.finrank ℂ (LocalH d ⊗[ℂ] LocalH d) = d * d := by
    simp [Module.finrank_tensorProduct, finrank_euclideanSpace]
  obtain ⟨s, v, hs_nonneg, hs_anti, hφ'_eq⟩ :=
    exists_orthonormal_schmidt_of_mem_symmSubspace hfinrank hφ'_symm
  have hsc (i : Fin (d * d)) : schmidtCoeff φ' i = s i :=
    schmidtCoeff_eq_of_orthonormalBasis_sum v v hs_nonneg hs_anti hφ'_eq i
  let S : Finset (Fin (d * d)) := Finset.univ.filter fun i : Fin (d * d) ↦ (i : ℕ) < 2
  have hS_card : S.card ≤ 2 := by
    have hinj : Function.Injective (fun i : S ↦ (⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩ : Fin 2)) :=
      fun _ _ hab ↦ Subtype.ext (Fin.ext (Fin.mk.inj hab))
    simpa using Fintype.card_le_of_injective _ hinj
  let imgS : Finset (LocalH d ⊗[ℂ] LocalH d) := S.image v
  let ℋ : Submodule ℂ (LocalH d ⊗[ℂ] LocalH d) := Submodule.span ℂ (↑imgS : Set _)
  have hℋ_dim : Module.finrank ℂ ℋ ≤ 2 :=
    (finrank_span_finset_le_card imgS).trans (Finset.card_image_le.trans hS_card)
  let ψ_φ : TwoCopyH d := ∑ i ∈ S, (s i : ℂ) • (v i ⊗ₜ[ℂ] v i)
  have hψ_φ_mem : ψ_φ ∈ subspaceSymm ℋ := by
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (tmul_self_mem_subspaceSymm ?_)
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi))
  have hψ_φ_norm_sq : ‖ψ_φ‖ ^ 2 = ∑ i ∈ S, (s i) ^ 2 :=
    norm_sq_sum_real_smul_orthonormal S (orthonormal_tmul_pair v.orthonormal v.orthonormal) s
  have hre_ψφ : (⟪ψ_φ, φ'⟫_ℂ).re = ∑ i ∈ S, (s i) ^ 2 := by
    have hinner : ⟪ψ_φ, φ'⟫_ℂ = ∑ i ∈ S, ((s i ^ 2 : ℝ) : ℂ) := by
      rw [show ψ_φ = ∑ i ∈ S, (s i : ℂ) • (v i ⊗ₜ[ℂ] v i) from rfl, hφ'_eq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp v.orthonormal]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [hji.symm]
      · simp
    rw [hinner, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  set X : ℝ := ∑ i ∈ S, (s i) ^ 2
  have hX_sq : X ^ 2 ≤ (1 / 2 : ℝ) * X := by
    have hsym_proj : ⟪ψ_φ, φ'⟫_ℂ = ⟪projA13_A24 d ψ_φ, φ'⟫_ℂ := by
      conv_lhs => rw [← hφ'_proj]
      exact (isSymmetric_projA13_A24 d ψ_φ φ').symm
    calc X ^ 2
        = ((⟪projA13_A24 d ψ_φ, φ'⟫_ℂ).re) ^ 2 := by rw [← hsym_proj, hre_ψφ]
      _ ≤ ‖⟪projA13_A24 d ψ_φ, φ'⟫_ℂ‖ ^ 2 := by
          rw [← sq_abs ((⟪projA13_A24 d ψ_φ, φ'⟫_ℂ).re)]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ (‖projA13_A24 d ψ_φ‖ * ‖φ'‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖projA13_A24 d ψ_φ‖ ^ 2 := by rw [hφ'_norm, mul_one]
      _ ≤ (1 / 2 : ℝ) * ‖ψ_φ‖ ^ 2 :=
          norm_projA13_A24_sq_le_half_of_mem_subspaceSymm hℋ_dim hψ_φ_mem
      _ = (1 / 2 : ℝ) * X := by rw [hψ_φ_norm_sq]
  have hX_le : X ≤ 1 / 2 := by nlinarith
  have hsum2_eq_X : ∑ k : Fin 2, (schmidtCoeff φ' k) ^ 2 = X := by
    rw [Fin.sum_univ_two]
    by_cases hd0 : d = 0
    · subst hd0
      have h0 := schmidtCoeff_of_min_finrank_le φ' (i := 0) (by simp [hfinrank])
      have h1 := schmidtCoeff_of_min_finrank_le φ' (i := 1) (by simp [hfinrank])
      have hS0 : S = ∅ := by ext i; exact Fin.elim0 i
      simp [X, hS0, h0, h1]
    · by_cases hd1 : d = 1
      · subst hd1
        have h0 : schmidtCoeff φ' 0 = s ⟨0, by omega⟩ := hsc ⟨0, by omega⟩
        have h1 := schmidtCoeff_of_min_finrank_le φ' (i := 1) (by simp [hfinrank])
        have hS1 : S = {⟨0, by omega⟩} := by ext i; fin_cases i; simp [S]
        simp [X, hS1, h0, h1]
      · have hd2 : 2 ≤ d := by omega
        have hdd4 : 4 ≤ d * d := Nat.mul_le_mul hd2 hd2
        let i0 : Fin (d * d) := ⟨0, by omega⟩
        let i1 : Fin (d * d) := ⟨1, by omega⟩
        have hS2 : S = {i0, i1} := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
        rw [show X = ∑ i ∈ S, (s i) ^ 2 from rfl, hS2,
          Finset.sum_pair (by simp [i0, i1] : i0 ≠ i1)]
        simp [hsc i0, hsc i1, i0, i1]
  rw [hnorm_φ_eq]; exact hjk.trans (hsum2_eq_X.trans_le hX_le)

/-- Optimal Schmidt-rank-$2$ unit witness
$|\psi_0\rangle = \frac{1}{\sqrt{2}}(|00\rangle \otimes |11\rangle + |11\rangle \otimes |00\rangle)$
attaining
$\langle \psi_0, (\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi_0 \rangle
= \frac{1}{2}$ for $d \ge 2$. -/
noncomputable def psi0Witness {d : ℕ} (hd : 2 ≤ d) : TwoCopyH d :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    ((basisKet ⟨0, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨0, by omega⟩) ⊗ₜ[ℂ]
        (basisKet ⟨1, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨1, by omega⟩) +
      (basisKet ⟨1, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨1, by omega⟩) ⊗ₜ[ℂ]
        (basisKet ⟨0, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨0, by omega⟩))
theorem psi0Witness_def {d : ℕ} (hd : 2 ≤ d) :
    psi0Witness hd = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      ((basisKet ⟨0, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨0, by omega⟩) ⊗ₜ[ℂ]
          (basisKet ⟨1, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨1, by omega⟩) +
        (basisKet ⟨1, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨1, by omega⟩) ⊗ₜ[ℂ]
          (basisKet ⟨0, by omega⟩ ⊗ₜ[ℂ] basisKet ⟨0, by omega⟩)) := rfl
theorem norm_psi0Witness {d : ℕ} (hd : 2 ≤ d) : ‖psi0Witness hd‖ = 1 := by
  let e0 : LocalH d := basisKet ⟨0, by omega⟩; let e1 : LocalH d := basisKet ⟨1, by omega⟩
  let u : TwoCopyH d := (e0 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] (e1 ⊗ₜ[ℂ] e1) + (e1 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] e0)
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℂ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, h01]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, h01.symm]
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [u, inner_add_left, inner_add_right, TensorProduct.inner_tmul, he00, he11, he01, he10]
    norm_num
  have hu_norm : ‖u‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u), hu_sq]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hu_norm,
    inv_mul_cancel₀ hsqrt_pos.ne']
theorem hasSchmidtRankAtMost_two_psi0Witness {d : ℕ} (hd : 2 ≤ d) :
    HasSchmidtRankAtMost 2 (psi0Witness hd) :=
  HasSchmidtRankAtMost.smul _ (hasSchmidtRankAtMost_two_add_tmul _ _ _ _)
theorem re_inner_projA13_A24_psi0Witness {d : ℕ} (hd : 2 ≤ d) :
    (⟪psi0Witness hd, projA13_A24 d (psi0Witness hd)⟫_ℂ).re = 1 / 2 := by
  let e0 : LocalH d := basisKet ⟨0, by omega⟩; let e1 : LocalH d := basisKet ⟨1, by omega⟩
  let u : TwoCopyH d := (e0 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] (e1 ⊗ₜ[ℂ] e1) + (e1 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] e0)
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, h01]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, h01.symm]
  have hpsi_symm : psi0Witness hd ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d) := by
    refine Submodule.smul_mem _ _ ?_
    rw [mem_symmSubspace_iff]; simp only [map_add, flipOp_tmul]; exact add_comm _ _
  have hflip24_u : ⟪u, flip24Op d u⟫_ℂ = 0 := by
    simp only [u, map_add, flip24Op_tmul, inner_add_left, inner_add_right,
      TensorProduct.inner_tmul, he01, he10]; ring
  have hflip24_psi : ⟪psi0Witness hd, flip24Op d (psi0Witness hd)⟫_ℂ = 0 := by
    change ⟪(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u, flip24Op d ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u)⟫_ℂ = 0
    rw [map_smul, inner_smul_left, inner_smul_right, hflip24_u, mul_zero, mul_zero]
  rw [← norm_projA13_A24_sq_eq_re_inner, norm_projA13_A24_sq_eq_half_sub_re_flip24Op hpsi_symm,
    norm_psi0Witness hd, hflip24_psi]; norm_num

/-- Variational attainment of the $S(2)$-norm: for $d \ge 2$, the maximum of
$\mathrm{Re}\langle \psi, (\Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}) \psi \rangle$
over unit vectors $\psi \in \mathrm{TwoCopyH}\, d$ with $\mathrm{SR}(\psi) \le 2$ equals $1 / 2$. -/
theorem isGreatest_re_inner_projA13_A24 {d : ℕ} (hd : 2 ≤ d) :
    IsGreatest {(⟪ψ, projA13_A24 d ψ⟫_ℂ).re | (ψ : TwoCopyH d) (_ : ‖ψ‖ = 1)
      (_ : HasSchmidtRankAtMost 2 ψ)} (1 / 2 : ℝ) := by
  refine ⟨⟨psi0Witness hd, norm_psi0Witness hd, hasSchmidtRankAtMost_two_psi0Witness hd,
    re_inner_projA13_A24_psi0Witness hd⟩, ?_⟩
  rintro _ ⟨ψ, hnorm, hsr, rfl⟩
  exact re_inner_projA13_A24_le_half_of_hasSchmidtRankAtMost_two hnorm hsr

end Papers.arxiv_2607_21367
