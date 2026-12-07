module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Well-Conditioned Softmax Attention Matrix (Section 3.1)

Formalizes the scaled dot-product softmax attention matrix construction and spectral analysis of
Katende (arXiv:2609.21523v2, Section 3.1, eq. `eq:softmaxA`):

- With keys $k_j = e_j$ and scaled queries $q_i = \sqrt{s}\,\log(s+1)\,e_i$ ($d_k = s$),
  $A = \mathrm{softmax}(\alpha I_s) = \frac{1}{2} I_s + \frac{1}{2s}\mathbf{1}\mathbf{1}^\top$.
- $A$ is symmetric, satisfies $\frac{1}{4}\|x\|^2 \le \|Ax\|^2 \le \|x\|^2$, and has singular
  values $\sigma_1(A) = 1$ (multiplicity $1$) and $\sigma_k(A) = 1/2$ ($2 \le k \le s$), giving
  $\kappa_2(A) = 2$ for $s \ge 2$.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 3.1 (L336–351),
  eq. `eq:softmaxA` (L346–350).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module InnerProductSpace

section AttentionMatrix

/-- Unit key vectors $k_j = e_j \in \mathbb{R}^s$. -/
noncomputable def attentionKey (s : ℕ) (j : Fin s) : EuclideanSpace ℝ (Fin s) :=
  EuclideanSpace.single j 1

/-- Scaled query vectors $q_i = \sqrt{s}\,\log(s+1)\,e_i \in \mathbb{R}^s$. -/
noncomputable def attentionQuery (s : ℕ) (i : Fin s) : EuclideanSpace ℝ (Fin s) :=
  (Real.sqrt (s : ℝ) * Real.log ((s : ℝ) + 1)) • EuclideanSpace.single i 1

/-- Scaled dot-product logit matrix $L_{ij} = \langle q_i, k_j \rangle / \sqrt{d_k}$ with
$d_k = s$. -/
noncomputable def attentionLogitMatrix (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ ⟪attentionQuery s i, attentionKey s j⟫_ℝ / Real.sqrt (s : ℝ)

lemma attentionLogitMatrix_eq (s : ℕ) (hs : 1 ≤ s) :
    attentionLogitMatrix s = Real.log ((s : ℝ) + 1) • (1 : Matrix (Fin s) (Fin s) ℝ) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsqrt_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  ext i j
  simp only [attentionLogitMatrix, Matrix.of_apply, attentionQuery, attentionKey,
    inner_smul_left, conj_trivial, EuclideanSpace.inner_single_right, PiLp.single_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    field_simp [hsqrt_ne]
  · simp [hij, Ne.symm hij]

/-- Softmax attention matrix $A = \mathrm{softmax}(\alpha I_s)$ for $\alpha = \log(s+1)$. -/
noncomputable def attentionMatrix (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.rowSoftmax (attentionLogitMatrix s)

/-- **Closed-form attention matrix (`eq:softmaxA`)**: for $1 \le s$,
$A = \frac{1}{2} I_s + \frac{1}{2s}\mathbf{1}\mathbf{1}^\top$. -/
theorem attentionMatrix_eq (s : ℕ) (hs : 1 ≤ s) :
    attentionMatrix s =
      (1 / 2 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ) +
        (1 / (2 * (s : ℝ))) • Matrix.of (fun _ _ : Fin s ↦ (1 : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hlog : Real.exp (Real.log ((s : ℝ) + 1)) = (s : ℝ) + 1 := Real.exp_log hs1_pos
  have hrow_sum : ∀ i : Fin s,
      ∑ r : Fin s, Real.exp (attentionLogitMatrix s i r) = 2 * (s : ℝ) := fun i ↦ by
    rw [attentionLogitMatrix_eq s hs]
    have hterm : ∀ r : Fin s,
        Real.exp ((Real.log ((s : ℝ) + 1) • (1 : Matrix (Fin s) (Fin s) ℝ)) i r) =
          1 + if i = r then (s : ℝ) else 0 := fun r ↦ by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hir : i = r
      · subst hir; simp only [↓reduceIte, mul_one, hlog]; ring
      · simp [hir]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ _r : Fin s, (1 : ℝ)) = s := by simp
    have h2 : (∑ r : Fin s, if i = r then (s : ℝ) else 0) = s := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2]; ring
  ext i j
  rw [attentionMatrix, Matrix.rowSoftmax_apply, Finset.softmax_apply, hrow_sum i,
    attentionLogitMatrix_eq s hs]
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, hlog]
    field_simp [hs_ne]
  · simp only [hij, ↓reduceIte, mul_zero, Real.exp_zero, mul_one, zero_add]

lemma attentionMatrix_transpose (s : ℕ) (hs : 1 ≤ s) :
    Matrix.transpose (attentionMatrix s) = attentionMatrix s := by
  rw [attentionMatrix_eq s hs]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, eq_comm]

private noncomputable def unitAllOnes (s : ℕ) : EuclideanSpace ℝ (Fin s) :=
  (1 / Real.sqrt (s : ℝ)) • WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ))

private lemma norm_unitAllOnes {s : ℕ} (hs : 1 ≤ s) : ‖unitAllOnes s‖ = 1 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : ‖unitAllOnes s‖ ^ 2 = 1 := by
    rw [unitAllOnes, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      PiLp.norm_sq_eq_of_L2]
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div, inv_pow, Real.sq_sqrt hs_pos.le]
    field_simp [hs_pos.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (unitAllOnes s)])

private lemma attentionMatrix_toEuclideanLin_apply {s : ℕ} (hs : 1 ≤ s)
    (x : EuclideanSpace ℝ (Fin s)) :
    (attentionMatrix s).toEuclideanLin x =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (⟪unitAllOnes s, x⟫_ℝ • unitAllOnes s) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hsqrt_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hinn : ⟪unitAllOnes s, x⟫_ℝ = (1 / Real.sqrt (s : ℝ)) * ∑ j : Fin s, x j := by
    rw [unitAllOnes, inner_smul_left, PiLp.inner_apply]
    simp only [conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_one _
  ext i
  rw [attentionMatrix_eq s hs, hinn]
  dsimp only [Matrix.toEuclideanLin, unitAllOnes]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply]
  have h1 :
      (∑ j : Fin s, ((1 / 2 : ℝ) * (if i = j then 1 else 0) + 1 / (2 * s) * 1) * x j) =
        (1 / 2 : ℝ) * x i + (1 / (2 * (s : ℝ))) * ∑ j : Fin s, x j := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, one_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1]
  have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = s := Real.mul_self_sqrt hs_pos.le
  field_simp [hsqrt_ne, hs_ne]
  rw [show Real.sqrt (s : ℝ) ^ 2 = s by exact Real.sq_sqrt hs_pos.le]
  ring

/-- Quadratic-form spectral bounds for `attentionMatrix s`: for every vector `x`,
$\frac{1}{4}\|x\|^2 \le \|Ax\|^2 \le \|x\|^2$, establishing $A^2 \succeq \frac{1}{4} I$. -/
theorem attentionMatrix_norm_sq_bounds {s : ℕ} (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin s)) :
    (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ‖(attentionMatrix s).toEuclideanLin x‖ ^ 2 ∧
      ‖(attentionMatrix s).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hnorm_u : ‖unitAllOnes s‖ = 1 := norm_unitAllOnes hs
  have hinner_id : ‖(attentionMatrix s).toEuclideanLin x‖ ^ 2 =
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + (3 / 4 : ℝ) * ⟪unitAllOnes s, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, attentionMatrix_toEuclideanLin_apply hs x]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      hnorm_u, one_pow, mul_one]
    rw [real_inner_comm x (unitAllOnes s)]
    ring
  have hcs : ⟪unitAllOnes s, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm (unitAllOnes s) x
    rw [hnorm_u, one_mul] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using hsq
  rw [hinner_id]
  exact ⟨by linarith [sq_nonneg ⟪unitAllOnes s, x⟫_ℝ], by linarith⟩

/-- Singular values of the attention matrix `attentionMatrix s`: $\sigma_1(A) = 1$,
$\sigma_k(A) = 1/2$ for $2 \le k \le s$, and $\kappa_2(A) = 2$ for $s \ge 2$. -/
theorem attentionMatrix_singularValues {s : ℕ} (hs : 1 ≤ s) :
    (attentionMatrix s).toEuclideanLin.singularValues 0 = 1 ∧
    (∀ k : Fin s, 1 ≤ k.1 → (attentionMatrix s).toEuclideanLin.singularValues k.1 = 1 / 2) ∧
    (∀ k : ℕ, s ≤ k → (attentionMatrix s).toEuclideanLin.singularValues k = 0) ∧
    (2 ≤ s →
      (attentionMatrix s).toEuclideanLin.singularValues 0 /
        (attentionMatrix s).toEuclideanLin.singularValues (s - 1) = 2) := by
  classical
  let E := EuclideanSpace ℝ (Fin s)
  let u₀ := unitAllOnes s
  have hu₀_norm : ‖u₀‖ = 1 := norm_unitAllOnes hs
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  let W : Submodule ℝ E := (Submodule.span ℝ {u₀})ᗮ
  have hfin_W : finrank ℝ W = s - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u₀})
    have hsp : finrank ℝ (Submodule.span ℝ {u₀}) = 1 := finrank_span_singleton hu₀_ne
    have hE : finrank ℝ E = s := finrank_euclideanSpace_fin
    change finrank ℝ (Submodule.span ℝ {u₀}) + finrank ℝ W = finrank ℝ E at h1
    omega
  let bW : OrthonormalBasis (Fin (s - 1)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hfin_W)
  let eVec : Fin s → E := fun i ↦
    if hi : i.1 = 0 then u₀ else (bW ⟨i.1 - 1, by omega⟩ : E)
  have heVec_orth : Orthonormal ℝ eVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      simp only [eVec, hi, ↓reduceDIte]
      rw [real_inner_self_eq_norm_sq, hu₀_norm]; norm_num
    · have hij : i ≠ j := fun h ↦ hj (congrArg Fin.val h ▸ hi)
      simp only [eVec, hi, hj, ↓reduceDIte, hij]
      have hw : (bW ⟨j.1 - 1, by omega⟩ : E) ∈ W := (bW ⟨j.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
      exact hw
    · have hij : i ≠ j := fun h ↦ hi (congrArg Fin.val h ▸ hj)
      simp only [eVec, hi, hj, ↓reduceDIte, hij]
      have hw : (bW ⟨i.1 - 1, by omega⟩ : E) ∈ W := (bW ⟨i.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
      exact hw
    · simp only [eVec, hi, hj, ↓reduceDIte]
      have hinn : ⟪(bW ⟨i.1 - 1, by omega⟩ : E), (bW ⟨j.1 - 1, by omega⟩ : E)⟫_ℝ =
          ⟪bW ⟨i.1 - 1, by omega⟩, bW ⟨j.1 - 1, by omega⟩⟫_ℝ := rfl
      rw [hinn, orthonormal_iff_ite.mp bW.orthonormal]
      have heqv : (⟨i.1 - 1, by omega⟩ : Fin (s - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [heqv]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range eVec) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card heVec_orth.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  let eb : OrthonormalBasis (Fin s) ℝ E := OrthonormalBasis.mk heVec_orth hspan
  have heb_apply : ∀ i, eb i = eVec i := fun i ↦ by simp [eb, OrthonormalBasis.coe_mk]
  have hadj : LinearMap.adjoint (attentionMatrix s).toEuclideanLin =
      (attentionMatrix s).toEuclideanLin := by
    apply LinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
    rw [LinearMap.adjoint_inner_left]
    have hL : ∀ u v : E, ⟪(attentionMatrix s).toEuclideanLin u, v⟫_ℝ =
        ⟪u, (attentionMatrix s).toEuclideanLin v⟫_ℝ := fun u v ↦ by
      dsimp only [Matrix.toEuclideanLin]
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym := congrArg (fun M : Matrix (Fin s) (Fin s) ℝ ↦ M j i)
        (attentionMatrix_transpose s hs)
      rw [Matrix.transpose_apply] at hsym
      rw [hsym]; ring
    exact (hL x y).symm
  let μ : Fin s → ℝ := fun k ↦ if k.1 = 0 then 1 else 1 / 4
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]
    split_ifs with hi hj hj <;> norm_num
    omega
  have heig : ∀ k : Fin s,
      (LinearMap.adjoint (attentionMatrix s).toEuclideanLin ∘ₗ
        (attentionMatrix s).toEuclideanLin) (eb k) = μ k • eb k := fun k ↦ by
    rw [LinearMap.comp_apply, hadj, heb_apply]
    by_cases hk : k.1 = 0
    · have he : eVec k = u₀ := by simp [eVec, hk]
      have hA : (attentionMatrix s).toEuclideanLin u₀ = u₀ := by
        rw [attentionMatrix_toEuclideanLin_apply hs u₀, real_inner_self_eq_norm_sq, hu₀_norm,
          one_pow, one_smul]
        change (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₀ = u₀
        rw [← add_smul]; norm_num
      simp only [μ, hk, ↓reduceIte, he, hA, one_smul]
    · have he : eVec k = (bW ⟨k.1 - 1, by omega⟩ : E) := by simp [eVec, hk]
      have hw : (bW ⟨k.1 - 1, by omega⟩ : E) ∈ W := (bW ⟨k.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
      rw [real_inner_comm] at hw
      have hA : (attentionMatrix s).toEuclideanLin (eVec k) = (1 / 2 : ℝ) • eVec k := by
        rw [he, attentionMatrix_toEuclideanLin_apply hs, hw, zero_smul, smul_zero, add_zero]
      simp only [μ, hk, ↓reduceIte, hA, map_smul, smul_smul]
      norm_num
  have hsq_sv : ∀ k : Fin s, (attentionMatrix s).toEuclideanLin.singularValues k ^ 2 = μ k :=
    fun k ↦ (attentionMatrix s).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      eb hμ_anti heig k
  have hsv0 : (attentionMatrix s).toEuclideanLin.singularValues 0 = 1 := by
    have h0 := hsq_sv ⟨0, hs⟩
    change (attentionMatrix s).toEuclideanLin.singularValues 0 ^ 2 = 1 at h0
    have hnn := (attentionMatrix s).toEuclideanLin.singularValues_nonneg 0
    nlinarith
  have hsvk : ∀ k : Fin s, 1 ≤ k.1 →
      (attentionMatrix s).toEuclideanLin.singularValues k.1 = 1 / 2 := fun k hk ↦ by
    have hk0 : k.1 ≠ 0 := by omega
    have hk_sq := hsq_sv k
    simp only [μ, hk0, ↓reduceIte] at hk_sq
    have hnn := (attentionMatrix s).toEuclideanLin.singularValues_nonneg k.1
    nlinarith
  have hsv_tail : ∀ k : ℕ, s ≤ k → (attentionMatrix s).toEuclideanLin.singularValues k = 0 :=
    fun k hk ↦ (attentionMatrix s).toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace_fin] using hk)
  refine ⟨hsv0, hsvk, hsv_tail, fun hs2 ↦ ?_⟩
  have hk_lt : s - 1 < s := by omega
  have hk1 : 1 ≤ (⟨s - 1, hk_lt⟩ : Fin s).1 := by simp; omega
  rw [hsv0, hsvk ⟨s - 1, hk_lt⟩ hk1]
  norm_num

end AttentionMatrix

end Papers.arxiv_2609_21523
