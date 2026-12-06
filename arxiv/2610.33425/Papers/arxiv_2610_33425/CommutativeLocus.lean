module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2610_33425.Errata
public import Papers.arxiv_2610_33425.NCManifolds

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2610_33425.RationalMapDim
import Papers.arxiv_2610_33425.SylvesterBlocks

/-!
# Zariski Krull Dimension of the Commutative `q`-Commutator Zero Locus (`q ≠ 1`)

This module formalizes the exact Zariski Krull dimension formula for the commutative zero locus
of the `q`-commutator polynomial $X Y - q Y X$ in $M_d(\mathbb{C})^2$ for every $d \ge 1$ and
every $q \ne 1$ from Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds*
(`arXiv:2610.33425v1`):

* `commZeroCoordsAt_qCommutatorPoly_dim_eq`: when $q \ne 1$, any commuting pair $(X, Y)$ with
  $X Y - q Y X = 0$ satisfies $X Y = Y X = 0$. Stratifying by $r = \mathrm{rank}(X) \in
  \{0, \dots, d\}$ and row/column basis permutations $(\sigma_R, \sigma_C) \in S_d \times S_d$,
  each stratum is parameterized by the $r^2 + r(d - r) + (d - r)r + (d - r)^2 = d^2$ affine
  coordinates of the block decomposition
  $$X' = \begin{pmatrix} X_{11} & X_{11} A \\ B X_{11} & B X_{11} A \end{pmatrix}, \qquad
    Y' = \begin{pmatrix} A Y_{22} B & -A Y_{22} \\ -Y_{22} B & Y_{22} \end{pmatrix},$$
  giving $\dim \mathcal{Z}_{\mathrm{comm}}(X Y - q Y X)_d = d^2$ together with the lower bound
  from $\{0\} \times M_d(\mathbb{C})$.
* `commZeroCoordsAt_qCommutatorPoly_two_dim_eq`: concrete non-vacuity instantiation at
  $d = 2$, $q = 2$, confirming that the hypotheses hold jointly and the dimension equals $4$.

## Main declarations

* `commZeroCoordsAt_qCommutatorPoly_dim_eq`
* `commZeroCoordsAt_qCommutatorPoly_two_dim_eq`

## Source correspondence

* Section 4, Theorem 4.1 (`lines 428–435`) of Jiachen Lu,
  *Noncommutative algebraic sets are not generically nc manifolds*, `arXiv:2610.33425v1`.
-/

public section

open AlgebraicGeometry Finset Matrix MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

private lemma range_mulVecLin_eq_span_col {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) :
    LinearMap.range M.mulVecLin = Submodule.span ℂ (Set.range fun j : Fin k ↦ M.col j) := by
  ext v; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨w, h⟩ ↦ ⟨w, h ▸ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]⟩,
    fun ⟨c, h⟩ ↦ ⟨c, h ▸ funext fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]⟩⟩

private lemma exists_perm_of_embedding {d r : ℕ} (hr : r ≤ d) (f : Fin r ↪ Fin d) :
    ∃ σ : Equiv.Perm (Fin d),
      ∀ a : Fin r, σ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (d - r) a)) = f a := by
  classical
  let S : Finset (Fin d) := Finset.univ.image f
  have hScompl_card : Sᶜ.card = d - r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
      Finset.card_fin]
  let eCompl : Fin (d - r) ≃ {x : Fin d // x ∈ Sᶜ} :=
    (Sᶜ.equivFin.trans (finCongr hScompl_card)).symm
  let g : Fin r ⊕ Fin (d - r) → Fin d := Sum.elim (fun a ↦ f a) (fun b ↦ (eCompl b).1)
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ heq
    rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂ <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (f.injective heq)
    · have hm : f a₁ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ a₁)
      rw [heq] at hm; exact False.elim ((Finset.mem_compl.mp (eCompl b₂).2) hm)
    · have hm : f a₂ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ a₂)
      rw [← heq] at hm; exact False.elim ((Finset.mem_compl.mp (eCompl b₁).2) hm)
    · exact congrArg Sum.inr (eCompl.injective (Subtype.ext heq))
  let eDom : Fin d ≃ Fin r ⊕ Fin (d - r) :=
    (finCongr (Nat.add_sub_of_le hr).symm).trans finSumFinEquiv.symm
  refine ⟨Equiv.ofBijective (g ∘ eDom)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg_inj.comp eDom.injective, rfl⟩),
    fun a ↦ by simp [Equiv.ofBijective_apply, eDom, g]⟩

private lemma exists_perm_basis_col {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) :
    ∃ (r : ℕ) (hr : r ≤ k) (σ : Equiv.Perm (Fin k)),
      r = M.rank ∧
      LinearIndependent ℂ
        (fun a : Fin r ↦ M.col (σ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (k - r) a)))) ∧
      ∀ j : Fin k, M.col j ∈ Submodule.span ℂ
        (Set.range fun a : Fin r ↦
          M.col (σ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (k - r) a)))) := by
  classical
  let r : ℕ := M.rank
  have hr : r ≤ k := by simpa using Matrix.rank_le_card_width M
  obtain ⟨sCol, hsCol_sub, hsCol_span, hsCol_ind⟩ :=
    exists_linearIndependent ℂ (Set.range fun j : Fin k ↦ M.col j)
  let _ : Fintype sCol := ((Set.finite_range _).subset hsCol_sub).fintype
  have hsCol_fin_card : Fintype.card sCol = r := by
    have hfin := (finrank_span_eq_card hsCol_ind).symm
    rw [Subtype.range_coe, hsCol_span, ← range_mulVecLin_eq_span_col] at hfin
    simpa [r, Matrix.rank] using hfin
  let eColSet : Fin r ≃ sCol := (Fintype.equivFinOfCardEq hsCol_fin_card).symm
  choose colChoice hcolChoice using fun a : Fin r ↦ hsCol_sub (eColSet a).2
  dsimp only at hcolChoice
  have hcolChoice_inj : Function.Injective colChoice := fun a₁ a₂ heq ↦
    eColSet.injective (Subtype.ext (by rw [← hcolChoice a₁, ← hcolChoice a₂, heq]))
  obtain ⟨σ, hσ⟩ := exists_perm_of_embedding hr ⟨colChoice, hcolChoice_inj⟩
  refine ⟨r, hr, σ, rfl, ?_, ?_⟩
  · have heq :
        (fun a : Fin r ↦ M.col (σ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (k - r) a)))) =
          (fun x : sCol ↦ (x : Fin m → ℂ)) ∘ eColSet := by
      ext a i; dsimp only [Function.comp_apply]; rw [hσ a]; exact congr_fun (hcolChoice a) i
    rw [heq]; exact hsCol_ind.comp eColSet eColSet.injective
  · intro j
    have heq : Set.range (fun a : Fin r ↦
        M.col (σ (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (k - r) a)))) = sCol := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨a, rfl⟩; rw [hσ a]; dsimp only [Function.Embedding.coeFn_mk]
        rw [hcolChoice a]; exact (eColSet a).2
      · intro hv; refine ⟨eColSet.symm ⟨v, hv⟩, ?_⟩
        rw [hσ]; dsimp only [Function.Embedding.coeFn_mk]; rw [hcolChoice]; simp
    rw [heq, hsCol_span]; exact Submodule.subset_span ⟨j, rfl⟩

private noncomputable def commBlockX (r d : ℕ) :
    Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r))
      (MvPolynomial
        ((Fin r × Fin r) ⊕ (Fin r × Fin (d - r)) ⊕ (Fin (d - r) × Fin r) ⊕
          (Fin (d - r) × Fin (d - r))) ℂ) :=
  let X₁₁ : Matrix (Fin r) (Fin r) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let A : Matrix (Fin r) (Fin (d - r)) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (Sum.inl (i, j)))
  let B : Matrix (Fin (d - r)) (Fin r) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (i, j))))
  Matrix.fromBlocks X₁₁ (X₁₁ * A) (B * X₁₁) (B * X₁₁ * A)

private noncomputable def commBlockY (r d : ℕ) :
    Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r))
      (MvPolynomial
        ((Fin r × Fin r) ⊕ (Fin r × Fin (d - r)) ⊕ (Fin (d - r) × Fin r) ⊕
          (Fin (d - r) × Fin (d - r))) ℂ) :=
  let A : Matrix (Fin r) (Fin (d - r)) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (Sum.inl (i, j)))
  let B : Matrix (Fin (d - r)) (Fin r) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (i, j))))
  let Y₂₂ : Matrix (Fin (d - r)) (Fin (d - r)) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (i, j))))
  Matrix.fromBlocks (A * Y₂₂ * B) (-(A * Y₂₂)) (-(Y₂₂ * B)) Y₂₂

private noncomputable def commBlockPolyMap (d r : ℕ) (hr : r ≤ d)
    (σR σC : Equiv.Perm (Fin d)) :
    (Fin 2 × Fin d × Fin d) →
      MvPolynomial
        ((Fin r × Fin r) ⊕ (Fin r × Fin (d - r)) ⊕ (Fin (d - r) × Fin r) ⊕
          (Fin (d - r) × Fin (d - r))) ℂ :=
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let Xmat := (Matrix.reindex e e (commBlockX r d)).submatrix σR.symm σC.symm
  let Ymat := (Matrix.reindex e e (commBlockY r d)).submatrix σC.symm σR.symm
  fun idx ↦ Fin.cases (Xmat idx.2.1 idx.2.2) (fun _ ↦ Ymat idx.2.1 idx.2.2) idx.1

private lemma map_fromBlocks {m₁ m₂ n₁ n₂ : Type*} {R S : Type*} (f : R → S)
    (A : Matrix m₁ n₁ R) (B : Matrix m₁ n₂ R) (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R) :
    (Matrix.fromBlocks A B C D).map f =
      Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext p q; rcases p with a | u <;> rcases q with b | w <;> simp

private lemma commZeroCoordsAt_qCommutatorPoly_subset_iUnion {d : ℕ} [NeZero d]
    {q : ℂ} (hq1 : q ≠ 1) :
    commZeroCoordsAt d {qCommutatorPoly q} ⊆
      ⋃ idx : Σ (_ : Fin (d + 1)), Equiv.Perm (Fin d) × Equiv.Perm (Fin d),
        Set.range (fun v j ↦
          MvPolynomial.aeval v (commBlockPolyMap d idx.1.1 (Nat.lt_succ_iff.mp idx.1.2)
            idx.2.1 idx.2.2 j)) := by
  classical
  intro z hz
  obtain ⟨hzq, hcomm⟩ := mem_commZeroCoordsAt_iff.mp hz
  let X : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let Y : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have hXYq : X * Y - q • (Y * X) = 0 := by
    have h0 := hzq (qCommutatorPoly q) (Set.mem_singleton _); rwa [lift_qCommutatorPoly] at h0
  have hXYcomm : X * Y = Y * X := hcomm 0 1
  have hXY0 : X * Y = 0 := by
    have hsub : (1 - q) • (X * Y) = 0 := by
      calc (1 - q) • (X * Y) = X * Y - q • (X * Y) := by rw [sub_smul, one_smul]
        _ = X * Y - q • (Y * X) := by rw [hXYcomm]
        _ = 0 := hXYq
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq1.symm)
  have hYX0 : Y * X = 0 := hXYcomm.symm.trans hXY0
  obtain ⟨r, hr, σC, _, hcol_basis, hcol_spans⟩ := exists_perm_basis_col X
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hcol_span_b : ∀ b : Fin (d - r),
      ∃ c : Fin r → ℂ,
        ∑ a : Fin r, c a • X.col (σC (e (Sum.inl a))) = X.col (σC (e (Sum.inr b))) :=
    fun b ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hcol_spans (σC (e (Sum.inr b))))
  choose coeffA hcoeffA using hcol_span_b
  let A : Matrix (Fin r) (Fin (d - r)) ℂ := Matrix.of fun a b ↦ coeffA b a
  let Cleft : Matrix (Fin d) (Fin r) ℂ := Matrix.of fun i a ↦ X i (σC (e (Sum.inl a)))
  have hCleft_rank : Cleft.rank = r := by
    rw [Matrix.rank, range_mulVecLin_eq_span_col]
    have hcols : (fun a : Fin r ↦ Cleft.col a) =
        fun a : Fin r ↦ X.col (σC (finCongr (Nat.add_sub_of_le hr) (Fin.castAdd (d - r) a))) := by
      ext a i; rfl
    rw [hcols]; simpa using finrank_span_eq_card hcol_basis
  obtain ⟨r', hr', σR, hr'_eq, hrow_basis', hrow_spans'⟩ := exists_perm_basis_col Cleftᵀ
  have hr_eq' : r' = r := by rw [hr'_eq, Matrix.rank_transpose, hCleft_rank]
  subst hr_eq'
  let eR : Fin r' ⊕ Fin (d - r') ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr'))
  have hrow_span_u : ∀ u : Fin (d - r'),
      ∃ c : Fin r' → ℂ,
        ∑ a : Fin r', c a • Cleft.row (σR (eR (Sum.inl a))) = Cleft.row (σR (eR (Sum.inr u))) :=
    fun u ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hrow_spans' (σR (eR (Sum.inr u))))
  choose coeffB hcoeffB using hrow_span_u
  let B : Matrix (Fin (d - r')) (Fin r') ℂ := Matrix.of fun u a ↦ coeffB u a
  let X' : Matrix (Fin r' ⊕ Fin (d - r')) (Fin r' ⊕ Fin (d - r')) ℂ :=
    Matrix.reindex eR.symm eR.symm (X.submatrix σR σC)
  let Y' : Matrix (Fin r' ⊕ Fin (d - r')) (Fin r' ⊕ Fin (d - r')) ℂ :=
    Matrix.reindex eR.symm eR.symm (Y.submatrix σC σR)
  let X₁₁ : Matrix (Fin r') (Fin r') ℂ := Matrix.of fun a b ↦ X' (Sum.inl a) (Sum.inl b)
  let Y₂₂ : Matrix (Fin (d - r')) (Fin (d - r')) ℂ := Matrix.of fun u w ↦ Y' (Sum.inr u) (Sum.inr w)
  have hX₁₁_rows : LinearIndependent ℂ (fun a : Fin r' ↦ X₁₁.row a) := by
    have heq : (fun a : Fin r' ↦ X₁₁.row a) =
        fun a : Fin r' ↦ Cleftᵀ.col (σR (eR (Sum.inl a))) := by
      ext a b; simp [X₁₁, X', Cleft, eR, e]
    rw [heq]; exact hrow_basis'
  have hX₁₁_unit : IsUnit X₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : ∑ a : Fin r', v a • X₁₁.row a = 0 := by
      ext b; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hv_mul b
    exact hv0 (funext (Fintype.linearIndependent_iff.mp hX₁₁_rows v hcomb))
  rcases hX₁₁_unit with ⟨uX, huX⟩
  let X₁₁_inv : Matrix (Fin r') (Fin r') ℂ :=
    ((uX⁻¹ : (Matrix (Fin r') (Fin r') ℂ)ˣ) : Matrix (Fin r') (Fin r') ℂ)
  have hX₁₁_inv_mul : X₁₁_inv * X₁₁ = 1 := by
    rw [← huX]; exact_mod_cast Units.inv_mul uX
  have hX₁₁_mul_inv : X₁₁ * X₁₁_inv = 1 := by
    rw [← huX]; exact_mod_cast Units.mul_inv uX
  have hX'_blocks : X' = Matrix.fromBlocks X₁₁ (X₁₁ * A) (B * X₁₁) (B * X₁₁ * A) := by
    have hcol_rel : ∀ (i : Fin d) (b : Fin (d - r')),
        X i (σC (eR (Sum.inr b))) = ∑ a : Fin r', X i (σC (eR (Sum.inl a))) * A a b := by
      intro i b
      simpa [A, eR, e, Finset.sum_apply, mul_comm] using (congr_fun (hcoeffA b) i).symm
    have hrow_rel : ∀ (u : Fin (d - r')) (a : Fin r'),
        X (σR (eR (Sum.inr u))) (σC (eR (Sum.inl a))) =
          ∑ c : Fin r', B u c * X (σR (eR (Sum.inl c))) (σC (eR (Sum.inl a))) := by
      intro u a; simpa [B, Cleft, eR, e, Finset.sum_apply] using (congr_fun (hcoeffB u) a).symm
    ext p q; rcases p with a | u <;> rcases q with b | w
    · simp [X', X₁₁]
    · simp [X', X₁₁, A, Matrix.mul_apply, hcol_rel]
    · simp [X', X₁₁, B, Matrix.mul_apply, hrow_rel]
    · dsimp only [X', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂]
      rw [hcol_rel]
      simp only [Matrix.mul_apply, X₁₁, X', Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Matrix.of_apply]
      simp_rw [hrow_rel]
  have hX'Y' : X' * Y' = 0 := by
    ext p q
    calc (X' * Y') p q
        = ∑ j, X (σR (eR p)) (σC (eR j)) * Y (σC (eR j)) (σR (eR q)) := by
            simp [X', Y', Matrix.mul_apply]
      _ = ∑ x, X (σR (eR p)) (σC x) * Y (σC x) (σR (eR q)) :=
            eR.sum_comp fun x ↦ X (σR (eR p)) (σC x) * Y (σC x) (σR (eR q))
      _ = ∑ l, X (σR (eR p)) l * Y l (σR (eR q)) :=
            Equiv.sum_comp σC fun l ↦ X (σR (eR p)) l * Y l (σR (eR q))
      _ = (X * Y) (σR (eR p)) (σR (eR q)) := Matrix.mul_apply.symm
      _ = 0 := by rw [hXY0, Matrix.zero_apply]
  have hY'X' : Y' * X' = 0 := by
    ext p q
    calc (Y' * X') p q
        = ∑ j, Y (σC (eR p)) (σR (eR j)) * X (σR (eR j)) (σC (eR q)) := by
            simp [X', Y', Matrix.mul_apply]
      _ = ∑ x, Y (σC (eR p)) (σR x) * X (σR x) (σC (eR q)) :=
            eR.sum_comp fun x ↦ Y (σC (eR p)) (σR x) * X (σR x) (σC (eR q))
      _ = ∑ l, Y (σC (eR p)) l * X l (σC (eR q)) :=
            Equiv.sum_comp σR fun l ↦ Y (σC (eR p)) l * X l (σC (eR q))
      _ = (Y * X) (σC (eR p)) (σC (eR q)) := Matrix.mul_apply.symm
      _ = 0 := by rw [hYX0, Matrix.zero_apply]
  let Y₁₁ : Matrix (Fin r') (Fin r') ℂ := Matrix.of fun a b ↦ Y' (Sum.inl a) (Sum.inl b)
  let Y₁₂ : Matrix (Fin r') (Fin (d - r')) ℂ := Matrix.of fun a w ↦ Y' (Sum.inl a) (Sum.inr w)
  let Y₂₁ : Matrix (Fin (d - r')) (Fin r') ℂ := Matrix.of fun u b ↦ Y' (Sum.inr u) (Sum.inl b)
  have hY'_decomp : Y' = Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := by
    ext p q; rcases p with a | u <;> rcases q with b | w <;> simp [Y₁₁, Y₁₂, Y₂₁, Y₂₂]
  have hmul1 : Matrix.fromBlocks X₁₁ (X₁₁ * A) (B * X₁₁) (B * X₁₁ * A) *
      Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ = 0 := by
    rw [← hX'_blocks, ← hY'_decomp]; exact hX'Y'
  have hmul2 : Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ *
      Matrix.fromBlocks X₁₁ (X₁₁ * A) (B * X₁₁) (B * X₁₁ * A) = 0 := by
    rw [← hX'_blocks, ← hY'_decomp]; exact hY'X'
  rw [Matrix.fromBlocks_multiply] at hmul1 hmul2
  have hblk11 : X₁₁ * Y₁₁ + (X₁₁ * A) * Y₂₁ = 0 := by
    ext a b; exact congr_fun (congr_fun hmul1 (Sum.inl a)) (Sum.inl b)
  have hblk12 : X₁₁ * Y₁₂ + (X₁₁ * A) * Y₂₂ = 0 := by
    ext a w; exact congr_fun (congr_fun hmul1 (Sum.inl a)) (Sum.inr w)
  have hblk21 : Y₂₁ * X₁₁ + Y₂₂ * (B * X₁₁) = 0 := by
    ext u b; exact congr_fun (congr_fun hmul2 (Sum.inr u)) (Sum.inl b)
  have hY₂₁_eq : Y₂₁ = -(Y₂₂ * B) := by
    have h := congrArg (fun M ↦ M * X₁₁_inv) hblk21
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc,
      hX₁₁_mul_inv, Matrix.mul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hY₁₂_eq : Y₁₂ = -(A * Y₂₂) := by
    have h := congrArg (fun M ↦ X₁₁_inv * M) hblk12
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      hX₁₁_inv_mul, Matrix.one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hY₁₁_eq : Y₁₁ = A * Y₂₂ * B := by
    have h := congrArg (fun M ↦ X₁₁_inv * M) hblk11
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      hX₁₁_inv_mul, Matrix.one_mul] at h
    rw [hY₂₁_eq, Matrix.mul_neg, add_neg_eq_zero, ← Matrix.mul_assoc] at h; exact h
  have hY'_blocks : Y' = Matrix.fromBlocks (A * Y₂₂ * B) (-(A * Y₂₂)) (-(Y₂₂ * B)) Y₂₂ := by
    rw [hY'_decomp, hY₁₁_eq, hY₁₂_eq, hY₂₁_eq]
  let v₀ : (Fin r' × Fin r') ⊕ (Fin r' × Fin (d - r')) ⊕ (Fin (d - r') × Fin r') ⊕
      (Fin (d - r') × Fin (d - r')) → ℂ :=
    Sum.elim (fun p ↦ X₁₁ p.1 p.2)
      (Sum.elim (fun p ↦ A p.1 p.2)
        (Sum.elim (fun p ↦ B p.1 p.2) (fun p ↦ Y₂₂ p.1 p.2)))
  let ev : MvPolynomial _ ℂ →+* ℂ := (MvPolynomial.aeval v₀).toRingHom
  have hX_map : (commBlockX r' d).map ev = X' := by
    rw [hX'_blocks]; dsimp only [commBlockX]
    rw [map_fromBlocks, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
    congr 1 <;> ext a b <;> simp [ev, v₀, X₁₁, A, B, Matrix.mul_apply]
  have hY_map : (commBlockY r' d).map ev = Y' := by
    rw [hY'_blocks]; dsimp only [commBlockY]
    rw [map_fromBlocks]
    congr 1 <;> ext a b <;> simp [ev, v₀, A, B, Y₂₂, Matrix.mul_apply, map_mul, map_neg]
  refine Set.mem_iUnion.mpr ⟨⟨⟨r', Nat.lt_succ_of_le hr'⟩, (σR, σC)⟩, ⟨v₀, ?_⟩⟩
  ext ⟨k, i, j⟩; fin_cases k
  · change ((commBlockX r' d).map ev) (eR.symm (σR.symm i)) (eR.symm (σC.symm j)) = X i j
    rw [hX_map]; simp [X']
  · change ((commBlockY r' d).map ev) (eR.symm (σC.symm i)) (eR.symm (σR.symm j)) = Y i j
    rw [hY_map]; simp [Y']

private def zeroFirstCommSubmodule (d : ℕ) : Submodule ℂ (Fin 2 × Fin d × Fin d → ℂ) where
  carrier := {z | ∀ i j : Fin d, z (0, i, j) = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  smul_mem' c _ ha i j := by simp [ha i j]

private lemma zeroFirstCommSubmodule_finrank (d : ℕ) :
    Module.finrank ℂ (zeroFirstCommSubmodule d) = d ^ 2 := by
  let e : zeroFirstCommSubmodule d ≃ₗ[ℂ] (Fin d × Fin d → ℂ) :=
    { toFun := fun z p ↦ z.1 (1, p.1, p.2)
      invFun := fun f ↦ ⟨fun idx ↦ if idx.1 = 0 then 0 else f idx.2, fun i j ↦ by simp⟩
      left_inv := fun z ↦ by
        ext ⟨r, i, j⟩; fin_cases r
        · exact (z.2 i j).symm
        · rfl
      right_inv := fun f ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

/-- **Commutative zero-locus dimension (`Theorem [commutative case]`, Section 4)**:
for every $d \ge 1$ and every $q \ne 1$, the Zariski Krull dimension of the commutative
zero locus `commZeroCoordsAt d {qCommutatorPoly q}` equals $d^2$. -/
theorem commZeroCoordsAt_qCommutatorPoly_dim_eq {d : ℕ} [NeZero d]
    {q : ℂ} (hq1 : q ≠ 1) :
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) =
      ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin 2 × Fin d × Fin d → ℂ) :=
    affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)
  refine le_antisymm ?_ ?_
  · refine (topologicalKrullDim_iUnion_le_zariskiClosure
        (commZeroCoordsAt_qCommutatorPoly_subset_iUnion (d := d) hq1)).trans
      (iSup_le fun idx ↦ ?_)
    have hle := topologicalKrullDim_zariskiClosure_range_poly_le
      (commBlockPolyMap d idx.1.1 (Nat.lt_succ_iff.mp idx.1.2) idx.2.1 idx.2.2)
    have hr : idx.1.1 ≤ d := Nat.lt_succ_iff.mp idx.1.2
    have hcard : Nat.card ((Fin idx.1.1 × Fin idx.1.1) ⊕ (Fin idx.1.1 × Fin (d - idx.1.1)) ⊕
        (Fin (d - idx.1.1) × Fin idx.1.1) ⊕ (Fin (d - idx.1.1) × Fin (d - idx.1.1))) = d ^ 2 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      calc idx.1.1 * idx.1.1 + (idx.1.1 * (d - idx.1.1) +
              ((d - idx.1.1) * idx.1.1 + (d - idx.1.1) * (d - idx.1.1)))
          = (idx.1.1 + (d - idx.1.1)) * (idx.1.1 + (d - idx.1.1)) := by ring
        _ = d * d := by rw [Nat.add_sub_of_le hr]
        _ = d ^ 2 := (sq d).symm
    rwa [hcard] at hle
  · have hsub_comm : (zeroFirstCommSubmodule d : Set (Fin 2 × Fin d × Fin d → ℂ)) ⊆
        commZeroCoordsAt d {qCommutatorPoly q} := by
      intro z hz; rw [mem_commZeroCoordsAt_iff]
      have h0 : (Matrix.of fun i j : Fin d ↦ z ((0 : Fin 2), i, j)) = 0 := by
        ext i j; exact hz i j
      exact ⟨fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp, lift_qCommutatorPoly]; simp [h0],
        fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [h0, Commute, SemiconjBy]⟩
    have hsub := topologicalKrullDim_subspace_mono hsub_comm
    rwa [topologicalKrullDim_affineZariski_submodule, zeroFirstCommSubmodule_finrank] at hsub

/-- Concrete non-vacuity instantiation of `commZeroCoordsAt_qCommutatorPoly_dim_eq` at `d = 2`
and `q = 2` (`2 ≠ 1`), confirming that the hypotheses hold jointly and the commutative
`2`-commutator zero locus in `M_2(ℂ)²` has Zariski Krull dimension `4`. -/
theorem commZeroCoordsAt_qCommutatorPoly_two_dim_eq :
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt 2 {qCommutatorPoly (2 : ℂ)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) =
      (4 : WithBot ℕ∞) := by
  simpa using commZeroCoordsAt_qCommutatorPoly_dim_eq (d := 2) (q := (2 : ℂ)) (by norm_num)

end Papers.arxiv_2610_33425
