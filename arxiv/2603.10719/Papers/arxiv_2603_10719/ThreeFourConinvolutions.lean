module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Krishnendu Gongopadhyay,
   Rahul Mondal, "On the Product of Coninvolutory Affine Transformations", arXiv:2603.10719,
   https://arxiv.org/abs/2603.10719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Coninvolutory
public import PaperLib.LinearAlgebra.Matrix.ConinvolutoryFour
public import Papers.arxiv_2603_10719.Basic
public import Papers.arxiv_2603_10719.LieAlgebra
public import Papers.arxiv_2603_10719.TwoConinvolutions

import PaperLib.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Products of Three and Four Coninvolutions in $\mathrm{Aff}(n, \mathbb{C})$

This module formalizes Sections 4 and 5 of Sandipan Dutta, Krishnendu Gongopadhyay, and Rahul
Mondal, *On the Product of Coninvolutory Affine Transformations* (`arXiv:2603.10719`), covering
consimilarity invariance of odd-length products of coninvolutions, the $h \overline{h}^{-1}$
factorization of affine coninvolutions, the classification of products of three coninvolutions,
conjugation invariance of even-length products, the non-invariance of coninvolutions under
conjugation, the four-coninvolution decomposition theorem for unit-modulus determinant affine
transformations, the $|\det(A)| \ne 1$ obstruction, and concrete non-vacuity witnesses. All
results are proved under standard Lean axioms.

## Main declarations

* `isProdConinvolutions_odd_of_isConsimilar`, `isProdConinvolutions_odd_consimilar_iff`:
  consimilarity invariance of products of $2m + 1$ coninvolutions (Lemma 4.1).
* `isConinvolution_iff_exists_mul_inv_conjAff`: $g \in \mathrm{Aff}(n, \mathbb{C})$ is a
  coninvolution iff $g = h \overline{h}^{-1}$ for some $h \in \mathrm{Aff}(n, \mathbb{C})$
  (Lemma 4.3).
* `isProdConinvolutions_three_iff_exists_isConsimilar_two`: $g \in \mathrm{Aff}(n, \mathbb{C})$
  is a product of three coninvolutions if and only if $g$ is consimilar to a product of two
  coninvolutions (Theorem 1.4).
* `isProdConinvolutions_even_conj_iff`: conjugation invariance of products of $2m$ coninvolutions
  (Lemma 5.1).
* `isConinvolution_translation_iff`, `conj_translation_eq`, `translation_conj_add_star_eq`,
  `isConinvolution_fin_zero`, `not_conj_invariant_isConinvolution`: translation coninvolutions,
  triviality for $n = 0$, and non-conjugacy-invariance of coninvolutions for every $n \ge 1$
  (Remark 5.2 and Example 5.3).
* `isProdConinvolutions_four_of_norm_det_eq_one`,
  `exists_le_four_isProdConinvolutions_of_norm_det_eq_one`,
  `isProdConinvolutions_four_iff_norm_det_eq_one`, `not_isProdConinvolutions_of_norm_det_ne_one`,
  `not_isProdConinvolutions_two_smul_one_fin_one`: four-coninvolution decomposition for
  $|\det(L(g))| = 1$ and the $|\det(L(g))| \ne 1$ obstruction (Theorem 1.5).
* `theorem_two_nonvacuity_witness`, `theorem_three_nonvacuity_witness`: explicit intended-domain
  witnesses in $\mathrm{Aff}(2, \mathbb{C})$ and $\mathrm{Aff}(5, \mathbb{C})$.

## Source correspondence

* `DGM-3.tex` (`arXiv:2603.10719v1`):
  - Section 1, Theorem 1.4 (lines 339–343) and Section 4.1 proof (lines 842–881):
    `isProdConinvolutions_three_iff_exists_isConsimilar_two`.
  - Section 1, Theorem 1.5 (lines 345–348), remark (lines 349–350), and Section 5.1
    proof (lines 936–976): `isProdConinvolutions_four_of_norm_det_eq_one`,
    `exists_le_four_isProdConinvolutions_of_norm_det_eq_one`,
    `isProdConinvolutions_four_iff_norm_det_eq_one`, `not_isProdConinvolutions_of_norm_det_ne_one`.
  - Section 4, Lemma 4.1 (lines 773–800): `isProdConinvolutions_odd_of_isConsimilar`,
    `isProdConinvolutions_odd_consimilar_iff`.
  - Section 4, Lemma 4.3 (lines 806–841): `isConinvolution_iff_exists_mul_inv_conjAff`.
  - Section 5, Lemma 5.1 (lines 883–903): `isProdConinvolutions_even_conj_iff`.
  - Section 5, Remark 5.2 and Example 5.3 (lines 904–932): `isConinvolution_translation_iff`,
    `conj_translation_eq`, `translation_conj_add_star_eq`, `isConinvolution_fin_zero`,
    `not_conj_invariant_isConinvolution`.

## Formalization Notes

* `DGM-3.tex` lines 908–932 (Example 5.3) state that coninvolutions are not conjugacy invariant in
  $\mathrm{Aff}(n, \mathbb{C})$, implicitly assuming $n \ge 1$. For $n = 0$,
  $\mathrm{Aff}(0, \mathbb{C})$ is trivial so every element is a coninvolution
  (`isConinvolution_fin_zero`); `not_conj_invariant_isConinvolution` makes `1 ≤ n` explicit.
-/

public section

namespace Papers.arxiv_2603_10719

open scoped Matrix

/-! ### Section 4: Products of three coninvolutions -/

section ThreeConinvolutions

private lemma odd_prod_consimilar {n : ℕ} (h : AffComplex n) :
    ∀ (m : ℕ) (l : List (AffComplex n)),
      l.length = 2 * m + 1 →
      (∀ a ∈ l, IsConinvolution a) →
      IsProdConinvolutions (2 * m + 1) (h * l.prod * (conjAff h)⁻¹)
  | 0, l, hlen, hl => by
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp only [List.length_nil, mul_zero, zero_add] at hlen; omega
    · have ha : IsConinvolution a := hl a List.mem_cons_self
      refine ⟨[h * a * (conjAff h)⁻¹], rfl, ?_, by simp⟩
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ha.consimilar h
    · simp only [List.length_cons, mul_zero, zero_add] at hlen; omega
  | m + 1, l, hlen, hl => by
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hlen <;>
      try omega
    have ha : IsConinvolution a := hl a (by simp)
    have hb : IsConinvolution b := hl b (by simp)
    have ht_len : t.length = 2 * m + 1 := by omega
    have ht_con : ∀ x ∈ t, IsConinvolution x := fun x hx ↦ hl x (by simp [hx])
    rcases odd_prod_consimilar h m t ht_len ht_con with ⟨l', hl'_len, hl'_con, hl'_prod⟩
    have ha' : IsConinvolution (h * a * (conjAff h)⁻¹) := ha.consimilar h
    have hb' : IsConinvolution (conjAff h * b * h⁻¹) := by
      have hc := hb.consimilar (conjAff h)
      simpa only [conjAff_conjAff] using hc
    refine ⟨(h * a * (conjAff h)⁻¹) :: (conjAff h * b * h⁻¹) :: l', by simp [hl'_len]; omega,
      ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · exact ha'
      · exact hb'
      · exact hl'_con x hx'
    · simp only [List.prod_cons, hl'_prod]
      group

/-- If $g \in \mathrm{Aff}(n, \mathbb{C})$ is a product of $2m + 1$ coninvolutions, then any
element consimilar to $g$ is also a product of $2m + 1$ coninvolutions. -/
theorem isProdConinvolutions_odd_of_isConsimilar {n m : ℕ} {g g' : AffComplex n}
    (hg : IsProdConinvolutions (2 * m + 1) g) (hsim : IsConsimilar g g') :
    IsProdConinvolutions (2 * m + 1) g' := by
  rcases hg with ⟨l, hlen, hl, rfl⟩
  rcases hsim with ⟨h, rfl⟩
  exact odd_prod_consimilar h m l hlen hl

/-- Being a product of $2m + 1$ coninvolutions is invariant under consimilarity in
$\mathrm{Aff}(n, \mathbb{C})$. -/
theorem isProdConinvolutions_odd_consimilar_iff {n m : ℕ} {g g' : AffComplex n}
    (hsim : IsConsimilar g g') :
    IsProdConinvolutions (2 * m + 1) g ↔ IsProdConinvolutions (2 * m + 1) g' :=
  ⟨fun h ↦ isProdConinvolutions_odd_of_isConsimilar h hsim,
    fun h ↦ isProdConinvolutions_odd_of_isConsimilar h ((equivalence_isConsimilar n).symm hsim)⟩

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is a coninvolution if and only
if there exists $h \in \mathrm{Aff}(n, \mathbb{C})$ such that $g = h \overline{h}^{-1}$. -/
theorem isConinvolution_iff_exists_mul_inv_conjAff {n : ℕ} (g : AffComplex n) :
    IsConinvolution g ↔ ∃ h : AffComplex n, g = h * (conjAff h)⁻¹ := by
  constructor
  · intro hg
    set A := linearPart g
    set v := transPart g
    have hg_pair : affOfPair A v = g := affOfPair_linearPart_transPart g
    have hcon_pair : IsConinvolution (affOfPair A v) := by rwa [hg_pair]
    rcases (isConinvolution_affOfPair_iff A v).mp hcon_pair with ⟨hA, hv⟩
    have hAcon : A.1.IsConinvolutory := (Matrix.isConinvolutory_iff).mpr hA
    rcases (Matrix.isConinvolutory_iff_exists_mul_inv_map_star A.1).mp hAcon with ⟨B, hB⟩
    let h : AffComplex n := affOfPair B ((2 : ℂ)⁻¹ • v)
    refine ⟨h, ?_⟩
    have hAB : A.1 * B.1.map star = B.1 := by
      have hBB : B⁻¹.1.map star * B.1.map star = 1 := by
        have hmul : (B⁻¹.1 * B.1).map star = B⁻¹.1.map star * B.1.map star := by
          ext a b
          simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
        rw [← hmul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        ext a b
        simp only [Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
      calc A.1 * B.1.map star
          = B.1 * (B⁻¹.1.map star * B.1.map star) := by rw [hB, Matrix.mul_assoc]
        _ = B.1 := by rw [hBB, Matrix.mul_one]
    have hgh : g * conjAff h = h := by
      rw [← hg_pair]
      dsimp only [h]
      rw [conjAff_affOfPair, affOfPair_mul, affOfPair_inj]
      refine ⟨Units.ext ?_, ?_⟩
      · simpa only [Units.val_mul, conjGL_val] using hAB
      · have hstar_half : star ((2 : ℂ)⁻¹ • v) = (2 : ℂ)⁻¹ • star v := by
          ext i
          simp
        rw [hstar_half, Matrix.mulVec_smul]
        have hAv : A.1 *ᵥ star v = -v := eq_neg_of_add_eq_zero_left hv
        rw [hAv]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
    calc g = g * conjAff h * (conjAff h)⁻¹ := (mul_inv_cancel_right g (conjAff h)).symm
      _ = h * (conjAff h)⁻¹ := by rw [hgh]
  · rintro ⟨h, rfl⟩
    rw [isConinvolution_def, map_mul, map_inv, conjAff_conjAff]
    group

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ can be expressed as a product
of three coninvolutions if and only if $g$ is consimilar to a product of two coninvolutory
affine transformations. -/
theorem isProdConinvolutions_three_iff_exists_isConsimilar_two {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 3 g ↔
      ∃ g' : AffComplex n, IsConsimilar g g' ∧ IsProdConinvolutions 2 g' := by
  rw [isProdConinvolutions_three_iff]
  constructor
  · rintro ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, rfl⟩
    rcases (isConinvolution_iff_exists_mul_inv_conjAff g₁).mp hg₁ with ⟨h, rfl⟩
    refine ⟨h⁻¹ * (h * (conjAff h)⁻¹ * g₂ * g₃) * conjAff h, ?_, ?_⟩
    · refine ⟨h⁻¹, ?_⟩
      simp only [map_inv, inv_inv]
    · rw [isProdConinvolutions_two_iff]
      refine ⟨(conjAff h)⁻¹ * g₂ * h, h⁻¹ * g₃ * conjAff h, ?_, ?_, ?_⟩
      · have hc := hg₂.consimilar (conjAff h)⁻¹
        simpa only [map_inv, conjAff_conjAff, inv_inv] using hc
      · have hc := hg₃.consimilar h⁻¹
        simpa only [map_inv, inv_inv] using hc
      · group
  · rintro ⟨g', ⟨h, hg'⟩, hprod⟩
    rw [isProdConinvolutions_two_iff] at hprod
    rcases hprod with ⟨g₁, g₂, hg₁, hg₂, hmul⟩
    have hg_eq : g = h⁻¹ * (g₁ * g₂) * conjAff h := by
      rw [hmul, hg']
      group
    refine ⟨h⁻¹ * g₁ * conjAff h, (conjAff h)⁻¹ * g₂ * h, h⁻¹ * conjAff h, ?_, ?_, ?_, ?_⟩
    · have hc := hg₁.consimilar h⁻¹
      simpa only [map_inv, inv_inv] using hc
    · have hc := hg₂.consimilar (conjAff h)⁻¹
      simpa only [map_inv, conjAff_conjAff, inv_inv] using hc
    · refine (isConinvolution_iff_exists_mul_inv_conjAff _).mpr ⟨h⁻¹, ?_⟩
      simp only [map_inv, inv_inv]
    · rw [hg_eq]
      group

end ThreeConinvolutions

/-! ### Section 5: Even products, conjugation non-invariance, and four coninvolutions -/

section FourConinvolutions

private lemma even_prod_conj {n : ℕ} (h : AffComplex n) :
    ∀ (m : ℕ) (l : List (AffComplex n)),
      l.length = 2 * m →
      (∀ a ∈ l, IsConinvolution a) →
      IsProdConinvolutions (2 * m) (h * l.prod * h⁻¹)
  | 0, l, hlen, _ => by
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil, mul_one, mul_inv_cancel]
    exact (isProdConinvolutions_zero_iff 1).mpr rfl
  | m + 1, l, hlen, hl => by
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hlen <;>
      try omega
    have ha : IsConinvolution a := hl a (by simp)
    have hb : IsConinvolution b := hl b (by simp)
    have ht_len : t.length = 2 * m := by omega
    have ht_con : ∀ x ∈ t, IsConinvolution x := fun x hx ↦ hl x (by simp [hx])
    have hab : IsProdConinvolutions 2 (a * b) :=
      (isProdConinvolutions_two_iff _).mpr ⟨a, b, ha, hb, rfl⟩
    have hab_conj : IsProdConinvolutions 2 (h * (a * b) * h⁻¹) :=
      (isStronglyCReversible_iff_isProdConinvolutions_two _).mp
        ((isStronglyCReversible_conj_iff h (a * b)).mpr
          ((isStronglyCReversible_iff_isProdConinvolutions_two _).mpr hab))
    have ht_conj : IsProdConinvolutions (2 * m) (h * t.prod * h⁻¹) :=
      even_prod_conj h m t ht_len ht_con
    have hmul := isProdConinvolutions_mul hab_conj ht_conj
    have heq : h * (a :: b :: t).prod * h⁻¹ = (h * (a * b) * h⁻¹) * (h * t.prod * h⁻¹) := by
      simp only [List.prod_cons]
      group
    have hnum : 2 + 2 * m = 2 * (m + 1) := by omega
    rwa [← heq, hnum] at hmul

/-- Being a product of $2m$ coninvolutions is invariant under conjugation in
$\mathrm{Aff}(n, \mathbb{C})$. -/
theorem isProdConinvolutions_even_conj_iff {n m : ℕ} (h g : AffComplex n) :
    IsProdConinvolutions (2 * m) (h * g * h⁻¹) ↔ IsProdConinvolutions (2 * m) g := by
  constructor
  · rintro ⟨l, hlen, hl, hprod⟩
    have hback := even_prod_conj h⁻¹ m l hlen hl
    rw [hprod] at hback
    have heq : h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g := by group
    rwa [heq] at hback
  · rintro ⟨l, hlen, hl, rfl⟩
    exact even_prod_conj h m l hlen hl

/-- A pure translation $(I_n, v) \in \mathrm{Aff}(n, \mathbb{C})$ is a coninvolution if and only
if $v + \overline{v} = 0$. -/
theorem isConinvolution_translation_iff {n : ℕ} (v : Fin n → ℂ) :
    IsConinvolution (affOfPair 1 v) ↔ v + star v = 0 := by
  rw [isConinvolution_affOfPair_iff]
  simp [add_comm]

/-- Conjugating a pure translation $(I_n, v)$ by $(A, 0)$ yields $(I_n, A v)$. -/
theorem conj_translation_eq {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    affOfPair A 0 * affOfPair 1 v * (affOfPair A 0)⁻¹ = affOfPair 1 (A.1 *ᵥ v) := by
  simp [Matrix.mulVec_zero]

/-- For a purely imaginary vector $v$ ($v + \overline{v} = 0$), the sum
$A v + \overline{A v}$ equals $(A - \overline{A}) v$. -/
theorem translation_conj_add_star_eq {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {v : Fin n → ℂ} (hv : v + star v = 0) :
    A.1 *ᵥ v + star (A.1 *ᵥ v) = (A.1 - A.1.map star) *ᵥ v := by
  have hstar_v : star v = -v := eq_neg_of_add_eq_zero_right hv
  have hstar_Av : star (A.1 *ᵥ v) = A.1.map star *ᵥ star v := by
    ext i
    simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [hstar_Av, hstar_v, Matrix.mulVec_neg, Matrix.sub_mulVec, sub_eq_add_neg]

/-- Every affine transformation in $\mathrm{Aff}(0, \mathbb{C})$ is a coninvolution (showing
that the `1 ≤ n` hypothesis in `not_conj_invariant_isConinvolution` is necessary). -/
theorem isConinvolution_fin_zero (g : AffComplex 0) : IsConinvolution g := by
  rw [isConinvolution_def]
  exact AffineEquiv.ext fun _ ↦ funext fun i ↦ Fin.elim0 i

/-- For every $n \ge 1$, the property of being a coninvolution in $\mathrm{Aff}(n, \mathbb{C})$
is not invariant under conjugation. -/
theorem not_conj_invariant_isConinvolution {n : ℕ} (hn : 1 ≤ n) :
    ∃ g h : AffComplex n, IsConinvolution g ∧ ¬ IsConinvolution (h * g * h⁻¹) := by
  let v : Fin n → ℂ := fun _ ↦ Complex.I
  have hv : v + star v = 0 := by
    ext i
    simp [v]
  let A : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
      inv := (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
      val_inv := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        simp
      inv_val := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        simp }
  refine ⟨affOfPair 1 v, affOfPair A 0, (isConinvolution_translation_iff v).mpr hv, ?_⟩
  rw [conj_translation_eq, isConinvolution_translation_iff, translation_conj_add_star_eq A hv]
  intro hzero
  have h0 := congrFun hzero ⟨0, by omega⟩
  have hAv : A.1 *ᵥ v = fun _ ↦ (-1 : ℂ) := by
    ext i
    simp [A, v, Matrix.smul_mulVec]
  have hAbarv : A.1.map star *ᵥ v = fun _ ↦ (1 : ℂ) := by
    have hmap : A.1.map star = (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [A, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        RCLike.star_def, map_mul, Complex.conj_I]
      split_ifs <;> simp
    rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [v]
  rw [Matrix.sub_mulVec, hAv, hAbarv] at h0
  simp only [Pi.sub_apply, Pi.zero_apply] at h0
  norm_num at h0

private lemma det_eq_one_of_isNilpotent_sub_one {m : ℕ} (U : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hU : IsNilpotent (U.1 - 1)) :
    U.1.det = 1 := by
  have hUunip : LinearMap.GeneralLinearGroup.IsUnipotent (Matrix.GeneralLinearGroup.toLin U) :=
    (Matrix.isUnipotent_toLin_iff_isNilpotent_sub_one U).mpr hU
  obtain ⟨m₀, k, M, s, e₁, e, S, _, hconj⟩ :=
    Matrix.exists_isConj_unipotent_jordanMatrix U hUunip
  have hdet_conj : (S.1 * U.1 * S⁻¹.1).det = U.1.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have hS : S.1.det * S⁻¹.1.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc S.1.det * U.1.det * S⁻¹.1.det = U.1.det * (S.1.det * S⁻¹.1.det) := by ring
      _ = U.1.det := by rw [hS, mul_one]
  rw [← hdet_conj, hconj, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, Matrix.det_jordanMatrix]
  refine Finset.prod_eq_one fun i _ ↦ one_pow (s i)

private lemma isProdConinvolutions_of_matrix_isProdConinvolutory {m k : ℕ}
    {T : Matrix.GeneralLinearGroup (Fin m) ℂ} (hT : T.1.IsProdConinvolutory k) :
    IsProdConinvolutions k (affOfPair T 0) := by
  rcases hT with ⟨l, hlen, hl, hprod⟩
  have hl_lift : ∀ (u : List (Matrix (Fin m) (Fin m) ℂ)),
      (∀ M ∈ u, M.IsConinvolutory) →
      ∃ l' : List (AffComplex m),
        l'.length = u.length ∧
        (∀ a ∈ l', IsConinvolution a) ∧
        (linearPart l'.prod).1 = u.prod ∧
        transPart l'.prod = 0 := by
    intro u
    induction u with
    | nil =>
      intro _
      exact ⟨[], rfl, fun _ h ↦ by simp at h, by simp, by simp⟩
    | cons M t ih =>
      intro hu
      have hM : M.IsConinvolutory := hu M List.mem_cons_self
      let Mu : Matrix.GeneralLinearGroup (Fin m) ℂ := hM.isUnit.unit
      have hMu_con : IsConinvolution (affOfPair Mu 0) := by
        rw [isConinvolution_affOfPair_iff]
        refine ⟨(Matrix.isConinvolutory_iff).mp hM, by simp⟩
      rcases ih (fun X hX ↦ hu X (List.mem_cons_of_mem M hX)) with
        ⟨l', hl'_len, hl'_con, hl'_lin, hl'_tr⟩
      refine ⟨affOfPair Mu 0 :: l', by simp [hl'_len], ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hMu_con
        · exact hl'_con a ha'
      · simp only [List.prod_cons, linearPart_mul, linearPart_affOfPair, Units.val_mul, hl'_lin]
        rfl
      · rw [List.prod_cons, transPart_mul, hl'_tr, transPart_affOfPair, Matrix.mulVec_zero,
          add_zero]
  rcases hl_lift l hl with ⟨l', hl'_len, hl'_con, hl'_lin, hl'_tr⟩
  refine ⟨l', hl'_len.trans hlen, hl'_con, ?_⟩
  rw [← affOfPair_linearPart_transPart l'.prod, affOfPair_inj]
  exact ⟨Units.ext (hl'_lin.trans hprod), hl'_tr⟩

/-- Every affine transformation $g = (A, v) \in \mathrm{Aff}(n, \mathbb{C})$ with
$|\det(A)| = 1$ can be expressed as a product of four coninvolutions. -/
theorem isProdConinvolutions_four_of_norm_det_eq_one {n : ℕ} {g : AffComplex n}
    (hdet : ‖(linearPart g).1.det‖ = 1) :
    IsProdConinvolutions 4 g := by
  obtain ⟨m₁, m₂, e, T, U, vU, k, _, _, hU, hconj⟩ :=
    exists_conj_decomp_no_eig_one_unipotent g
  have h4_iff : IsProdConinvolutions 4 g ↔
      IsProdConinvolutions 4 (fromBlocksAff (affOfPair T 0) (affOfPair U vU)) := by
    have h1 := (isProdConinvolutions_even_conj_iff (m := 2) k g).symm
    change IsProdConinvolutions 4 g ↔ IsProdConinvolutions 4 (k * g * k⁻¹) at h1
    rw [h1, hconj, isProdConinvolutions_reindexAff_iff]
  rw [h4_iff]
  have hlin_conj : (linearPart (k * g * k⁻¹)).1.det = (linearPart g).1.det := by
    simp only [linearPart_mul, linearPart_inv, Units.val_mul, Matrix.det_mul]
    have hk : (linearPart k).1.det * (linearPart k)⁻¹.1.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc (linearPart k).1.det * (linearPart g).1.det * (linearPart k)⁻¹.1.det
        = (linearPart g).1.det * ((linearPart k).1.det * (linearPart k)⁻¹.1.det) := by ring
      _ = (linearPart g).1.det := by rw [hk, mul_one]
  have hdet_TU : (linearPart g).1.det = T.1.det * U.1.det := by
    rw [← hlin_conj, hconj, linearPart_reindexAff, Matrix.det_reindex_self,
      linearPart_fromBlocksAff, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      linearPart_affOfPair, linearPart_affOfPair]
  have hdetU : U.1.det = 1 := det_eq_one_of_isNilpotent_sub_one U hU
  have hdetT : ‖T.1.det‖ = 1 := by
    rw [hdet_TU, hdetU, mul_one] at hdet
    exact hdet
  have hT4 : IsProdConinvolutions 4 (affOfPair T 0) :=
    isProdConinvolutions_of_matrix_isProdConinvolutory
      (Matrix.isProdConinvolutory_four_of_norm_det_eq_one hdetT)
  have hU4 : IsProdConinvolutions 4 (affOfPair U vU) :=
    isProdConinvolutions_le (by omega)
      (isProdConinvolutions_two_of_isNilpotent_sub_one (affOfPair U vU) (by simpa using hU))
  exact fromBlocksAff_isProdConinvolutions hT4 hU4

/-- Every affine transformation $g = (A, v) \in \mathrm{Aff}(n, \mathbb{C})$ with
$|\det(A)| = 1$ can be expressed as a product of at most four coninvolutions. -/
theorem exists_le_four_isProdConinvolutions_of_norm_det_eq_one {n : ℕ} {g : AffComplex n}
    (hdet : ‖(linearPart g).1.det‖ = 1) :
    ∃ k ≤ 4, IsProdConinvolutions k g :=
  ⟨4, le_rfl, isProdConinvolutions_four_of_norm_det_eq_one hdet⟩

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is a product of four
coninvolutions if and only if $|\det(L(g))| = 1$. -/
theorem isProdConinvolutions_four_iff_norm_det_eq_one {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 4 g ↔ ‖(linearPart g).1.det‖ = 1 :=
  ⟨fun h ↦ h.norm_det_linearPart, isProdConinvolutions_four_of_norm_det_eq_one⟩

/-- No affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ with $|\det(L(g))| \ne 1$ can
be expressed as a product of $k$ coninvolutions for any $k \in \mathbb{N}$. -/
theorem not_isProdConinvolutions_of_norm_det_ne_one {n : ℕ} {g : AffComplex n}
    (hdet : ‖(linearPart g).1.det‖ ≠ 1) (k : ℕ) :
    ¬ IsProdConinvolutions k g :=
  fun h ↦ hdet h.norm_det_linearPart

/-- Concrete obstruction witness in $\mathrm{Aff}(1, \mathbb{C})$: scaling by $2$ has
$|\det(2 I_1)| = 2 \ne 1$ and cannot be written as a product of $k$ coninvolutions for any
$k \in \mathbb{N}$. -/
theorem not_isProdConinvolutions_two_smul_one_fin_one (k : ℕ) :
    let A : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      { val := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
        inv := (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
        val_inv := by ext i j; fin_cases i; fin_cases j; norm_num
        inv_val := by ext i j; fin_cases i; fin_cases j; norm_num }
    ¬ IsProdConinvolutions k (affOfPair A 0) := by
  intro A
  refine not_isProdConinvolutions_of_norm_det_ne_one ?_ k
  simp [A]

end FourConinvolutions

/-! ### Intended-domain non-vacuity witnesses -/

section Witnesses

private noncomputable def diagThreeUnitDetGL : Matrix.GeneralLinearGroup (Fin 3) ℂ where
  val := Matrix.diagonal ![(2 : ℂ), (2 : ℂ), (4 : ℂ)⁻¹]
  inv := Matrix.diagonal ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹, (4 : ℂ)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Non-vacuity witness in $\mathrm{Aff}(2, \mathbb{C})$ for the three-coninvolution
characterization: an explicit affine transformation with nontrivial unipotent linear part and
nonzero complex translation that is a product of three coninvolutions and consimilar to a
product of two coninvolutions. -/
theorem theorem_two_nonvacuity_witness :
    ∃ g : AffComplex 2,
      linearPart g ≠ 1 ∧
      transPart g ≠ 0 ∧
      ‖(linearPart g).1.det‖ = 1 ∧
      IsProdConinvolutions 3 g ∧
      ∃ g' : AffComplex 2, IsConsimilar g g' ∧ IsProdConinvolutions 2 g' := by
  let g : AffComplex 2 := affOfPair (jordanBlockOneGL 2) ![(1 : ℂ), Complex.I]
  have hlin_ne : linearPart g ≠ 1 := by
    intro h1
    have h01 := congrFun (congrFun (congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ ↦ M.1) h1)
      0) 1
    simp [g, jordanBlockOneGL_val, Matrix.jordanBlock_apply] at h01
  have htr_ne : transPart g ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    simp [g] at h0'
  have h2 : IsProdConinvolutions 2 g :=
    (isStronglyCReversible_iff_isProdConinvolutions_two g).mp
      (isStronglyCReversible_jordanBlock_one 2 ![(1 : ℂ), Complex.I])
  have h3 : IsProdConinvolutions 3 g := isProdConinvolutions_le (by omega) h2
  exact ⟨g, hlin_ne, htr_ne, h3.norm_det_linearPart, h3,
    (isProdConinvolutions_three_iff_exists_isConsimilar_two g).mp h3⟩

/-- Non-vacuity witness in $\mathrm{Aff}(5, \mathbb{C})$ for the four-coninvolution theorem:
$(\mathrm{diag}(2, 2, 1/4), 0) \oplus (J(1, 2), (1, i))$ has $|\det(L(g))| = 1$, nonzero complex
translation, is a product of four coninvolutions, and is not a product of two coninvolutions
(since $\mathrm{diag}(2, 2, 1/4) \oplus J(1, 2)$ has determinant $1$ but is not $c$-reversible). -/
theorem theorem_three_nonvacuity_witness :
    ∃ g : AffComplex 5,
      ‖(linearPart g).1.det‖ = 1 ∧
      transPart g ≠ 0 ∧
      IsProdConinvolutions 4 g ∧
      ¬ IsProdConinvolutions 2 g := by
  let g : AffComplex (3 + 2) :=
    fromBlocksAff (affOfPair diagThreeUnitDetGL 0)
      (affOfPair (jordanBlockOneGL 2) ![(1 : ℂ), Complex.I])
  have hdet_diag : diagThreeUnitDetGL.1.det = 1 := by
    simp only [diagThreeUnitDetGL, Matrix.det_diagonal, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hdet_g : (linearPart g).1.det = 1 := by
    simp only [g, linearPart_fromBlocksAff, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      linearPart_affOfPair, hdet_diag, jordanBlockOneGL_val, Matrix.det_jordanBlock, one_pow,
      mul_one]
  have hnorm_det : ‖(linearPart g).1.det‖ = 1 := by
    rw [hdet_g, norm_one]
  have htr_ne : transPart g ≠ 0 := by
    intro h0
    have h3 : transPart g (Fin.natAdd 3 0) = 0 := congrFun h0 (Fin.natAdd 3 0)
    rw [transPart_fromBlocksAff_natAdd] at h3
    simp at h3
  have hnot2 : ¬ IsProdConinvolutions 2 g := by
    intro h2
    have hrev : (linearPart g).1.IsConjReversible :=
      (isProdConinvolutions_two_iff_linearPart_isConjReversible g).mp h2
    rcases hrev with ⟨_, B, hB⟩
    have htr_eq : (linearPart g).1.trace = ((linearPart g).1⁻¹.map star).trace := by
      have h1 := congrArg Matrix.trace hB
      have hconj_tr : (B.1 * (linearPart g).1 * B⁻¹.1).trace = (linearPart g).1.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mul]
      rwa [hconj_tr] at h1
    have htrace_reind : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
        ((Matrix.fromBlocks M 0 0 N).reindex finSumFinEquiv finSumFinEquiv).trace =
          M.trace + N.trace := by
      intro M N
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp finSumFinEquiv.symm
        (fun x ↦ Matrix.fromBlocks M 0 0 N x x), Fintype.sum_sum_type]
      rfl
    have hinv_g : (linearPart g).1⁻¹ =
        (Matrix.fromBlocks diagThreeUnitDetGL⁻¹.1 0 0 (jordanBlockOneGL 2)⁻¹.1).reindex
          finSumFinEquiv finSumFinEquiv := by
      let φ := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 3) (n := 2))
      rw [show (linearPart g).1 =
          (Matrix.fromBlocks diagThreeUnitDetGL.1 0 0 (jordanBlockOneGL 2).1).reindex
            finSumFinEquiv finSumFinEquiv by
        simp [g, linearPart_fromBlocksAff]]
      refine Matrix.inv_eq_right_inv ?_
      change φ (Matrix.fromBlocks diagThreeUnitDetGL.1 0 0 (jordanBlockOneGL 2).1) *
        φ (Matrix.fromBlocks diagThreeUnitDetGL⁻¹.1 0 0 (jordanBlockOneGL 2)⁻¹.1) = 1
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have htr_lhs : (linearPart g).1.trace = (25 : ℂ) / 4 := by
      rw [show (linearPart g).1 =
          (Matrix.fromBlocks diagThreeUnitDetGL.1 0 0 (jordanBlockOneGL 2).1).reindex
            finSumFinEquiv finSumFinEquiv by
          simp [g, linearPart_fromBlocksAff],
        htrace_reind]
      have h1 : diagThreeUnitDetGL.1.trace = (17 : ℂ) / 4 := by
        simp only [diagThreeUnitDetGL, Matrix.trace_diagonal, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
      have h2' : (jordanBlockOneGL 2).1.trace = 2 := by
        simp only [jordanBlockOneGL_val, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
          Matrix.jordanBlock_apply, ↓reduceIte]
        norm_num
      rw [h1, h2']
      norm_num
    have htr_Jinv : ((jordanBlockOneGL 2)⁻¹.1).trace = 2 := by
      let JinvMat : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j : Fin 2 ↦
          match i.1, j.1 with
          | 0, 0 => (1 : ℂ)
          | 0, 1 => -1
          | 1, 0 => 0
          | _, _ => 1
      have hJinv : (jordanBlockOneGL 2)⁻¹.1 = JinvMat := by
        have hmul : (jordanBlockOneGL 2).1 * JinvMat = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [JinvMat, jordanBlockOneGL_val, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.jordanBlock_apply]
        calc (jordanBlockOneGL 2)⁻¹.1
            = (jordanBlockOneGL 2)⁻¹.1 * 1 := (Matrix.mul_one _).symm
          _ = (jordanBlockOneGL 2)⁻¹.1 * ((jordanBlockOneGL 2).1 * JinvMat) := by rw [← hmul]
          _ = ((jordanBlockOneGL 2)⁻¹.1 * (jordanBlockOneGL 2).1) * JinvMat := by
                rw [Matrix.mul_assoc]
          _ = JinvMat := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [hJinv]
      simp only [JinvMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.val_zero, Fin.val_one]
      norm_num
    have htr_rhs : ((linearPart g).1⁻¹.map star).trace = 7 := by
      have hmap_tr : ((linearPart g).1⁻¹.map star).trace = star ((linearPart g).1⁻¹.trace) := by
        simp [Matrix.trace, Matrix.diag_apply, star_sum]
      rw [hmap_tr, hinv_g, htrace_reind, htr_Jinv]
      have htr_diaginv : diagThreeUnitDetGL⁻¹.1.trace = 5 := by
        change (Matrix.diagonal ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹, (4 : ℂ)]).trace = 5
        rw [Matrix.trace_diagonal, Fin.sum_univ_three]
        norm_num
      rw [htr_diaginv]
      norm_num
    rw [htr_lhs, htr_rhs] at htr_eq
    norm_num at htr_eq
  exact ⟨g, hnorm_det, htr_ne, isProdConinvolutions_four_of_norm_det_eq_one hnorm_det, hnot2⟩

end Witnesses

end Papers.arxiv_2603_10719
