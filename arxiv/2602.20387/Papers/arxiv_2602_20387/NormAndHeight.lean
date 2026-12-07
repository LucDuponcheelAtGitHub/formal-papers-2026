module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Papers.arxiv_2602_20387.CharacteristicPoly
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Basic

/-!
# Auxiliary Rational Function, Algebraic Norms, and Weil Heights for $k$-Lucas Roots

This module formalizes the auxiliary rational function $f_k(x) = \frac{x - 1}{2 + (k + 1)(x - 2)}$,
its enclosure bounds at the dominant Pisot root $\alpha(k)$ of $\Psi_k(X)$, the algebraic norms
down to $\mathbb{Q}$ in $\mathbb{K} = \mathbb{Q}(\alpha(k))$, and the absolute logarithmic Weil
height bounds used in Baker–Matveev linear forms in logarithms from Herbert Batte,
"On Wagstaff primes in the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

## Main declarations

- `auxRatFun`, `auxRatFunC`: the real and complex auxiliary rational functions
  $f_k(x) = (x - 1) / (2 + (k + 1)(x - 2))$.
- `half_lt_auxRatFun_dominantRoot`, `auxRatFun_dominantRoot_le_three_fourths`: the localization
  bounds $1 / 2 < f_k(\alpha(k)) \le 3 / 4$ for all $k \ge 2$.
- `norm_dominantRoot_eq`, `abs_norm_dominantRoot_eq_one`, `norm_two_mul_dominantRoot_sub_one`,
  `norm_auxRatFun_dominantRoot`, `norm_prod_pos_and_le_one`, `abs_norm_prod_lt_one`: exact
  norm formulas in $\mathbb{Q}(\alpha(k)) / \mathbb{Q}$ and unit-magnitude bounds for $k \ge 3$.
- `absLogHeight₁_dominantRoot_eq`, `absLogHeight₁_auxRatFun_lt`, `absLogHeight₁_gammaTwo_lt`:
  exact value $h(\alpha(k)) = (\log \alpha(k)) / k$ and upper bounds
  $h(f_k(\alpha(k))) < 3 \log k$ and $h(3(2\alpha(k) - 1)f_k(\alpha(k))) < 9 \log k$.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eq. (2.6)):
  `auxRatFun`, `auxRatFunC`, `half_lt_auxRatFun_dominantRoot`,
  `auxRatFun_dominantRoot_le_three_fourths`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.2, Lemma 2.1):
  `norm_dominantRoot_eq`, `abs_norm_dominantRoot_eq_one`, `norm_two_mul_dominantRoot_sub_one`,
  `norm_auxRatFun_dominantRoot`, `norm_prod_pos_and_le_one`, `abs_norm_prod_lt_one`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.2, Eq. (2.10); Section 3.2.1, Lemma 3.1):
  `absLogHeight₁_dominantRoot_eq`, `absLogHeight₁_auxRatFun_lt`,
  `absLogHeight₁_gammaTwo_lt`.

## Formalization notes

- In `Wagstaff_k-Lucas_numbers.tex` (`arXiv:2602.20387v1`, Section 2.2, Lemma 2.1 item (ii),
  line 191, and its application in Lemma 3.1 lines 324–328), the alternating sign $(-1)^{k+1}$ is
  omitted on $N_{\mathbb{K}/\mathbb{Q}}(2\alpha - 1) = (-1)^{k+1}(2^{k+1} - 3)$ (for $k = 2$,
  $N(2\alpha - 1) = -5 \ne 5$; see `norm_two_mul_dominantRoot_two_sub_one_ne`). The Lean theorems
  record the exact signed norm and use absolute values of norms in the nonvanishing proof.
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2602_20387

section AuxiliaryRationalFunction

/-- The real auxiliary rational function $f_k(x) = \frac{x - 1}{2 + (k + 1)(x - 2)}$ appearing in
the Binet formula for the $k$-generalized Lucas sequence. -/
@[expose] noncomputable def auxRatFun (k : ℕ) (x : ℝ) : ℝ :=
  (x - 1) / (2 + ((k : ℝ) + 1) * (x - 2))

/-- Definitional unfolding of `auxRatFun`. -/
theorem auxRatFun_def (k : ℕ) (x : ℝ) :
    auxRatFun k x = (x - 1) / (2 + ((k : ℝ) + 1) * (x - 2)) := rfl

/-- The complex auxiliary rational function $f_k(z) = \frac{z - 1}{2 + (k + 1)(z - 2)}$. -/
@[expose] noncomputable def auxRatFunC (k : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / (2 + ((k : ℂ) + 1) * (z - 2))

/-- Definitional unfolding of `auxRatFunC`. -/
theorem auxRatFunC_def (k : ℕ) (z : ℂ) :
    auxRatFunC k z = (z - 1) / (2 + ((k : ℂ) + 1) * (z - 2)) := rfl

/-- Coercing `auxRatFun k x` to `ℂ` agrees with `auxRatFunC k (x : ℂ)`. -/
@[simp]
theorem ofReal_auxRatFun (k : ℕ) (x : ℝ) :
    (auxRatFun k x : ℂ) = auxRatFunC k (x : ℂ) := by
  simp [auxRatFun, auxRatFunC]

private lemma succ_lt_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 1 < 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (2 + (m + 1)) = 2 * 2 ^ (2 + m) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ']
    omega

private lemma three_mul_sub_one_le_two_pow {k : ℕ} (hk : 3 ≤ k) : 3 * k - 1 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (3 + (m + 1)) = 2 * 2 ^ (3 + m) := by
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega, pow_succ']
    omega

/-- For `2 ≤ k`, the denominator `2 + (k + 1) * (dominantRoot k - 2)` of `auxRatFun` is
strictly positive. -/
theorem two_add_succ_mul_dominantRoot_sub_two_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < 2 + ((k : ℝ) + 1) * (dominantRoot k - 2) := by
  have hlow := two_mul_one_sub_inv_two_pow_lt_dominantRoot hk
  have hsub : 2 - dominantRoot k < 2 * (2 : ℝ)⁻¹ ^ k := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt_pow : ((k : ℝ) + 1) < (2 : ℝ) ^ k := by exact_mod_cast succ_lt_two_pow hk
  have hprod_lt : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k < 1 := by
    have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
  nlinarith

/-- Strict lower bound `1 / 2 < auxRatFun k (dominantRoot k)` for all `2 ≤ k`. -/
theorem half_lt_auxRatFun_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 < auxRatFun k (dominantRoot k) := by
  rw [auxRatFun, lt_div_iff₀ (two_add_succ_mul_dominantRoot_sub_two_pos hk)]
  have hlt2 := dominantRoot_lt_two hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

private lemma eight_fifths_le_dominantRoot_two : (8 / 5 : ℝ) ≤ dominantRoot 2 := by
  refine le_csSup ⟨2, fun _ h ↦ h.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [charPoly_def, Polynomial.aeval_sub, Polynomial.aeval_X_pow, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- Upper bound `auxRatFun k (dominantRoot k) ≤ 3 / 4` for all `2 ≤ k`. -/
theorem auxRatFun_dominantRoot_le_three_fourths {k : ℕ} (hk : 2 ≤ k) :
    auxRatFun k (dominantRoot k) ≤ 3 / 4 := by
  rw [auxRatFun, div_le_iff₀ (two_add_succ_mul_dominantRoot_sub_two_pos hk)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · push_cast
    linarith [eight_fifths_le_dominantRoot_two]
  · have hlow := two_mul_one_sub_inv_two_pow_lt_dominantRoot hk
    have hk_le : 3 * (k : ℝ) - 1 ≤ (2 : ℝ) ^ k := by
      have hnat := three_mul_sub_one_le_two_pow hk3
      have hcast : ((3 * k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
      have hsub : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [hsub] at hcast
    have hprod_le : (3 * (k : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
      have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
    have hk3_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith

/-- For `2 ≤ k`, `0 < auxRatFun k (dominantRoot k)`. -/
theorem auxRatFun_dominantRoot_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < auxRatFun k (dominantRoot k) :=
  lt_trans (by norm_num) (half_lt_auxRatFun_dominantRoot hk)

/-- For `2 ≤ k`, `auxRatFun k (dominantRoot k) ≠ 0`. -/
theorem auxRatFun_dominantRoot_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    auxRatFun k (dominantRoot k) ≠ 0 :=
  (auxRatFun_dominantRoot_pos hk).ne'

end AuxiliaryRationalFunction

section Norms

private lemma isIntegral_dominantRoot_complex {k : ℕ} (hk : 2 ≤ k) :
    IsIntegral ℚ (dominantRoot k : ℂ) :=
  ((isIntegral_dominantRoot hk).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)).tower_top

private lemma norm_smul_rat {K : Type*} [Field K] [Algebra ℚ K] (q : ℚ) (x : K) :
    Algebra.norm ℚ (q • x) = q ^ Module.finrank ℚ K * Algebra.norm ℚ x := by
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap]

private lemma norm_gen_sub_algebraMap {k : ℕ} (hk : 2 ≤ k) (q : ℚ) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ (dominantRoot k : ℂ) -
      algebraMap ℚ ℚ⟮(dominantRoot k : ℂ)⟯ q) =
      (-1 : ℚ) ^ k * (charPoly ℚ k).eval q := by
  classical
  set αC : ℂ := (dominantRoot k : ℂ)
  let K := ℚ⟮αC⟯
  have hint : IsIntegral ℚ αC := isIntegral_dominantRoot_complex hk
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  have : NumberField K := {}
  let αK : K := AdjoinSimple.gen ℚ αC
  let pb := adjoin.powerBasis hint
  have hpb_gen : pb.gen = αK := adjoin.powerBasis_gen hint
  have hmin_αK : minpoly ℚ αK = charPoly ℚ k := by
    have hval : minpoly ℚ (K.val αK) = minpoly ℚ αK :=
      minpoly.algHom_eq K.val Subtype.val_injective αK
    rw [← hval]
    exact minpoly_rat_dominantRoot_complex hk
  have hmin_pb : minpoly ℚ pb.gen = charPoly ℚ k := by
    rw [hpb_gen]; exact hmin_αK
  let s : Multiset ℂ := (charPoly ℚ k).aroots ℂ
  have hchar_ne : charPoly ℚ k ≠ 0 := charPoly_ne_zero ℚ k
  have hnd : s.Nodup := nodup_roots (irreducible_charPoly_rat hk).separable.map
  have hcard : s.card = k := by
    have hsplits : ((charPoly ℚ k).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    rw [show s = ((charPoly ℚ k).map (algebraMap ℚ ℂ)).roots from rfl,
      ← hsplits.natDegree_eq_card_roots, natDegree_map, charPoly_natDegree (by omega)]
  let e : (K →ₐ[ℚ] ℂ) ≃ s.toFinset :=
    pb.liftEquiv.trans
      { toFun := fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr
          (mem_aroots.mpr ⟨hchar_ne, hmin_pb ▸ x.2⟩)⟩
        invFun := fun z ↦ ⟨z.1, hmin_pb.symm ▸ (mem_aroots.mp (Multiset.mem_toFinset.mp z.2)).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  have he_apply (σ : K →ₐ[ℚ] ℂ) : ((e σ).1 : ℂ) = σ αK := by
    change σ pb.gen = σ αK
    rw [hpb_gen]
  have hprod_emb :
      algebraMap ℚ ℂ (Algebra.norm ℚ (αK - algebraMap ℚ K q)) =
        (s.map fun z ↦ z - (q : ℂ)).prod := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (αK - algebraMap ℚ K q)]
    have hrew : ∏ σ : K →ₐ[ℚ] ℂ, σ (αK - algebraMap ℚ K q) =
        ∏ σ : K →ₐ[ℚ] ℂ, ((e σ).1 - (q : ℂ)) := by
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [map_sub, AlgHom.commutes, he_apply]; rfl
    rw [hrew, Fintype.prod_equiv e (fun σ ↦ ((e σ).1 - (q : ℂ))) (fun x ↦ (x.1 : ℂ) - (q : ℂ))
      (fun _ ↦ rfl), Finset.prod_coe_sort s.toFinset (fun z ↦ z - (q : ℂ)),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  have hchar_splits : (charPoly ℂ k).Splits := IsAlgClosed.splits _
  have hs_eq : s = (charPoly ℂ k).roots := by
    simp [s, Polynomial.aroots_def, map_charPoly]
  have hchar_prod : charPoly ℂ k = (s.map fun z ↦ X - C z).prod := by
    rw [hs_eq]
    exact hchar_splits.eq_prod_roots_of_monic (charPoly_monic ℂ k)
  have heval_q : algebraMap ℚ ℂ ((charPoly ℚ k).eval q) = (s.map fun z ↦ (q : ℂ) - z).prod := by
    have h1 : algebraMap ℚ ℂ ((charPoly ℚ k).eval q) = (charPoly ℂ k).eval (q : ℂ) := by
      rw [← map_charPoly (algebraMap ℚ ℂ) k, Polynomial.eval_map]
      exact (Polynomial.eval₂_hom (algebraMap ℚ ℂ) q).symm
    rw [h1, hchar_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hneg_prod : (s.map fun z ↦ (q : ℂ) - z).prod =
      (-1 : ℂ) ^ k * (s.map fun z ↦ z - (q : ℂ)).prod := by
    have hmap_neg : (s.map fun z ↦ (q : ℂ) - z) =
        (s.map fun z ↦ z - (q : ℂ)).map (fun w ↦ -w) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun z _ ↦ by simp
    rw [hmap_neg, Multiset.prod_map_neg, Multiset.card_map, hcard]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
  apply (algebraMap ℚ ℂ).injective
  rw [hprod_emb, map_mul, map_pow, map_neg, map_one, heval_q, hneg_prod, ← mul_assoc, hsign,
    one_mul]

private lemma charPoly_eval_half (k : ℕ) :
    (charPoly ℚ k).eval (1 / 2 : ℚ) = 3 * (2 : ℚ)⁻¹ ^ k - 2 := by
  have h := aeval_sub_one_mul_charPoly (R := ℚ) k (1 / 2 : ℚ)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.map_id] at h
  have hsub : (1 / 2 : ℚ) - 1 = -(1 / 2 : ℚ) := by norm_num
  rw [hsub] at h
  have hpow : (1 / 2 : ℚ) ^ (k + 1) - 2 * (1 / 2 : ℚ) ^ k + 1 =
      -(1 / 2 : ℚ) * (3 * (2 : ℚ)⁻¹ ^ k - 2) := by
    rw [pow_succ', one_div]; ring
  rw [hpow] at h
  exact mul_left_cancel₀ (by norm_num : -(1 / 2 : ℚ) ≠ 0) h

private lemma charPoly_eval_two_mul_div_succ {k : ℕ} (hk : 2 ≤ k) :
    (charPoly ℚ k).eval (2 * (k : ℚ) / ((k : ℚ) + 1)) =
      (((k : ℚ) + 1) ^ (k + 1) - (2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k) /
        (((k : ℚ) - 1) * ((k : ℚ) + 1) ^ k) := by
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkm1_ne : (k : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have h := aeval_sub_one_mul_charPoly (R := ℚ) k (2 * (k : ℚ) / ((k : ℚ) + 1))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.map_id] at h
  have hsub : 2 * (k : ℚ) / ((k : ℚ) + 1) - 1 = ((k : ℚ) - 1) / ((k : ℚ) + 1) := by
    field_simp; ring
  rw [hsub] at h
  have hrhs : (2 * (k : ℚ) / ((k : ℚ) + 1)) ^ (k + 1) -
      2 * (2 * (k : ℚ) / ((k : ℚ) + 1)) ^ k + 1 =
      (((k : ℚ) - 1) / ((k : ℚ) + 1)) *
        ((((k : ℚ) + 1) ^ (k + 1) - (2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k) /
          (((k : ℚ) - 1) * ((k : ℚ) + 1) ^ k)) := by
    rw [div_pow, div_pow, mul_pow, mul_pow, pow_succ ((k : ℚ) + 1) k, pow_succ (2 : ℚ) k,
      pow_succ (k : ℚ) k]
    field_simp
    ring
  rw [hrhs] at h
  exact mul_left_cancel₀ (div_ne_zero hkm1_ne hk1_ne) h

/-- In $\mathbb{K} = \mathbb{Q}(\alpha(k))$, the field norm of $\alpha(k)$ down to $\mathbb{Q}$
is $(-1)^{k+1}$. -/
theorem norm_dominantRoot_eq {k : ℕ} (hk : 2 ≤ k) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) = (-1 : ℚ) ^ (k + 1) := by
  have h := norm_gen_sub_algebraMap hk 0
  rw [map_zero, sub_zero, charPoly_eval_zero (by omega)] at h
  rw [h, pow_succ']
  ring

/-- Unit norm magnitude: $|N_{\mathbb{K}/\mathbb{Q}}(\alpha(k))| = 1$ for all $k \ge 2$. -/
theorem abs_norm_dominantRoot_eq_one {k : ℕ} (hk : 2 ≤ k) :
    |Algebra.norm ℚ (AdjoinSimple.gen ℚ (dominantRoot k : ℂ))| = 1 := by
  rw [norm_dominantRoot_eq hk, abs_pow, abs_neg, abs_one, one_pow]

/-- In $\mathbb{K} = \mathbb{Q}(\alpha(k))$,
$N_{\mathbb{K}/\mathbb{Q}}(2\alpha(k) - 1) = (-1)^{k+1}(2^{k+1} - 3)$. -/
theorem norm_two_mul_dominantRoot_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Algebra.norm ℚ (2 * AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) =
      (-1 : ℚ) ^ (k + 1) * ((2 : ℚ) ^ (k + 1) - 3) := by
  set αK := AdjoinSimple.gen ℚ (dominantRoot k : ℂ)
  have hfac : 2 * αK - 1 = (2 : ℚ) • (αK - algebraMap ℚ ℚ⟮(dominantRoot k : ℂ)⟯ (1 / 2 : ℚ)) := by
    rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
    ring
  rw [hfac, norm_smul_rat, finrank_adjoin_dominantRoot_complex hk,
    norm_gen_sub_algebraMap hk (1 / 2 : ℚ), charPoly_eval_half k]
  have hpow : (2 : ℚ) ^ k * ((-1 : ℚ) ^ k * (3 * (2 : ℚ)⁻¹ ^ k - 2)) =
      (-1 : ℚ) ^ k * (3 * ((2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ k) - 2 * (2 : ℚ) ^ k) := by ring
  have hinv : (2 : ℚ) ^ k * (2 : ℚ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_pow]
  rw [hpow, hinv, pow_succ', pow_succ']
  ring

/-- Counterexample at $k = 2$ showing $N_{\mathbb{Q}(\alpha_2)/\mathbb{Q}}(2\alpha_2 - 1) = -5
\ne 2^3 - 3 = 5$ (the sign $(-1)^{k+1}$ is essential for even $k$). -/
theorem norm_two_mul_dominantRoot_two_sub_one_ne :
    Algebra.norm ℚ (2 * AdjoinSimple.gen ℚ (dominantRoot 2 : ℂ) - 1) = -5 ∧
      Algebra.norm ℚ (2 * AdjoinSimple.gen ℚ (dominantRoot 2 : ℂ) - 1) ≠
        (2 : ℚ) ^ (2 + 1) - 3 := by
  rw [norm_two_mul_dominantRoot_sub_one (by decide : 2 ≤ 2)]
  norm_num

/-- In $\mathbb{K} = \mathbb{Q}(\alpha(k))$,
$N_{\mathbb{K}/\mathbb{Q}}(f_k(\alpha(k))) = \frac{(k - 1)^2}{2^{k+1} k^k - (k + 1)^{k+1}}$. -/
theorem norm_auxRatFun_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) /
      (2 + ((k : ℚ) + 1) * (AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 2))) =
      ((k : ℚ) - 1) ^ 2 / ((2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k - ((k : ℚ) + 1) ^ (k + 1)) := by
  set αK := AdjoinSimple.gen ℚ (dominantRoot k : ℂ)
  let K := ℚ⟮(dominantRoot k : ℂ)⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot_complex hk)
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkm1_ne : (k : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hnum : αK - 1 = αK - algebraMap ℚ K 1 := by simp
  have hden : 2 + ((k : K) + 1) * (αK - 2) =
      ((k : ℚ) + 1) • (αK - algebraMap ℚ K (2 * (k : ℚ) / ((k : ℚ) + 1))) := by
    rw [Algebra.smul_def, map_div₀, map_mul, map_ofNat, map_add, map_one, map_natCast]
    have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast hk1_ne
    field_simp
    ring
  have hden' : (2 + ((k : ℚ) + 1) * (αK - 2) : K) =
      ((k : ℚ) + 1) • (αK - algebraMap ℚ K (2 * (k : ℚ) / ((k : ℚ) + 1))) := by
    simpa [map_natCast] using hden
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv, hnum, hden',
    norm_smul_rat, finrank_adjoin_dominantRoot_complex hk,
    norm_gen_sub_algebraMap hk 1, charPoly_eval_one ℚ k,
    norm_gen_sub_algebraMap hk (2 * (k : ℚ) / ((k : ℚ) + 1)),
    charPoly_eval_two_mul_div_succ hk]
  have hsign_ne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hk1_pow_ne : ((k : ℚ) + 1) ^ k ≠ 0 := pow_ne_zero k hk1_ne
  field_simp
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

private lemma one_add_inv_pow_le_succ (k : ℕ) :
    (1 + ((k : ℝ) + 1)⁻¹) ^ (k + 1) ≤ (k : ℝ) + 2 := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hneg : (-2 : ℝ) ≤ -((k : ℝ) + 2)⁻¹ := by
    have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hbern := one_add_mul_le_pow hneg (k + 1)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
  have h1 : 1 + ((k + 1 : ℕ) : ℝ) * -((k : ℝ) + 2)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
    rw [hcast]; field_simp; ring
  rw [h1] at hbern
  have hprod : (1 + ((k : ℝ) + 1)⁻¹) * (1 + -((k : ℝ) + 2)⁻¹) = 1 := by
    field_simp; ring
  have hpow_prod : (1 + ((k : ℝ) + 1)⁻¹) ^ (k + 1) * (1 + -((k : ℝ) + 2)⁻¹) ^ (k + 1) = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hbase_pos : 0 < 1 + -((k : ℝ) + 2)⁻¹ := by
    have : 1 + -((k : ℝ) + 2)⁻¹ = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by field_simp; ring
    rw [this]; positivity
  nlinarith [pow_pos hbase_pos (k + 1), inv_mul_cancel₀ hk2_pos.ne']

private lemma succ_pow_succ_lt_two_pow_mul_pow {k : ℕ} (hk : 6 ≤ k) :
    ((k : ℚ) + 1) ^ (k + 1) < (2 : ℚ) ^ k * (k : ℚ) ^ k := by
  suffices hreal : ((k : ℝ) + 1) ^ (k + 1) < (2 : ℝ) ^ k * (k : ℝ) ^ k by exact_mod_cast hreal
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have hk_pos : (0 : ℝ) < ((6 + m : ℕ) : ℝ) := by positivity
  have hratio : (((6 + m : ℕ) : ℝ) + 1) ^ ((6 + m) + 1) ≤
      (((6 + m : ℕ) : ℝ) + 1) ^ 2 * ((6 + m : ℕ) : ℝ) ^ (6 + m) := by
    have hsplit : (((6 + m : ℕ) : ℝ) + 1) ^ ((6 + m) + 1) =
        (((6 + m : ℕ) : ℝ) + 1) * (((6 + m : ℕ) : ℝ) ^ (6 + m) *
          (1 + (((5 + m : ℕ) : ℝ) + 1)⁻¹) ^ ((5 + m) + 1)) := by
      have heq : (1 + (((5 + m : ℕ) : ℝ) + 1)⁻¹) =
          (((6 + m : ℕ) : ℝ) + 1) / ((6 + m : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [heq, div_pow, show (5 + m) + 1 = 6 + m by omega, pow_succ']
      field_simp
    have hb := one_add_inv_pow_le_succ (5 + m)
    have hb' : (1 + (((5 + m : ℕ) : ℝ) + 1)⁻¹) ^ ((5 + m) + 1) ≤ ((6 + m : ℕ) : ℝ) + 1 := by
      convert hb using 1; push_cast; ring
    have hnonneg : 0 ≤ (((6 + m : ℕ) : ℝ) + 1) * ((6 + m : ℕ) : ℝ) ^ (6 + m) := by positivity
    calc
      (((6 + m : ℕ) : ℝ) + 1) ^ ((6 + m) + 1)
          = (((6 + m : ℕ) : ℝ) + 1) * ((6 + m : ℕ) : ℝ) ^ (6 + m) *
              (1 + (((5 + m : ℕ) : ℝ) + 1)⁻¹) ^ ((5 + m) + 1) := by rw [hsplit]; ring
      _ ≤ (((6 + m : ℕ) : ℝ) + 1) * ((6 + m : ℕ) : ℝ) ^ (6 + m) *
              (((6 + m : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left hb' hnonneg
      _ = (((6 + m : ℕ) : ℝ) + 1) ^ 2 * ((6 + m : ℕ) : ℝ) ^ (6 + m) := by ring
  have hsq_lt : (((6 + m : ℕ) : ℝ) + 1) ^ 2 < (2 : ℝ) ^ (6 + m) := by
    suffices hnat : (6 + m + 1) ^ 2 < 2 ^ (6 + m) by exact_mod_cast hnat
    clear hk_pos hratio
    induction m with
    | zero => decide
    | succ m ih =>
      have hpow : 2 ^ (6 + (m + 1)) = 2 * 2 ^ (6 + m) := by
        rw [show 6 + (m + 1) = (6 + m) + 1 by omega, pow_succ']
      have hstep : (6 + (m + 1) + 1) ^ 2 ≤ 2 * (6 + m + 1) ^ 2 := by
        have h1 : 6 + (m + 1) + 1 = m + 8 := by omega
        have h2 : 6 + m + 1 = m + 7 := by omega
        rw [h1, h2]
        nlinarith
      omega
  exact hratio.trans_lt (mul_lt_mul_of_pos_right hsq_lt (pow_pos hk_pos _))

private lemma norm_prod_ratio_pos_and_lt_one {k : ℕ} (hk : 3 ≤ k) :
    0 < ((k : ℚ) - 1) ^ 2 * ((2 : ℚ) ^ (k + 1) - 3) /
      ((2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k - ((k : ℚ) + 1) ^ (k + 1)) ∧
    ((k : ℚ) - 1) ^ 2 * ((2 : ℚ) ^ (k + 1) - 3) /
      ((2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k - ((k : ℚ) + 1) ^ (k + 1)) < 1 := by
  have hnum_pos : 0 < ((k : ℚ) - 1) ^ 2 * ((2 : ℚ) ^ (k + 1) - 3) := by
    have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
    have hpow : (16 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
      exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (k + 1) from Nat.pow_le_pow_right (by decide) (by omega))
    nlinarith
  suffices hlt : ((k : ℚ) - 1) ^ 2 * ((2 : ℚ) ^ (k + 1) - 3) <
      (2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k - ((k : ℚ) + 1) ^ (k + 1) by
    have hden_pos : 0 < (2 : ℚ) ^ (k + 1) * (k : ℚ) ^ k - ((k : ℚ) + 1) ^ (k + 1) := by linarith
    exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hlt⟩
  rcases eq_or_lt_of_le hk with rfl | hk4
  · norm_num
  rcases eq_or_lt_of_le (show 4 ≤ k by omega) with rfl | hk5
  · norm_num
  rcases eq_or_lt_of_le (show 5 ≤ k by omega) with rfl | hk6
  · norm_num
  have h1 := succ_pow_succ_lt_two_pow_mul_pow (by omega : 6 ≤ k)
  have h2 : 2 * ((k : ℚ) - 1) ^ 2 < (k : ℚ) ^ k := by
    have hk_ge : (6 : ℚ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
    have hk3_le : (k : ℚ) ^ 3 ≤ (k : ℚ) ^ k :=
      pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ k)
    have hcub : 2 * ((k : ℚ) - 1) ^ 2 < (k : ℚ) ^ 3 := by nlinarith
    exact hcub.trans_le hk3_le
  have hpow2 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := pow_succ' 2 k
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  nlinarith

/-- For all $k \ge 2$,
$0 < |N_{\mathbb{K}/\mathbb{Q}}((2\alpha(k) - 1) f_k(\alpha(k)))| \le 1$. -/
theorem norm_prod_pos_and_le_one {k : ℕ} (hk : 2 ≤ k) :
    0 < |Algebra.norm ℚ ((2 * AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) *
      ((AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) /
        (2 + ((k : ℚ) + 1) * (AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 2))))| ∧
    |Algebra.norm ℚ ((2 * AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) *
      ((AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) /
        (2 + ((k : ℚ) + 1) * (AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 2))))| ≤ 1 := by
  rw [map_mul, norm_two_mul_dominantRoot_sub_one hk, norm_auxRatFun_dominantRoot hk,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← abs_mul,
    mul_div_assoc', mul_comm ((2 : ℚ) ^ (k + 1) - 3)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num
  · obtain ⟨hpos, hlt⟩ := norm_prod_ratio_pos_and_lt_one (by omega : 3 ≤ k)
    rw [abs_of_pos hpos]
    exact ⟨hpos, hlt.le⟩

/-- For all $k \ge 3$,
$|N_{\mathbb{K}/\mathbb{Q}}((2\alpha(k) - 1) f_k(\alpha(k)))| < 1$. -/
theorem abs_norm_prod_lt_one {k : ℕ} (hk : 3 ≤ k) :
    |Algebra.norm ℚ ((2 * AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) *
      ((AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 1) /
        (2 + ((k : ℚ) + 1) * (AdjoinSimple.gen ℚ (dominantRoot k : ℂ) - 2))))| < 1 := by
  have hk2 : 2 ≤ k := by omega
  rw [map_mul, norm_two_mul_dominantRoot_sub_one hk2, norm_auxRatFun_dominantRoot hk2,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← abs_mul,
    mul_div_assoc', mul_comm ((2 : ℚ) ^ (k + 1) - 3)]
  obtain ⟨hpos, hlt⟩ := norm_prod_ratio_pos_and_lt_one hk
  rwa [abs_of_pos hpos]

end Norms

section Heights

private lemma aeval_dominantRoot_int_complex {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.aeval (dominantRoot k : ℂ) (charPoly ℤ k) = 0 := by
  have hreal : Polynomial.aeval (dominantRoot k) (charPoly ℤ k) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_charPoly]
    simpa [Polynomial.aeval_def] using aeval_dominantRoot_eq_zero hk
  have hmap := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ ℝ ℂ) (dominantRoot k) (charPoly ℤ k)
  simpa [hreal] using hmap

private lemma aeval_dominantRoot_rat_complex {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.aeval (dominantRoot k : ℂ) (charPoly ℚ k) = 0 := by
  rw [← map_charPoly (algebraMap ℤ ℚ) k, Polynomial.aeval_map_algebraMap]
  exact aeval_dominantRoot_int_complex hk

private lemma aeval_gen_int_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.aeval (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) (charPoly ℤ k) = 0 := by
  apply Subtype.ext
  have h := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ ℚ⟮(dominantRoot k : ℂ)⟯ ℂ)
    (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) (charPoly ℤ k)
  change (IsScalarTower.toAlgHom ℤ ℚ⟮(dominantRoot k : ℂ)⟯ ℂ) _ = 0
  rw [← h]
  change Polynomial.aeval (dominantRoot k : ℂ) (charPoly ℤ k) = 0
  exact aeval_dominantRoot_int_complex hk

private lemma aeval_embedding_gen_complex {k : ℕ} (hk : 2 ≤ k)
    (w : NumberField.InfinitePlace ℚ⟮(dominantRoot k : ℂ)⟯) :
    Polynomial.aeval (w.embedding (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)))
      (charPoly ℂ k) = 0 := by
  let φ : ℚ⟮(dominantRoot k : ℂ)⟯ →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
  have h1 :
      Polynomial.aeval (φ (AdjoinSimple.gen ℚ (dominantRoot k : ℂ))) (charPoly ℚ k) = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    have hα0 : Polynomial.aeval (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) (charPoly ℚ k) = 0 := by
      rw [← map_charPoly (algebraMap ℤ ℚ) k, Polynomial.aeval_map_algebraMap]
      exact aeval_gen_int_eq_zero hk
    rw [hα0, map_zero]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_charPoly] at h1
  simpa [φ, Polynomial.aeval_def] using h1

private lemma mahlerMeasure_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.mahlerMeasure (dominantRoot k : ℂ) = dominantRoot k := by
  have hint : IsIntegral ℤ (dominantRoot k : ℂ) :=
    (isIntegral_dominantRoot hk).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  have hmin : minpoly ℚ (dominantRoot k : ℂ) = charPoly ℚ k :=
    minpoly_rat_dominantRoot_complex hk
  have hprim : TauCeti.primitiveMinpoly (dominantRoot k : ℂ) = charPoly ℤ k := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hint]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hmin, map_charPoly]
  have hlead : ((TauCeti.primitiveMinpoly (dominantRoot k : ℂ)).leadingCoeff : ℝ) = 1 := by
    rw [hprim, (charPoly_monic ℤ k).leadingCoeff, Int.cast_one]
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlead, one_mul, hmin]
  have hmem : (dominantRoot k : ℂ) ∈ (charPoly ℚ k).aroots ℂ :=
    mem_aroots.mpr ⟨charPoly_ne_zero ℚ k, aeval_dominantRoot_rat_complex hk⟩
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  rw [ht, Multiset.map_cons, Multiset.prod_cons]
  have hnorm_α : max 1 ‖(dominantRoot k : ℂ)‖ = dominantRoot k := by
    rw [Complex.norm_real, Real.norm_of_nonneg (dominantRoot_pos hk).le]
    exact max_eq_right (one_lt_dominantRoot hk).le
  have ht_prod : (t.map fun z ↦ max 1 ‖z‖).prod = 1 := by
    refine Multiset.prod_eq_one fun r hr ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    have hz_mem : z ∈ (charPoly ℚ k).aroots ℂ := ht ▸ Multiset.mem_cons_of_mem hz
    have hnd : ((charPoly ℚ k).aroots ℂ).Nodup :=
      nodup_roots (irreducible_charPoly_rat hk).separable.map
    have hzne : z ≠ (dominantRoot k : ℂ) := by
      intro hzeq; subst hzeq; rw [ht, Multiset.nodup_cons] at hnd; exact hnd.1 hz
    have hzc : Polynomial.aeval z (charPoly ℂ k) = 0 := by
      have hz0 := (mem_aroots.mp hz_mem).2
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_charPoly] at hz0
      simpa [Polynomial.aeval_def] using hz0
    exact max_eq_left (norm_lt_one_of_aeval_eq_zero_of_ne hk hzc hzne).le
  rw [hnorm_α, ht_prod, mul_one]

/-- For all $k \ge 2$, the absolute logarithmic Weil height of $\alpha(k)$ equals
$(\log \alpha(k)) / k$. -/
theorem absLogHeight₁_dominantRoot_eq {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (dominantRoot k : ℂ) = Real.log (dominantRoot k) / (k : ℝ) := by
  have hmah := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (dominantRoot k : ℂ)
  rw [mahlerMeasure_dominantRoot hk, minpoly_rat_dominantRoot_complex hk,
    charPoly_natDegree (by omega)] at hmah
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  exact (eq_div_iff hk_ne).mpr (by linarith)

private lemma infinitePlace_apply_gen_lt_two {k : ℕ} (hk : 2 ≤ k)
    (w : NumberField.InfinitePlace ℚ⟮(dominantRoot k : ℂ)⟯) :
    w (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) < 2 := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq]
  have hroot := aeval_embedding_gen_complex hk w
  by_cases heq : w.embedding (AdjoinSimple.gen ℚ (dominantRoot k : ℂ)) = (dominantRoot k : ℂ)
  · rw [heq, Complex.norm_real, Real.norm_of_nonneg (dominantRoot_pos hk).le]
    exact dominantRoot_lt_two hk
  · exact (norm_lt_one_of_aeval_eq_zero_of_ne hk hroot heq).trans one_lt_two

private lemma numberField_adjoin_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    NumberField ℚ⟮(dominantRoot k : ℂ)⟯ :=
  have : FiniteDimensional ℚ ℚ⟮(dominantRoot k : ℂ)⟯ :=
    adjoin.finiteDimensional (isIntegral_dominantRoot_complex hk)
  {}

/-- Absolute logarithmic Weil height bound: $h(f_k(\alpha(k))) < 3 \log k$ for all $k \ge 2$. -/
theorem absLogHeight₁_auxRatFun_lt {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (auxRatFunC k (dominantRoot k : ℂ)) < 3 * Real.log (k : ℝ) := by
  let K := ℚ⟮(dominantRoot k : ℂ)⟯
  have : NumberField K := numberField_adjoin_dominantRoot hk
  let αK : K := AdjoinSimple.gen ℚ (dominantRoot k : ℂ)
  have hint_αK : IsIntegral ℤ αK :=
    ⟨charPoly ℤ k, charPoly_monic ℤ k,
      by rw [← Polynomial.aeval_def]; exact aeval_gen_int_eq_zero hk⟩
  let y0K : K := αK - 1
  let y1K : K := ((k + 1 : ℕ) : K) * αK - ((2 * k : ℕ) : K)
  have hint_y0 : IsIntegral ℤ y0K := hint_αK.sub isIntegral_one
  have hint_y1 : IsIntegral ℤ y1K :=
    ((isIntegral_algebraMap (x := ((k + 1 : ℕ) : ℤ))).mul hint_αK).sub
      (isIntegral_algebraMap (x := ((2 * k : ℕ) : ℤ)))
  let y : Fin 2 → NumberField.RingOfIntegers K := ![⟨y0K, hint_y0⟩, ⟨y1K, hint_y1⟩]
  have hy_coe (i : Fin 2) : ((y i : NumberField.RingOfIntegers K) : K) = ![y0K, y1K] i := by
    fin_cases i <;> rfl
  have hαK_coe : (αK : ℂ) = (dominantRoot k : ℂ) := AdjoinSimple.coe_gen ℚ (dominantRoot k : ℂ)
  have hy1_coe : (y1K : ℂ) = (((2 + ((k : ℝ) + 1) * (dominantRoot k - 2) : ℝ)) : ℂ) := by
    change (((k + 1 : ℕ) : ℂ) * (αK : ℂ) - ((2 * k : ℕ) : ℂ)) = _
    rw [hαK_coe]; push_cast; ring
  have hy1_ne : y1K ≠ 0 := by
    intro h0
    have h0' : (y1K : ℂ) = 0 := congr_arg Subtype.val h0
    have hreal : 2 + ((k : ℝ) + 1) * (dominantRoot k - 2) = 0 :=
      Complex.ofReal_eq_zero.mp (hy1_coe.symm.trans h0')
    linarith [two_add_succ_mul_dominantRoot_sub_two_pos hk]
  have hy_ne : y ≠ 0 := by
    intro h0
    exact hy1_ne (congr_arg Subtype.val (congr_fun h0 1))
  have hval_eq : auxRatFunC k (dominantRoot k : ℂ) = ((y0K / y1K : K) : ℂ) := by
    rw [IntermediateField.coe_div, hy1_coe]
    have hy0_coe : (y0K : ℂ) = (dominantRoot k : ℂ) - 1 := by
      change (αK : ℂ) - 1 = _; rw [hαK_coe]
    rw [hy0_coe, auxRatFunC_def]
    push_cast
    rfl
  have hlog_eq : NumberField.absLogHeight₁ (auxRatFunC k (dominantRoot k : ℂ)) =
      Height.logHeight₁ (y0K / y1K) / (k : ℝ) := by
    rw [hval_eq, ← IntermediateField.algebraMap_apply, NumberField.absLogHeight₁_map,
      NumberField.absLogHeight₁_eq_div, finrank_adjoin_dominantRoot_complex hk]
  rw [hlog_eq]
  have hdiv_le : Height.logHeight₁ (y0K / y1K) ≤ Height.logHeight (fun i ↦ (y i : K)) := by
    have h := Height.logHeight₁_div_le_logHeight (fun i ↦ (y i : K)) 0 1
    simpa [hy_coe] using h
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hbound : ∀ i (w : NumberField.InfinitePlace K), w (y i) ≤ 7 := by
      intro i w
      have hwα : w αK < 2 := infinitePlace_apply_gen_lt_two (by decide) w
      rw [← NumberField.InfinitePlace.norm_embedding_eq] at hwα ⊢
      fin_cases i
      · change ‖w.embedding y0K‖ ≤ 7
        simp only [y0K, map_sub, map_one]
        calc
          ‖w.embedding αK - 1‖ ≤ ‖w.embedding αK‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by rw [norm_one]; linarith
          _ ≤ 7 := by norm_num
      · change ‖w.embedding y1K‖ ≤ 7
        simp only [y1K, map_sub, map_mul, map_natCast]
        by_cases heq : w.embedding αK = (dominantRoot 2 : ℂ)
        · rw [heq]
          have hreal : ((2 + 1 : ℕ) : ℂ) * (dominantRoot 2 : ℂ) - ((2 * 2 : ℕ) : ℂ) =
              ((3 * dominantRoot 2 - 4 : ℝ) : ℂ) := by push_cast; ring
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by
            linarith [three_halves_lt_dominantRoot (by decide : 2 ≤ 2)])]
          linarith [dominantRoot_lt_two (by decide : 2 ≤ 2)]
        · have hw1 : ‖w.embedding αK‖ < 1 :=
            norm_lt_one_of_aeval_eq_zero_of_ne (by decide)
              (aeval_embedding_gen_complex (by decide : 2 ≤ 2) w) heq
          calc
            ‖((2 + 1 : ℕ) : ℂ) * w.embedding αK - ((2 * 2 : ℕ) : ℂ)‖
                ≤ ‖((2 + 1 : ℕ) : ℂ) * w.embedding αK‖ + ‖((2 * 2 : ℕ) : ℂ)‖ := norm_sub_le _ _
            _ = 3 * ‖w.embedding αK‖ + 4 := by
                rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
                norm_num
            _ ≤ 7 := by linarith
    have hmul := NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne hbound
    rw [finrank_adjoin_dominantRoot_complex (by decide)] at hmul
    have hlog := Real.log_le_log (Height.mulHeight_pos _) hmul
    rw [← Height.logHeight_eq_log_mulHeight, Real.log_pow] at hlog
    have hlt_log : Real.log 7 < Real.log ((2 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt_log
    push_cast at hdiv_le hlog hlt_log ⊢
    linarith
  · have hbound : ∀ i (w : NumberField.InfinitePlace K), w (y i) ≤ 4 * (k : ℝ) + 2 := by
      intro i w
      have hwα : w αK < 2 := infinitePlace_apply_gen_lt_two hk w
      rw [← NumberField.InfinitePlace.norm_embedding_eq] at hwα ⊢
      have hk3_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      fin_cases i
      · change ‖w.embedding y0K‖ ≤ 4 * (k : ℝ) + 2
        simp only [y0K, map_sub, map_one]
        calc
          ‖w.embedding αK - 1‖ ≤ ‖w.embedding αK‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by rw [norm_one]; linarith
          _ ≤ 4 * (k : ℝ) + 2 := by linarith
      · change ‖w.embedding y1K‖ ≤ 4 * (k : ℝ) + 2
        simp only [y1K, map_sub, map_mul, map_natCast]
        calc
          ‖((k + 1 : ℕ) : ℂ) * w.embedding αK - ((2 * k : ℕ) : ℂ)‖
              ≤ ‖((k + 1 : ℕ) : ℂ) * w.embedding αK‖ + ‖((2 * k : ℕ) : ℂ)‖ := norm_sub_le _ _
          _ = ((k + 1 : ℕ) : ℝ) * ‖w.embedding αK‖ + ((2 * k : ℕ) : ℝ) := by
              rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ ((k + 1 : ℕ) : ℝ) * 2 + ((2 * k : ℕ) : ℝ) := by gcongr
          _ = 4 * (k : ℝ) + 2 := by push_cast; ring
    have hmul := NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne hbound
    rw [finrank_adjoin_dominantRoot_complex hk] at hmul
    have hlog := Real.log_le_log (Height.mulHeight_pos _) hmul
    rw [← Height.logHeight_eq_log_mulHeight, Real.log_pow] at hlog
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk3_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk2_ge : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpoly_lt : 4 * (k : ℝ) + 2 < (k : ℝ) ^ 3 := by nlinarith
    have hlt_log : Real.log (4 * (k : ℝ) + 2) < Real.log ((k : ℝ) ^ 3) :=
      Real.log_lt_log (by linarith) hpoly_lt
    rw [Real.log_pow] at hlt_log
    have hdiv_le' : Height.logHeight₁ (y0K / y1K) / (k : ℝ) ≤ Real.log (4 * (k : ℝ) + 2) :=
      (div_le_iff₀ hk_pos).mpr (by linarith)
    push_cast at hlt_log ⊢
    linarith

/-- For all $k \ge 2$, the absolute logarithmic Weil height of
$\gamma_2 = 3(2\alpha(k) - 1)f_k(\alpha(k))$ satisfies $h(\gamma_2) < 9 \log k$. -/
theorem absLogHeight₁_gammaTwo_lt {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁
      ((3 : ℂ) * (2 * (dominantRoot k : ℂ) - 1) * auxRatFunC k (dominantRoot k : ℂ)) <
      9 * Real.log (k : ℝ) := by
  let K := ℚ⟮(dominantRoot k : ℂ)⟯
  have : NumberField K := numberField_adjoin_dominantRoot hk
  let αK : K := AdjoinSimple.gen ℚ (dominantRoot k : ℂ)
  let fK : K := (αK - 1) / (2 + ((k : K) + 1) * (αK - 2))
  let gK : K := 3 * (2 * αK - 1) * fK
  have hαK_coe : (αK : ℂ) = (dominantRoot k : ℂ) := AdjoinSimple.coe_gen ℚ (dominantRoot k : ℂ)
  have hf_coe : (fK : ℂ) = auxRatFunC k (dominantRoot k : ℂ) := by
    change ((αK : ℂ) - 1) / (2 + ((k : ℂ) + 1) * ((αK : ℂ) - 2)) = _
    rw [hαK_coe, auxRatFunC_def]
  have hg_coe : (gK : ℂ) = (3 : ℂ) * (2 * (dominantRoot k : ℂ) - 1) *
      auxRatFunC k (dominantRoot k : ℂ) := by
    change (3 : ℂ) * (2 * (αK : ℂ) - 1) * (fK : ℂ) = _
    rw [hαK_coe, hf_coe]
  have hlog_g : NumberField.absLogHeight₁
      ((3 : ℂ) * (2 * (dominantRoot k : ℂ) - 1) * auxRatFunC k (dominantRoot k : ℂ)) =
      Height.logHeight₁ gK / (k : ℝ) := by
    rw [← hg_coe, ← IntermediateField.algebraMap_apply, NumberField.absLogHeight₁_map,
      NumberField.absLogHeight₁_eq_div, finrank_adjoin_dominantRoot_complex hk]
  have hlog_f : NumberField.absLogHeight₁ (auxRatFunC k (dominantRoot k : ℂ)) =
      Height.logHeight₁ fK / (k : ℝ) := by
    rw [← hf_coe, ← IntermediateField.algebraMap_apply, NumberField.absLogHeight₁_map,
      NumberField.absLogHeight₁_eq_div, finrank_adjoin_dominantRoot_complex hk]
  have hlog_α : NumberField.absLogHeight₁ (dominantRoot k : ℂ) =
      Height.logHeight₁ αK / (k : ℝ) := by
    rw [← hαK_coe, ← IntermediateField.algebraMap_apply, NumberField.absLogHeight₁_map,
      NumberField.absLogHeight₁_eq_div, finrank_adjoin_dominantRoot_complex hk]
  have h3 : Height.logHeight₁ (3 : K) = (k : ℝ) * Real.log 3 := by
    have h := NumberField.logHeight₁_natCast (K := K) 3
    rw [finrank_adjoin_dominantRoot_complex hk] at h
    simpa using h
  have h2 : Height.logHeight₁ (2 : K) = (k : ℝ) * Real.log 2 := by
    have h := NumberField.logHeight₁_natCast (K := K) 2
    rw [finrank_adjoin_dominantRoot_complex hk] at h
    simpa using h
  have h2α1 : Height.logHeight₁ (2 * αK - 1) ≤
      Height.logHeight₁ (2 : K) + Height.logHeight₁ αK + (k : ℝ) * Real.log 2 := by
    have hsub := Height.logHeight₁_sub_le (2 * αK) (1 : K)
    have hmul := Height.logHeight₁_mul_le (2 : K) αK
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank,
      finrank_adjoin_dominantRoot_complex hk] at hsub
    linarith
  have hg_le : Height.logHeight₁ gK ≤
      Height.logHeight₁ (3 : K) + Height.logHeight₁ (2 * αK - 1) + Height.logHeight₁ fK := by
    have h1 := Height.logHeight₁_mul_le (3 * (2 * αK - 1)) fK
    have h2' := Height.logHeight₁_mul_le (3 : K) (2 * αK - 1)
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hα_bound : Height.logHeight₁ αK / (k : ℝ) < Real.log 2 / 2 := by
    rw [← hlog_α, absLogHeight₁_dominantRoot_eq hk]
    have hlogα : Real.log (dominantRoot k) < Real.log 2 :=
      Real.log_lt_log (dominantRoot_pos hk) (dominantRoot_lt_two hk)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact (div_lt_div_iff₀ hk_pos two_pos).mpr (by nlinarith)
  have hf_bound : Height.logHeight₁ fK / (k : ℝ) < 3 * Real.log (k : ℝ) := by
    rw [← hlog_f]; exact absLogHeight₁_auxRatFun_lt hk
  have hconst_bound : Real.log 3 + 2 * Real.log 2 + Real.log 2 / 2 ≤ 6 * Real.log (k : ℝ) := by
    have hlogk : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log two_pos hk2_real
    have h32 : Real.log 3 ≤ (7 / 2 : ℝ) * Real.log 2 := by
      have hpow : Real.log ((3 : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ 7) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hpow
      push_cast at hpow
      linarith
    linarith
  rw [hlog_g, div_lt_iff₀ hk_pos]
  have hsum : Height.logHeight₁ gK ≤
      (k : ℝ) * (Real.log 3 + 2 * Real.log 2 + Height.logHeight₁ αK / (k : ℝ) +
        Height.logHeight₁ fK / (k : ℝ)) := by
    have hmul_k : (k : ℝ) * (Height.logHeight₁ αK / (k : ℝ) + Height.logHeight₁ fK / (k : ℝ)) =
        Height.logHeight₁ αK + Height.logHeight₁ fK := by
      field_simp
    linarith [hg_le, h2α1, h3, h2, hmul_k]
  have hlt_inner : Real.log 3 + 2 * Real.log 2 + Height.logHeight₁ αK / (k : ℝ) +
      Height.logHeight₁ fK / (k : ℝ) < 9 * Real.log (k : ℝ) := by
    linarith
  nlinarith

end Heights

end Papers.arxiv_2602_20387
