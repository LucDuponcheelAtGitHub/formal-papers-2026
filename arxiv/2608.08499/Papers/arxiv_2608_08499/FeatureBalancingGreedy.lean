module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Hritiz Gogoi, Vishnu
   Narayanan, "Max-$k$-Cut via Node Features", arXiv:2608.08499,
   https://arxiv.org/abs/2608.08499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08499.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Max-$k$-Cut via Node Features: Greedy Feature Balancing and Rank-1 Bounds

Formalization of Section 4 of `arXiv:2608.08499`:

- Feature-balancing energy identity $\mathrm{Cut}(c) = \frac{1}{2}(\|t\|^2 - \Phi(c))$ and
  centering identity $\Phi(c) = \sum_\ell \|s_\ell - t/k\|^2 + \|t\|^2 / k$.
- Existence of non-negative feature representations for any non-negatively weighted graph via
  the signless Laplacian $Q = \mathrm{Diag}(d) + W$.
- The greedy feature-balancing algorithm sorting vertices by non-increasing feature norm and
  assigning each vertex to a part minimizing inner product with the running part sum.
- Worst-case $(1 - 1/k)$-approximation guarantee for greedy feature balancing.
- Exact optimality of greedy feature balancing under feature dominance.
- Rank-1 *a posteriori* optimality-gap bounds, including the Chandra--Wong ($1/50$) and
  Goldberg--Shapiro ($1/74$) specializations.

## Source correspondence

- `main.tex`, Section 4, lines 651--988.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators InnerProductSpace

section FeatureEnergy

private lemma real_norm_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℝ), RCLike.re_to_real]

private lemma real_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℝ), RCLike.re_to_real]

private lemma norm_sum_fin_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (s : Fin k → E) :
    ‖∑ ℓ : Fin k, s ℓ‖ ^ 2 =
      (∑ ℓ : Fin k, ‖s ℓ‖ ^ 2) +
        ∑ ℓ : Fin k, ∑ m ∈ Finset.univ.erase ℓ, inner ℝ (s m) (s ℓ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  simp only [RCLike.re_to_real, sum_inner, inner_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun m ↦ inner ℝ (s m) (s ℓ)) (Finset.mem_univ ℓ),
    real_inner_self_eq_norm_sq]

private lemma fintype_sum_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (g : α → β → M) : (∑ a : α, ∑ b : β, g a b) = ∑ b : β, ∑ a : α, g a b :=
  Finset.sum_comm

private lemma sum_offDiag_inner_partFeatureSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k) :
    (∑ ℓ : Fin k, ∑ m ∈ Finset.univ.erase ℓ,
      inner ℝ (partFeatureSum f c m) (partFeatureSum f c ℓ)) =
      ∑ i : V, ∑ j : V, if c i ≠ c j then inner ℝ (f i) (f j) else 0 := by
  have hterm : ∀ ℓ m : Fin k,
      inner ℝ (partFeatureSum f c m) (partFeatureSum f c ℓ) =
        ∑ i : V, ∑ j : V, if c i = m ∧ c j = ℓ then inner ℝ (f i) (f j) else 0 := by
    intro ℓ m
    rw [partFeatureSum_def, partFeatureSum_def, sum_inner]
    simp_rw [inner_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = m <;> simp [hci]
  simp_rw [hterm]
  have herase : ∀ ℓ : Fin k,
      (∑ m ∈ Finset.univ.erase ℓ,
        ∑ i : V, ∑ j : V, if c i = m ∧ c j = ℓ then inner ℝ (f i) (f j) else 0) =
      ∑ i : V, ∑ j : V,
        ∑ m : Fin k, if m ≠ ℓ ∧ c i = m ∧ c j = ℓ then inner ℝ (f i) (f j) else 0 := by
    intro ℓ
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ ℓ)]
    rw [fintype_sum_comm (M := ℝ) (fun x i ↦
      ∑ j : V, if c i = x ∧ c j = ℓ then inner ℝ (f i) (f j) else 0)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fintype_sum_comm (M := ℝ) (fun x j ↦
      if c i = x ∧ c j = ℓ then inner ℝ (f i) (f j) else 0)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ), add_sub_cancel_left]
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [(Finset.mem_erase.mp hm).1]
  simp_rw [herase]
  rw [fintype_sum_comm (M := ℝ) (fun ℓ i ↦
    ∑ j : V, ∑ m : Fin k, if m ≠ ℓ ∧ c i = m ∧ c j = ℓ then inner ℝ (f i) (f j) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fintype_sum_comm (M := ℝ) (fun ℓ j ↦
    ∑ m : Fin k, if m ≠ ℓ ∧ c i = m ∧ c j = ℓ then inner ℝ (f i) (f j) else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcij : c i = c j
  · simp only [hcij, ne_eq, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hml : m = ℓ <;> by_cases hmc : c j = m <;> simp_all
  · simp only [hcij, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single (c j)]
    · rw [Finset.sum_eq_single (c i)]
      · simp [hcij]
      · intro m _ hmi
        simp [hmi.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · intro ℓ _ hℓj
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [hℓj.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Expresses the $k$-cut value $\mathrm{Cut}(c)$ in terms of the total feature norm squared and
the feature energy $\Phi(c) = \sum_{\ell} \|s_\ell\|^2$. -/
theorem cutVal_eq_half_norm_sq_sub_featureEnergy {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin r)}
    (hf : IsFeatureRep W f) {k : ℕ} (c : V → Fin k) :
    cutVal W c = (1 / 2 : ℝ) * (‖totalFeatureSum f‖ ^ 2 - featureEnergy f c) := by
  classical
  rw [cutVal_def, ← sum_partFeatureSum_eq_totalFeatureSum f c, norm_sum_fin_sq_eq,
    featureEnergy_def, add_sub_cancel_left, sum_offDiag_inner_partFeatureSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcij : c i = c j
  · simp [hcij]
  · have hij : i ≠ j := fun h ↦ hcij (congrArg c h)
    simp [hcij, hf i j hij]

/-- Centers the feature energy $\Phi(c) = \sum_\ell \|s_\ell\|^2$ around the balanced target
$t / k$. -/
theorem featureEnergy_eq_centered_sum_add {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    featureEnergy f c =
      (∑ ℓ : Fin k, ‖partFeatureSum f c ℓ - ((1 / (k : ℝ)) • totalFeatureSum f)‖ ^ 2) +
        ‖totalFeatureSum f‖ ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsq : ∀ ℓ : Fin k,
      ‖partFeatureSum f c ℓ - ((1 / (k : ℝ)) • totalFeatureSum f)‖ ^ 2 =
        ‖partFeatureSum f c ℓ‖ ^ 2 -
          2 * inner ℝ (partFeatureSum f c ℓ) ((1 / (k : ℝ)) • totalFeatureSum f) +
          ‖(1 / (k : ℝ)) • totalFeatureSum f‖ ^ 2 := fun ℓ ↦
    real_norm_sub_sq (partFeatureSum f c ℓ) ((1 / (k : ℝ)) • totalFeatureSum f)
  rw [featureEnergy_def]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← sum_inner (𝕜 := ℝ), sum_partFeatureSum_eq_totalFeatureSum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinner :
      inner ℝ (totalFeatureSum f) ((1 / (k : ℝ)) • totalFeatureSum f) =
        (1 / (k : ℝ)) * ‖totalFeatureSum f‖ ^ 2 := by
    simp [inner_smul_right]
  have hnorm :
      ‖(1 / (k : ℝ)) • totalFeatureSum f‖ ^ 2 =
        (1 / (k : ℝ)) ^ 2 * ‖totalFeatureSum f‖ ^ 2 := by
    simp [norm_smul, mul_pow]
  rw [hinner, hnorm]
  field_simp [hk0]
  ring

/-- A perfectly feature-balanced $k$-partition attains the minimum possible feature energy
$\|t\|^2 / k$. -/
theorem featureEnergy_eq_div_of_isPerfectFeatureBalanced {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} {k : ℕ} (hk : 1 ≤ k) {c : V → Fin k}
    (hbal : IsPerfectFeatureBalanced f c) :
    featureEnergy f c = ‖totalFeatureSum f‖ ^ 2 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [featureEnergy_eq_centered_sum_add f hk c]
  have hzero : ∀ ℓ : Fin k,
      partFeatureSum f c ℓ - ((1 / (k : ℝ)) • totalFeatureSum f) = 0 := by
    intro ℓ
    have hsum : (k : ℝ) • partFeatureSum f c ℓ = totalFeatureSum f := by
      rw [← sum_partFeatureSum_eq_totalFeatureSum f c]
      have hconst : ∑ m : Fin k, partFeatureSum f c m =
          ∑ _m : Fin k, partFeatureSum f c ℓ :=
        Finset.sum_congr rfl fun m _ ↦ hbal m ℓ
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ k]
    rw [← hsum, smul_smul, one_div_mul_cancel hk0, one_smul, sub_self]
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]

/-- Maximizing $\mathrm{Cut}(c)$ under a feature representation is equivalent to minimizing the
feature energy $\Phi(c)$. -/
theorem cutVal_le_iff_featureEnergy_ge {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin r)}
    (hf : IsFeatureRep W f) {k : ℕ} (c₁ c₂ : V → Fin k) :
    cutVal W c₁ ≤ cutVal W c₂ ↔ featureEnergy f c₂ ≤ featureEnergy f c₁ := by
  rw [cutVal_eq_half_norm_sq_sub_featureEnergy hf c₁,
    cutVal_eq_half_norm_sq_sub_featureEnergy hf c₂]
  constructor <;> intro h <;> linarith

end FeatureEnergy

section SignlessLaplacian

/-- Constructive edge-incidence feature vectors in $\mathbb{R}^{V \times V}$ realizing the
signless Laplacian factorization $Q = \mathrm{Diag}(d) + W = F^\top F$ for a non-negatively
weighted graph $W \in \mathbb{S}^V$. -/
noncomputable def signlessLaplacianFeature {V : Type*} [Fintype V]
    (W : Matrix.SymmFrobenius V) (u : V) :
    EuclideanSpace ℝ (Fin (Fintype.card (V × V))) :=
  WithLp.toLp 2 fun p : Fin (Fintype.card (V × V)) ↦
    let ab := (Fintype.equivFin (V × V)).symm p
    @ite _ (ab.1 ≠ ab.2 ∧ (u = ab.1 ∨ u = ab.2)) (Classical.propDecidable _)
      (Real.sqrt (W.toMatrix ab.1 ab.2 / 2)) 0

theorem signlessLaplacianFeature_isNonnegFeatures {V : Type*} [Fintype V]
    (W : Matrix.SymmFrobenius V) :
    IsNonnegFeatures (signlessLaplacianFeature W) := by
  classical
  intro u p
  simp only [signlessLaplacianFeature, WithLp.ofLp_toLp]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem signlessLaplacianFeature_isFeatureRep {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j) :
    IsFeatureRep W (signlessLaplacianFeature W) := by
  classical
  intro i j hij
  let e := Fintype.equivFin (V × V)
  let g : V → V → V → ℝ := fun u a b ↦
    if a ≠ b ∧ (u = a ∨ u = b) then Real.sqrt (W.toMatrix a b / 2) else 0
  have hinner : inner ℝ (signlessLaplacianFeature W i) (signlessLaplacianFeature W j) =
      ∑ ab : V × V, g i ab.1 ab.2 * g j ab.1 ab.2 := by
    rw [PiLp.inner_apply]
    simp only [signlessLaplacianFeature, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
      mul_comm]
    convert Equiv.sum_comp e.symm (fun ab : V × V ↦ g i ab.1 ab.2 * g j ab.1 ab.2)
  rw [hinner, Fintype.sum_prod_type,
    ← Finset.add_sum_erase (M := ℝ) Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (M := ℝ) (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrow_i : (∑ b : V, g i i b * g j i b) = W.toMatrix i j / 2 := by
    rw [Finset.sum_eq_single j]
    · simpa [g, hij, hij.symm] using
        Real.mul_self_sqrt (div_nonneg (hnonneg i j hij) zero_le_two)
    · intro b _ hbj; simp [g, hbj.symm, hij.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hrow_j : (∑ b : V, g i j b * g j j b) = W.toMatrix j i / 2 := by
    rw [Finset.sum_eq_single i]
    · simpa [g, hij, hij.symm] using
        Real.mul_self_sqrt (div_nonneg (hnonneg j i hij.symm) zero_le_two)
    · intro b _ hbi; simp [g, hbi.symm, hij]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hrest : (∑ a ∈ (Finset.univ.erase i).erase j, ∑ b : V, g i a b * g j a b) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    by_cases hib : i = b
    · subst hib; simp [g, haj.symm, hij.symm]
    · simp [g, hai.symm, hib]
  rw [hrow_i, hrow_j, hrest, W.toMatrix_apply_comm j i]
  ring

theorem featureGram_signlessLaplacianFeature {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j) :
    featureGram (signlessLaplacianFeature W) =
      diagMatrix (fun i ↦ ∑ j : V, W.toMatrix i j) + W := by
  classical
  ext i j
  rw [toMatrix_featureGram_apply, map_add, Matrix.add_apply, toMatrix_diagMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hW i, add_zero]
    let e := Fintype.equivFin (V × V)
    let g : V → V → ℝ := fun a b ↦
      if a ≠ b ∧ (i = a ∨ i = b) then Real.sqrt (W.toMatrix a b / 2) else 0
    have hself : inner ℝ (signlessLaplacianFeature W i) (signlessLaplacianFeature W i) =
        ∑ ab : V × V, (g ab.1 ab.2) ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [signlessLaplacianFeature, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, ← sq]
      convert Equiv.sum_comp e.symm (fun ab : V × V ↦ (g ab.1 ab.2) ^ 2)
    rw [hself, Fintype.sum_prod_type,
      ← Finset.add_sum_erase (M := ℝ) Finset.univ _ (Finset.mem_univ i)]
    have hdiag_term : (∑ b : V, (g i b) ^ 2) = ∑ b : V, W.toMatrix i b / 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hib : i = b
      · subst hib; simp [g, hW i]
      · simpa [g, hib] using Real.sq_sqrt (div_nonneg (hnonneg i b hib) zero_le_two)
    have hoff_term : (∑ a ∈ Finset.univ.erase i, ∑ b : V, (g a b) ^ 2) =
        ∑ a ∈ Finset.univ.erase i, W.toMatrix a i / 2 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      rw [Finset.sum_eq_single i]
      · simpa [g, hai, hai.symm] using Real.sq_sqrt (div_nonneg (hnonneg a i hai) zero_le_two)
      · intro b _ hbi; simp [g, hai.symm, Ne.symm hbi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag_term, hoff_term,
      ← Finset.add_sum_erase (M := ℝ) Finset.univ (fun b : V ↦ W.toMatrix i b / 2)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (M := ℝ) Finset.univ (fun b : V ↦ W.toMatrix i b)
        (Finset.mem_univ i),
      hW i, zero_div, zero_add, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [W.toMatrix_apply_comm a i]; ring
  · simp only [hij, ↓reduceIte, zero_add]
    exact (signlessLaplacianFeature_isFeatureRep hnonneg i j hij).symm

private lemma posSemidef_toMatrix_featureGram_local {V : Type*} [Finite V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) : (featureGram f).toMatrix.PosSemidef := by
  let _ := Fintype.ofFinite V
  have hsum : (featureGram f).toMatrix =
      ∑ p : Fin r,
        (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (fun i : V ↦ f i p))).toMatrix := by
    ext i j
    rw [toMatrix_featureGram_apply, PiLp.inner_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, RCLike.inner_apply, mul_comm]
  rw [hsum]
  exact Finset.sum_induction _ (fun A : Matrix V V ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
    fun p _ ↦ Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _

/-- Every non-negatively weighted graph admits a feature representation of dimension
$r = \mathrm{rank}(Q) \le |V|$ realizing the signless Laplacian factorization
$Q = \mathrm{Diag}(d) + W = F^\top F \succeq 0$ (`main.tex:791--795`, Remark 10). -/
theorem signlessLaplacian_exists_featureRep {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j) :
    let Q := diagMatrix (fun i ↦ ∑ j : V, W.toMatrix i j) + W
    Q.toMatrix.PosSemidef ∧ Q.toMatrix.rank ≤ Fintype.card V ∧
      ∃ f : V → EuclideanSpace ℝ (Fin Q.toMatrix.rank),
        IsFeatureRep W f ∧ featureGram f = Q := by
  intro Q
  have hQ_eq : Q = featureGram (signlessLaplacianFeature W) :=
    (featureGram_signlessLaplacianFeature hW hnonneg).symm
  have hQ_psd : Q.toMatrix.PosSemidef := by
    rw [hQ_eq]
    exact posSemidef_toMatrix_featureGram_local (signlessLaplacianFeature W)
  have hQ_rank : Q.toMatrix.rank ≤ Fintype.card V := Q.toMatrix.rank_le_card_width
  obtain ⟨Fmat, hFmat⟩ :=
    hQ_psd.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin Q.toMatrix.rank)
      (by simp)
  let f : V → EuclideanSpace ℝ (Fin Q.toMatrix.rank) := fun i ↦ WithLp.toLp 2 (fun p ↦ Fmat p i)
  have hf_gram : featureGram f = Q := by
    ext i j
    rw [toMatrix_featureGram_apply, PiLp.inner_apply]
    have hFij : Q.toMatrix i j = (Fmat.conjTranspose * Fmat) i j := congrFun₂ hFmat i j
    rw [hFij, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [f, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
  have hf_rep : IsFeatureRep W f := by
    intro i j hij
    have h := congrFun₂ (congrArg Matrix.SymmFrobenius.toMatrix hf_gram) i j
    rw [toMatrix_featureGram_apply] at h
    simpa [Q, hij] using h.symm
  exact ⟨hQ_psd, hQ_rank, f, hf_rep, hf_gram⟩

end SignlessLaplacian

section GreedyAlgorithm

/-- Running feature sum of part $\ell$ immediately before step $t$ under ordering $\pi$ and
assignment $c$. -/
noncomputable def prefixPartSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (t : Fin (Fintype.card V))
    (ℓ : Fin k) : EuclideanSpace ℝ (Fin r) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ c (π s) = ℓ), f (π s)

@[simp, grind =]
theorem prefixPartSum_apply {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (t : Fin (Fintype.card V))
    (ℓ : Fin k) (p : Fin r) :
    prefixPartSum f π c t ℓ p =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ c (π s) = ℓ),
        f (π s) p := by
  simp [prefixPartSum]

theorem sum_prefixPartSum_eq_sum_lt {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (t : Fin (Fintype.card V)) :
    ∑ ℓ : Fin k, prefixPartSum f π c t ℓ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t), f (π s) := by
  have hfilt : ∀ ℓ : Fin k,
      Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ c (π s) = ℓ) =
        (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t)).filter
          (fun s ↦ c (π s) = ℓ) := by
    intro ℓ
    ext s
    simp
  simp_rw [prefixPartSum, hfilt]
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t))
    (t := (Finset.univ : Finset (Fin k))) (g := fun s ↦ c (π s))
    (fun _ _ ↦ Finset.mem_univ _) (fun s ↦ f (π s))

/-- Predicate characterizing an execution of the greedy feature-balancing algorithm: vertices are
processed in non-increasing feature norm order $\pi$, and each vertex $\pi(t)$ is assigned to a
part minimizing inner product with the current aggregate part sum. -/
def IsGreedyAssignment {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ)
    (π : Fin (Fintype.card V) ≃ V) (c : V → Fin k) : Prop :=
  Antitone (fun t : Fin (Fintype.card V) ↦ ‖f (π t)‖) ∧
    ∀ (t : Fin (Fintype.card V)) (ℓ : Fin k),
      inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) ≤
        inner ℝ (f (π t)) (prefixPartSum f π c t ℓ)

theorem isGreedyAssignment_iff {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} {k : ℕ}
    {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k} :
    IsGreedyAssignment f k π c ↔
      Antitone (fun t : Fin (Fintype.card V) ↦ ‖f (π t)‖) ∧
        ∀ (t : Fin (Fintype.card V)) (ℓ : Fin k),
          inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) ≤
            inner ℝ (f (π t)) (prefixPartSum f π c t ℓ) :=
  Iff.rfl

/-- Canonical ordering of $V$ in non-increasing order of feature norm $\|f_v\|$. -/
noncomputable def normSortedEquiv {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) : Fin (Fintype.card V) ≃ V :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  (Tuple.sortDesc (fun i : Fin (Fintype.card V) ↦ ‖f (e i)‖)).trans e

theorem antitone_norm_normSortedEquiv {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) :
    Antitone (fun t : Fin (Fintype.card V) ↦ ‖f (normSortedEquiv f t)‖) := by
  simpa [normSortedEquiv, Function.comp_def] using
    Tuple.antitone_sortDesc (fun i : Fin (Fintype.card V) ↦ ‖f ((Fintype.equivFin V).symm i)‖)

private noncomputable def greedyChooseStep {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hk : 1 ≤ k) (m : ℕ) (hm : m < Fintype.card V) (prev : Fin m → Fin k) : Fin k :=
  let v := π ⟨m, hm⟩
  let s : Fin k → EuclideanSpace ℝ (Fin r) := fun ℓ ↦
    ∑ i : Fin m, if prev i = ℓ then f (π ⟨i.1, Nat.lt_trans i.2 hm⟩) else 0
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  (Finset.exists_min_image Finset.univ (fun ℓ ↦ inner ℝ (f v) (s ℓ)) hne).choose

private lemma greedyChooseStep_spec {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hk : 1 ≤ k) (m : ℕ) (hm : m < Fintype.card V) (prev : Fin m → Fin k) (ℓ : Fin k) :
    let v := π ⟨m, hm⟩
    let s : Fin k → EuclideanSpace ℝ (Fin r) := fun ℓ' ↦
      ∑ i : Fin m, if prev i = ℓ' then f (π ⟨i.1, Nat.lt_trans i.2 hm⟩) else 0
    inner ℝ (f v) (s (greedyChooseStep f k π hk m hm prev)) ≤ inner ℝ (f v) (s ℓ) := by
  dsimp only [greedyChooseStep]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact (Finset.exists_min_image Finset.univ (fun ℓ' ↦ inner ℝ (f (π ⟨m, hm⟩))
    (∑ i : Fin m, if prev i = ℓ' then f (π ⟨i.1, Nat.lt_trans i.2 hm⟩) else 0)) hne).choose_spec.2
    ℓ (Finset.mem_univ ℓ)

private noncomputable def greedyPrefixSeq {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hk : 1 ≤ k) : (m : ℕ) → Fin m → Fin k
  | 0 => Fin.elim0
  | m + 1 => fun i ↦
      if hi : i.1 < m then
        greedyPrefixSeq f k π hk m ⟨i.1, hi⟩
      else if hm : m < Fintype.card V then
        greedyChooseStep f k π hk m hm (greedyPrefixSeq f k π hk m)
      else
        ⟨0, hk⟩

private lemma greedyPrefixSeq_le {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hk : 1 ≤ k) {m N : ℕ} (hmN : m ≤ N) {j : ℕ} (hjm : j < m) :
    greedyPrefixSeq f k π hk N ⟨j, Nat.lt_of_lt_of_le hjm hmN⟩ =
      greedyPrefixSeq f k π hk m ⟨j, hjm⟩ := by
  induction hmN with
  | refl => rfl
  | @step N' hmN' ih =>
      simp only [greedyPrefixSeq, Nat.lt_of_lt_of_le hjm hmN', ↓reduceDIte]
      exact ih

/-- Concrete greedy feature-balancing partition assignment along ordering $\pi$. -/
noncomputable def greedyFeatureBalance {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hk : 1 ≤ k) (v : V) : Fin k :=
  greedyPrefixSeq f k π hk (Fintype.card V) (π.symm v)

/-- For an antitone norm ordering $\pi$, `greedyFeatureBalance` produces a valid greedy
assignment. -/
theorem greedyFeatureBalance_isGreedyAssignment {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (π : Fin (Fintype.card V) ≃ V)
    (hπ : Antitone (fun t : Fin (Fintype.card V) ↦ ‖f (π t)‖)) (hk : 1 ≤ k) :
    IsGreedyAssignment f k π (greedyFeatureBalance f k π hk) := by
  refine ⟨hπ, fun t ℓ ↦ ?_⟩
  set m : ℕ := t.1
  have hm : m < Fintype.card V := t.2
  have hct : greedyFeatureBalance f k π hk (π t) =
      greedyChooseStep f k π hk m hm (greedyPrefixSeq f k π hk m) := by
    have h1 : greedyFeatureBalance f k π hk (π t) =
        greedyPrefixSeq f k π hk (m + 1) ⟨m, Nat.lt_succ_self m⟩ := by
      simp only [greedyFeatureBalance, Equiv.symm_apply_apply]
      exact greedyPrefixSeq_le f k π hk (Nat.succ_le_of_lt hm) (Nat.lt_succ_self m)
    rw [h1]
    simp [greedyPrefixSeq, hm]
  have hpref : ∀ ℓ' : Fin k,
      prefixPartSum f π (greedyFeatureBalance f k π hk) t ℓ' =
        ∑ i : Fin m,
          if greedyPrefixSeq f k π hk m i = ℓ' then f (π ⟨i.1, Nat.lt_trans i.2 hm⟩) else 0 := by
    intro ℓ'
    have hfilt :
        Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧
          greedyFeatureBalance f k π hk (π s) = ℓ') =
        (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t)).filter
          (fun s ↦ greedyFeatureBalance f k π hk (π s) = ℓ') := by
      ext s
      simp
    rw [prefixPartSum, hfilt, Finset.sum_filter]
    refine Finset.sum_bij
      (fun (s : Fin (Fintype.card V)) (hs : s ∈ Finset.univ.filter (· < t)) ↦
        (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_univ _
    · intro s₁ _ s₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro i _
      refine ⟨⟨i.1, Nat.lt_trans i.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, ?_⟩
      ext
      rfl
    · intro s hs
      have hsm : s.1 < m := (Finset.mem_filter.mp hs).2
      have hcs : greedyFeatureBalance f k π hk (π s) =
          greedyPrefixSeq f k π hk m ⟨s.1, hsm⟩ := by
        simp only [greedyFeatureBalance, Equiv.symm_apply_apply]
        exact greedyPrefixSeq_le f k π hk (Nat.le_of_lt hm) hsm
      simp [hcs]
  rw [hct, hpref, hpref]
  exact greedyChooseStep_spec f k π hk m hm (greedyPrefixSeq f k π hk m) ℓ

private noncomputable def prefixPartSumNat {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (m : ℕ) (ℓ : Fin k) : EuclideanSpace ℝ (Fin r) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s.1 < m ∧ c (π s) = ℓ), f (π s)

private lemma prefixPartSumNat_eq_prefixPartSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (t : Fin (Fintype.card V)) (ℓ : Fin k) :
    prefixPartSumNat f π c t.1 ℓ = prefixPartSum f π c t ℓ := by
  simp only [prefixPartSumNat, prefixPartSum]
  congr 1

private lemma prefixPartSumNat_card {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) (ℓ : Fin k) :
    prefixPartSumNat f π c (Fintype.card V) ℓ = partFeatureSum f c ℓ := by
  simp only [prefixPartSumNat, partFeatureSum_def]
  refine Finset.sum_bij (fun (s : Fin (Fintype.card V)) _ ↦ π s) ?_ ?_ ?_ ?_
  · intro s hs
    simp [(Finset.mem_filter.mp hs).2.2]
  · intro s₁ _ s₂ _ h
    exact π.injective h
  · intro v hv
    refine ⟨π.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.symm v).2, ?_⟩,
      π.apply_symm_apply v⟩
    simpa using (Finset.mem_filter.mp hv).2
  · intro _ _
    rfl

private lemma prefixPartSumNat_succ {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) {m : ℕ} (hm : m < Fintype.card V) (ℓ : Fin k) :
    prefixPartSumNat f π c (m + 1) ℓ =
      prefixPartSumNat f π c m ℓ +
        if c (π ⟨m, hm⟩) = ℓ then f (π ⟨m, hm⟩) else 0 := by
  classical
  let t : Fin (Fintype.card V) := ⟨m, hm⟩
  have hsplit :
      Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s.1 < m + 1 ∧ c (π s) = ℓ) =
        insert t (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s.1 < m ∧ c (π s) = ℓ)) ∩
          (if c (π t) = ℓ then Finset.univ else Finset.univ.erase t) := by
    ext s
    by_cases hst : s = t
    · rw [hst]
      by_cases hct : c (π t) = ℓ <;> simp [hct, t]
    · have hne : s.1 ≠ m := fun h ↦ hst (Fin.ext h)
      by_cases hct : c (π t) = ℓ
      · simp only [hct, ↓reduceIte, Finset.inter_univ, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, hst, false_or]
        omega
      · simp only [hct, ↓reduceIte, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, hst, false_or, Finset.mem_erase, ne_eq, not_false_eq_true,
          and_true]
        omega
  simp only [prefixPartSumNat]
  by_cases hct : c (π t) = ℓ
  · have hnotmem : t ∉ Finset.univ.filter
        (fun s : Fin (Fintype.card V) ↦ s.1 < m ∧ c (π s) = ℓ) := by
      simp [t]
    rw [hsplit]
    simp [hct, Finset.sum_insert hnotmem, add_comm, t]
  · rw [hsplit]
    have heq :
        (insert t (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s.1 < m ∧ c (π s) = ℓ))) ∩
          Finset.univ.erase t =
        Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s.1 < m ∧ c (π s) = ℓ) := by
      ext s
      by_cases hst : s = t
      · subst hst; simp [t]
      · simp [hst]
    simp [hct, heq, t]

/-- Telescoping decomposition of the feature energy $\Phi(c)$ along vertex ordering $\pi$. -/
theorem featureEnergy_eq_sum_norm_sq_add_two_mul_prefix {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} (c : V → Fin k) :
    featureEnergy f c =
      (∑ v : V, ‖f v‖ ^ 2) +
        2 * ∑ t : Fin (Fintype.card V), inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) := by
  classical
  have hind : ∀ (m : ℕ) (hm : m ≤ Fintype.card V),
      (∑ ℓ : Fin k, ‖prefixPartSumNat f π c m ℓ‖ ^ 2) =
        (∑ i : Fin m, ‖f (π ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)‖ ^ 2) +
          2 * ∑ i : Fin m,
            inner ℝ (f (π ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩))
              (prefixPartSum f π c ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
                (c (π ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩))) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [prefixPartSumNat]
    | succ m ih =>
        intro hm1
        have hm : m < Fintype.card V := Nat.lt_of_succ_le hm1
        let t : Fin (Fintype.card V) := ⟨m, hm⟩
        have hstep : ∀ ℓ : Fin k,
            ‖prefixPartSumNat f π c (m + 1) ℓ‖ ^ 2 =
              ‖prefixPartSumNat f π c m ℓ‖ ^ 2 +
                if c (π t) = ℓ then
                  ‖f (π t)‖ ^ 2 + 2 * inner ℝ (f (π t)) (prefixPartSum f π c t ℓ)
                else 0 := by
          intro ℓ
          rw [prefixPartSumNat_succ f π c hm ℓ]
          by_cases hct : c (π t) = ℓ
          · simp only [hct, ↓reduceIte, t]
            rw [real_norm_add_sq, real_inner_comm,
              prefixPartSumNat_eq_prefixPartSum f π c ⟨m, hm⟩ ℓ]
            ring
          · simp [hct, t]
        have hite_sum :
            (∑ ℓ : Fin k,
              if c (π t) = ℓ then ‖f (π t)‖ ^ 2 + 2 * inner ℝ (f (π t)) (prefixPartSum f π c t ℓ)
              else 0) =
              ‖f (π t)‖ ^ 2 + 2 * inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) := by
          rw [Finset.sum_eq_single (c (π t))]
          · simp
          · intro ℓ _ hne
            simp [Ne.symm hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [ih (Nat.le_of_lt hm), hite_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, mul_add]
        ring
  rw [featureEnergy_def]
  simp_rw [← prefixPartSumNat_card f π c]
  rw [hind (Fintype.card V) le_rfl]
  have hv : (∑ i : Fin (Fintype.card V), ‖f (π ⟨i.1, i.2⟩)‖ ^ 2) = ∑ v : V, ‖f v‖ ^ 2 :=
    Equiv.sum_comp π (fun v ↦ ‖f v‖ ^ 2)
  rw [hv]

end GreedyAlgorithm

section ApproximationGuarantee

private lemma two_mul_sum_lt_eq_sum_all {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hsym : ∀ a b : Fin n, g a b = g b a) (hdiag : ∀ a : Fin n, g a a = 0) :
    2 * ∑ t : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s < t), g t s =
      ∑ t : Fin n, ∑ s : Fin n, g t s := by
  classical
  have hupper :
      (∑ t : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ t < s), g t s) =
        ∑ t : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s < t), g t s := by
    simp_rw [Finset.sum_filter]
    rw [fintype_sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hsym s t]
  have hsplit : ∀ t : Fin n,
      (∑ s : Fin n, g t s) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s < t), g t s) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ t < s), g t s) := by
    intro t
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · simp [hlt, lt_asymm hlt]
    · simp [hdiag s]
    · simp [hgt, lt_asymm hgt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  linarith

/-- Any $k$-cut on a non-negatively weighted graph has value at most half the total entry sum of
$W$. -/
theorem cutVal_le_half_totalWeight {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j)
    {k : ℕ} (c : V → Fin k) :
    cutVal W c ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W.toMatrix i j := by
  classical
  rw [cutVal_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hcij : c i = c j
  · simp only [hcij, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      rw [hW i]
    · exact hnonneg i j hij
  · simp [hcij]

/-- The optimal Max-$k$-Cut value on a non-negatively weighted graph is at most half the total
weight sum. -/
theorem maxKCutOpt_le_half_totalWeight {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j)
    {k : ℕ} (hk : 1 ≤ k) :
    maxKCutOpt W k ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W.toMatrix i j := by
  obtain ⟨cOpt, hcOpt⟩ := exists_optimal_cut W hk
  rw [← hcOpt]
  exact cutVal_le_half_totalWeight hW hnonneg cOpt

/-- Greedy feature balancing achieves a cut value of at least $(1 - 1/k)$ times half the total
edge weight. -/
theorem greedy_approx_totalWeight {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    {f : V → EuclideanSpace ℝ (Fin r)} (hf : IsFeatureRep W f)
    {k : ℕ} (hk : 1 ≤ k) {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k}
    (hgreedy : IsGreedyAssignment f k π c) :
    (((k : ℝ) - 1) / (k : ℝ)) * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W.toMatrix i j) ≤
      cutVal W c := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hstep_sum : ∀ t : Fin (Fintype.card V),
      (k : ℝ) * inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t),
          W.toMatrix (π t) (π s) := by
    intro t
    have hle : (k : ℝ) * inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) ≤
        ∑ ℓ : Fin k, inner ℝ (f (π t)) (prefixPartSum f π c t ℓ) := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        fun ℓ _ ↦ hgreedy.2 t ℓ
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    refine hle.trans_eq ?_
    rw [← inner_sum, sum_prefixPartSum_eq_sum_lt, inner_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : π t ≠ π s := π.injective.ne (ne_of_gt (Finset.mem_filter.mp hs).2)
    exact (hf (π t) (π s) hne).symm
  have hall_steps := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    fun t _ ↦ hstep_sum t
  rw [← Finset.mul_sum] at hall_steps
  have hleft_id :
      2 * (∑ t : Fin (Fintype.card V),
          inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t)))) =
        ∑ i : V, ∑ j : V, if c i = c j then W.toMatrix i j else 0 := by
    have hterm_t : ∀ t : Fin (Fintype.card V),
        inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t),
            if c (π s) = c (π t) then W.toMatrix (π t) (π s) else 0 := by
      intro t
      rw [prefixPartSum, inner_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hst : s < t
      · have hne : π t ≠ π s := π.injective.ne (ne_of_gt hst)
        by_cases hcs : c (π s) = c (π t)
        · simp [hst, hcs, hf (π t) (π s) hne]
        · simp [hst, hcs]
      · simp [hst]
    simp_rw [hterm_t]
    rw [two_mul_sum_lt_eq_sum_all
      (fun t s ↦ if c (π s) = c (π t) then W.toMatrix (π t) (π s) else 0)
      (fun a b ↦ by
        by_cases hab : c (π b) = c (π a)
        · simp [hab, W.toMatrix_apply_comm]
        · simp [hab, Ne.symm hab])
      (fun a ↦ by simp [hW (π a)])]
    have houter :
        (∑ t : Fin (Fintype.card V),
            ∑ s : Fin (Fintype.card V),
              if c (π s) = c (π t) then W.toMatrix (π t) (π s) else 0) =
          ∑ t : Fin (Fintype.card V),
            ∑ j : V, if c j = c (π t) then W.toMatrix (π t) j else 0 :=
      Finset.sum_congr rfl fun t _ ↦
        Equiv.sum_comp π (fun j : V ↦ if c j = c (π t) then W.toMatrix (π t) j else 0)
    rw [houter, Equiv.sum_comp π (fun i : V ↦ ∑ j : V, if c j = c i then W.toMatrix i j else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcij : c i = c j <;> simp [hcij, eq_comm]
  have hright_id :
      2 * (∑ t : Fin (Fintype.card V),
          ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t),
            W.toMatrix (π t) (π s)) =
        ∑ i : V, ∑ j : V, W.toMatrix i j := by
    rw [two_mul_sum_lt_eq_sum_all (fun t s ↦ W.toMatrix (π t) (π s))
      (fun a b ↦ W.toMatrix_apply_comm (π a) (π b)) (fun a ↦ hW (π a))]
    have houter :
        (∑ t : Fin (Fintype.card V), ∑ s : Fin (Fintype.card V), W.toMatrix (π t) (π s)) =
          ∑ t : Fin (Fintype.card V), ∑ j : V, W.toMatrix (π t) j :=
      Finset.sum_congr rfl fun t _ ↦ Equiv.sum_comp π (fun j : V ↦ W.toMatrix (π t) j)
    rw [houter]
    exact Equiv.sum_comp π (fun i : V ↦ ∑ j : V, W.toMatrix i j)
  have hpart :
      (∑ i : V, ∑ j : V, if c i = c j then W.toMatrix i j else 0) +
        (∑ i : V, ∑ j : V, if c i ≠ c j then W.toMatrix i j else 0) =
      ∑ i : V, ∑ j : V, W.toMatrix i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcij : c i = c j <;> simp [hcij]
  have hscaled : (k : ℝ) * (2 * ∑ t : Fin (Fintype.card V),
      inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t)))) ≤
      2 * (∑ t : Fin (Fintype.card V),
        ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t),
          W.toMatrix (π t) (π s)) := by
    linarith
  rw [hleft_id, hright_id] at hscaled
  rw [cutVal_def]
  have hsub : (∑ i : V, ∑ j : V, if c i = c j then W.toMatrix i j else 0) =
      (∑ i : V, ∑ j : V, W.toMatrix i j) -
        (∑ i : V, ∑ j : V, if c i ≠ c j then W.toMatrix i j else 0) := by
    linarith
  rw [hsub] at hscaled
  have hfinal : (((k : ℝ) - 1) / (k : ℝ)) * (∑ i : V, ∑ j : V, W.toMatrix i j) ≤
      ∑ i : V, ∑ j : V, if c i ≠ c j then W.toMatrix i j else 0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
    linarith
  linarith

/-- Greedy feature balancing is a $(1 - 1/k)$-approximation algorithm for Max-$k$-Cut on any
graph with a non-negative-inner-product feature representation. -/
theorem greedy_approx_guarantee {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    {f : V → EuclideanSpace ℝ (Fin r)} (hf : IsFeatureRep W f)
    (hnonneg : ∀ i j : V, i ≠ j → 0 ≤ inner ℝ (f i) (f j))
    {k : ℕ} (hk : 1 ≤ k) {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k}
    (hgreedy : IsGreedyAssignment f k π c) :
    (((k : ℝ) - 1) / (k : ℝ)) * maxKCutOpt W k ≤ cutVal W c := by
  have hWnonneg : ∀ i j : V, i ≠ j → 0 ≤ W.toMatrix i j := by
    intro i j hij
    rw [hf i j hij]
    exact hnonneg i j hij
  have hcoeff : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_left (maxKCutOpt_le_half_totalWeight hW hWnonneg hk) hcoeff).trans
    (greedy_approx_totalWeight hW hf hk hgreedy)

end ApproximationGuarantee

section FeatureDominanceOptimality

private lemma inner_nonneg_of_coord_nonneg {r : ℕ} {u v : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ p : Fin r, 0 ≤ u p) (hv : ∀ p : Fin r, 0 ≤ v p) :
    0 ≤ inner ℝ u v := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hv p) (hu p)

private lemma inner_le_of_coord_le {r : ℕ} {u v₁ v₂ : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ p : Fin r, 0 ≤ u p) (hv : ∀ p : Fin r, v₁ p ≤ v₂ p) :
    inner ℝ u v₁ ≤ inner ℝ u v₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hv p) (hu p)

private lemma norm_sq_le_of_coord_le {r : ℕ} {u v : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ p : Fin r, 0 ≤ u p) (huv : ∀ p : Fin r, u p ≤ v p) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hu p, huv p]

private lemma norm_sq_lt_of_coord_le_of_ne {r : ℕ} {u v : EuclideanSpace ℝ (Fin r)}
    (hu : ∀ p : Fin r, 0 ≤ u p) (huv : ∀ p : Fin r, u p ≤ v p) (hne : u ≠ v) :
    ‖u‖ ^ 2 < ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hex : ∃ p₀ : Fin r, u p₀ < v p₀ := by
    by_contra h
    push Not at h
    apply hne
    ext p
    exact le_antisymm (huv p) (h p)
  obtain ⟨p₀, hp₀⟩ := hex
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hu p, huv p]
  · simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hu p₀, hp₀]

private lemma sum_apply_finset {ι : Type*} (s : Finset ι) {r : ℕ}
    (g : ι → EuclideanSpace ℝ (Fin r)) (p : Fin r) :
    (∑ i ∈ s, g i) p = ∑ i ∈ s, g i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma sum_nonneg_coord {ι : Type*} (s : Finset ι) {r : ℕ}
    (g : ι → EuclideanSpace ℝ (Fin r)) (hg : ∀ i ∈ s, ∀ p : Fin r, 0 ≤ g i p)
    (p : Fin r) : 0 ≤ (∑ i ∈ s, g i) p := by
  rw [sum_apply_finset]
  exact Finset.sum_nonneg fun i hi ↦ hg i hi p

/-- Lower bound on the feature energy $\Phi(c')$ of any $k$-partition in the presence of a
feature-dominating set $I$ of size $k - 1$. -/
theorem featureEnergy_lower_bound_of_isFeatureDominating {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} (hfnonneg : IsNonnegFeatures f)
    {k : ℕ} (hk : 2 ≤ k) {I : Finset V} (hdom : IsFeatureDominating f k I)
    (c' : V → Fin k) :
    (∑ i ∈ I, ‖f i‖ ^ 2) +
        ‖∑ j ∈ @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ,
          f j‖ ^ 2 ≤ featureEnergy f c' := by
  classical
  obtain ⟨hIcard, hIdom⟩ := hdom
  set R : Finset V := Finset.univ \ I
  set σ : EuclideanSpace ℝ (Fin r) := ∑ j ∈ R, f j
  have hR_eq :
      @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ = R := by
    ext v; simp [R]
  rw [hR_eq]
  have hIdom' : ∀ i ∈ I, ∀ p : Fin r, σ p ≤ f i p := fun i hi p ↦ by
    dsimp only [σ]
    rw [sum_apply_finset, ← hR_eq]
    exact hIdom i hi p
  have hσ_nonneg : ∀ p : Fin r, 0 ≤ σ p := fun p ↦ sum_nonneg_coord R f (fun j _ ↦ hfnonneg j) p
  let Ipart : Fin k → Finset V := fun ℓ ↦ I.filter (fun i ↦ c' i = ℓ)
  let Rpart : Fin k → Finset V := fun ℓ ↦ R.filter (fun j ↦ c' j = ℓ)
  let u : Fin k → EuclideanSpace ℝ (Fin r) := fun ℓ ↦ ∑ i ∈ Ipart ℓ, f i
  let v : Fin k → EuclideanSpace ℝ (Fin r) := fun ℓ ↦ ∑ j ∈ Rpart ℓ, f j
  have hu_nonneg : ∀ ℓ p, 0 ≤ u ℓ p :=
    fun ℓ p ↦ sum_nonneg_coord (Ipart ℓ) f (fun i _ ↦ hfnonneg i) p
  have hv_nonneg : ∀ ℓ p, 0 ≤ v ℓ p :=
    fun ℓ p ↦ sum_nonneg_coord (Rpart ℓ) f (fun j _ ↦ hfnonneg j) p
  have hpart_split : ∀ ℓ : Fin k, partFeatureSum f c' ℓ = u ℓ + v ℓ := by
    intro ℓ
    ext p
    simp only [partFeatureSum_apply, PiLp.add_apply, u, v, sum_apply_finset, Ipart, Rpart, R,
      Finset.sum_filter]
    rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hc : c' x = ℓ <;> simp [hc]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hc : c' x = ℓ <;> simp [hc]
  have hu_norm_sq : ∀ ℓ : Fin k,
      (∑ i ∈ Ipart ℓ, ‖f i‖ ^ 2) +
          ((Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) • ‖σ‖ ^ 2 ≤
        ‖u ℓ‖ ^ 2 := by
    intro ℓ
    have hexp : ‖u ℓ‖ ^ 2 =
        (∑ i ∈ Ipart ℓ, ‖f i‖ ^ 2) +
          ∑ i ∈ Ipart ℓ, ∑ h ∈ (Ipart ℓ).erase i, inner ℝ (f h) (f i) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
      simp only [RCLike.re_to_real, u, sum_inner, inner_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase (Ipart ℓ) (fun h ↦ inner ℝ (f h) (f i)) hi,
        real_inner_self_eq_norm_sq]
    rw [hexp]
    gcongr
    have hpair : ∀ i ∈ Ipart ℓ, ∀ h ∈ (Ipart ℓ).erase i, ‖σ‖ ^ 2 ≤ inner ℝ (f h) (f i) := by
      intro i hi h hh
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      have hhI : h ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
      have h1 : ‖σ‖ ^ 2 ≤ inner ℝ σ (f i) := by
        rw [← real_inner_self_eq_norm_sq]
        exact inner_le_of_coord_le hσ_nonneg (hIdom' i hiI)
      have h2 : inner ℝ σ (f i) ≤ inner ℝ (f h) (f i) := by
        rw [real_inner_comm (f i) σ, real_inner_comm (f i) (f h)]
        exact inner_le_of_coord_le (hfnonneg i) (hIdom' h hhI)
      exact h1.trans h2
    have hsum_ge :
        ∑ i ∈ Ipart ℓ, ∑ _h ∈ (Ipart ℓ).erase i, ‖σ‖ ^ 2 ≤
          ∑ i ∈ Ipart ℓ, ∑ h ∈ (Ipart ℓ).erase i, inner ℝ (f h) (f i) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun h hh ↦ hpair i hi h hh
    refine le_trans ?_ hsum_ge
    have hconst_in :
        (∑ i ∈ Ipart ℓ, ∑ _h ∈ (Ipart ℓ).erase i, ‖σ‖ ^ 2) =
          ∑ _i ∈ Ipart ℓ, ((Ipart ℓ).card - 1) • ‖σ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi]
    rw [hconst_in, Finset.sum_const, smul_smul]
  have hcard_sum : ∑ ℓ : Fin k, (Ipart ℓ).card = k - 1 := by
    rw [← hIcard]
    simp only [Ipart]
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp
    · intro ℓ₁ _ ℓ₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hu_total : ∑ ℓ : Fin k, ∑ i ∈ Ipart ℓ, ‖f i‖ ^ 2 = ∑ i ∈ I, ‖f i‖ ^ 2 := by
    simp only [Ipart]
    exact Finset.sum_fiberwise_of_maps_to (g := c') (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ ‖f i‖ ^ 2)
  by_cases hmult : ∃ ℓ₁ : Fin k, 2 ≤ (Ipart ℓ₁).card
  · obtain ⟨ℓ₁, hℓ₁⟩ := hmult
    have h1 : 1 ≤ ∑ ℓ : Fin k, (Ipart ℓ).card * ((Ipart ℓ).card - 1) := by
      have hterm : 1 ≤ (Ipart ℓ₁).card * ((Ipart ℓ₁).card - 1) := by
        have hsub : 1 ≤ (Ipart ℓ₁).card - 1 := by omega
        exact Nat.mul_pos (by omega) hsub
      exact hterm.trans (Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin k)))
        (f := fun ℓ : Fin k ↦ (Ipart ℓ).card * ((Ipart ℓ).card - 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ₁))
    have h2 : (∑ i ∈ I, ‖f i‖ ^ 2) + ‖σ‖ ^ 2 ≤ ∑ ℓ : Fin k, ‖u ℓ‖ ^ 2 := by
      have hsum : ∑ ℓ : Fin k, ((∑ i ∈ Ipart ℓ, ‖f i‖ ^ 2) +
            ((Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) • ‖σ‖ ^ 2) ≤
          ∑ ℓ : Fin k, ‖u ℓ‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ hu_norm_sq ℓ
      rw [Finset.sum_add_distrib, hu_total] at hsum
      have hnsmul :
          (∑ ℓ : Fin k, ((Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) • ‖σ‖ ^ 2) =
            ((∑ ℓ : Fin k, (Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) : ℝ) * ‖σ‖ ^ 2 := by
        simp [nsmul_eq_mul, Finset.sum_mul]
      rw [hnsmul] at hsum
      have hmul : (1 : ℝ) * ‖σ‖ ^ 2 ≤
          ((∑ ℓ : Fin k, (Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) : ℝ) * ‖σ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _)
      linarith
    have h3 : ∑ ℓ : Fin k, ‖u ℓ‖ ^ 2 ≤ featureEnergy f c' := by
      rw [featureEnergy_def]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [hpart_split ℓ, real_norm_add_sq]
      have hinner_nn : 0 ≤ inner ℝ (u ℓ) (v ℓ) :=
        inner_nonneg_of_coord_nonneg (hu_nonneg ℓ) (hv_nonneg ℓ)
      nlinarith [sq_nonneg ‖v ℓ‖]
    change ∑ i ∈ I, ‖f i‖ ^ 2 + ‖σ‖ ^ 2 ≤ _
    exact h2.trans h3
  · push Not at hmult
    let B : Finset (Fin k) := Finset.univ.filter (fun ℓ ↦ (Ipart ℓ).card = 1)
    let E : Finset (Fin k) := Finset.univ.filter (fun ℓ ↦ (Ipart ℓ).card = 0)
    have hBE_union : B ∪ E = Finset.univ := by
      ext ℓ
      have hlt : (Ipart ℓ).card < 2 := hmult ℓ
      have hcases : (Ipart ℓ).card = 1 ∨ (Ipart ℓ).card = 0 := by omega
      simp only [B, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro hcases
    have hBE_disj : Disjoint B E :=
      Finset.disjoint_left.mpr fun ℓ hB hE ↦ by
        have h1 := (Finset.mem_filter.mp hB).2
        have h0 := (Finset.mem_filter.mp hE).2
        omega
    have hBcard : B.card = k - 1 := by
      have hsum : ∑ ℓ ∈ B ∪ E, (Ipart ℓ).card = k - 1 := by rw [hBE_union]; exact hcard_sum
      have hBsum : ∑ ℓ ∈ B, (Ipart ℓ).card = B.card := by
        have hc : ∑ ℓ ∈ B, (Ipart ℓ).card = ∑ _ℓ ∈ B, 1 :=
          Finset.sum_congr rfl fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
        rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
      have hEsum : ∑ ℓ ∈ E, (Ipart ℓ).card = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
      rw [Finset.sum_union hBE_disj, hBsum, hEsum, add_zero] at hsum
      omega
    have hEcard : E.card = 1 := by
      have htot : (B ∪ E).card = k := by
        rw [hBE_union]
        exact Finset.card_fin k
      rw [Finset.card_union_of_disjoint hBE_disj, hBcard] at htot
      omega
    obtain ⟨ℓ₀, hEeq⟩ := Finset.card_eq_one.mp hEcard
    have hσ_split : (∑ ℓ ∈ B, v ℓ) + v ℓ₀ = σ := by
      have hv_all : ∑ ℓ : Fin k, v ℓ = σ := by
        simp only [v, Rpart, σ]
        exact Finset.sum_fiberwise_of_maps_to (g := c') (t := (Finset.univ : Finset (Fin k)))
          (fun _ _ ↦ Finset.mem_univ _) f
      rw [← hv_all, ← hBE_union, Finset.sum_union hBE_disj, hEeq, Finset.sum_singleton]
    have hB_bound : ∀ ℓ ∈ B, ‖u ℓ‖ ^ 2 + 2 * inner ℝ σ (v ℓ) ≤ ‖partFeatureSum f c' ℓ‖ ^ 2 := by
      intro ℓ hℓ
      have hc1 : (Ipart ℓ).card = 1 := (Finset.mem_filter.mp hℓ).2
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
      have hi₀I : i₀ ∈ I := by
        have : i₀ ∈ Ipart ℓ := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp this).1
      have hu_eq : u ℓ = f i₀ := by simp [u, hi₀]
      rw [hpart_split ℓ, real_norm_add_sq]
      have hinner_ge : inner ℝ σ (v ℓ) ≤ inner ℝ (u ℓ) (v ℓ) := by
        rw [hu_eq, real_inner_comm (v ℓ) σ, real_inner_comm (v ℓ) (f i₀)]
        exact inner_le_of_coord_le (hv_nonneg ℓ) (hIdom' i₀ hi₀I)
      nlinarith [sq_nonneg ‖v ℓ‖]
    have hE_bound : ‖u ℓ₀‖ ^ 2 + ‖v ℓ₀‖ ^ 2 ≤ ‖partFeatureSum f c' ℓ₀‖ ^ 2 := by
      have hc0 : (Ipart ℓ₀).card = 0 := by
        have : ℓ₀ ∈ E := by rw [hEeq]; exact Finset.mem_singleton_self ℓ₀
        exact (Finset.mem_filter.mp this).2
      have hemp : Ipart ℓ₀ = ∅ := Finset.card_eq_zero.mp hc0
      have hu0 : u ℓ₀ = 0 := by simp [u, hemp]
      rw [hpart_split ℓ₀, hu0, zero_add, norm_zero]
      linarith
    have hu_ge_I : ∑ i ∈ I, ‖f i‖ ^ 2 ≤ ∑ ℓ : Fin k, ‖u ℓ‖ ^ 2 := by
      rw [← hu_total]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have h := hu_norm_sq ℓ
      have hnn : 0 ≤ (((Ipart ℓ).card * ((Ipart ℓ).card - 1) : ℕ) • ‖σ‖ ^ 2) :=
        nsmul_nonneg (sq_nonneg _) _
      linarith
    rw [featureEnergy_def, ← hBE_union, Finset.sum_union hBE_disj, hEeq, Finset.sum_singleton]
    have hsumB := Finset.sum_le_sum hB_bound
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum] at hsumB
    have hu_split : (∑ ℓ ∈ B, ‖u ℓ‖ ^ 2) + ‖u ℓ₀‖ ^ 2 = ∑ ℓ : Fin k, ‖u ℓ‖ ^ 2 := by
      rw [← hBE_union, Finset.sum_union hBE_disj, hEeq, Finset.sum_singleton]
    set vB : EuclideanSpace ℝ (Fin r) := ∑ ℓ ∈ B, v ℓ
    have hvB_nonneg : ∀ p : Fin r, 0 ≤ vB p :=
      fun p ↦ sum_nonneg_coord B v (fun ℓ _ ↦ hv_nonneg ℓ) p
    have hσ_quad : ‖σ‖ ^ 2 ≤ 2 * inner ℝ σ vB + ‖v ℓ₀‖ ^ 2 := by
      rw [← hσ_split, real_norm_add_sq, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm (v ℓ₀) vB]
      have hnn : 0 ≤ inner ℝ vB (v ℓ₀) := inner_nonneg_of_coord_nonneg hvB_nonneg (hv_nonneg ℓ₀)
      nlinarith [sq_nonneg ‖vB‖]
    change ∑ i ∈ I, ‖f i‖ ^ 2 + ‖σ‖ ^ 2 ≤ _
    linarith

/-- Upper bound on the feature energy $\Phi(c)$ produced by any greedy assignment under a
feature-dominating set $I$ of size $k - 1$, handling all norm and inner-product ties. -/
theorem greedy_featureEnergy_le_of_isFeatureDominating {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} (hfnonneg : IsNonnegFeatures f)
    {k : ℕ} (hk : 2 ≤ k) {I : Finset V} (hdom : IsFeatureDominating f k I)
    {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k}
    (hgreedy : IsGreedyAssignment f k π c) :
    featureEnergy f c ≤ (∑ i ∈ I, ‖f i‖ ^ 2) +
      ‖∑ j ∈ @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ,
        f j‖ ^ 2 := by
  classical
  obtain ⟨hIcard, hIdom⟩ := hdom
  set R : Finset V := Finset.univ \ I
  set σ : EuclideanSpace ℝ (Fin r) := ∑ j ∈ R, f j
  have hR_eq :
      @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ = R := by
    ext v; simp [R]
  rw [hR_eq]
  have hIdom' : ∀ i ∈ I, ∀ p : Fin r, σ p ≤ f i p := fun i hi p ↦ by
    dsimp only [σ]
    rw [sum_apply_finset, ← hR_eq]
    exact hIdom i hi p
  have hσ_nonneg : ∀ p : Fin r, 0 ≤ σ p := fun p ↦ sum_nonneg_coord R f (fun j _ ↦ hfnonneg j) p
  have hdom_norm : ∀ i ∈ I, ‖σ‖ ≤ ‖f i‖ := by
    intro i hi
    have hsq := norm_sq_le_of_coord_le hσ_nonneg (hIdom' i hi)
    nlinarith [norm_nonneg σ, norm_nonneg (f i)]
  have hR_le_σ : ∀ j ∈ R, ∀ p : Fin r, f j p ≤ σ p := by
    intro j hj p
    have hsplit : σ = f j + ∑ j' ∈ R.erase j, f j' := (Finset.add_sum_erase R f hj).symm
    have hrest : 0 ≤ (∑ j' ∈ R.erase j, f j') p :=
      sum_nonneg_coord (R.erase j) f (fun j' _ ↦ hfnonneg j') p
    have happly : σ p = f j p + (∑ j' ∈ R.erase j, f j') p := by
      rw [hsplit]; rfl
    linarith
  have hR_tie : ∀ j ∈ R, ‖σ‖ ≤ ‖f j‖ → f j = σ ∧ ∀ j' ∈ R, j' ≠ j → f j' = 0 := by
    intro j hj hnorm
    have hfj_eq_σ : f j = σ := by
      by_contra hne
      have hlt := norm_sq_lt_of_coord_le_of_ne (hfnonneg j) (hR_le_σ j hj) hne
      nlinarith [norm_nonneg σ, norm_nonneg (f j)]
    refine ⟨hfj_eq_σ, fun j' hj' hne ↦ ?_⟩
    have hsplit : σ = f j + ∑ u ∈ R.erase j, f u := (Finset.add_sum_erase R f hj).symm
    have hsum0 : ∑ u ∈ R.erase j, f u = 0 := by
      have : f j + ∑ u ∈ R.erase j, f u = f j + 0 := by rw [← hsplit, hfj_eq_σ, add_zero]
      exact add_left_cancel this
    ext p
    have h0 : (∑ u ∈ R.erase j, f u) p = 0 := by rw [hsum0]; rfl
    rw [sum_apply_finset] at h0
    have hle0 : f j' p ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (fun u _ ↦ hfnonneg u p)
        (Finset.mem_erase.mpr ⟨hne, hj'⟩)
    exact le_antisymm hle0 (hfnonneg j' p)
  have hstep_bound : ∀ t : Fin (Fintype.card V),
      inner ℝ (f (π t)) (prefixPartSum f π c t (c (π t))) ≤
        if π t ∈ I then 0
        else ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
          inner ℝ (f (π t)) (f (π s)) := by
    intro t
    by_cases htI : π t ∈ I
    · simp only [htI, ↓reduceIte]
      let S_nz : Finset V :=
        (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ f (π s) ≠ 0)).image π
      have hsub : S_nz ⊆ I.erase (π t) ∪ (S_nz \ I) := by
        intro u hu
        by_cases huI : u ∈ I
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, huI⟩)
          rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
          exact π.injective.ne (ne_of_lt (Finset.mem_filter.mp hs).2.1)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huI⟩)
      have hcard_R : (S_nz \ I).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        obtain ⟨hu₁S, hu₁I⟩ := Finset.mem_sdiff.mp hu₁
        obtain ⟨hu₂S, hu₂I⟩ := Finset.mem_sdiff.mp hu₂
        rcases Finset.mem_image.mp hu₁S with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hu₂S with ⟨s₂, hs₂, rfl⟩
        have hs₁lt : s₁ < t := (Finset.mem_filter.mp hs₁).2.1
        have hs₂nz : f (π s₂) ≠ 0 := (Finset.mem_filter.mp hs₂).2.2
        have hs₁R : π s₁ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁I⟩
        have hs₂R : π s₂ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂I⟩
        have hnorm1 : ‖σ‖ ≤ ‖f (π s₁)‖ :=
          (hdom_norm (π t) htI).trans (hgreedy.1 (le_of_lt hs₁lt))
        by_contra hne
        exact hs₂nz ((hR_tie (π s₁) hs₁R hnorm1).2 (π s₂) hs₂R (Ne.symm hne))
      have hcard_lt : S_nz.card < k := by
        have h1 : S_nz.card ≤ (I.erase (π t)).card + (S_nz \ I).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_erase_of_mem htI, hIcard] at h1
        omega
      have hex_empty : ∃ ℓ₀ : Fin k, ℓ₀ ∉ S_nz.image c := by
        by_contra hall
        push Not at hall
        have huniv : (Finset.univ : Finset (Fin k)) ⊆ S_nz.image c := fun ℓ _ ↦ hall ℓ
        have hle : k ≤ (S_nz.image c).card := by
          simpa using Finset.card_le_card huniv
        have hle2 := hle.trans Finset.card_image_le
        omega
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_empty
      have hpref0 : prefixPartSum f π c t ℓ₀ = 0 := by
        rw [prefixPartSum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        obtain ⟨hst, hcs⟩ := (Finset.mem_filter.mp hs).2
        by_contra hfnz
        have hmem : π s ∈ S_nz :=
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hfnz⟩, rfl⟩
        exact hℓ₀ (Finset.mem_image.mpr ⟨π s, hmem, hcs⟩)
      refine (hgreedy.2 t ℓ₀).trans ?_
      simp [hpref0]
    · simp only [htI, ↓reduceIte]
      let I_prev : Finset V :=
        (Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ I)).image π
      have hI_sub : I_prev ⊆ I := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
        exact (Finset.mem_filter.mp hs).2.2
      have hcard_lt : I_prev.card < k := by
        have hle := (Finset.card_le_card hI_sub).trans_eq hIcard
        omega
      have hex_free : ∃ ℓ₀ : Fin k, ℓ₀ ∉ I_prev.image c := by
        by_contra hall
        push Not at hall
        have huniv : (Finset.univ : Finset (Fin k)) ⊆ I_prev.image c := fun ℓ _ ↦ hall ℓ
        have hle : k ≤ (I_prev.image c).card := by
          simpa using Finset.card_le_card huniv
        have hle2 := hle.trans Finset.card_image_le
        omega
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_free
      have hcoord_le : ∀ p : Fin r,
          prefixPartSum f π c t ℓ₀ p ≤
            (∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
              f (π s)) p := by
        intro p
        rw [prefixPartSum_apply, sum_apply_finset]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hfnonneg (π s) p)
        intro s hs
        obtain ⟨hst, hcs⟩ := (Finset.mem_filter.mp hs).2
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hst, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hsI
        have hmem : π s ∈ I_prev :=
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hsI⟩, rfl⟩
        exact hℓ₀ (Finset.mem_image.mpr ⟨π s, hmem, hcs⟩)
      refine (hgreedy.2 t ℓ₀).trans ?_
      refine (inner_le_of_coord_le (hfnonneg (π t)) hcoord_le).trans_eq ?_
      rw [inner_sum]
  rw [featureEnergy_eq_sum_norm_sq_add_two_mul_prefix f π c]
  have hv_split : (∑ v : V, ‖f v‖ ^ 2) = (∑ i ∈ I, ‖f i‖ ^ 2) + ∑ j ∈ R, ‖f j‖ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
  have hσ_norm_sq : ‖σ‖ ^ 2 =
      (∑ j ∈ R, ‖f j‖ ^ 2) +
        2 * ∑ t : Fin (Fintype.card V),
          if π t ∈ R then
            ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
              inner ℝ (f (π t)) (f (π s))
          else 0 := by
    have hsum_R : ∀ {M : Type} [AddCommMonoid M] (g : V → M),
        (∑ t : Fin (Fintype.card V), if π t ∈ R then g (π t) else 0) = ∑ j ∈ R, g j := by
      intro M _ g
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (s := Finset.univ.filter (fun t : Fin (Fintype.card V) ↦ π t ∈ R))
        (t := R) (fun (t : Fin (Fintype.card V)) _ ↦ π t)
        (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun j hj ↦ ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩,
          π.apply_symm_apply j⟩)
        (fun _ _ ↦ rfl)
    have hR_sum : σ = ∑ t : Fin (Fintype.card V), if π t ∈ R then f (π t) else 0 :=
      (hsum_R (M := EuclideanSpace ℝ (Fin r)) f).symm
    have hdiag : (∑ t : Fin (Fintype.card V), ‖if π t ∈ R then f (π t) else 0‖ ^ 2) =
        ∑ j ∈ R, ‖f j‖ ^ 2 := by
      have hite : ∀ t : Fin (Fintype.card V),
          ‖if π t ∈ R then f (π t) else 0‖ ^ 2 = if π t ∈ R then ‖f (π t)‖ ^ 2 else 0 := by
        intro t
        by_cases htR : π t ∈ R <;> simp [htR]
      simp_rw [hite]
      exact hsum_R (fun j ↦ ‖f j‖ ^ 2)
    rw [hR_sum, norm_sum_fin_sq_eq, hdiag]
    congr 1
    let g : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ := fun t s ↦
      inner ℝ (if π s ∈ R then f (π s) else 0) (if π t ∈ R then f (π t) else 0)
    have hoff : (∑ t : Fin (Fintype.card V),
        ∑ s ∈ Finset.univ.erase t, g t s) =
        ∑ t : Fin (Fintype.card V),
          ((∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t), g t s) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ t < s), g t s)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.sum_filter]
      have hself := Finset.add_sum_erase (M := ℝ) Finset.univ (fun s ↦ g t s) (Finset.mem_univ t)
      have hpart_t : (∑ s : Fin (Fintype.card V), g t s) =
          g t t +
            ((∑ s : Fin (Fintype.card V), if s < t then g t s else 0) +
              ∑ s : Fin (Fintype.card V), if t < s then g t s else 0) := by
        rw [← hself, ← Finset.sum_add_distrib,
          ← Finset.add_sum_erase (M := ℝ) Finset.univ
            (fun s ↦ (if s < t then g t s else 0) + if t < s then g t s else 0)
            (Finset.mem_univ t)]
        simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        rcases lt_trichotomy s t with hlt | rfl | hgt
        · simp [hlt, lt_asymm hlt]
        · exact False.elim (hne rfl)
        · simp [hgt, lt_asymm hgt]
      linarith
    have hupper : (∑ t : Fin (Fintype.card V),
        ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ t < s), g t s) =
        ∑ t : Fin (Fintype.card V),
          ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t), g t s := by
      simp_rw [Finset.sum_filter]
      rw [fintype_sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp [g, real_inner_comm]
    rw [hoff, Finset.sum_add_distrib, hupper]
    have hlt_eq : (∑ t : Fin (Fintype.card V),
        ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t), g t s) =
        ∑ t : Fin (Fintype.card V),
          if π t ∈ R then
            ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
              inner ℝ (f (π t)) (f (π s))
          else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases htR : π t ∈ R
      · simp only [htR, ↓reduceIte, g, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hst : s < t <;> by_cases hsR : π s ∈ R <;> simp [hst, hsR, real_inner_comm]
      · simp [htR, g]
    linarith
  have hsteps := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    fun t _ ↦ hstep_bound t
  have hrew_steps : (∑ t : Fin (Fintype.card V),
      if π t ∈ I then (0 : ℝ)
      else ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
        inner ℝ (f (π t)) (f (π s))) =
      ∑ t : Fin (Fintype.card V),
        if π t ∈ R then
          ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card V) ↦ s < t ∧ π s ∈ R),
            inner ℝ (f (π t)) (f (π s))
        else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases htI : π t ∈ I
    · have htR : π t ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 htI
      simp [htI, htR]
    · have htR : π t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htI⟩
      simp [htI, htR]
  rw [hrew_steps] at hsteps
  change _ ≤ ∑ i ∈ I, ‖f i‖ ^ 2 + ‖σ‖ ^ 2
  linarith

/-- Under feature dominance and non-negative features, greedy feature balancing returns an
optimal $k$-cut. -/
theorem greedy_optimal_of_featureDominance {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin r)}
    (hf : IsFeatureRep W f) (hfnonneg : IsNonnegFeatures f)
    {k : ℕ} (hk : 2 ≤ k) (hdom : HasFeatureDominance f k)
    {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k}
    (hgreedy : IsGreedyAssignment f k π c) :
    ∀ c' : V → Fin k, cutVal W c' ≤ cutVal W c := by
  obtain ⟨I, hIdom⟩ := hdom
  intro c'
  rw [cutVal_le_iff_featureEnergy_ge hf]
  exact (greedy_featureEnergy_le_of_isFeatureDominating hfnonneg hk hIdom hgreedy).trans
    (featureEnergy_lower_bound_of_isFeatureDominating hfnonneg hk hIdom c')

/-- Under feature dominance and non-negative features, the cut value attained by greedy feature
balancing equals `maxKCutOpt W k`. -/
theorem greedy_cutVal_eq_maxKCutOpt_of_featureDominance {V : Type*} [Fintype V] {r : ℕ}
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin r)}
    (hf : IsFeatureRep W f) (hfnonneg : IsNonnegFeatures f)
    {k : ℕ} (hk : 2 ≤ k) (hdom : HasFeatureDominance f k)
    {π : Fin (Fintype.card V) ≃ V} {c : V → Fin k}
    (hgreedy : IsGreedyAssignment f k π c) :
    cutVal W c = maxKCutOpt W k := by
  obtain ⟨cOpt, hcOpt⟩ := exists_optimal_cut W (by omega : 1 ≤ k)
  exact le_antisymm (cutVal_le_maxKCutOpt W c)
    (hcOpt ▸ greedy_optimal_of_featureDominance hf hfnonneg hk hdom hgreedy cOpt)

end FeatureDominanceOptimality

section RankOneBounds

/-- *A posteriori* optimality-gap bound for rank-1 feature graphs: if a $k$-partition
$c^{\mathrm{ALG}}$ satisfies $\Phi(c^{\mathrm{ALG}}) \le \alpha\,\Phi(c^*)$ with $\alpha \ge 1$,
then $\mathrm{Cut}(c^*) - \mathrm{Cut}(c^{\mathrm{ALG}}) \le
\frac{\alpha - 1}{2\alpha}\,\Phi(c^{\mathrm{ALG}})$. -/
theorem rankOne_aposteriori_bound {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin 1)}
    (hf : IsFeatureRep W f) {k : ℕ} {cAlg cOpt : V → Fin k} {α : ℝ}
    (hα : 1 ≤ α) (hratio : featureEnergy f cAlg ≤ α * featureEnergy f cOpt) :
    cutVal W cOpt - cutVal W cAlg ≤ ((α - 1) / (2 * α)) * featureEnergy f cAlg := by
  rw [cutVal_eq_half_norm_sq_sub_featureEnergy hf cOpt,
    cutVal_eq_half_norm_sq_sub_featureEnergy hf cAlg]
  have h2a : (0 : ℝ) < 2 * α := by linarith
  have hdiv : ((α - 1) / (2 * α)) * featureEnergy f cAlg =
      ((α - 1) * featureEnergy f cAlg) / (2 * α) := div_mul_eq_mul_div _ _ _
  rw [hdiv, le_div_iff₀ h2a]
  nlinarith [mul_comm α (featureEnergy f cOpt)]

/-- Specialization of the rank-1 *a posteriori* bound using the Chandra--Wong ratio
$\alpha = 25/24$, yielding
$\mathrm{Cut}(c^*) - \mathrm{Cut}(c^{\mathrm{ALG}}) \le \frac{1}{50}\,\Phi(c^{\mathrm{ALG}})$. -/
theorem rankOne_chandra_wong_bound {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin 1)}
    (hf : IsFeatureRep W f) {k : ℕ} {cAlg cOpt : V → Fin k}
    (hratio : featureEnergy f cAlg ≤ (25 / 24 : ℝ) * featureEnergy f cOpt) :
    cutVal W cOpt - cutVal W cAlg ≤ (1 / 50 : ℝ) * featureEnergy f cAlg := by
  have h := rankOne_aposteriori_bound hf (by norm_num : (1 : ℝ) ≤ 25 / 24) hratio
  norm_num at h
  linarith

/-- Specialization of the rank-1 *a posteriori* bound on instances admitting a perfectly
feature-balanced partition using the Goldberg--Shapiro ratio $\alpha = 37/36$, yielding
$\mathrm{Cut}(c^*) - \mathrm{Cut}(c^{\mathrm{ALG}}) \le \frac{1}{74}\,\Phi(c^{\mathrm{ALG}})$. -/
theorem rankOne_goldberg_shapiro_bound {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} {f : V → EuclideanSpace ℝ (Fin 1)}
    (hf : IsFeatureRep W f) {k : ℕ} {cAlg cOpt : V → Fin k}
    (hratio : featureEnergy f cAlg ≤ (37 / 36 : ℝ) * featureEnergy f cOpt) :
    cutVal W cOpt - cutVal W cAlg ≤ (1 / 74 : ℝ) * featureEnergy f cAlg := by
  have h := rankOne_aposteriori_bound hf (by norm_num : (1 : ℝ) ≤ 37 / 36) hratio
  norm_num at h
  linarith

end RankOneBounds

end Papers.arxiv_2608_08499
