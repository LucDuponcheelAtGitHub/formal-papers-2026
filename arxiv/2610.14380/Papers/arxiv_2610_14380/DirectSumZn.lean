module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14380.SparsificationTheorem
public import Papers.arxiv_2610_14380.ThetaPointCount

/-!
# Exponential Kissing Numbers from Sparsified $\mathbb{Z}^n$ (Section 5.1)

This module formalizes Section 5.1 (`thm: new G/A for Zn`, `thm:large p`) of Bennett, Hhan, Li,
and Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density", arXiv:2610.14380
(2026-10-09): for $\mathbb{Z}^n$ and target $\vec{t} = (1/2, \ldots, 1/2)^\top$, the ratio
$G / A \ge \alpha_{p,1}^n$ where $\alpha_{p,1} = 2 / c_p$, yielding rank-$n$ exact locally dense
sublattices and $\kappa_p(n) \ge \Omega(\alpha_{p,1}^n) = 2^{\Omega(n)}$ for all
$p > p_0 \approx 2.1397$, as well as $\lim_{p \to \infty} \alpha_{p,1} = 2$.

## Main declarations

- `alphaZn`, `targetHalf`, `one_lt_alphaZn`, `tendsto_alphaZn_atTop_two`:
  the exponential growth base $\alpha_{p,1} = 2 / c_p$ and the target
  $\vec{t} = (1/2, \ldots, 1/2)^\top$.
- `goodCount_div_annoyingCount_stdIntLattice_ge`: $G / A \ge \alpha_{p,1}^n$ for $\mathbb{Z}^n$.
- `exists_isExactLocallyDense_stdIntLattice_pow`, `maxKissingNumber_eventually_ge_alphaZn_pow`:
  rank-$n$ exact locally dense sublattices of $\mathbb{Z}^n$ and
  $\kappa_p(n) \ge \alpha_{p,1}^n / 8$ for all sufficiently large $n$ when $p > p_0$.

## Source correspondence

- Theorem 5.1 (`goodCount_div_annoyingCount_stdIntLattice_ge`): $G / A \ge \alpha_{p,1}^n$
- Corollary 5.2: `exists_isExactLocallyDense_stdIntLattice_pow`,
  `maxKissingNumber_eventually_ge_alphaZn_pow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Topology
open scoped BigOperators Matrix

/-! ### Section 5.1: Exponential Kissing Number from $\mathbb{Z}^n$ for $p > p_0$ -/

section ZnConstruction

/-- The constant $\alpha_{p,1} = 2 / c_p$ of Section 5.1. -/
noncomputable def alphaZn (p : ℝ) : ℝ :=
  2 / intPointBoundConst p

/-- Definitional equation for `alphaZn`. -/
theorem alphaZn_def (p : ℝ) : alphaZn p = 2 / intPointBoundConst p := by
  unfold alphaZn; rfl

/-- The half-integer target vector $\vec{t} = (1/2, \ldots, 1/2)^\top \in \mathbb{R}^n$. -/
noncomputable def targetHalf (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / 2

/-- Definitional equation for `targetHalf`. -/
theorem targetHalf_def (n : ℕ) : targetHalf n = fun _ : Fin n ↦ (1 / 2 : ℝ) := by
  unfold targetHalf; rfl

lemma targetHalf_apply (n : ℕ) (i : Fin n) : targetHalf n i = 1 / 2 := by
  unfold targetHalf; rfl

/-- When $p > p_0$, we have $\alpha_{p,1} > 1$. -/
theorem one_lt_alphaZn {p : ℝ} (hp : znCriticalP < p) : 1 < alphaZn p := by
  obtain ⟨hpos, hlt2⟩ := intPointBoundConst_lt_two_of_gt_znCriticalP hp
  rw [alphaZn_def, one_lt_div hpos]
  exact hlt2

/-- $\lim_{p \to \infty} \alpha_{p,1} = 2$. -/
theorem tendsto_alphaZn_atTop_two : Tendsto alphaZn atTop (𝓝 2) := by
  have h1 : Tendsto (fun p ↦ (2 : ℝ) / intPointBoundConst p) atTop (𝓝 ((2 : ℝ) / 1)) :=
    tendsto_const_nhds.div tendsto_intPointBoundConst_atTop_one one_ne_zero
  rw [div_one] at h1
  exact h1.congr fun p ↦ (alphaZn_def p).symm

private lemma binary_lpNorm_sub_targetHalf {p : ℝ} (hp : 0 < p) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    lpNorm p (x - targetHalf n) = (n : ℝ) ^ (1 / p) / 2 := by
  rw [lpNorm_def]
  have hterm : ∀ i : Fin n, |(x - targetHalf n) i| ^ p = (1 / 2 : ℝ) ^ p := fun i ↦ by
    rw [Pi.sub_apply]
    rcases hx i with hi | hi
    · rw [hi, targetHalf_apply, zero_sub, abs_neg, abs_of_pos (by norm_num)]
    · rw [hi, targetHalf_apply]; norm_num
  have hsum : ∑ i : Fin n, |(x - targetHalf n) i| ^ p = (n : ℝ) * (1 / 2 : ℝ) ^ p := by
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (by norm_num) p),
    ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne', Real.rpow_one]
  ring

/-- Distance from `targetHalf n` to `stdIntLattice n` is `n ^ (1 / p) / 2`, and the CVP set is
precisely `{0, 1}^n` of cardinality `2 ^ n`. -/
private theorem distToLattice_and_cvpSet_stdIntLattice {p : ℝ} (hp : 1 ≤ p) {n : ℕ} :
    distToLattice p (targetHalf n) (stdIntLattice n) = (n : ℝ) ^ (1 / p) / 2 ∧
    cvpSet p (targetHalf n) (stdIntLattice n) = {x : Fin n → ℝ | ∀ i, x i = 0 ∨ x i = 1} ∧
    (cvpSet p (targetHalf n) (stdIntLattice n)).ncard = 2 ^ n := by
  have hp0 : 0 < p := by linarith
  have hL : IsLattice (stdIntLattice n) := (isRankLattice_stdIntLattice n).isLattice
  have h01_mem : ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) → x ∈ stdIntLattice n := fun x hx ↦ by
    rw [mem_stdIntLattice_iff]
    intro i
    rcases hx i with hi | hi
    · exact ⟨0, by simp [hi]⟩
    · exact ⟨1, by simp [hi]⟩
  have hcoord_ge : ∀ x ∈ stdIntLattice n, ∀ i : Fin n, (1 / 2 : ℝ) ≤ |x i - targetHalf n i| := by
    intro x hx i
    obtain ⟨z, hz⟩ := (mem_stdIntLattice_iff.mp hx) i
    rw [← hz, targetHalf_apply]
    rcases le_or_gt z 0 with hz0 | hz1
    · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      rw [abs_of_nonneg (by linarith)]; linarith
  have hnorm_ge : ∀ x ∈ stdIntLattice n, (n : ℝ) ^ (1 / p) / 2 ≤ lpNorm p (x - targetHalf n) := by
    intro x hx
    have hpow : (n : ℝ) * (1 / 2 : ℝ) ^ p ≤ (lpNorm p (x - targetHalf n)) ^ p := by
      rw [lpNorm_rpow hp0]
      calc (n : ℝ) * (1 / 2 : ℝ) ^ p
          = ∑ _i : Fin n, (1 / 2 : ℝ) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, |(x - targetHalf n) i| ^ p := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Real.rpow_le_rpow (by norm_num) (hcoord_ge x hx i) hp0.le
    have htake := Real.rpow_le_rpow (by positivity) hpow (one_div_pos.mpr hp0).le
    rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg (by norm_num) p),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (lpNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one] at htake
    linarith
  have hzero_mem : (0 : Fin n → ℝ) ∈ stdIntLattice n := (stdIntLattice n).zero_mem
  have hdist_le : distToLattice p (targetHalf n) (stdIntLattice n) ≤ (n : ℝ) ^ (1 / p) / 2 := by
    have h1 := distToLattice_le_lpNorm_sub p (targetHalf n) hzero_mem
    have hnorm0 : lpNorm p ((0 : Fin n → ℝ) - targetHalf n) = (n : ℝ) ^ (1 / p) / 2 :=
      binary_lpNorm_sub_targetHalf hp0 fun _ ↦ Or.inl rfl
    rwa [hnorm0] at h1
  have hdist_ge : (n : ℝ) ^ (1 / p) / 2 ≤ distToLattice p (targetHalf n) (stdIntLattice n) := by
    obtain ⟨v, hvL, hveq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp (targetHalf n) hL
    rw [← hveq]
    exact hnorm_ge v hvL
  have hdist_eq : distToLattice p (targetHalf n) (stdIntLattice n) = (n : ℝ) ^ (1 / p) / 2 :=
    le_antisymm hdist_le hdist_ge
  have hcvp_eq : cvpSet p (targetHalf n) (stdIntLattice n) =
      {x : Fin n → ℝ | ∀ i, x i = 0 ∨ x i = 1} := by
    ext x
    rw [cvpSet_def, Set.mem_ofPred_eq, hdist_eq]
    constructor
    · rintro ⟨hxL, hxnorm⟩ i
      have hpow : ∑ j : Fin n, |x j - targetHalf n j| ^ p =
          ∑ _j : Fin n, (1 / 2 : ℝ) ^ p := by
        have h1 := congr_arg (fun t : ℝ ↦ t ^ p) hxnorm
        rw [lpNorm_rpow hp0, Real.div_rpow (by positivity) (by norm_num),
          ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
        have h2 : (n : ℝ) / (2 : ℝ) ^ p = ∑ _j : Fin n, (1 / 2 : ℝ) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
            Real.inv_rpow (by norm_num), div_eq_mul_inv]
        simpa [Pi.sub_apply] using h1.trans h2
      have hterm_le : ∀ j ∈ Finset.univ, (1 / 2 : ℝ) ^ p ≤ |x j - targetHalf n j| ^ p :=
        fun j _ ↦ Real.rpow_le_rpow (by norm_num) (hcoord_ge x hxL j) hp0.le
      have hj_eq : |x i - targetHalf n i| ^ p = (1 / 2 : ℝ) ^ p := by
        have hzero : ∑ j ∈ Finset.univ, (|x j - targetHalf n j| ^ p - (1 / 2 : ℝ) ^ p) = 0 := by
          rw [Finset.sum_sub_distrib, hpow, sub_self]
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ |x j - targetHalf n j| ^ p - (1 / 2 : ℝ) ^ p :=
          fun j hj ↦ sub_nonneg.mpr (hterm_le j hj)
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
        exact sub_eq_zero.mp hi0
      have habs : |x i - targetHalf n i| = 1 / 2 := by
        have htake := congr_arg (fun t : ℝ ↦ t ^ (1 / p)) hj_eq
        rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one] at htake
      rw [targetHalf_apply] at habs
      obtain ⟨z, hz⟩ := (mem_stdIntLattice_iff.mp hxL) i
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with hpos | hneg
      · right; linarith
      · left; linarith
    · intro hx01
      exact ⟨h01_mem x hx01, binary_lpNorm_sub_targetHalf hp0 hx01⟩
  have hcard : (cvpSet p (targetHalf n) (stdIntLattice n)).ncard = 2 ^ n := by
    rw [hcvp_eq]
    let e : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
    have he_inj : Function.Injective e := fun b₁ b₂ h ↦ by
      funext i
      have hi := congr_fun h i
      dsimp only [e] at hi
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
    have himg : Set.range e = {x : Fin n → ℝ | ∀ i, x i = 0 ∨ x i = 1} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, rfl⟩ i
        dsimp only [e]; split_ifs <;> simp
      · intro hx01
        refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
        rcases hx01 i with hi | hi
        · simp [e, hi]
        · simp [e, hi]
    rw [← himg, Set.ncard_range_of_injective he_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  exact ⟨hdist_eq, hcvp_eq, hcard⟩

/-- **Theorem 5.1 (`thm: new G/A for Zn`)**: for any $p \ge 1$ and $n \ge 1$,
with $\mathcal{L} = \mathbb{Z}^n$, $\vec{t} = (1/2, \ldots, 1/2)^\top$, and $r = n^{1/p} / 2$,
we have $G(\mathbb{Z}^n, \vec{t}, r) / A(\mathbb{Z}^n, \vec{t}, r) \ge \alpha_{p,1}^n$
(indeed strictly `$>`$ when $1 \le n$). -/
theorem goodCount_div_annoyingCount_stdIntLattice_ge {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (hn : 1 ≤ n) :
    let r : ℝ := (n : ℝ) ^ (1 / p) / 2
    alphaZn p ^ n ≤
      (goodCount p (stdIntLattice n) (targetHalf n) r : ℝ) /
        (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hL : IsRankLattice n (stdIntLattice n) := isRankLattice_stdIntLattice n
  intro r
  have hr : 0 < r := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  obtain ⟨hdist, _, hcvp_card⟩ := distToLattice_and_cvpSet_stdIntLattice (n := n) hp
  have h2t : (2 : ℤ) • targetHalf n ∈ stdIntLattice n := by
    rw [mem_stdIntLattice_iff]
    intro i
    exact ⟨1, by simp [two_smul, targetHalf_apply]; norm_num⟩
  obtain ⟨hAfin, hA_eq⟩ := annoyingCount_eq_openBallCount_of_two_smul_mem hp hL.isLattice h2t
    hdist.ge
  have hA_lt : (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ) <
      (intPointBoundConst p) ^ n := by
    rw [hA_eq]
    exact openBallCount_stdIntLattice_lt_pow_intPointBoundConst hp hn
  have hA_pos : (0 : ℝ) < (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ) := by
    exact_mod_cast one_le_annoyingCount hp0 hr hAfin
  have hG_eq : goodCount p (stdIntLattice n) (targetHalf n) r = 2 ^ n := by
    rw [goodCount_def, goodSet_def, ← hcvp_card, cvpSet_def, hdist]
  rw [hG_eq, Nat.cast_pow, Nat.cast_ofNat, alphaZn_def, div_pow, le_div_iff₀ hA_pos,
    div_mul_eq_mul_div, div_le_iff₀ (pow_pos (intPointBoundConst_pos hp) n)]
  exact mul_le_mul_of_nonneg_left hA_lt.le (by positivity)

/-- **Corollary 5.2 (`thm:large p`, exact locally dense sublattice of $\mathbb{Z}^n$)**:
for every $p > p_0$, $\alpha_{p,1} > 1$, and for all sufficiently large $n$ there exist a rank-$n$
sublattice $\mathcal{L}' \le \mathbb{Z}^n$ and $\vec{t}' \in \mathbb{R}^n$ forming a
$(p, n, \lceil \alpha_{p,1}^n / 8 \rceil)$-exact locally dense lattice with
$\kappa_p(\mathcal{L}' + \mathbb{Z}\vec{t}') \ge \lceil \alpha_{p,1}^n / 8 \rceil$. -/
theorem exists_isExactLocallyDense_stdIntLattice_pow {p : ℝ} (hp : znCriticalP < p) :
    1 < alphaZn p ∧
    ∀ᶠ n : ℕ in atTop,
      ∃ (L' : Submodule ℤ (Fin n → ℝ)) (t' : Fin n → ℝ),
        L' ≤ stdIntLattice n ∧
        IsExactLocallyDense p n (Nat.ceil (alphaZn p ^ n / 8)) L' t' ∧
        (alphaZn p ^ n / 8 : ℝ) ≤ (kissingNumber p (L' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
  have hp1 : 1 ≤ p := le_trans znCriticalP_spec.1 hp.le
  have hp0 : 0 < p := by linarith
  have hα : 1 < alphaZn p := one_lt_alphaZn hp
  refine ⟨hα, ?_⟩
  have hpow : Tendsto (fun n : ℕ ↦ alphaZn p ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hα
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop 64] with n hn1 hn64
  have hL : IsRankLattice n (stdIntLattice n) := isRankLattice_stdIntLattice n
  let r : ℝ := (n : ℝ) ^ (1 / p) / 2
  have hr : 0 < r := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    positivity
  have ht_span : targetHalf n ∈ Submodule.span ℝ (stdIntLattice n : Set (Fin n → ℝ)) := by
    have hsum : targetHalf n = ∑ j : Fin n, ((1 / 2 : ℝ) • Pi.single j (1 : ℝ)) := by
      funext i
      simp [targetHalf_apply, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [SetLike.mem_coe, mem_stdIntLattice_iff]
    intro i
    by_cases hij : i = j
    · subst hij; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hij]⟩
  have ht_not : targetHalf n ∉ stdIntLattice n := by
    intro hmem
    obtain ⟨z, hz⟩ := (mem_stdIntLattice_iff.mp hmem) ⟨0, hn1⟩
    rw [targetHalf_apply] at hz
    have h2 : (2 * z : ℤ) = 1 := by
      have : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  obtain ⟨hdist, _, _⟩ := distToLattice_and_cvpSet_stdIntLattice (n := n) hp1
  have h2t : (2 : ℤ) • targetHalf n ∈ stdIntLattice n := by
    rw [mem_stdIntLattice_iff]
    intro i
    exact ⟨1, by simp [two_smul, targetHalf_apply]; norm_num⟩
  obtain ⟨hAfin, _⟩ := annoyingCount_eq_openBallCount_of_two_smul_mem hp1 hL.isLattice h2t
    hdist.ge
  have hA_pos : (0 : ℝ) < (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ) := by
    exact_mod_cast one_le_annoyingCount hp0 hr hAfin
  have hGA_div := goodCount_div_annoyingCount_stdIntLattice_ge hp1 hn1
  have hGA_64 : 64 * annoyingCount p (stdIntLattice n) (targetHalf n) r ≤
      goodCount p (stdIntLattice n) (targetHalf n) r := by
    have h64_div : (64 : ℝ) ≤
        (goodCount p (stdIntLattice n) (targetHalf n) r : ℝ) /
          (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ) := hn64.trans hGA_div
    exact_mod_cast (le_div_iff₀ hA_pos).mp h64_div
  obtain ⟨L', t', hle, hLD, hkn⟩ :=
    exists_isExactLocallyDense_of_sparsification hp1 hL ht_span ht_not hr hAfin hGA_64
  have hceil_le : Nat.ceil (alphaZn p ^ n / 8) ≤
      Nat.ceil ((goodCount p (stdIntLattice n) (targetHalf n) r : ℝ) /
        (8 * (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ))) := by
    refine Nat.ceil_mono ?_
    have h8 : (goodCount p (stdIntLattice n) (targetHalf n) r : ℝ) /
        (8 * (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ)) =
        ((goodCount p (stdIntLattice n) (targetHalf n) r : ℝ) /
          (annoyingCount p (stdIntLattice n) (targetHalf n) r : ℝ)) / 8 := by ring
    rw [h8]
    exact div_le_div_of_nonneg_right hGA_div (by norm_num)
  have hLD' : IsExactLocallyDense p n (Nat.ceil (alphaZn p ^ n / 8)) L' t' := by
    rcases (isExactLocallyDense_def _ _ _ _ _).mp hLD with
      ⟨hp', hn', hL', ht', hcvp', hdm', hmult'⟩
    exact (isExactLocallyDense_def _ _ _ _ _).mpr
      ⟨hp', hn', hL', ht', hceil_le.trans hcvp', hdm', hmult'⟩
  have hkn' : (alphaZn p ^ n / 8 : ℝ) ≤
      (kissingNumber p (L' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
    have h1 : (Nat.ceil (alphaZn p ^ n / 8) : ℝ) ≤
        (kissingNumber p (L' ⊔ Submodule.span ℤ {t'}) : ℝ) := by
      exact_mod_cast (hceil_le.trans hkn)
    exact (Nat.le_ceil _).trans h1
  exact ⟨L', t', hle, hLD', hkn'⟩

/-- **Corollary 5.2 (`thm:large p`)**: for every $p > p_0$,
$\kappa_p(n) \ge \alpha_{p,1}^n / 8$ for all sufficiently large $n$. -/
theorem maxKissingNumber_eventually_ge_alphaZn_pow {p : ℝ} (hp : znCriticalP < p) :
    ∀ᶠ n : ℕ in atTop, (alphaZn p ^ n / 8 : ℝ) ≤ (maxKissingNumber p n : ℝ) := by
  have hp1 : 1 ≤ p := le_trans znCriticalP_spec.1 hp.le
  obtain ⟨_, hev⟩ := exists_isExactLocallyDense_stdIntLattice_pow hp
  filter_upwards [hev, eventually_ge_atTop 1] with n ⟨L', t', _, hLD, hkn⟩ _
  let M : Submodule ℤ (Fin n → ℝ) := L' ⊔ Submodule.span ℤ {t'}
  have hlat : IsLattice M := isLattice_sup_zspan_of_isExactLocallyDense hLD
  obtain ⟨hlo, _⟩ := finrank_sup_zspan_bounds hLD
  have hlo' : n ≤ Module.finrank ℤ M := hlo
  have hle_ambient : Module.finrank ℤ M ≤ n := by
    have hsp : Submodule.span ℤ (M : Set (Fin n → ℝ)) = M := Submodule.span_eq M
    have hdisc : DiscreteTopology (Submodule.span ℤ (M : Set (Fin n → ℝ))) := by
      rw [hsp]; exact (isLattice_def _).mp hlat
    have hfr := Real.finrank_eq_int_finrank_of_discrete (s := (M : Set (Fin n → ℝ))) hdisc
    rw [Set.finrank, Set.finrank, (LinearEquiv.ofEq _ _ hsp).finrank_eq] at hfr
    rw [← hfr]
    simpa using Submodule.finrank_le (Submodule.span ℝ (M : Set (Fin n → ℝ)))
  have hrank : IsRankLattice n M :=
    (isRankLattice_def _ _).mpr ⟨(isLattice_def _).mp hlat, le_antisymm hle_ambient hlo'⟩
  exact hkn.trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp1 hrank)

end ZnConstruction

end Papers.arxiv_2610_14380
