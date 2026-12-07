module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.Covering
public import Papers.arxiv_2608_18818.Hypercontractivity

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Quantized $q$-ary Phase--Riesz Products and the Rank-Sensitive Covering Bound

Over a finite field $F$ of cardinality $q$, this module constructs under standard Lean axioms
the positive and negative $q$-ary phase--Riesz products attached to an $F$-linearly independent
tuple of polynomial speeds and proves the rank-sensitive lower bound on the covering excess
$S = |\mathcal{F}| - q^k$:

1. **Speed combination map, phase evaluation map, and positive phase product**: `speedSub`,
   `speedComb`, `speedComb_injective`, `phaseEvalMap`, `phaseEvalMap_surjective`,
   `card_fiber_phaseEvalMap`, `positivePhaseProduct`, `positivePhaseProduct_eq_prod_sum`,
   `positivePhaseProduct_nonneg`, and `expect_positivePhaseProduct`.
2. **Phase excess function and all-level Fourier energy**: `phaseExcess`, `phaseExcess_bounds`,
   `expect_phaseExcess`, `phaseFourier_phaseExcess_of_ne_zero`, `logRatioL`, and
   `all_level_energy`.
3. **Negative Riesz product, master excess inequality, and rank-sensitive bound**:
   `oneCoordNegDensity`, `oneCoordNegDensity_eq_sub_sum`, `negativeRieszProduct`,
   `expect_negativeRieszProduct`, `levelSumQ`, `levelSumQ_le`, `riesz_test_ineq`,
   `master_eps_ineq`, `master_excess_ineq`, `rankExcessConst`, `rank_excess_lower_bound`,
   `rank_excess_lower_bound_of_two_le`, and `exists_abs_const_rank_excess_lower_bound`.

## Main declarations

- `Papers.arxiv_2608_18818.speedComb`, `Papers.arxiv_2608_18818.speedComb_injective`,
  `Papers.arxiv_2608_18818.phaseEvalMap`, `Papers.arxiv_2608_18818.phaseEvalMap_surjective`,
  `Papers.arxiv_2608_18818.card_fiber_phaseEvalMap`,
  `Papers.arxiv_2608_18818.positivePhaseProduct`,
  `Papers.arxiv_2608_18818.positivePhaseProduct_eq_prod_sum`,
  `Papers.arxiv_2608_18818.positivePhaseProduct_nonneg_and_expect`
- `Papers.arxiv_2608_18818.phaseExcess`, `Papers.arxiv_2608_18818.phaseExcess_bounds`,
  `Papers.arxiv_2608_18818.expect_phaseExcess`,
  `Papers.arxiv_2608_18818.phaseFourier_phaseExcess_of_ne_zero`,
  `Papers.arxiv_2608_18818.logRatioL`, `Papers.arxiv_2608_18818.all_level_energy`
- `Papers.arxiv_2608_18818.oneCoordNegDensity`,
  `Papers.arxiv_2608_18818.negativeRieszProduct`, `Papers.arxiv_2608_18818.levelSumQ`,
  `Papers.arxiv_2608_18818.levelSumQ_le`, `Papers.arxiv_2608_18818.riesz_test_ineq`,
  `Papers.arxiv_2608_18818.master_excess_ineq`, `Papers.arxiv_2608_18818.rankExcessConst`,
  `Papers.arxiv_2608_18818.rank_excess_lower_bound`,
  `Papers.arxiv_2608_18818.rank_excess_lower_bound_of_two_le`,
  `Papers.arxiv_2608_18818.exists_abs_const_rank_excess_lower_bound`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`
(`arXiv:2608.18818v2`):

- Section 1.3, Theorem 1.3:
  `rankExcessConst`, `rank_excess_lower_bound`, `rank_excess_lower_bound_of_two_le`,
  `exists_abs_const_rank_excess_lower_bound`.
- Section 4, Eqs. , : `speedSub`, `speedComb`,
  `speedComb_injective`.
- Section 4.1:
  `phaseEvalMap`, `phaseEvalMap_surjective`, `card_fiber_phaseEvalMap`, `positivePhaseProduct`,
  `positivePhaseProduct_eq_prod_sum`, `positivePhaseProduct_nonneg_and_expect`, `phaseExcess`,
  `phaseExcess_bounds`, `expect_phaseExcess`, `phaseFourier_phaseExcess_of_ne_zero`.
- Section 4.2: `logRatioL`,
  `all_level_energy`.
- Section 4.3:
  `oneCoordNegDensity`, `oneCoordNegDensity_eq_sub_sum`, `negativeRieszProduct`,
  `expect_negativeRieszProduct`, `levelSumQ`, `levelSumQ_le`, `riesz_test_ineq`,
  `master_eps_ineq`, `master_excess_ineq`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

open scoped Papers.arxiv_2608_18818

/-! ### Section 4.1: Speed combinations, phase evaluation, and positive phase product -/

section PositivePhaseProduct

/-- Membership $f \in F[T]_{< D+k}$ whenever $\deg f \le D$ and $k \ge 1$. -/
theorem mem_degreeLT_of_natDegree_le {F : Type*} [Field F] {D k : ℕ} {f : F[X]}
    (hdeg : f.natDegree ≤ D) (hk : 1 ≤ k) : f ∈ Polynomial.degreeLT F (D + k) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact Submodule.zero_mem _
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf, Nat.cast_lt]
    omega

/-- Viewing the $i$-th polynomial speed $m_i$ of degree $\le D$ inside $V_{D+k}$ when $k \ge 1$. -/
noncomputable def speedSub {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (i : Fin d) :
    Polynomial.degreeLT F (D + k) :=
  ⟨m i, mem_degreeLT_of_natDegree_le (hm_deg i) hk⟩

lemma speedSub_def {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (i : Fin d) :
    speedSub m hm_deg hk i = ⟨m i, mem_degreeLT_of_natDegree_le (hm_deg i) hk⟩ := by rfl

@[simp, grind =]
theorem coe_speedSub {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (i : Fin d) :
    (speedSub m hm_deg hk i : F[X]) = m i := by rfl

/-- Linear speed-combination map $A : F^d \to V_{D+k}$ sending $a \mapsto \sum_{i=1}^d a_i m_i$. -/
noncomputable def speedComb {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) :
    (Fin d → F) →ₗ[F] Polynomial.degreeLT F (D + k) where
  toFun a := ∑ i : Fin d, a i • speedSub m hm_deg hk i
  map_add' a₁ a₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_smul, Finset.smul_sum]

lemma speedComb_def {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (a : Fin d → F) :
    speedComb m hm_deg hk a = ∑ i : Fin d, a i • speedSub m hm_deg hk i := by rfl

@[simp, grind =]
theorem speedComb_apply {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (a : Fin d → F) :
    speedComb m hm_deg hk a = ∑ i : Fin d, a i • speedSub m hm_deg hk i := by rfl

theorem coe_speedComb {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (a : Fin d → F) :
    (speedComb m hm_deg hk a : F[X]) = ∑ i : Fin d, a i • m i := by
  simp [speedComb_apply]

/-- Value of `speedComb` on a single-coordinate vector `Pi.single i c`. -/
theorem speedComb_single {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (i : Fin d) (c : F) :
    speedComb m hm_deg hk (Pi.single i c) = c • speedSub m hm_deg hk i := by
  rw [speedComb_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]

/-- Injectivity of `speedComb` when the speeds $m_1, \dots, m_d$ are linearly independent over
$F$. -/
theorem speedComb_injective {F : Type*} [Field F] {D k d : ℕ} {m : Fin d → F[X]}
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (hli : LinearIndependent F m) :
    Function.Injective (speedComb m hm_deg hk) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  have hsum : ∑ i : Fin d, a i • m i = 0 := by
    simpa using congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  exact funext (Fintype.linearIndependent_iff.mp hli a hsum)

/-- Dimension bound $d \le D + k$ when $m_1, \dots, m_d$ are linearly independent of degree
$\le D$ and $k \ge 1$. -/
theorem rank_le_deg_add {F : Type*} [Field F] {D k d : ℕ} {m : Fin d → F[X]}
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (hli : LinearIndependent F m) :
    d ≤ D + k := by
  have hle := LinearMap.finrank_le_finrank_of_injective (speedComb_injective hm_deg hk hli)
  rwa [Module.finrank_fin_fun, finrank_degreeLT] at hle

/-- Phase evaluation map $\Lambda : V_{D+k} \to F^d$ sending $x \mapsto (\langle m_1, x \rangle,
\dots, \langle m_d, x \rangle)$. -/
noncomputable def phaseEvalMap {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) :
    Polynomial.degreeLT F (D + k) →ₗ[F] (Fin d → F) where
  toFun x i := coeffPairing F (D + k) (speedSub m hm_deg hk i) x
  map_add' x₁ x₂ := by ext i; exact map_add (coeffPairing F (D + k) (speedSub m hm_deg hk i)) x₁ x₂
  map_smul' c x := by ext i; exact map_smul (coeffPairing F (D + k) (speedSub m hm_deg hk i)) c x

lemma phaseEvalMap_def {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (x : Polynomial.degreeLT F (D + k))
    (i : Fin d) :
    phaseEvalMap m hm_deg hk x i = coeffPairing F (D + k) (speedSub m hm_deg hk i) x := by rfl

@[simp, grind =]
theorem phaseEvalMap_apply {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (x : Polynomial.degreeLT F (D + k))
    (i : Fin d) :
    phaseEvalMap m hm_deg hk x i = coeffPairing F (D + k) (speedSub m hm_deg hk i) x := by rfl

/-- Adjointness identity $a \cdot \Lambda(x) = \langle A a, x \rangle$ between `speedComb` and
`phaseEvalMap`. -/
theorem dotProd_phaseEvalMap {F : Type*} [Field F] {D k d : ℕ} (m : Fin d → F[X])
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (a : Fin d → F)
    (x : Polynomial.degreeLT F (D + k)) :
    dotProd a (phaseEvalMap m hm_deg hk x) =
      coeffPairing F (D + k) (speedComb m hm_deg hk a) x := by
  rw [dotProd_def, speedComb_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseEvalMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Surjectivity of `phaseEvalMap` when $m_1, \dots, m_d$ are linearly independent over $F$. -/
theorem phaseEvalMap_surjective {F : Type*} [Field F] {D k d : ℕ} {m : Fin d → F[X]}
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (hli : LinearIndependent F m) :
    Function.Surjective (phaseEvalMap m hm_deg hk) := by
  classical
  let S := speedComb m hm_deg hk
  have hker : LinearMap.ker S = ⊥ := LinearMap.ker_eq_bot.mpr (speedComb_injective hm_deg hk hli)
  obtain ⟨L, hL⟩ := S.exists_leftInverse_of_injective hker
  intro b
  let φ : Module.Dual F (Polynomial.degreeLT F (D + k)) :=
    { toFun := fun u ↦ ∑ j : Fin d, L u j * b j
      map_add' := fun u₁ u₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum] }
  let x := (coeffPairingEquiv F (D + k)).symm φ
  refine ⟨x, funext fun i ↦ ?_⟩
  have hLi : L (speedSub m hm_deg hk i) = Pi.single i 1 := by
    have h1 := LinearMap.congr_fun hL (Pi.single i (1 : F))
    simpa [S] using h1
  rw [phaseEvalMap_apply, coeffPairing_symm, ← coeffPairingEquiv_apply,
    (coeffPairingEquiv F (D + k)).apply_symm_apply]
  change ∑ j : Fin d, L (speedSub m hm_deg hk i) j * b j = b i
  rw [hLi, Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]

/-- Exact fibre cardinality $|\{x \in V_{D+k} : \Lambda(x) = b\}| = q^{D + k - d}$ under linear
independence of $m_1, \dots, m_d$. -/
theorem card_fiber_phaseEvalMap {F : Type*} [Field F] [Fintype F] {D k d : ℕ} {m : Fin d → F[X]}
    (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) (hli : LinearIndependent F m)
    (b : Fin d → F)
    [Fintype {x : Polynomial.degreeLT F (D + k) // phaseEvalMap m hm_deg hk x = b}] :
    Fintype.card {x : Polynomial.degreeLT F (D + k) // phaseEvalMap m hm_deg hk x = b} =
      Fintype.card F ^ (D + k - d) := by
  classical
  let Λ := phaseEvalMap m hm_deg hk
  obtain ⟨x₀, hx₀⟩ := phaseEvalMap_surjective hm_deg hk hli b
  let e : {x : Polynomial.degreeLT F (D + k) // Λ x = b} ≃ LinearMap.ker Λ :=
    { toFun := fun x ↦ ⟨x.1 - x₀, LinearMap.mem_ker.mpr (by rw [map_sub, x.2, hx₀, sub_self])⟩
      invFun := fun y ↦ ⟨y.1 + x₀, by rw [map_add, LinearMap.mem_ker.mp y.2, hx₀, zero_add]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 x₀) }
  have hrr := LinearMap.finrank_range_add_finrank_ker Λ
  have hrange : LinearMap.range Λ = ⊤ :=
    LinearMap.range_eq_top.mpr (phaseEvalMap_surjective hm_deg hk hli)
  rw [hrange, finrank_top, Module.finrank_fin_fun, finrank_degreeLT] at hrr
  have hker_dim : Module.finrank F (LinearMap.ker Λ) = D + k - d := by omega
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := F), hker_dim]

/-- Positive $q$-ary phase product $R_b^+(x) = q^d \mathbf{1}_{\{\Lambda(x) = b\}}$. -/
noncomputable def positivePhaseProduct (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) (x : Polynomial.degreeLT F (D + k)) : ℝ := by
  classical exact if phaseEvalMap m hm_deg hk x = b then (Fintype.card F : ℝ) ^ d else 0

lemma positivePhaseProduct_def (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) (x : Polynomial.degreeLT F (D + k)) :
    positivePhaseProduct F m hm_deg hk b x =
      by classical exact if phaseEvalMap m hm_deg hk x = b then (Fintype.card F : ℝ) ^ d else 0 :=
  by rfl

/-- Character-product expansion $R_b^+(x) = \prod_{i=1}^d \sum_{c \in F} \psi(c(\langle m_i, x
\rangle - b_i))$ of the positive phase product. -/
theorem positivePhaseProduct_eq_prod_sum (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) (x : Polynomial.degreeLT F (D + k)) :
    (positivePhaseProduct F m hm_deg hk b x : ℂ) =
      ∏ i : Fin d, ∑ c : F,
        canonicalAddChar F (c * (coeffPairing F (D + k) (speedSub m hm_deg hk i) x - b i)) := by
  classical
  have hfactor : ∀ i : Fin d,
      (∑ c : F,
        canonicalAddChar F (c * (coeffPairing F (D + k) (speedSub m hm_deg hk i) x - b i))) =
      if phaseEvalMap m hm_deg hk x i = b i then (Fintype.card F : ℂ) else 0 := fun i ↦ by
    rw [phaseEvalMap_apply]
    by_cases hi : coeffPairing F (D + k) (speedSub m hm_deg hk i) x = b i
    · rw [ite_eq_left hi, hi, sub_self]; simp
    · rw [ite_eq_right hi]
      have hne : coeffPairing F (D + k) (speedSub m hm_deg hk i) x - b i ≠ 0 := sub_ne_zero.mpr hi
      simpa [mul_comm] using sum_canonicalAddChar_eq_zero F hne
  simp_rw [hfactor]
  rw [positivePhaseProduct_def]
  by_cases hxb : phaseEvalMap m hm_deg hk x = b
  · rw [ite_eq_left hxb]
    have hall : ∀ i : Fin d, (if phaseEvalMap m hm_deg hk x i = b i then (Fintype.card F : ℂ)
        else 0) = (Fintype.card F : ℂ) := fun i ↦ ite_eq_left (congrFun hxb i)
    simp_rw [hall]
    simp
  · rw [ite_eq_right hxb, Complex.ofReal_zero]
    have hex : ∃ i : Fin d, phaseEvalMap m hm_deg hk x i ≠ b i := by
      by_contra! hall; exact hxb (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Pointwise nonnegativity $R_b^+(x) \ge 0$ of `positivePhaseProduct`. -/
theorem positivePhaseProduct_nonneg (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) (x : Polynomial.degreeLT F (D + k)) :
    0 ≤ positivePhaseProduct F m hm_deg hk b x := by
  classical
  rw [positivePhaseProduct_def]
  split_ifs <;> positivity

/-- Uniform expectation $\mathbb{E}_x R_b^+(x) = 1$ when $m_1, \dots, m_d$ are linearly
independent. -/
theorem expect_positivePhaseProduct (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (hli : LinearIndependent F m) (b : Fin d → F) :
    (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), positivePhaseProduct F m hm_deg hk b x = 1 := by
  classical
  have hd_le : d ≤ D + k := rank_le_deg_add hm_deg hk hli
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : Polynomial.degreeLT F (D + k), positivePhaseProduct F m hm_deg hk b x =
      (Fintype.card F : ℝ) ^ d *
        (Fintype.card {x : Polynomial.degreeLT F (D + k) // phaseEvalMap m hm_deg hk x = b} :
          ℝ) := by
    simp_rw [positivePhaseProduct_def]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  rw [hsum, card_fiber_phaseEvalMap hm_deg hk hli b, card_degreeLT, Nat.cast_pow, Nat.cast_pow,
    ← pow_add, show d + (D + k - d) = D + k by omega,
    inv_mul_cancel₀ (pow_ne_zero _ hq_pos.ne')]

/-- Combined nonnegativity and unit-mean normalization of `positivePhaseProduct`. -/
theorem positivePhaseProduct_nonneg_and_expect (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (hli : LinearIndependent F m) (b : Fin d → F) :
    (∀ x, 0 ≤ positivePhaseProduct F m hm_deg hk b x) ∧
      (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), positivePhaseProduct F m hm_deg hk b x = 1 :=
  ⟨positivePhaseProduct_nonneg F m hm_deg hk b, expect_positivePhaseProduct F hm_deg hk hli b⟩

end PositivePhaseProduct

/-! ### Section 4.1 & 4.2: Phase excess function $Y(b)$ and all-level Fourier energy -/

section PhaseExcessAndEnergy

/-- Phase excess function $Y(b) = \mathbb{E}_x \Phi(x) R_b^+(x) - 1$ on $F^d$. -/
noncomputable def phaseExcess (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) : ℝ :=
  (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
    (∑ x : Polynomial.degreeLT F (D + k),
      coveringMult F D k cF x * positivePhaseProduct F m hm_deg hk b x) - 1

lemma phaseExcess_def (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (b : Fin d → F) :
    phaseExcess F cF m hm_deg hk b =
      (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        (∑ x : Polynomial.degreeLT F (D + k),
          coveringMult F D k cF x * positivePhaseProduct F m hm_deg hk b x) - 1 := by rfl

/-- Pointwise bounds $0 \le Y(b) \le |\mathcal{F}| - 1$ when $\delta(\mathcal{F}) < q^{-k}$ and
$m_1, \dots, m_d$ are linearly independent. -/
theorem phaseExcess_bounds (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {cF : Finset F[X]} (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (hli : LinearIndependent F m) (b : Fin d → F) :
    0 ≤ phaseExcess F cF m hm_deg hk b ∧ phaseExcess F cF m hm_deg hk b ≤ (cF.card : ℝ) - 1 := by
  have hR_nn := positivePhaseProduct_nonneg F m hm_deg hk b
  have hR_mean := expect_positivePhaseProduct F hm_deg hk hli b
  rw [phaseExcess_def]
  refine ⟨sub_nonneg.mpr (probability_density_test F hdeg hcov hR_nn hR_mean), ?_⟩
  have hupper : (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k),
          coveringMult F D k cF x * positivePhaseProduct F m hm_deg hk b x ≤ cF.card := by
    calc
      (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
          ∑ x : Polynomial.degreeLT F (D + k),
            coveringMult F D k cF x * positivePhaseProduct F m hm_deg hk b x
        ≤ (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
            ∑ x : Polynomial.degreeLT F (D + k),
              (cF.card : ℝ) * positivePhaseProduct F m hm_deg hk b x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (coveringMult_le_card F D k cF x) (hR_nn x)
      _ = (cF.card : ℝ) * ((Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
            ∑ x : Polynomial.degreeLT F (D + k), positivePhaseProduct F m hm_deg hk b x) := by
          rw [← Finset.mul_sum]; ring
      _ = cF.card := by rw [hR_mean, mul_one]
  linarith

/-- Uniform phase expectation $\mathbb{E}_{b \in F^d} Y(b) = (|\mathcal{F}| - q^k) / q^k$. -/
theorem expect_phaseExcess (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) :
    ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ b : Fin d → F, phaseExcess F cF m hm_deg hk b =
      ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqd_ne : ((Fintype.card F : ℝ) ^ d) ≠ 0 := pow_ne_zero d hq_pos.ne'
  have hqk_ne : ((Fintype.card F : ℝ) ^ k) ≠ 0 := pow_ne_zero k hq_pos.ne'
  have hfib_sum : ∀ x : Polynomial.degreeLT F (D + k),
      ∑ b : Fin d → F, positivePhaseProduct F m hm_deg hk b x = (Fintype.card F : ℝ) ^ d :=
    fun x ↦ by
      simp_rw [positivePhaseProduct_def]
      rw [Fintype.sum_eq_single (phaseEvalMap m hm_deg hk x)]
      · simp
      · intro b hb; exact ite_eq_right hb.symm
  simp_rw [phaseExcess_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ x : Polynomial.degreeLT F (D + k),
        ∑ b : Fin d → F, coveringMult F D k cF x * positivePhaseProduct F m hm_deg hk b x =
      (Fintype.card F : ℝ) ^ d * ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, hfib_sum x, mul_comm]
  rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hexp := expect_coveringMult F (D := D) (k := k) hne hdeg
  calc
    ((Fintype.card F : ℝ) ^ d)⁻¹ *
        ((Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
          ((Fintype.card F : ℝ) ^ d *
            ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x) -
          (Fintype.card F : ℝ) ^ d)
      = (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
          ∑ x : Polynomial.degreeLT F (D + k), coveringMult F D k cF x - 1 := by
        field_simp
    _ = cF.card * (Fintype.card F : ℝ) ^ (-(k : ℤ)) - 1 := by rw [hexp]
    _ = ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k := by
        rw [zpow_neg, zpow_natCast]; field_simp

/-- Phase Fourier identification $\widehat{Y}(a) = \widehat{\Phi}(A a)$ for every nonzero
$a \in F^d$. -/
theorem phaseFourier_phaseExcess_of_ne_zero (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    {a : Fin d → F} (ha : a ≠ 0) :
    phaseFourier (canonicalAddChar F) (fun b ↦ (phaseExcess F cF m hm_deg hk b : ℂ)) a =
      coeffFourier F (fun x ↦ (coveringMult F D k cF x : ℂ)) (speedComb m hm_deg hk a) := by
  classical
  have hψ : canonicalAddChar F ≠ 1 := canonicalAddChar_ne_one F
  have hq_ne : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let G₁ : (Fin d → F) → ℂ := fun b ↦
    ((Fintype.card (Polynomial.degreeLT F (D + k)) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT F (D + k),
        (coveringMult F D k cF x : ℂ) * (positivePhaseProduct F m hm_deg hk b x : ℂ))
  have hsplit : (fun b : Fin d → F ↦ (phaseExcess F cF m hm_deg hk b : ℂ)) =
      G₁ + fun _ ↦ (-1 : ℂ) := by
    ext b; simp [G₁, phaseExcess_def, sub_eq_add_neg]
  rw [hsplit, phaseFourier_add, phaseFourier_const_of_ne_zero hψ (-1) ha, add_zero]
  rw [phaseFourier_def, coeffFourier_apply]
  have hsum_b : ∀ x : Polynomial.degreeLT F (D + k),
      ∑ b : Fin d → F, (positivePhaseProduct F m hm_deg hk b x : ℂ) *
        starRingEnd ℂ (phaseChar (canonicalAddChar F) a b) =
      ((Fintype.card F : ℂ) ^ d) *
        starRingEnd ℂ (canonicalAddChar F
          (coeffPairing F (D + k) (speedComb m hm_deg hk a) x)) := fun x ↦ by
    simp_rw [positivePhaseProduct_def]
    rw [Fintype.sum_eq_single (phaseEvalMap m hm_deg hk x)]
    · rw [ite_eq_left rfl, Complex.ofReal_pow, Complex.ofReal_natCast, phaseChar_def,
        dotProd_phaseEvalMap]
    · intro b hb; rw [ite_eq_right hb.symm, Complex.ofReal_zero, zero_mul]
  simp only [G₁]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcongr : ∑ x : Polynomial.degreeLT F (D + k),
        ∑ b : Fin d → F, (coveringMult F D k cF x : ℂ) *
          (positivePhaseProduct F m hm_deg hk b x : ℂ) *
          starRingEnd ℂ (phaseChar (canonicalAddChar F) a b) =
      ((Fintype.card F : ℂ) ^ d) * ∑ x : Polynomial.degreeLT F (D + k),
        (coveringMult F D k cF x : ℂ) *
          starRingEnd ℂ (canonicalAddChar F
            (coeffPairing F (D + k) (speedComb m hm_deg hk a) x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hsum_b x]; ring
  rw [hcongr]
  field_simp

/-- Real-valued form $\widehat{Y}(a) = \widehat{\Phi}_{\mathbb{R}}(A a)$ of the phase Fourier
identification for nonzero $a \in F^d$. -/
theorem phaseFourier_phaseExcess_eq_real_of_ne_zero (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    {a : Fin d → F} (ha : a ≠ 0) :
    phaseFourier (canonicalAddChar F) (fun b ↦ (phaseExcess F cF m hm_deg hk b : ℂ)) a =
      (coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) : ℂ) := by
  rw [phaseFourier_phaseExcess_of_ne_zero F cF m hm_deg hk ha,
    coeffFourier_coveringMult F hne hdeg]

/-- Logarithmic excess parameter $L = \log(e N q^k / (N - q^k))$. -/
noncomputable def logRatioL (q k N : ℕ) : ℝ :=
  Real.log ((Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k) / ((N : ℝ) - (q : ℝ) ^ k))

lemma logRatioL_def (q k N : ℕ) :
    logRatioL q k N =
      Real.log ((Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k) / ((N : ℝ) - (q : ℝ) ^ k)) := by rfl

/-- For $q \ge 2$, $k \ge 1$, and $N > q^k$, `logRatioL q k N` strictly exceeds $\log(2q)$ (and
hence is strictly positive). -/
theorem log_two_mul_lt_logRatioL {q k N : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hN : q ^ k < N) :
    Real.log (2 * (q : ℝ)) < logRatioL q k N := by
  have hq_real : (2 : ℝ) ≤ q := mod_cast hq
  have hqk_lt : (q : ℝ) ^ k < N := mod_cast hN
  have hS_pos : 0 < (N : ℝ) - (q : ℝ) ^ k := sub_pos.mpr hqk_lt
  have hS_lt_N : (N : ℝ) - (q : ℝ) ^ k < N := by
    have : 0 < (q : ℝ) ^ k := by positivity
    linarith
  have hq_le_qk : (q : ℝ) ≤ (q : ℝ) ^ k :=
    (pow_one (q : ℝ)).symm.le.trans (pow_le_pow_right₀ (by linarith) hk)
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : 2 * (q : ℝ) * ((N : ℝ) - (q : ℝ) ^ k) < Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k := by
    have h1 : 2 * (q : ℝ) * ((N : ℝ) - (q : ℝ) ^ k) < 2 * (q : ℝ) * (N : ℝ) := by gcongr
    have h2 : 2 * (q : ℝ) ≤ Real.exp 1 * (q : ℝ) ^ k :=
      mul_le_mul he_ge2 hq_le_qk (by positivity) (by positivity)
    have h3 : 2 * (q : ℝ) * (N : ℝ) ≤ Real.exp 1 * (q : ℝ) ^ k * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  rw [logRatioL_def]
  exact Real.log_lt_log (by positivity) ((lt_div_iff₀ hS_pos).mpr hmul)

/-- Positivity of `logRatioL q k N` when $q \ge 2$, $k \ge 1$, and $N > q^k$. -/
theorem logRatioL_pos {q k N : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hN : q ^ k < N) :
    0 < logRatioL q k N := by
  have hq_real : (2 : ℝ) ≤ q := mod_cast hq
  exact (Real.log_pos (by linarith)).trans (log_two_mul_lt_logRatioL hq hk hN)

/-- All-level Fourier energy bound: for every $s \ge 1$,
$\sum_{|a|_0 = s} \widehat{\Phi}(A a)^2 \le \varepsilon^2 (C q L / \log(2q))^s$ where
$\varepsilon = (|\mathcal{F}| - q^k) / q^k$ and $L = \log(e |\mathcal{F}| q^k / S)$. -/
theorem all_level_energy (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (hk : 1 ≤ k) {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hli : LinearIndependent F m)
    {s : ℕ} (hs : 1 ≤ s) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) ^ 2 ≤
      (((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k) ^ 2 *
        (levelConst * ((Fintype.card F : ℝ) *
          logRatioL (Fintype.card F) k cF.card /
            Real.log (2 * (Fintype.card F : ℝ)))) ^ s := by
  set q := Fintype.card F
  set N := cF.card
  have hN_gt : q ^ k < N := card_gt_pow_of_covering F hk hne hdeg hcov
  have hN_pos : (0 : ℝ) < N := by
    have : 0 < q ^ k := pow_pos Fintype.card_pos k
    exact_mod_cast this.trans hN_gt
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  have hS_pos : 0 < (N : ℝ) - (q : ℝ) ^ k := sub_pos.mpr (by exact_mod_cast hN_gt)
  let F₀ : (Fin d → F) → ℝ := fun b ↦ phaseExcess F cF m hm_deg hk b / (N : ℝ)
  have hF₀ : ∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1 := fun b ↦ by
    obtain ⟨h0, h1⟩ := phaseExcess_bounds F hdeg hcov hm_deg hk hli b
    exact ⟨div_nonneg h0 hN_pos.le, (div_le_one hN_pos).mpr (by linarith)⟩
  have hlevel := sum_norm_sq_phaseFourier_le (canonicalAddChar_ne_one F) hs hF₀
  dsimp only at hlevel
  set ε := ((N : ℝ) - (q : ℝ) ^ k) / (q : ℝ) ^ k
  have hμ_eq : ((q : ℝ) ^ d)⁻¹ * ∑ b : Fin d → F, F₀ b = ε / (N : ℝ) := by
    simp only [F₀, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
    rw [expect_phaseExcess F hne hdeg m hm_deg hk]
  have hlog_eq : Real.log (Real.exp 1 / (ε / (N : ℝ))) = logRatioL q k N := by
    rw [logRatioL_def]; congr 1; simp only [ε]; field_simp
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
      ‖phaseFourier (canonicalAddChar F) (fun b ↦ (F₀ b : ℂ)) a‖ ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) ^ 2 := by
    intro a ha
    have ha_ne : a ≠ 0 := by
      have hws : hammingNorm a = s := (Finset.mem_filter.mp ha).2
      intro ha0; rw [ha0, hammingNorm_zero] at hws; omega
    have hsmul : (fun b : Fin d → F ↦ (F₀ b : ℂ)) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • fun b ↦ (phaseExcess F cF m hm_deg hk b : ℂ) := by
      ext b; simp [F₀, div_eq_inv_mul]
    rw [hsmul, phaseFourier_smul,
      phaseFourier_phaseExcess_eq_real_of_ne_zero F hne hdeg m hm_deg hk ha_ne,
      norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹),
      Complex.norm_of_nonneg (coveringMultFourierReal_nonneg F D k cF _), mul_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hμ_eq, hlog_eq] at hlevel
  have hmul := mul_le_mul_of_nonneg_left hlevel (sq_nonneg (N : ℝ))
  have hlhs : (N : ℝ) ^ 2 * (((N : ℝ)⁻¹) ^ 2 *
      ∑ x ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk x) ^ 2) =
      ∑ x ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk x) ^ 2 := by
    field_simp
  have hrhs : (N : ℝ) ^ 2 * ((ε / (N : ℝ)) ^ 2 *
      (levelConst * ((q : ℝ) / Real.log (2 * (q : ℝ))) * logRatioL q k N) ^ s) =
      ε ^ 2 * (levelConst * ((q : ℝ) * logRatioL q k N / Real.log (2 * (q : ℝ)))) ^ s := by
    have hbase : levelConst * ((q : ℝ) / Real.log (2 * (q : ℝ))) * logRatioL q k N =
        levelConst * ((q : ℝ) * logRatioL q k N / Real.log (2 * (q : ℝ))) := by ring
    rw [hbase]; field_simp
  linarith

end PhaseExcessAndEnergy

/-! ### Section 4.3: Negative Riesz product, master inequality, and rank-sensitive bound -/

section NegativeRieszAndRankBound

/-- One-coordinate negative density $r_\rho(y)$ equal to $1 - \rho$ at $y = 0$ and
$1 + \rho / (q - 1)$ at $y \neq 0$. -/
noncomputable def oneCoordNegDensity (F : Type*) [Field F] [Fintype F] (ρ : ℝ) (y : F) : ℝ := by
  classical exact if y = 0 then 1 - ρ else 1 + ρ / ((Fintype.card F : ℝ) - 1)

lemma oneCoordNegDensity_def (F : Type*) [Field F] [Fintype F] (ρ : ℝ) (y : F) :
    oneCoordNegDensity F ρ y =
      by classical exact if y = 0 then 1 - ρ else 1 + ρ / ((Fintype.card F : ℝ) - 1) := by rfl

@[simp, grind =] theorem oneCoordNegDensity_zero (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    oneCoordNegDensity F ρ 0 = 1 - ρ := by
  classical simp [oneCoordNegDensity_def]

/-- Evaluation of `oneCoordNegDensity` at a nonzero element $y \in F^\times$. -/
theorem oneCoordNegDensity_of_ne_zero (F : Type*) [Field F] [Fintype F] (ρ : ℝ) {y : F}
    (hy : y ≠ 0) :
    oneCoordNegDensity F ρ y = 1 + ρ / ((Fintype.card F : ℝ) - 1) := by
  classical rw [oneCoordNegDensity_def, ite_eq_right hy]

/-- Character-sum representation $r_\rho(y) = 1 - \frac{\rho}{q - 1} \sum_{c \in F^\times}
\psi(c y)$ of `oneCoordNegDensity`. -/
theorem oneCoordNegDensity_eq_sub_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ρ : ℝ) (y : F) :
    (oneCoordNegDensity F ρ y : ℂ) =
      1 - ((ρ : ℂ) / ((Fintype.card F : ℂ) - 1)) *
        ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)), canonicalAddChar F (c * y) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_ne : ((Fintype.card F : ℂ) - 1) ≠ 0 := by
    have hgt : (1 : ℕ) ≠ Fintype.card F := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast hgt.symm)
  have hfilter : Finset.univ.filter (· ≠ (0 : F)) = Finset.univ.erase 0 := by
    ext c; simp [Finset.mem_erase]
  have hsum_split : (1 : ℂ) + ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
        canonicalAddChar F (c * y) = ∑ c : F, canonicalAddChar F (c * y) := by
    rw [hfilter]
    have her := Finset.add_sum_erase Finset.univ (fun c : F ↦ canonicalAddChar F (c * y))
      (Finset.mem_univ 0)
    simpa only [zero_mul, AddChar.map_zero_eq_one] using her
  by_cases hy : y = 0
  · subst hy
    have hfull : ∑ c : F, canonicalAddChar F (c * 0) = (Fintype.card F : ℂ) := by simp
    have hnz : ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)), canonicalAddChar F (c * 0) =
        (Fintype.card F : ℂ) - 1 := eq_sub_of_add_eq' (hsum_split.trans hfull)
    rw [oneCoordNegDensity_zero, hnz, div_mul_cancel₀ _ hq1_ne]; push_cast; rfl
  · have hfull : ∑ c : F, canonicalAddChar F (c * y) = 0 := by
      simpa [mul_comm] using sum_canonicalAddChar_eq_zero F hy
    have hnz : ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)), canonicalAddChar F (c * y) = -1 :=
      eq_neg_of_add_eq_zero_right (hsum_split.trans hfull)
    rw [oneCoordNegDensity_of_ne_zero F ρ hy, hnz]; push_cast; ring

/-- Pointwise nonnegativity $r_\rho(y) \ge 0$ for $0 \le \rho \le 1$. -/
theorem oneCoordNegDensity_nonneg (F : Type*) [Field F] [Fintype F] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y : F) :
    0 ≤ oneCoordNegDensity F ρ y := by
  classical
  have hq : (2 : ℝ) ≤ Fintype.card F := mod_cast (Fintype.one_lt_card (α := F))
  rw [oneCoordNegDensity_def]
  split_ifs
  · linarith
  · exact add_nonneg zero_le_one (div_nonneg hρ0 (by linarith))

/-- Coordinate sum $\sum_{y \in F} r_\rho(y) = q$. -/
theorem sum_oneCoordNegDensity (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ∑ y : F, oneCoordNegDensity F ρ y = Fintype.card F := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ Fintype.card F := mod_cast hq
  have hq1_ne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by linarith
  rw [← Finset.add_sum_erase Finset.univ (oneCoordNegDensity F ρ) (Finset.mem_univ (0 : F)),
    oneCoordNegDensity_zero]
  have herase : ∑ y ∈ Finset.univ.erase (0 : F), oneCoordNegDensity F ρ y =
      ((Fintype.card F : ℝ) - 1) * (1 + ρ / ((Fintype.card F : ℝ) - 1)) := by
    have hcongr : ∀ y ∈ Finset.univ.erase (0 : F),
        oneCoordNegDensity F ρ y = 1 + ρ / ((Fintype.card F : ℝ) - 1) := fun y hy ↦
      oneCoordNegDensity_of_ne_zero F ρ (Finset.ne_of_mem_erase hy)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega)]
    simp
  rw [herase]; field_simp; ring

/-- Negative $q$-ary Riesz product $R_\rho^-(x) = \prod_{i=1}^d r_\rho(\langle m_i, x \rangle)$. -/
noncomputable def negativeRieszProduct (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (ρ : ℝ) (x : Polynomial.degreeLT F (D + k)) : ℝ :=
  ∏ i : Fin d, oneCoordNegDensity F ρ (phaseEvalMap m hm_deg hk x i)

lemma negativeRieszProduct_def (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (ρ : ℝ) (x : Polynomial.degreeLT F (D + k)) :
    negativeRieszProduct F m hm_deg hk ρ x =
      ∏ i : Fin d, oneCoordNegDensity F ρ (phaseEvalMap m hm_deg hk x i) := by rfl

@[simp, grind =]
theorem negativeRieszProduct_apply (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (ρ : ℝ) (x : Polynomial.degreeLT F (D + k)) :
    negativeRieszProduct F m hm_deg hk ρ x =
      ∏ i : Fin d, oneCoordNegDensity F ρ (phaseEvalMap m hm_deg hk x i) := by rfl

/-- Pointwise nonnegativity $R_\rho^-(x) \ge 0$ for $0 \le \rho \le 1$. -/
theorem negativeRieszProduct_nonneg (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Polynomial.degreeLT F (D + k)) :
    0 ≤ negativeRieszProduct F m hm_deg hk ρ x :=
  Finset.prod_nonneg fun _ _ ↦ oneCoordNegDensity_nonneg F hρ0 hρ1 _

/-- Uniform expectation $\mathbb{E}_x R_\rho^-(x) = 1$ when $m_1, \dots, m_d$ are linearly
independent. -/
theorem expect_negativeRieszProduct (F : Type*) [Field F] [Fintype F] {D k d : ℕ}
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (hli : LinearIndependent F m) (ρ : ℝ) :
    (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k), negativeRieszProduct F m hm_deg hk ρ x = 1 := by
  classical
  have hd_le : d ≤ D + k := rank_le_deg_add hm_deg hk hli
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hfib : ∑ x : Polynomial.degreeLT F (D + k), negativeRieszProduct F m hm_deg hk ρ x =
      ∑ b : Fin d → F, (Fintype.card F : ℝ) ^ (D + k - d) *
        ∏ i : Fin d, oneCoordNegDensity F ρ (b i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := phaseEvalMap m hm_deg hk)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst : ∀ x ∈ Finset.univ.filter (fun x ↦ phaseEvalMap m hm_deg hk x = b),
        negativeRieszProduct F m hm_deg hk ρ x = ∏ i : Fin d, oneCoordNegDensity F ρ (b i) :=
      fun x hx ↦ by rw [negativeRieszProduct_apply, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      card_fiber_phaseEvalMap hm_deg hk hli b, Nat.cast_pow]
  have hprod_sum : (∑ b : Fin d → F, ∏ i : Fin d, oneCoordNegDensity F ρ (b i)) =
      (Fintype.card F : ℝ) ^ d := by
    rw [← Fintype.prod_sum]
    simp [sum_oneCoordNegDensity]
  rw [hfib, ← Finset.mul_sum, hprod_sum, ← pow_add, show D + k - d + d = D + k by omega,
    card_degreeLT, Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ hq_pos.ne')]

private lemma addChar_map_sum {ι A : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ)
    (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ψ.map_add_eq_mul, ih, Finset.prod_insert hi]

/-- Character-sum expansion of `negativeRieszProduct` over all tuples $a \in F^d$. -/
theorem negativeRieszProduct_eq_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {D k d : ℕ} (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (ρ : ℝ) (x : Polynomial.degreeLT F (D + k)) :
    (negativeRieszProduct F m hm_deg hk ρ x : ℂ) =
      ∑ a : Fin d → F, (-((ρ : ℂ) / ((Fintype.card F : ℂ) - 1))) ^ hammingNorm a *
        canonicalAddChar F (coeffPairing F (D + k) (speedComb m hm_deg hk a) x) := by
  set w : ℂ := -((ρ : ℂ) / ((Fintype.card F : ℂ) - 1))
  have hcoord : ∀ y : F, (oneCoordNegDensity F ρ y : ℂ) =
      ∑ c : F, if c = 0 then (1 : ℂ) else w * canonicalAddChar F (c * y) := fun y ↦ by
    rw [oneCoordNegDensity_eq_sub_sum F ρ y,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    have herase : Finset.univ.erase (0 : F) = Finset.univ.filter (· ≠ (0 : F)) := by
      ext c; simp [Finset.mem_erase]
    rw [ite_eq_left rfl, herase]
    have hcongr : ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
          (if c = 0 then (1 : ℂ) else w * canonicalAddChar F (c * y)) =
        w * ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)), canonicalAddChar F (c * y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_filter.mp hc).2
    rw [hcongr]; dsimp only [w]; ring
  rw [negativeRieszProduct_apply, Complex.ofReal_prod]
  simp_rw [hcoord]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfac : ∀ i : Fin d,
      (if a i = 0 then (1 : ℂ)
        else w * canonicalAddChar F (a i * phaseEvalMap m hm_deg hk x i)) =
      (if a i ≠ 0 then w else 1) *
        canonicalAddChar F (a i * phaseEvalMap m hm_deg hk x i) := fun i ↦ by
    by_cases ha : a i = 0 <;> simp [ha]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
  dsimp [hammingNorm]
  rw [← addChar_map_sum, ← dotProd_def, dotProd_phaseEvalMap]

/-- Exact real Fourier expansion of $\mathbb{E}_x \Phi(x) R_\rho^-(x)$ over $a \in F^d$. -/
theorem expect_coveringMult_mul_negativeRieszProduct (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {D k d : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0)
    (hdeg : ∀ f ∈ cF, f.natDegree ≤ D) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D)
    (hk : 1 ≤ k) (ρ : ℝ) :
    (Fintype.card (Polynomial.degreeLT F (D + k)) : ℝ)⁻¹ *
        ∑ x : Polynomial.degreeLT F (D + k),
          coveringMult F D k cF x * negativeRieszProduct F m hm_deg hk ρ x =
      ∑ a : Fin d → F, (-ρ / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm a *
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, negativeRieszProduct_eq_sum F m hm_deg hk ρ, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  have hchar : ∀ x : Polynomial.degreeLT F (D + k),
      canonicalAddChar F (coeffPairing F (D + k) (speedComb m hm_deg hk a) x) =
        starRingEnd ℂ (canonicalAddChar F
          (coeffPairing F (D + k) (-(speedComb m hm_deg hk a)) x)) := fun x ↦ by
    rw [map_neg, LinearMap.neg_apply, star_canonicalAddChar, neg_neg]
  have hterm : (Fintype.card (Polynomial.degreeLT F (D + k)) : ℂ)⁻¹ *
      ∑ x : Polynomial.degreeLT F (D + k), (coveringMult F D k cF x : ℂ) *
        ((-((ρ : ℂ) / ((Fintype.card F : ℂ) - 1))) ^ hammingNorm a *
          canonicalAddChar F (coeffPairing F (D + k) (speedComb m hm_deg hk a) x)) =
      (-((ρ : ℂ) / ((Fintype.card F : ℂ) - 1))) ^ hammingNorm a *
        coeffFourier F (fun x ↦ (coveringMult F D k cF x : ℂ))
          (-(speedComb m hm_deg hk a)) := by
    rw [coeffFourier_apply, ← mul_assoc,
      mul_comm ((-((ρ : ℂ) / ((Fintype.card F : ℂ) - 1))) ^ hammingNorm a), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hchar x]; ring
  rw [hterm, coeffFourier_coveringMult F hne hdeg, coveringMultFourierReal_neg]
  push_cast; ring

/-- Level-$s$ Fourier sum $Q_s = \sum_{|a|_0 = s} \widehat{\Phi}(A a)$. -/
noncomputable def levelSumQ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (s : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
    coveringMultFourierReal F D k cF (speedComb m hm_deg hk a)

lemma levelSumQ_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (s : ℕ) :
    levelSumQ F cF m hm_deg hk s =
      ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) := by rfl

/-- Nonnegativity $Q_s \ge 0$ of `levelSumQ`. -/
theorem levelSumQ_nonneg (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k)
    (s : ℕ) :
    0 ≤ levelSumQ F cF m hm_deg hk s :=
  Finset.sum_nonneg fun _ _ ↦ coveringMultFourierReal_nonneg F D k cF _

@[simp, grind =]
theorem levelSumQ_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) :
    levelSumQ F cF m hm_deg hk 0 = cF.card * (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
  have hfilt : Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = 0) = {0} := by
    ext a; simp [hammingNorm_eq_zero]
  rw [levelSumQ_def, hfilt, Finset.sum_singleton, map_zero, coveringMultFourierReal_zero]

/-- Decomposition of the first-level Fourier sum $Q_1 = \sum_{i=1}^d \sum_{c \in F^\times}
\widehat{\Phi}(c m_i)$. -/
theorem levelSumQ_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (cF : Finset F[X]) (m : Fin d → F[X]) (hm_deg : ∀ i, (m i).natDegree ≤ D) (hk : 1 ≤ k) :
    levelSumQ F cF m hm_deg hk 1 =
      ∑ i : Fin d, ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
        coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i) := by
  let nz : Finset F := Finset.univ.filter (· ≠ (0 : F))
  let S : Fin d → Finset (Fin d → F) := fun i ↦ nz.image (Pi.single i)
  have hdisj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro a hai haj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hai
    obtain ⟨c', _, heq⟩ := Finset.mem_image.mp haj
    have hci : (Pi.single (M := fun _ : Fin d ↦ F) j c') i =
        (Pi.single (M := fun _ : Fin d ↦ F) i c) i := congrFun heq i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hci
    exact (Finset.mem_filter.mp hc).2 hci.symm
  have hbiUnion : Finset.univ.biUnion S =
      Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = 1) := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S, nz,
      Finset.mem_image]
    constructor
    · rintro ⟨i, c, hc, rfl⟩
      exact hammingNorm_single_of_ne_zero i hc
    · intro h1
      dsimp [hammingNorm] at h1
      rw [Finset.card_eq_one] at h1
      obtain ⟨i, hi⟩ := h1
      have hai : a i ≠ 0 := by
        have : i ∈ Finset.univ.filter (fun j : Fin d ↦ a j ≠ 0) := hi ▸ Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2
      refine ⟨i, a i, hai, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · rw [Pi.single_eq_of_ne hji]
        symm
        by_contra haj
        have hjmem : j ∈ ({i} : Finset (Fin d)) :=
          hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩
        exact hji (Finset.mem_singleton.mp hjmem)
  rw [levelSumQ_def, ← hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [S]
  rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ Pi.single_injective (M := fun _ : Fin d ↦ F) i h)]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [speedComb_single]

/-- Quantization bound $Q_s \le q^k \varepsilon^2 (C q L / \log(2q))^s$ for $s \ge 1$. -/
theorem levelSumQ_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hli : LinearIndependent F m)
    {s : ℕ} (hs : 1 ≤ s) :
    levelSumQ F cF m hm_deg hk s ≤
      (Fintype.card F : ℝ) ^ k *
        (((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k) ^ 2 *
        (levelConst * ((Fintype.card F : ℝ) *
          logRatioL (Fintype.card F) k cF.card /
            Real.log (2 * (Fintype.card F : ℝ)))) ^ s := by
  rw [levelSumQ_def, mul_assoc]
  calc
    ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk a)
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
          (Fintype.card F : ℝ) ^ k *
            coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ coveringMultFourierReal_le_pow_mul_sq F D k cF _
    _ = (Fintype.card F : ℝ) ^ k *
          ∑ a ∈ Finset.univ.filter (fun a : Fin d → F ↦ hammingNorm a = s),
            coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Fintype.card F : ℝ) ^ k *
          ((((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k) ^ 2 *
            (levelConst * ((Fintype.card F : ℝ) *
              logRatioL (Fintype.card F) k cF.card /
                Real.log (2 * (Fintype.card F : ℝ)))) ^ s) :=
        mul_le_mul_of_nonneg_left (all_level_energy F hk hne hdeg hcov hm_deg hli hs)
          (by positivity)

/-- Riesz probability-density test inequality discarding odd Hamming levels $\ge 3$. -/
theorem riesz_test_ineq (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_deg : ∀ i, (m i).natDegree ≤ D) (hli : LinearIndependent F m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k -
        (ρ / ((Fintype.card F : ℝ) - 1)) *
          (∑ i : Fin d, ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
            coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i)) +
        ∑ s ∈ (Finset.Icc 2 d).filter Even,
          (ρ / ((Fintype.card F : ℝ) - 1)) ^ s * levelSumQ F cF m hm_deg hk s := by
  have hq : (2 : ℝ) ≤ Fintype.card F := mod_cast (Fintype.one_lt_card (α := F))
  have hqk_ne : ((Fintype.card F : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by positivity)
  set t : ℝ := ρ / ((Fintype.card F : ℝ) - 1)
  have ht_nn : 0 ≤ t := div_nonneg hρ0 (by linarith)
  have htest := sub_nonneg.mpr (probability_density_test F hdeg hcov
    (negativeRieszProduct_nonneg F m hm_deg hk hρ0 hρ1)
    (expect_negativeRieszProduct F hm_deg hk hli ρ))
  rw [expect_coveringMult_mul_negativeRieszProduct F hne hdeg m hm_deg hk ρ] at htest
  have hfib : ∑ a : Fin d → F, (-t) ^ hammingNorm a *
        coveringMultFourierReal F D k cF (speedComb m hm_deg hk a) =
      ∑ s ∈ Finset.range (d + 1), (-t) ^ s * levelSumQ F cF m hm_deg hk s := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := Finset.range (d + 1))
      (fun a _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin d))))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [levelSumQ_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  have hneg_t : -ρ / ((Fintype.card F : ℝ) - 1) = -t := neg_div _ _
  rw [hneg_t, hfib] at htest
  have heps : levelSumQ F cF m hm_deg hk 0 - 1 =
      ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k := by
    rw [levelSumQ_zero, zpow_neg, zpow_natCast]; field_simp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at htest
    have hicc : (Finset.Icc 2 0).filter Even = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hicc]; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, add_zero]
    linarith
  · have hrange : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 d) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 d := by simp only [Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert h0_not, Finset.sum_insert h1_not, pow_zero, one_mul,
      pow_one] at htest
    have htail : ∑ s ∈ Finset.Icc 2 d, (-t) ^ s * levelSumQ F cF m hm_deg hk s ≤
        ∑ s ∈ (Finset.Icc 2 d).filter Even, t ^ s * levelSumQ F cF m hm_deg hk s := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 d) Even]
      have heven : ∑ s ∈ (Finset.Icc 2 d).filter Even, (-t) ^ s * levelSumQ F cF m hm_deg hk s =
          ∑ s ∈ (Finset.Icc 2 d).filter Even, t ^ s * levelSumQ F cF m hm_deg hk s :=
        Finset.sum_congr rfl fun s hs ↦ by rw [((Finset.mem_filter.mp hs).2).neg_pow t]
      have hodd : ∑ s ∈ (Finset.Icc 2 d).filter (fun s ↦ ¬Even s),
            (-t) ^ s * levelSumQ F cF m hm_deg hk s ≤ 0 :=
        Finset.sum_nonpos fun s hs ↦ by
          have hs_odd : Odd s := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hs).2
          rw [hs_odd.neg_pow t, neg_mul, neg_nonpos]
          exact mul_nonneg (pow_nonneg ht_nn s) (levelSumQ_nonneg F cF m hm_deg hk s)
      linarith
    rw [← levelSumQ_one F cF m hm_deg hk]
    linarith

/-- First-level lower bound $\sum_{i=1}^d \sum_{c \in F^\times} \widehat{\Phi}(c m_i) \ge
d (q - 1) q^{-k}$ when every $m_i$ belongs to $\mathcal{F}$. -/
theorem first_level_lower_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F] {D k d : ℕ}
    (hk : 1 ≤ k) {cF : Finset F[X]} {m : Fin d → F[X]} (hm_mem : ∀ i, m i ∈ cF)
    (hm_deg : ∀ i, (m i).natDegree ≤ D) :
    (d : ℝ) * ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤
      ∑ i : Fin d, ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
        coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i) := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard_nz : ((Finset.univ.filter (· ≠ (0 : F))).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    have herase : Finset.univ.filter (· ≠ (0 : F)) = Finset.univ.erase 0 := by
      ext c; simp [Finset.mem_erase]
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.cast_sub hq1,
      Nat.cast_one]
  have hpt : ∀ (i : Fin d) (c : F), c ≠ 0 →
      (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤
        coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i) := fun i c _ ↦ by
    refine zpow_neg_le_coveringMultFourierReal_of_mem F (hm_mem i) ?_
    refine mem_circulantBlock_of_eq_C_mul F hk c ?_
    rw [SetLike.val_smul, Polynomial.smul_eq_C_mul, coe_speedSub]
  calc
    (d : ℝ) * ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-(k : ℤ))
      = ∑ _i : Fin d, ∑ _c ∈ Finset.univ.filter (· ≠ (0 : F)),
          (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
        simp [hcard_nz, mul_assoc]
    _ ≤ ∑ i : Fin d, ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
          coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c hc ↦
          hpt i c (Finset.mem_filter.mp hc).2

/-- Explicit quadratic constant $8 C^2 = 2^{25}$ in the master excess inequality. -/
noncomputable def masterQuadConst : ℝ := 8 * levelConst ^ 2

lemma masterQuadConst_def : masterQuadConst = 8 * levelConst ^ 2 := by rfl

/-- Positivity of `masterQuadConst`. -/
theorem masterQuadConst_pos : 0 < masterQuadConst := by
  rw [masterQuadConst_def]; have := levelConst_pos; positivity

private lemma sum_half_pow_le_two : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  intro n
  have hid : (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma sum_Icc_two_even_pow_le (d : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    ∑ s ∈ (Finset.Icc 2 d).filter Even, θ ^ s ≤ 2 * θ ^ 2 := by
  have hsub : ∑ s ∈ (Finset.Icc 2 d).filter Even, θ ^ s ≤ ∑ s ∈ Finset.Icc 2 d, θ ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ pow_nonneg hθ0 _
  refine hsub.trans ?_
  by_cases hd : d < 2
  · have hempty : Finset.Icc 2 d = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]; positivity
  · have himg : Finset.Icc 2 d = (Finset.range (d - 1)).image (fun i ↦ i + 2) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h2, hsd⟩ ↦ ⟨s - 2, by omega, by omega⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩; omega
    rw [himg, Finset.sum_image (fun i _ j _ h ↦ by omega)]
    calc
      ∑ i ∈ Finset.range (d - 1), θ ^ (i + 2)
        = θ ^ 2 * ∑ i ∈ Finset.range (d - 1), θ ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_comm]
      _ ≤ θ ^ 2 * ∑ i ∈ Finset.range (d - 1), (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hθ0 hθ1 i) (sq_nonneg θ)
      _ ≤ θ ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (sq_nonneg θ)
      _ = 2 * θ ^ 2 := mul_comm _ _

/-- Master inequality in normalized form: if $2 C \rho L / \log(2q) \le 1 / 2$, then
$0 \le \varepsilon - \rho d q^{-k} + C' q^k \varepsilon^2 \rho^2 (L / \log(2q))^2$. -/
theorem master_eps_ineq (F : Type*) [Field F] [Fintype F] {D k d : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_mem : ∀ i, m i ∈ cF) (hm_deg : ∀ i, (m i).natDegree ≤ D)
    (hli : LinearIndependent F m) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ_cond : 2 * levelConst * ρ *
      (logRatioL (Fintype.card F) k cF.card / Real.log (2 * (Fintype.card F : ℝ))) ≤ 1 / 2) :
    let q := Fintype.card F
    let ε := ((cF.card : ℝ) - (q : ℝ) ^ k) / (q : ℝ) ^ k
    let L := logRatioL q k cF.card
    0 ≤ ε - ρ * (d : ℝ) * (q : ℝ) ^ (-(k : ℤ)) +
      masterQuadConst * (q : ℝ) ^ k * ε ^ 2 * ρ ^ 2 * (L / Real.log (2 * (q : ℝ))) ^ 2 := by
  classical
  set q := Fintype.card F
  set N := cF.card
  set ε := ((N : ℝ) - (q : ℝ) ^ k) / (q : ℝ) ^ k
  set L := logRatioL q k N
  set M := L / Real.log (2 * (q : ℝ))
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ q := mod_cast hq
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  have hN_gt : q ^ k < N := card_gt_pow_of_covering F hk hne hdeg hcov
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  have hM_gt1 : 1 < M := (one_lt_div hlog2q_pos).mpr (log_two_mul_lt_logRatioL hq hk hN_gt)
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hlc_val : levelConst = 2048 := levelConst_def
  have hρ1 : ρ ≤ 1 := by
    have h1 : 2 * levelConst * ρ * 1 ≤ 2 * levelConst * ρ * M :=
      mul_le_mul_of_nonneg_left hM_gt1.le (by rw [hlc_val]; positivity)
    nlinarith
  have hriesz := riesz_test_ineq F hk hne hdeg hcov hm_deg hli hρ0 hρ1
  have hfirst : ρ * (d : ℝ) * (q : ℝ) ^ (-(k : ℤ)) ≤
      (ρ / ((q : ℝ) - 1)) * ∑ i : Fin d, ∑ c ∈ Finset.univ.filter (· ≠ (0 : F)),
        coveringMultFourierReal F D k cF (c • speedSub m hm_deg hk i) := by
    have hmul := mul_le_mul_of_nonneg_left (first_level_lower_bound F hk hm_mem hm_deg)
      (div_nonneg hρ0 hq1_pos.le)
    have hlhs : (ρ / ((q : ℝ) - 1)) * ((d : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ (-(k : ℤ))) =
        ρ * (d : ℝ) * (q : ℝ) ^ (-(k : ℤ)) := by field_simp
    linarith
  set θ := 2 * levelConst * ρ * M
  have hθ0 : 0 ≤ θ := by unfold θ; rw [hlc_val]; positivity
  have hq_ratio : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 :=
    (div_le_iff₀ hq1_pos).mpr (by linarith)
  have heven_le : ∑ s ∈ (Finset.Icc 2 d).filter Even,
        (ρ / ((q : ℝ) - 1)) ^ s * levelSumQ F cF m hm_deg hk s ≤
      (q : ℝ) ^ k * ε ^ 2 * (2 * θ ^ 2) := by
    have hterm : ∀ s ∈ (Finset.Icc 2 d).filter Even,
        (ρ / ((q : ℝ) - 1)) ^ s * levelSumQ F cF m hm_deg hk s ≤
          (q : ℝ) ^ k * ε ^ 2 * θ ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
      have hQs := levelSumQ_le F hk hne hdeg hcov hm_deg hli hs1
      have hmul := mul_le_mul_of_nonneg_left hQs
        (pow_nonneg (div_nonneg hρ0 hq1_pos.le) s)
      have hbase_le :
          (ρ / ((q : ℝ) - 1)) * (levelConst * ((q : ℝ) * L / Real.log (2 * (q : ℝ)))) ≤ θ := by
        have heq :
            (ρ / ((q : ℝ) - 1)) * (levelConst * ((q : ℝ) * L / Real.log (2 * (q : ℝ)))) =
              ((q : ℝ) / ((q : ℝ) - 1)) * (levelConst * ρ * M) := by unfold M; ring
        have hlc_nn : 0 ≤ levelConst * ρ * M := by rw [hlc_val]; positivity
        rw [heq]; unfold θ
        calc
          ((q : ℝ) / ((q : ℝ) - 1)) * (levelConst * ρ * M)
            ≤ 2 * (levelConst * ρ * M) := mul_le_mul_of_nonneg_right hq_ratio hlc_nn
          _ = 2 * levelConst * ρ * M := by ring
      calc
        (ρ / ((q : ℝ) - 1)) ^ s * levelSumQ F cF m hm_deg hk s
          ≤ (ρ / ((q : ℝ) - 1)) ^ s *
              ((q : ℝ) ^ k * ε ^ 2 *
                (levelConst * ((q : ℝ) * L / Real.log (2 * (q : ℝ)))) ^ s) := hmul
        _ = (q : ℝ) ^ k * ε ^ 2 *
              ((ρ / ((q : ℝ) - 1)) *
                (levelConst * ((q : ℝ) * L / Real.log (2 * (q : ℝ))))) ^ s := by
            rw [mul_pow]; ring
        _ ≤ (q : ℝ) ^ k * ε ^ 2 * θ ^ s :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg (div_nonneg hρ0 hq1_pos.le)
                (mul_nonneg levelConst_pos.le
                  (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (logRatioL_pos hq hk hN_gt).le)
                    hlog2q_pos.le))) hbase_le s)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) k) (sq_nonneg ε))
    calc
      ∑ s ∈ (Finset.Icc 2 d).filter Even,
          (ρ / ((q : ℝ) - 1)) ^ s * levelSumQ F cF m hm_deg hk s
        ≤ ∑ s ∈ (Finset.Icc 2 d).filter Even, (q : ℝ) ^ k * ε ^ 2 * θ ^ s :=
          Finset.sum_le_sum hterm
      _ = (q : ℝ) ^ k * ε ^ 2 * ∑ s ∈ (Finset.Icc 2 d).filter Even, θ ^ s :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (q : ℝ) ^ k * ε ^ 2 * (2 * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_two_even_pow_le d hθ0 hρ_cond)
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) k) (sq_nonneg ε))
  have hquad_eq : (q : ℝ) ^ k * ε ^ 2 * (2 * θ ^ 2) =
      masterQuadConst * (q : ℝ) ^ k * ε ^ 2 * ρ ^ 2 * M ^ 2 := by
    rw [masterQuadConst_def]; unfold θ; ring
  dsimp only
  linarith

/-- Master excess inequality: if $2 C \rho L / \log(2q) \le 1 / 2$, then
$0 \le S - \rho d + C' S^2 \rho^2 (L / \log(2q))^2$ where $S = |\mathcal{F}| - q^k$. -/
theorem master_excess_ineq (F : Type*) [Field F] [Fintype F] {D k d : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    {m : Fin d → F[X]} (hm_mem : ∀ i, m i ∈ cF) (hm_deg : ∀ i, (m i).natDegree ≤ D)
    (hli : LinearIndependent F m) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ_cond : 2 * levelConst * ρ *
      (logRatioL (Fintype.card F) k cF.card / Real.log (2 * (Fintype.card F : ℝ))) ≤ 1 / 2) :
    let q := Fintype.card F
    let S : ℝ := (cF.card : ℝ) - (q : ℝ) ^ k
    let L := logRatioL q k cF.card
    0 ≤ S - ρ * (d : ℝ) +
      masterQuadConst * S ^ 2 * ρ ^ 2 * (L / Real.log (2 * (q : ℝ))) ^ 2 := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos hq_pos k
  have heps := master_eps_ineq F hk hne hdeg hcov hm_mem hm_deg hli hρ0 hρ_cond
  dsimp only at heps ⊢
  have hmul := mul_le_mul_of_nonneg_left heps hqk_pos.le
  have hid : (Fintype.card F : ℝ) ^ k *
      ((((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k) -
        ρ * (d : ℝ) * (Fintype.card F : ℝ) ^ (-(k : ℤ)) +
        masterQuadConst * (Fintype.card F : ℝ) ^ k *
          (((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) / (Fintype.card F : ℝ) ^ k) ^ 2 *
          ρ ^ 2 * (logRatioL (Fintype.card F) k cF.card /
            Real.log (2 * (Fintype.card F : ℝ))) ^ 2) =
      ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) - ρ * (d : ℝ) +
        masterQuadConst * ((cF.card : ℝ) - (Fintype.card F : ℝ) ^ k) ^ 2 * ρ ^ 2 *
          (logRatioL (Fintype.card F) k cF.card /
            Real.log (2 * (Fintype.card F : ℝ))) ^ 2 := by
    rw [zpow_neg, zpow_natCast]; field_simp
  linarith

private lemma exists_linearIndependent_subset_card_familyRank {F : Type*} [Field F]
    (cF : Finset F[X]) :
    ∃ m : Fin (familyRank F cF) → F[X], (∀ i, m i ∈ cF) ∧ LinearIndependent F m := by
  classical
  obtain ⟨b, hb_sub, hspan, hli_b⟩ := exists_linearIndependent F (cF : Set F[X])
  let _ : Fintype b := (cF.finite_toSet.subset hb_sub).fintype
  let W := Submodule.span F (cF : Set F[X])
  let w : b → W := fun x ↦ ⟨x.1, Submodule.subset_span (hb_sub x.2)⟩
  have hli_w : LinearIndependent F w :=
    LinearIndependent.of_comp W.subtype hli_b
  have himg : W.subtype '' Set.range w = b := by
    rw [← Set.range_comp]; exact Subtype.range_coe
  have hmap : Submodule.map W.subtype (Submodule.span F (Set.range w)) =
      Submodule.map W.subtype ⊤ := by
    rw [Submodule.map_span, himg, hspan, Submodule.map_top, Submodule.range_subtype]
  have htop_w : ⊤ ≤ Submodule.span F (Set.range w) :=
    (Submodule.map_injective_of_injective W.injective_subtype hmap).symm.le
  let B : Module.Basis b F W := Module.Basis.mk hli_w htop_w
  have hcard : Fintype.card b = familyRank F cF := by
    rw [familyRank_def, Module.finrank_eq_card_basis B]
  let e : Fin (familyRank F cF) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, fun i ↦ hb_sub (e i).2, hli_b.comp e e.injective⟩

/-- Explicit absolute constant $c_0 = 2^{-14} = 1 / 16384$ in the rank-sensitive excess lower
bound. -/
noncomputable def rankExcessConst : ℝ := 1 / 16384

lemma rankExcessConst_def : rankExcessConst = 1 / 16384 := by rfl

/-- Positivity of `rankExcessConst`. -/
theorem rankExcessConst_pos : 0 < rankExcessConst := by
  rw [rankExcessConst_def]; norm_num

/-- Rank-sensitive lower bound on the covering excess $S = |\mathcal{F}| - q^k$: for every finite
field $F$ of size $q$, every $k \ge 1$, and every family $\mathcal{F}$ of nonzero polynomials with
$\delta(\mathcal{F}) < q^{-k}$, $S > 0$ and
$S \ge c_0 d(\mathcal{F})^{2/3} (\log(2q) / L)^{2/3}$. -/
theorem rank_excess_lower_bound {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    let q := Fintype.card F; let N := cF.card; let S : ℝ := (N : ℝ) - (q : ℝ) ^ k
    let d := familyRank F cF; let L := Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S)
    0 < S ∧
      rankExcessConst * (d : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) ≤ S := by
  set q := Fintype.card F; set N := cF.card
  set S : ℝ := (N : ℝ) - (q : ℝ) ^ k; set d := familyRank F cF
  let D : ℕ := cF.sup Polynomial.natDegree
  have hdeg : ∀ f ∈ cF, f.natDegree ≤ D := fun f hf ↦ Finset.le_sup hf
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (2 : ℝ) ≤ q := mod_cast hq
  have hN_gt : q ^ k < N := card_gt_pow_of_covering F hk hne hdeg hcov
  have hS_ge1 : (1 : ℝ) ≤ S := by
    have hcast : ((q ^ k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := mod_cast hN_gt
    push_cast at hcast; dsimp only [S]; linarith
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  refine ⟨hS_pos, ?_⟩
  set L := logRatioL q k N
  have hL_eq : Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S) = L := rfl
  rw [hL_eq]
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  have hL_gt : Real.log (2 * (q : ℝ)) < L := log_two_mul_lt_logRatioL hq hk hN_gt
  have hL_pos : 0 < L := hlog2q_pos.trans hL_gt
  set M := L / Real.log (2 * (q : ℝ))
  have hM_gt1 : 1 < M := (one_lt_div hlog2q_pos).mpr hL_gt
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hinv_M : Real.log (2 * (q : ℝ)) / L = M⁻¹ := by unfold M; rw [inv_div]
  rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
  · rw [← hd0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact hS_pos.le
  · have hd_real_pos : (0 : ℝ) < d := mod_cast hd_pos
    set u := (d : ℝ) ^ ((1 : ℝ) / 3)
    set v := M ^ ((1 : ℝ) / 3)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hd_real_pos _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hM_pos _
    have hu3 : u ^ 3 = (d : ℝ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hd_real_pos.le]; norm_num
    have hv3 : v ^ 3 = M := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hM_pos.le]; norm_num
    have hu2 : (d : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hd_real_pos.le]; norm_num
    have hv2 : (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) = (v ^ 2)⁻¹ := by
      rw [hinv_M, Real.inv_rpow hM_pos.le, ← Real.rpow_natCast v 2, ← Real.rpow_mul hM_pos.le]
      norm_num
    rw [hu2, hv2]
    by_cases hdM : (d : ℝ) ≤ M
    · have huv : u ≤ v := by
        by_contra! hlt
        linarith [pow_lt_pow_left₀ hlt hv_pos.le (by norm_num : 3 ≠ 0)]
      have hrat_le1 : u ^ 2 * (v ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hu_pos.le huv 2
      have h1 : rankExcessConst * u ^ 2 * (v ^ 2)⁻¹ ≤ rankExcessConst := by
        rw [mul_assoc]; exact mul_le_of_le_one_right rankExcessConst_pos.le hrat_le1
      have hconst_le1 : rankExcessConst ≤ 1 := by rw [rankExcessConst_def]; norm_num
      exact (h1.trans hconst_le1).trans hS_ge1
    · push Not at hdM
      have hvu : v ≤ u := by
        by_contra! hlt
        linarith [pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 3 ≠ 0)]
      obtain ⟨m, hm_mem, hli⟩ := exists_linearIndependent_subset_card_familyRank cF
      have hm_deg : ∀ i, (m i).natDegree ≤ D := fun i ↦ hdeg (m i) (hm_mem i)
      set ρ : ℝ := (1 / 8192 : ℝ) / (u * v ^ 2)
      have hρ0 : 0 ≤ ρ := by positivity
      have hρ_cond : 2 * levelConst * ρ * M ≤ 1 / 2 := by
        have hrew : 2 * levelConst * ρ * M = (1 / 2) * (v / u) := by
          rw [levelConst_def, ← hv3]; unfold ρ; field_simp; ring
        rw [hrew]; linarith [(div_le_one hu_pos).mpr hvu]
      have hmaster := master_excess_ineq F hk hne hdeg hcov hm_mem hm_deg hli hρ0 hρ_cond
      dsimp only at hmaster
      change 0 ≤ S - ρ * (d : ℝ) + masterQuadConst * S ^ 2 * ρ ^ 2 * M ^ 2 at hmaster
      have hlin_term : ρ * (d : ℝ) = (1 / 8192) * (u ^ 2 * (v ^ 2)⁻¹) := by
        rw [← hu3]; unfold ρ; field_simp
      have hquad_term : masterQuadConst * S ^ 2 * ρ ^ 2 * M ^ 2 =
          (1 / 2) * S ^ 2 * (v ^ 2 * (u ^ 2)⁻¹) := by
        rw [masterQuadConst_def, levelConst_def, ← hv3]; unfold ρ; field_simp; ring
      rw [hlin_term, hquad_term] at hmaster
      have hscaled := mul_le_mul_of_nonneg_left hmaster
        (mul_nonneg (sq_nonneg u) (sq_nonneg v))
      have hpoly : u ^ 2 * v ^ 2 *
          (S - (1 / 8192) * (u ^ 2 * (v ^ 2)⁻¹) + (1 / 2) * S ^ 2 * (v ^ 2 * (u ^ 2)⁻¹)) =
          (S * v ^ 2) * u ^ 2 - (1 / 8192) * (u ^ 2) ^ 2 + (1 / 2) * (S * v ^ 2) ^ 2 := by
        field_simp
      rw [mul_zero, hpoly] at hscaled
      change rankExcessConst * u ^ 2 * (v ^ 2)⁻¹ ≤ S
      by_contra! hlt
      rw [rankExcessConst_def] at hlt
      have hAv : S * v ^ 2 < (1 / 16384) * u ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right hlt (pow_pos hv_pos 2)
        have hrhs : 1 / 16384 * u ^ 2 * (v ^ 2)⁻¹ * v ^ 2 = (1 / 16384) * u ^ 2 := by field_simp
        linarith
      have hA_pos : 0 < S * v ^ 2 := by positivity
      have hB_pos : 0 < u ^ 2 := by positivity
      nlinarith

/-- Specialization of `rank_excess_lower_bound` to $k \ge 2$. -/
theorem rank_excess_lower_bound_of_two_le {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    let q := Fintype.card F; let N := cF.card; let S : ℝ := (N : ℝ) - (q : ℝ) ^ k
    let d := familyRank F cF; let L := Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S)
    0 < S ∧
      rankExcessConst * (d : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) ≤ S :=
  rank_excess_lower_bound (by omega) hne hcov

/-- Existential absolute-constant form of the rank-sensitive excess lower bound for $k \ge 2$. -/
theorem exists_abs_const_rank_excess_lower_bound :
    ∃ c > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] {k : ℕ}, 2 ≤ k →
      ∀ {cF : Finset F[X]}, (∀ f ∈ cF, f ≠ 0) →
        loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) →
          let q := Fintype.card F; let N := cF.card; let S : ℝ := (N : ℝ) - (q : ℝ) ^ k
          let d := familyRank F cF; let L := Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / S)
          0 < S ∧
            c * (d : ℝ) ^ ((2 : ℝ) / 3) *
              (Real.log (2 * (q : ℝ)) / L) ^ ((2 : ℝ) / 3) ≤ S :=
  ⟨rankExcessConst, rankExcessConst_pos,
    fun {_} [_] [_] {_} hk {_} hne hcov ↦ rank_excess_lower_bound_of_two_le hk hne hcov⟩

/-- Concrete non-vacuity witness for `rank_excess_lower_bound_of_two_le` over $\mathbb{F}_2$
($k = 2$, $q = 2$, $|\mathcal{F}| = 7$, $S = 3$, and rank $d \ge 3$). -/
theorem nonvacuity_rank_excess_zmod_two :
    ∃ cF : Finset (ZMod 2)[X],
      (∀ f ∈ cF, f ≠ 0) ∧
      loneliness (ZMod 2) cF < (Fintype.card (ZMod 2) : ℝ) ^ (-(2 : ℤ)) ∧
      3 ≤ familyRank (ZMod 2) cF ∧
      0 < (cF.card : ℝ) - (Fintype.card (ZMod 2) : ℝ) ^ 2 ∧
      rankExcessConst * (familyRank (ZMod 2) cF : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log (2 * (Fintype.card (ZMod 2) : ℝ)) /
          Real.log (Real.exp 1 * (cF.card : ℝ) * (Fintype.card (ZMod 2) : ℝ) ^ 2 /
            ((cF.card : ℝ) - (Fintype.card (ZMod 2) : ℝ) ^ 2))) ^ ((2 : ℝ) / 3) ≤
        (cF.card : ℝ) - (Fintype.card (ZMod 2) : ℝ) ^ 2 := by
  let cF := standardMonicFamily (ZMod 2) 2
  have hne : ∀ f ∈ cF, f ≠ 0 := fun _ hf ↦ ((mem_standardMonicFamily_iff.mp hf).1).ne_zero
  have hcov : loneliness (ZMod 2) cF < (Fintype.card (ZMod 2) : ℝ) ^ (-(2 : ℤ)) :=
    (loneliness_lt_zpow_neg_iff_le (ZMod 2) cF 2).mpr (loneliness_standardMonicFamily_le (ZMod 2) 2)
  let v : Fin 3 → (ZMod 2)[X] := fun i ↦ Polynomial.X ^ (i : ℕ)
  have hv_mem : ∀ i : Fin 3, v i ∈ cF := fun i ↦ by
    rw [mem_standardMonicFamily_iff]
    exact ⟨Polynomial.monic_X_pow (i : ℕ), by rw [Polynomial.natDegree_X_pow]; omega⟩
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    rw [Fin.sum_univ_three] at ha
    have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (j : ℕ)) ha
    fin_cases j
    · simpa [v] using hcoeff
    · simpa [v, Polynomial.coeff_one] using hcoeff
    · simpa [v, Polynomial.coeff_one, Polynomial.coeff_X] using hcoeff
  let W := Submodule.span (ZMod 2) (cF : Set (ZMod 2)[X])
  let vW : Fin 3 → W := fun i ↦ ⟨v i, Submodule.subset_span (hv_mem i)⟩
  have hvW_li : LinearIndependent (ZMod 2) vW := LinearIndependent.of_comp W.subtype hv_li
  have _ : FiniteDimensional (ZMod 2) W := FiniteDimensional.span_of_finite _ cF.finite_toSet
  have hrank : 3 ≤ familyRank (ZMod 2) cF := by
    rw [familyRank_def]
    simpa using hvW_li.fintype_card_le_finrank
  obtain ⟨hS_pos, hbound⟩ := rank_excess_lower_bound_of_two_le (by norm_num : 2 ≤ 2) hne hcov
  exact ⟨cF, hne, hcov, hrank, hS_pos, hbound⟩

end NegativeRieszAndRankBound

end Papers.arxiv_2608_18818
