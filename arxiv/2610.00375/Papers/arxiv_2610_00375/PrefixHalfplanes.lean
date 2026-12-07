module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00375.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Papers.arxiv_2610_00375.Chaining
import Papers.arxiv_2610_00375.OnlineThinning

/-!
# Prefix Discrepancy for Planar Halfplanes via Online Thinning and Partial Coloring

This module formalizes the partial-coloring lemma and the full prefix-halfplane discrepancy
theorems in Gleb Smirnov, *Optimal discrepancy for triangles* (`arXiv:2610.00375`,
`arXiv:2610.00375v2`), proved under standard Lean axioms:

1. **Partial coloring for prefix halfplanes** (`partialPrefixConst`, `partialPrefixConst_pos`,
   `exists_partial_coloring_prefix_halfplanes`, `lem_partial`, `lem_partial_of_injective`):
   applying online vector thinning (`thm_SV_rademacher`) to the halfplane discrepancy body
   `K_D(X)` at scale `D = 2 √C₂ n^{1/4}`, using the smooth test density `ψ_D` from dyadic chaining
   (`exists_smooth_compactSupport_halfplaneBody_le`) along standard basis vectors `e_i`, bounding
   the expected number of discarded coordinates by `n / 2` via Cauchy--Schwarz and Parseval's
   identity, and extracting a deterministic partial coloring `χ ∈ {-1, 0, 1}ⁿ` with at most
   `n / 2` zeros and prefix halfplane discrepancy at most `4 √C₂ n^{1/4}`.
2. **Spencer iteration and full prefix-halfplane coloring** (`prefixHalfplaneConst`,
   `prefixHalfplaneConst_pos`, `exists_coloring_prefix_halfplanes`,
   `abs_sum_prefix_of_isHalfplane_le`, `thm_prefix`, `thm_prefix1`, `thm_prefix1_of_injective`):
   iterating the partial-coloring step on the uncolored subset in its induced order via strong
   induction on cardinality, summing the geometric discrepancy series
   `∑_{r ≥ 0} C₃ (n 2^{-r})^{1/4} = (C₃ / (1 - 2^{-1/4})) n^{1/4}` to obtain a full coloring
   `χ ∈ {-1, 1}ⁿ` simultaneously controlling all halfplane traces across all prefixes.

## Main declarations

* `Papers.arxiv_2610_00375.partialPrefixConst`,
  `Papers.arxiv_2610_00375.partialPrefixConst_pos`
* `Papers.arxiv_2610_00375.exists_partial_coloring_prefix_halfplanes`,
  `Papers.arxiv_2610_00375.lem_partial`,
  `Papers.arxiv_2610_00375.lem_partial_of_injective`
* `Papers.arxiv_2610_00375.prefixHalfplaneConst`,
  `Papers.arxiv_2610_00375.prefixHalfplaneConst_pos`
* `Papers.arxiv_2610_00375.exists_coloring_prefix_halfplanes`,
  `Papers.arxiv_2610_00375.abs_sum_prefix_of_isHalfplane_le`
* `Papers.arxiv_2610_00375.thm_prefix`,
  `Papers.arxiv_2610_00375.thm_prefix1`,
  `Papers.arxiv_2610_00375.thm_prefix1_of_injective`

## Source correspondence

Corresponds to §1 (`main.tex:132-138`, Theorem 1.2
) and §4 (`main.tex:562-580, 598-655`,
Theorem 4.1  and Lemma 4.3 ) of `arXiv:2610.00375v2`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Pointwise RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Partial Coloring for Prefix Halfplanes -/

/-- Explicit absolute constant `C₃ = 4 √C₂ > 0` in the partial-coloring prefix-halfplane bound. -/
def partialPrefixConst : ℝ :=
  4 * Real.sqrt halfplaneEnergyConst

private lemma partialPrefixConst_eq :
    partialPrefixConst = 4 * Real.sqrt halfplaneEnergyConst := by rfl

lemma one_le_partialPrefixConst : 1 ≤ partialPrefixConst := by
  rw [partialPrefixConst_eq]
  have h1 : 1 ≤ Real.sqrt halfplaneEnergyConst :=
    Real.one_le_sqrt.mpr one_le_halfplaneEnergyConst
  linarith

lemma partialPrefixConst_pos : 0 < partialPrefixConst :=
  lt_of_lt_of_le zero_lt_one one_le_partialPrefixConst

private lemma sum_inner_single_sq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial, Real.norm_eq_abs, sq_abs]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, ← hs_eq]
    exact ⟨ha_int.add hs_int, integral_add ha_int hs_int⟩

private lemma sum_sqrt_coord_grad_sq_le {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    ∑ i : Fin n, Real.sqrt (∫ z, ⟪gradient ψ z, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2) ≤
      Real.sqrt n * Real.sqrt (gradEnergy ψ) := by
  let a : Fin n → ℝ := fun i ↦ ∫ z, ⟪gradient ψ z, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2
  have ha_nonneg : ∀ i : Fin n, 0 ≤ a i := fun _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have ha_int : ∀ i : Fin n,
      Integrable (fun z ↦ ⟪gradient ψ z, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2) := fun _ ↦
    integrable_inner_gradient_sq_of_contDiff_hasCompactSupport hψ_smooth hψ_supp _
  have hsum_a : ∑ i : Fin n, a i = gradEnergy ψ := by
    dsimp [a]
    rw [← (integrable_finset_sum_real Finset.univ fun i _ ↦ ha_int i).2, gradEnergy_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact sum_inner_single_sq (gradient ψ z)
  have hcs : (∑ i : Fin n, 1 * Real.sqrt (a i)) ^ 2 ≤
      (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, (Real.sqrt (a i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (a i))
  simp only [one_mul] at hcs
  have hrhs : (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, (Real.sqrt (a i)) ^ 2 =
      (Real.sqrt n * Real.sqrt (gradEnergy ψ)) ^ 2 := by
    have h1 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
    have h2 : ∑ i : Fin n, (Real.sqrt (a i)) ^ 2 = gradEnergy ψ := by
      rw [← hsum_a]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ha_nonneg i)
    rw [h1, h2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (gradEnergy_nonneg ψ)]
  rw [hrhs] at hcs
  exact le_of_sq_le_sq hcs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma exists_isSignVector_le_of_integral_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_int : Integrable f (Discrepancy.rademacherPi (Fin n))) {B : ℝ}
    (h_le : ∫ ε, f ε ∂(Discrepancy.rademacherPi (Fin n)) ≤ B) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧ f ε ≤ B := by
  let μ := Discrepancy.rademacherPi (Fin n)
  by_contra! hbad
  let g : (Fin n → ℝ) → ℝ := fun ε ↦ f ε - B
  have hg_int : Integrable g μ := hf_int.sub (integrable_const B)
  have hg_pos : ∀ᵐ ε ∂μ, 0 < g ε :=
    Discrepancy.ae_isSignVector_rademacherPi.mono fun ε hε ↦ sub_pos.mpr (hbad ε hε)
  have hg_nn : ∀ᵐ ε ∂μ, 0 ≤ g ε := hg_pos.mono fun _ h ↦ h.le
  have hg_int_le : ∫ ε, g ε ∂μ ≤ 0 := by
    have hsub : ∫ ε, g ε ∂μ = (∫ ε, f ε ∂μ) - B := by
      rw [integral_sub hf_int (integrable_const B), integral_const]
      simp [μ]
    linarith
  have hg_int_eq : ∫ ε, g ε ∂μ = 0 :=
    le_antisymm hg_int_le (integral_nonneg_of_ae hg_nn)
  have hae0 : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_int_eq
  have hfalse : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hae0, hg_pos] with ε h0 hp
    exact hp.ne' h0
  simp [ae_iff] at hfalse

/-- Explicit-constant partial-coloring theorem for prefix halfplanes: every ordered planar point
family `p : Fin n → ℝ²` admits a partial coloring `χ ∈ {-1, 0, 1}ⁿ` with at most `n / 2` zeros
such that `|prefixColoringSum p χ F k| ≤ partialPrefixConst * n^{1/4}` for all
`F ∈ halfplaneTraces (pointSet p)` and all `k : ℕ`. -/
theorem exists_partial_coloring_prefix_halfplanes {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : Fin n → ℝ,
      Discrepancy.IsPartialSignVector χ ∧
      (Nat.card {i : Fin n | χ i = 0} : ℝ) ≤ (n : ℝ) / 2 ∧
      ∀ F ∈ halfplaneTraces (pointSet p), ∀ k : ℕ,
        |prefixColoringSum p χ F k| ≤ partialPrefixConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Discrepancy.isPartialSignVector_zero (Fin 0), ?_, fun F _ k ↦ ?_⟩
    · have hcard : Nat.card {i : Fin 0 | (0 : Fin 0 → ℝ) i = 0} = 0 := by simp
      rw [hcard]
      norm_num
    · have hsum : prefixColoringSum p 0 F k = 0 := by
        classical
        rw [prefixColoringSum_eq_sum_filter]
        simp
      rw [hsum, abs_zero]
      exact mul_nonneg partialPrefixConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    set D : ℝ := 2 * Real.sqrt halfplaneEnergyConst * (n : ℝ) ^ (1 / 4 : ℝ)
    have hD_pos : 0 < D :=
      mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr halfplaneEnergyConst_pos))
        (Real.rpow_pos_of_pos hn_pos _)
    obtain ⟨ψ_D, hψ_smooth, hψ_supp, hψ_norm, hψ_sub, hψ_energy⟩ :=
      exists_smooth_compactSupport_halfplaneBody_le p hD_pos
    have hE_le : gradEnergy ψ_D ≤ (n : ℝ) / 4 := by
      have hD_sq : D ^ 2 = 4 * halfplaneEnergyConst * (n : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp [D]
        rw [mul_pow, mul_pow, Real.sq_sqrt halfplaneEnergyConst_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc (n : ℝ) ^ (3 / 2 : ℝ)
            = (n : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hn_pos 1 (1 / 2)
          _ = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      have hquot : halfplaneEnergyConst * (n : ℝ) ^ (3 / 2 : ℝ) / D ^ 2 = (n : ℝ) / 4 := by
        rw [hD_sq, hn32]
        have hc_ne : halfplaneEnergyConst ≠ 0 := halfplaneEnergyConst_pos.ne'
        have hr_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hc_ne, hr_ne]
      exact hψ_energy.trans_eq hquot
    let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    obtain ⟨accept, _h_online, _h_meas, h_det, h_int, h_exp⟩ :=
      thm_SV_rademacher (convex_halfplaneBody p D) (isZeroSymmetric_halfplaneBody p D)
        hψ_smooth hψ_supp hψ_norm hψ_sub v
    have hexp_half :
        ∫ ε, (discardedCount accept ε : ℝ) ∂(Discrepancy.rademacherPi (Fin n)) ≤
          (n : ℝ) / 2 := by
      have hcs := sum_sqrt_coord_grad_sq_le hψ_smooth hψ_supp
      have hprod : Real.sqrt n * Real.sqrt (gradEnergy ψ_D) ≤ (n : ℝ) / 2 := by
        calc Real.sqrt n * Real.sqrt (gradEnergy ψ_D)
            ≤ Real.sqrt n * Real.sqrt ((n : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE_le) (Real.sqrt_nonneg _)
          _ = Real.sqrt ((n : ℝ) * ((n : ℝ) / 4)) :=
              (Real.sqrt_mul (Nat.cast_nonneg n) _).symm
          _ = Real.sqrt (((n : ℝ) / 2) ^ 2) := by
              congr 1; ring
          _ = (n : ℝ) / 2 := Real.sqrt_sq (by positivity)
      exact h_exp.trans (hcs.trans hprod)
    obtain ⟨ε, hε, hdisc⟩ := exists_isSignVector_le_of_integral_le h_int hexp_half
    let χ : Fin n → ℝ := fun i ↦ if accept ε i then ε i else 0
    refine ⟨χ, ?_, ?_, ?_⟩
    · rw [Discrepancy.isPartialSignVector_iff]
      intro i
      dsimp [χ]
      cases accept ε i
      · exact Or.inr (Or.inl rfl)
      · rcases Discrepancy.isSignVector_iff.mp hε i with h1 | hm1
        · exact Or.inl h1
        · exact Or.inr (Or.inr hm1)
    · let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ accept ε i = false
      have hcard_eq : Nat.card {i : Fin n | χ i = 0} = discardedCount accept ε := by
        have hset : {i : Fin n | χ i = 0} = (Z : Set (Fin n)) := by
          ext i
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Z, χ]
          cases accept ε i
          · simp
          · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
            rcases Discrepancy.isSignVector_iff.mp hε i with h1 | hm1 <;> linarith
        rw [hset, Nat.card_eq_fintype_card]
        simp [Z, discardedCount_apply]
      rw [hcard_eq]
      exact hdisc
    · intro F hF k
      obtain ⟨z, hzK, h2z⟩ := Set.mem_smul_set.mp (h_det ε hε k)
      have hzF : |⟪indicatorVec p F, z⟫| ≤ D := mem_halfplaneBody_iff.mp hzK F hF
      have hpair : prefixColoringSum p χ F k =
          ⟪indicatorVec p F, acceptedPrefixSum v accept ε k⟫ := by
        classical
        rw [acceptedPrefixSum_apply, inner_sum, prefixColoringSum_eq_sum_filter]
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k ∧ accept ε j = true),
            ⟪indicatorVec p F, ε j • v j⟫ = if p j ∈ F then ε j else 0 := by
          intro j _
          dsimp [v]
          rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
            indicatorVec_apply]
          split_ifs <;> ring
        dsimp only [χ]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [hpair, ← h2z, inner_smul_right, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |⟪indicatorVec p F, z⟫|
          ≤ 2 * D := mul_le_mul_of_nonneg_left hzF zero_le_two
        _ = partialPrefixConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [partialPrefixConst_eq]; dsimp [D]; ring

/-- Partial-coloring lemma for prefix halfplanes: there exists an absolute constant `C₃ > 0` such
that every ordered planar point family `p : Fin n → ℝ²` admits a partial coloring
`χ ∈ {-1, 0, 1}ⁿ` with at most `n / 2` zeros satisfying
`|prefixColoringSum p χ F k| ≤ C₃ * n^{1/4}` for all `F ∈ halfplaneTraces (pointSet p)` and all
`0 ≤ k ≤ n`. -/
theorem lem_partial :
    ∃ C₃ > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsPartialSignVector χ ∧
        (Nat.card {i : Fin n | χ i = 0} : ℝ) ≤ (n : ℝ) / 2 ∧
        ∀ F ∈ halfplaneTraces (pointSet p), ∀ k ≤ n,
          |prefixColoringSum p χ F k| ≤ C₃ * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨partialPrefixConst, partialPrefixConst_pos, fun n p ↦ ?_⟩
  obtain ⟨χ, hpart, hzeros, hdisc⟩ := exists_partial_coloring_prefix_halfplanes p
  exact ⟨χ, hpart, hzeros, fun F hF k _ ↦ hdisc F hF k⟩

/-- Injective planar-set form of the partial-coloring lemma for prefix halfplanes, stated directly
in terms of `coloringSum p χ (F ∩ prefixPointSet p k)`. -/
theorem lem_partial_of_injective [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    ∃ C₃ > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      Function.Injective p →
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsPartialSignVector χ ∧
        (Nat.card {i : Fin n | χ i = 0} : ℝ) ≤ (n : ℝ) / 2 ∧
        ∀ F ∈ halfplaneTraces (pointSet p), ∀ k ≤ n,
          |coloringSum p χ (F ∩ prefixPointSet p k)| ≤ C₃ * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨partialPrefixConst, partialPrefixConst_pos, fun n p hp ↦ ?_⟩
  obtain ⟨χ, hpart, hzeros, hdisc⟩ := exists_partial_coloring_prefix_halfplanes p
  refine ⟨χ, hpart, hzeros, fun F hF k _ ↦ ?_⟩
  rw [← prefixColoringSum_eq_coloringSum_inter_of_injective hp]
  exact hdisc F hF k

/-! ### 2. Spencer Iteration and Full Prefix-Halfplane Discrepancy -/

/-- Explicit absolute constant `C = C₃ / (1 - 2^{-1/4}) > 0` in the full prefix-halfplane
discrepancy bound. -/
def prefixHalfplaneConst : ℝ :=
  partialPrefixConst / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))

lemma prefixHalfplaneConst_def :
    prefixHalfplaneConst = partialPrefixConst / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) := by rfl

private lemma two_rpow_neg_quarter_lt_one : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
  calc (2 : ℝ) ^ (-1 / 4 : ℝ)
      < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 1 := Real.rpow_zero 2

lemma one_le_prefixHalfplaneConst : 1 ≤ prefixHalfplaneConst := by
  rw [prefixHalfplaneConst_def]
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-1 / 4 : ℝ) :=
    sub_pos.mpr two_rpow_neg_quarter_lt_one
  have hden_le : 1 - (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
    linarith
  rw [le_div_iff₀ hden_pos, one_mul]
  exact hden_le.trans one_le_partialPrefixConst

lemma prefixHalfplaneConst_pos : 0 < prefixHalfplaneConst :=
  lt_of_lt_of_le zero_lt_one one_le_prefixHalfplaneConst

private lemma downward_closed_fin_iff_lt_card {r : ℕ} {P : Fin r → Prop} [DecidablePred P]
    (hdown : ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ → P j₂ → P j₁) (j : Fin r) :
    P j ↔ (j : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter P := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, hdown t j (Finset.mem_Iic.mp ht) hj⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hnj
    have hsub : Finset.univ.filter P ⊆ Finset.Iio j := fun t ht ↦ by
      rw [Finset.mem_Iio]
      by_contra hge
      exact hnj (hdown j t (not_lt.mp hge) (Finset.mem_filter.mp ht).2)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

/-- Explicit-constant full prefix-halfplane discrepancy theorem: every ordered planar point family
`p : Fin n → ℝ²` admits a coloring `χ ∈ {-1, 1}ⁿ` such that
`|prefixColoringSum p χ F k| ≤ prefixHalfplaneConst * n^{1/4}` for all
`F ∈ halfplaneTraces (pointSet p)` and all `k : ℕ`. -/
theorem exists_coloring_prefix_halfplanes {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : Fin n → ℝ,
      Discrepancy.IsSignVector χ ∧
      ∀ F ∈ halfplaneTraces (pointSet p), ∀ k : ℕ,
        |prefixColoringSum p χ F k| ≤ prefixHalfplaneConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin 0), fun F _ k ↦ ?_⟩
      have hsum : prefixColoringSum p (fun _ ↦ 1) F k = 0 := by
        rw [prefixColoringSum_eq_sum_filter]
        simp
      rw [hsum, abs_zero]
      exact mul_nonneg prefixHalfplaneConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    · obtain ⟨χ₁, hχ₁_part, hχ₁_zeros, hχ₁_disc⟩ := exists_partial_coloring_prefix_halfplanes p
      let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ χ₁ i = 0
      set r : ℕ := U.card
      have hr_le : (r : ℝ) ≤ (m : ℝ) / 2 := by
        have hcard : Nat.card {i : Fin m | χ₁ i = 0} = r := by
          have hset : {i : Fin m | χ₁ i = 0} = (U : Set (Fin m)) := by
            ext i; simp [U]
          rw [hset, Nat.card_eq_fintype_card]
          simp [r]
        rwa [← hcard]
      have hr_lt : r < m := by
        have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
        have hr_lt_real : (r : ℝ) < (m : ℝ) := by linarith
        exact Nat.cast_lt.mp hr_lt_real
      let iso : Fin r ≃o U := U.orderIsoOfFin rfl
      let e : Fin r → Fin m := fun j ↦ (iso j).1
      have he_inj : Function.Injective e := fun j₁ j₂ h ↦ iso.injective (Subtype.ext h)
      obtain ⟨χ₂, hχ₂_sign, hχ₂_disc⟩ := ih r hr_lt (p ∘ e)
      let χ : Fin m → ℝ := fun i ↦ if hi : i ∈ U then χ₂ (iso.symm ⟨i, hi⟩) else χ₁ i
      refine ⟨χ, ?_, ?_⟩
      · rw [Discrepancy.isSignVector_iff]
        intro i
        dsimp [χ]
        split_ifs with hi
        · exact Discrepancy.isSignVector_iff.mp hχ₂_sign _
        · have hne0 : χ₁ i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          rcases Discrepancy.isPartialSignVector_iff.mp hχ₁_part i with h1 | h0 | hm1
          · exact Or.inl h1
          · exact absurd h0 hne0
          · exact Or.inr hm1
      · intro F hF k
        have hdecomp : ∀ i : Fin m,
            χ i = χ₁ i + (if hi : i ∈ U then χ₂ (iso.symm ⟨i, hi⟩) else 0) := by
          intro i
          dsimp [χ]
          split_ifs with hi
          · have h0 : χ₁ i = 0 := (Finset.mem_filter.mp hi).2
            linarith
          · ring
        let F' : Finset (EuclideanSpace ℝ (Fin 2)) := F ∩ pointSet (p ∘ e)
        have hsub_pts : pointSet (p ∘ e) ⊆ pointSet p := by
          intro x hx
          rcases mem_pointSet_iff.mp hx with ⟨j, rfl⟩
          exact mem_pointSet_iff.mpr ⟨e j, rfl⟩
        have hF' : F' ∈ halfplaneTraces (pointSet (p ∘ e)) :=
          inter_mem_halfplaneTraces hF hsub_pts
        let k' : ℕ := (Finset.univ.filter fun j : Fin r ↦ (e j : ℕ) < k).card
        have hdown : ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ → (e j₂ : ℕ) < k → (e j₁ : ℕ) < k := by
          intro j₁ j₂ hj hlt
          have he_le : e j₁ ≤ e j₂ := iso.monotone hj
          exact lt_of_le_of_lt he_le hlt
        have hsum_eq : prefixColoringSum p χ F k =
            prefixColoringSum p χ₁ F k + prefixColoringSum (p ∘ e) χ₂ F' k' := by
          rw [prefixColoringSum_eq_sum_filter, prefixColoringSum_eq_sum_filter,
            prefixColoringSum_eq_sum_filter]
          simp_rw [hdecomp]
          rw [Finset.sum_add_distrib]
          congr 1
          let emb : Fin r ↪ Fin m := ⟨e, he_inj⟩
          have hrest :
              ∑ x ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k ∧ p i ∈ F),
                (if hi : x ∈ U then χ₂ (iso.symm ⟨x, hi⟩) else 0) =
              ∑ x ∈ (Finset.univ.filter (fun j : Fin r ↦ (e j : ℕ) < k ∧ p (e j) ∈ F)).map emb,
                (if hi : x ∈ U then χ₂ (iso.symm ⟨x, hi⟩) else 0) := by
            rw [← Finset.sum_filter_ne_zero (s := Finset.univ.filter _)]
            symm
            rw [← Finset.sum_filter_ne_zero (s := Finset.map emb _)]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
              Function.Embedding.coeFn_mk]
            split_ifs with hxU
            · have hne : χ₂ (iso.symm ⟨x, hxU⟩) ≠ 0 := by
                rcases Discrepancy.isSignVector_iff.mp hχ₂_sign (iso.symm ⟨x, hxU⟩) with
                  h1 | hm1 <;> linarith
              simp only [ne_eq, hne, not_false_eq_true, and_true]
              constructor
              · rintro ⟨j, ⟨hjk, hjF⟩, rfl⟩
                exact ⟨hjk, hjF⟩
              · rintro ⟨hxk, hxF⟩
                have he_symm : e (iso.symm ⟨x, hxU⟩) = x :=
                  congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxU⟩)
                exact ⟨iso.symm ⟨x, hxU⟩, by simpa [he_symm] using And.intro hxk hxF, he_symm⟩
            · simp only [ne_eq, not_true_eq_false, and_false]
          rw [hrest, Finset.sum_map]
          have hval : ∀ j : Fin r,
              (if hi : emb j ∈ U then χ₂ (iso.symm ⟨emb j, hi⟩) else 0) = χ₂ j := by
            intro j
            have hjU : e j ∈ U := (iso j).2
            simp only [emb, Function.Embedding.coeFn_mk, hjU, ↓reduceDIte]
            have hsub_eq : (⟨e j, hjU⟩ : U) = iso j := Subtype.ext rfl
            rw [hsub_eq, iso.symm_apply_apply]
          simp_rw [hval]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, F',
            Finset.mem_inter, mem_pointSet_iff]
          rw [downward_closed_fin_iff_lt_card hdown j]
          exact ⟨fun ⟨hjk', hjF⟩ ↦ ⟨hjk', hjF, j, rfl⟩, fun ⟨hjk', hjF, _⟩ ↦ ⟨hjk', hjF⟩⟩
        rw [hsum_eq]
        have hr_pow : (r : ℝ) ^ (1 / 4 : ℝ) ≤
            (2 : ℝ) ^ (-1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
          calc (r : ℝ) ^ (1 / 4 : ℝ)
              ≤ ((m : ℝ) / 2) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le (by norm_num)
            _ = (m : ℝ) ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.div_rpow (Nat.cast_nonneg m) zero_le_two (1 / 4 : ℝ)
            _ = (2 : ℝ) ^ (-1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
                rw [div_eq_inv_mul, ← Real.rpow_neg zero_le_two, neg_div]
        have hstep1 := hχ₁_disc F hF k
        have hstep2 := hχ₂_disc F' hF' k'
        have halg : partialPrefixConst +
            prefixHalfplaneConst * (2 : ℝ) ^ (-1 / 4 : ℝ) = prefixHalfplaneConst := by
          have hden_ne : 1 - (2 : ℝ) ^ (-1 / 4 : ℝ) ≠ 0 :=
            (sub_pos.mpr two_rpow_neg_quarter_lt_one).ne'
          have hmul : prefixHalfplaneConst * (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) =
              partialPrefixConst := by
            rw [prefixHalfplaneConst_def]
            exact div_mul_cancel₀ partialPrefixConst hden_ne
          linarith
        calc |prefixColoringSum p χ₁ F k + prefixColoringSum (p ∘ e) χ₂ F' k'|
            ≤ |prefixColoringSum p χ₁ F k| + |prefixColoringSum (p ∘ e) χ₂ F' k'| :=
              abs_add_le _ _
          _ ≤ partialPrefixConst * (m : ℝ) ^ (1 / 4 : ℝ) +
                prefixHalfplaneConst * (r : ℝ) ^ (1 / 4 : ℝ) :=
              add_le_add hstep1 hstep2
          _ ≤ partialPrefixConst * (m : ℝ) ^ (1 / 4 : ℝ) +
                prefixHalfplaneConst * ((2 : ℝ) ^ (-1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_pow prefixHalfplaneConst_pos.le)
          _ = (partialPrefixConst + prefixHalfplaneConst * (2 : ℝ) ^ (-1 / 4 : ℝ)) *
                (m : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ = prefixHalfplaneConst * (m : ℝ) ^ (1 / 4 : ℝ) := by rw [halg]

/-- Convenience bound for arbitrary open or closed planar halfplanes `P`: any coloring `χ` whose
prefix halfplane trace sums are bounded by `B` satisfies
`|∑_{i < k, p_i ∈ P} χ_i| ≤ B` for every `P` with `IsHalfplane P` and every prefix cutoff
`k : ℕ`. -/
lemma abs_sum_prefix_of_isHalfplane_le {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} {χ : Fin n → ℝ} {B : ℝ}
    (hχ : ∀ F ∈ halfplaneTraces (pointSet p), ∀ k : ℕ, |prefixColoringSum p χ F k| ≤ B)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P)
    [DecidablePred (· ∈ P)] (k : ℕ) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k ∧ p i ∈ P), χ i| ≤ B := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := (pointSet p).filter (· ∈ P)
  have hF : F ∈ halfplaneTraces (pointSet p) :=
    mem_halfplaneTraces_iff.mpr (isHalfplaneTrace_iff.mpr ⟨P, hP, fun x ↦ Finset.mem_filter⟩)
  have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k ∧ p i ∈ P), χ i =
      prefixColoringSum p χ F k := by
    rw [prefixColoringSum_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [F, mem_pointSet_iff]
  rw [heq]
  exact hχ F hF k

/-- Prefix-halfplane discrepancy theorem: there exists an absolute constant `C > 0` such that
every ordered planar point family `p : Fin n → ℝ²` admits a coloring `χ ∈ {-1, 1}ⁿ` satisfying
`|prefixColoringSum p χ F k| ≤ C * n^{1/4}` for all `F ∈ halfplaneTraces (pointSet p)` and all
`0 ≤ k ≤ n`. -/
theorem thm_prefix :
    ∃ C > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsSignVector χ ∧
        ∀ F ∈ halfplaneTraces (pointSet p), ∀ k ≤ n,
          |prefixColoringSum p χ F k| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨prefixHalfplaneConst, prefixHalfplaneConst_pos, fun n p ↦ ?_⟩
  obtain ⟨χ, hsign, hdisc⟩ := exists_coloring_prefix_halfplanes p
  exact ⟨χ, hsign, fun F hF k _ ↦ hdisc F hF k⟩

/-- Introductory prefix-halfplane discrepancy theorem: there exists an absolute constant `C > 0`
such that every ordered planar point family `p : Fin n → ℝ²` admits a coloring `χ ∈ {-1, 1}ⁿ`
satisfying `|prefixColoringSum p χ F k| ≤ C * n^{1/4}` for all
`F ∈ halfplaneTraces (pointSet p)` and all `0 ≤ k ≤ n`. -/
theorem thm_prefix1 :
    ∃ C > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsSignVector χ ∧
        ∀ F ∈ halfplaneTraces (pointSet p), ∀ k ≤ n,
          |prefixColoringSum p χ F k| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  thm_prefix

/-- Injective planar-set form of the prefix-halfplane discrepancy theorem, stated directly in
terms of `coloringSum p χ (F ∩ prefixPointSet p k)`. -/
theorem thm_prefix1_of_injective [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    ∃ C > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)),
      Function.Injective p →
      ∃ χ : Fin n → ℝ,
        Discrepancy.IsSignVector χ ∧
        ∀ F ∈ halfplaneTraces (pointSet p), ∀ k ≤ n,
          |coloringSum p χ (F ∩ prefixPointSet p k)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨prefixHalfplaneConst, prefixHalfplaneConst_pos, fun n p hp ↦ ?_⟩
  obtain ⟨χ, hsign, hdisc⟩ := exists_coloring_prefix_halfplanes p
  refine ⟨χ, hsign, fun F hF k _ ↦ ?_⟩
  rw [← prefixColoringSum_eq_coloringSum_inter_of_injective hp]
  exact hdisc F hF k

end

end Papers.arxiv_2610_00375
