module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10894.IdealSubringDuality

import Mathlib.MeasureTheory.Measure.Real

/-!
# Markov Cardinality Bound for `(W(T₀, K₀) · M) ∩ H₀^r`

Defines the sparse vector subgroup `sparseVecSubgroup T₀ K₀` and the intersection subgroup
`hitH0Subgroup H₀ M T₀ K₀ := (M * W(T₀, K₀)) ∩ H₀^r`, and establishes the exponential Markov
cardinality tail bound `prob_hitH0Subgroup_gt_le` over i.i.d. `r × r` random matrices
`M ~ ξ^{r × r}`.

## Main declarations

* `Papers.arxiv_2609_10894.sparseVecSubgroup`, `Papers.arxiv_2609_10894.hitH0Subgroup`:
  sparse-difference subgroup `W(T₀, K₀)` and its intersection with `H₀^r` under `M`.
* `Papers.arxiv_2609_10894.prob_hitH0Subgroup_gt_le`: exponential tail bound for the event that
  `|hitH0Subgroup H₀ M T₀ K₀| > (4/5)^r * |H₀|^r`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Sparse subgroups and character difference counts -/

section MatrixSubgroupMarkov

/-- Subgroup of vectors `y : Fin r → R` whose coordinates outside `T₀` lie in `K₀`. -/
@[expose]
def sparseVecSubgroup {R : Type*} [AddCommGroup R] {r : ℕ}
    (T₀ : Finset (Fin r)) (K₀ : AddSubgroup R) : AddSubgroup (Fin r → R) where
  carrier := { y : Fin r → R | ∀ k ∉ T₀, y k ∈ K₀ }
  zero_mem' := fun _ _ ↦ K₀.zero_mem
  add_mem' := fun ha hb k hk ↦ K₀.add_mem (ha k hk) (hb k hk)
  neg_mem' := fun ha k hk ↦ K₀.neg_mem (ha k hk)

/-- Intersection `(M * sparseVecSubgroup T₀ K₀) ∩ H₀^r` as a subgroup of `Fin r → H₀`. -/
@[expose]
def hitH0Subgroup {R : Type*} [CommRing R] {r : ℕ} (H₀ : AddSubgroup R)
    (M : Matrix (Fin r) (Fin r) R) (T₀ : Finset (Fin r)) (K₀ : AddSubgroup R) :
    AddSubgroup (Fin r → H₀) where
  carrier := { w : Fin r → H₀ | ∃ y ∈ sparseVecSubgroup T₀ K₀, M *ᵥ y = fun k ↦ (w k : R) }
  zero_mem' := ⟨0, (sparseVecSubgroup T₀ K₀).zero_mem, by ext k; simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩
    refine ⟨y₁ + y₂, (sparseVecSubgroup T₀ K₀).add_mem hy₁ hy₂, ?_⟩
    rw [Matrix.mulVec_add, h1, h2]
    rfl
  neg_mem' := by
    rintro w ⟨y, hy, h⟩
    refine ⟨-y, (sparseVecSubgroup T₀ K₀).neg_mem hy, ?_⟩
    rw [Matrix.mulVec_neg, h]
    rfl

private noncomputable def coordDiffCount {R : Type*} [CommRing R] (H₀ : AddSubgroup R) {r : ℕ}
    (y : Fin r → R) (χ : AddChar R ℂ) : ℕ :=
  let _ : DecidablePred (fun k : Fin r ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1) := Classical.decPred _
  (Finset.univ.filter fun k : Fin r ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1).card

private lemma coordDiffCount_one {R : Type*} [CommRing R] (H₀ : AddSubgroup R) {r : ℕ}
    (y : Fin r → R) : coordDiffCount H₀ y (1 : AddChar R ℂ) = 0 := by
  classical
  dsimp only [coordDiffCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  push Not
  intro h _
  rfl

private lemma prob_mulVec_mem_H0_le {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} {δ₀ : ℝ}
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    {r : ℕ} (y : Fin r → R) :
    (iidMatMeasure ξ r r).real { x | ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ } ≤
      (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ)) *
        ∑ χ ∈ perpChars H₀, (1 - δ₀) ^ coordDiffCount H₀ y χ) ^ r := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let eMat : (Fin r × Fin r → R) ≃ (Fin r → (Fin r → R)) := Equiv.curry (Fin r) (Fin r) R
  have hprod : (iidMatMeasure ξ r r).real { x | ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ } =
      ∏ _i : Fin r,
        (Measure.pi fun _ : Fin r ↦ ξ).real { m : Fin r → R | ∑ k, y k * m k ∈ H₀ } := by
    rw [measureReal_eq_sum_filter, Finset.sum_filter]
    have h1 : ∑ x : Fin r × Fin r → R,
          (if ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ then
            (iidMatMeasure ξ r r).real {x} else 0) =
        ∑ f : Fin r → (Fin r → R),
          ∏ i : Fin r, if ∑ k, y k * f i k ∈ H₀ then
            (Measure.pi fun _ ↦ ξ).real {f i} else 0 := by
      refine Fintype.sum_equiv eMat _ _ fun x ↦ ?_
      have hdot : ∀ i : Fin r, (matOfPair x *ᵥ y) i = ∑ k : Fin r, y k * eMat x i k := fun i ↦ by
        simp [Matrix.mulVec, dotProduct, matOfPair_apply, mul_comm, eMat]
      by_cases hx : ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀
      · have hpi : ∀ i : Fin r, ∑ k, y k * eMat x i k ∈ H₀ := fun i ↦ hdot i ▸ hx i
        rw [ite_eq_left hx, iidMatMeasure_def, measureReal_pi_singleton, Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [ite_eq_left (hpi i), measureReal_pi_singleton]; rfl
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        have hpi : ¬ ∑ k, y k * eMat x i k ∈ H₀ := fun h ↦ hi (hdot i ▸ h)
        rw [ite_eq_right hx]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hpi)).symm
    rw [h1, ← Fintype.prod_sum (fun (_ : Fin r) (m : Fin r → R) ↦
      if ∑ k, y k * m k ∈ H₀ then (Measure.pi fun _ ↦ ξ).real {m} else 0)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [measureReal_eq_sum_filter, Finset.sum_filter]
  have hsingle : (Measure.pi fun _ : Fin r ↦ ξ).real { m : Fin r → R | ∑ k, y k * m k ∈ H₀ } ≤
      ((Nat.card H₀ : ℝ) / (Nat.card R : ℝ)) *
        ∑ χ ∈ perpChars H₀, (1 - δ₀) ^ coordDiffCount H₀ y χ := by
    let μ := Measure.pi fun _ : Fin r ↦ ξ
    have hcard_perp : (perpChars H₀).card * Nat.card H₀ = Nat.card R :=
      card_perpChars_mul_card_eq H₀
    have hperp_ne : (perpChars H₀).card ≠ 0 := (Finset.card_pos.mpr ⟨1, one_mem_perpChars H₀⟩).ne'
    have hcoef : (((perpChars H₀).card : ℂ))⁻¹ =
        (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ) : ℝ) : ℂ) := by
      have hce : ((perpChars H₀).card : ℝ) * (Nat.card H₀ : ℝ) = (Nat.card R : ℝ) := by
        exact_mod_cast hcard_perp
      have hR_ne : (Nat.card R : ℝ) ≠ 0 :=
        (by exact_mod_cast Nat.card_pos (α := R) : (0 : ℝ) < _).ne'
      have hr : (((perpChars H₀).card : ℝ))⁻¹ = (Nat.card H₀ : ℝ) / (Nat.card R : ℝ) := by
        field_simp [hce.symm]; exact hce.symm
      rw [← hr]; simp
    have hind : ∀ m : Fin r → R,
        (if ∑ k, y k * m k ∈ H₀ then (1 : ℂ) else 0) =
          (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ) : ℝ) : ℂ) *
            ∑ χ ∈ perpChars H₀, (χ (∑ k, y k * m k) : ℂ) := fun m ↦ by
      rw [sum_perpChars_apply H₀ (∑ k, y k * m k), Set.indicator_apply, SetLike.mem_coe, ← hcoef]
      split_ifs
      · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hperp_ne)]
      · simp
    have hsum_c : (μ.real { m : Fin r → R | ∑ k, y k * m k ∈ H₀ } : ℂ) =
        (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ) : ℝ) : ℂ) *
          ∑ χ ∈ perpChars H₀, ∏ k : Fin r, ∫ a : R, (smulAddChar (y k) χ a : ℂ) ∂ξ := by
      have hchar_sum : ∀ (χ : AddChar R ℂ) (s : Finset (Fin r)) (f : Fin r → R),
          χ (∑ k ∈ s, f k) = ∏ k ∈ s, χ (f k) := by
        intro χ s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, χ.map_add_eq_mul, ih]
      calc (μ.real { m : Fin r → R | ∑ k, y k * m k ∈ H₀ } : ℂ)
          = ∑ m : Fin r → R, (μ.real {m} : ℂ) *
              (if ∑ k, y k * m k ∈ H₀ then (1 : ℂ) else 0) := by
            rw [measureReal_eq_sum_filter, Finset.sum_filter, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
        _ = (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ) : ℝ) : ℂ) *
              ∑ χ ∈ perpChars H₀, ∑ m : Fin r → R, (μ.real {m} : ℂ) *
                ∏ k : Fin r, (smulAddChar (y k) χ (m k) : ℂ) := by
            simp_rw [hind, mul_left_comm ((μ.real _ : ℂ)), ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hchar_sum χ Finset.univ (fun k ↦ y k * m k)]
            simp only [smulAddChar_apply]
        _ = (((Nat.card H₀ : ℝ) / (Nat.card R : ℝ) : ℝ) : ℂ) *
              ∑ χ ∈ perpChars H₀, ∏ k : Fin r, ∫ a : R, (smulAddChar (y k) χ a : ℂ) ∂ξ := by
            congr 1; refine Finset.sum_congr rfl fun χ _ ↦ ?_
            have h1 : ∀ k : Fin r,
                (∫ a : R, (smulAddChar (y k) χ a : ℂ) ∂ξ) =
                  ∑ a : R, (ξ.real {a} : ℂ) * (smulAddChar (y k) χ a : ℂ) := fun k ↦ by
              rw [integral_fintype Integrable.of_finite]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [Complex.real_smul]
            simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib,
              ← Complex.ofReal_prod, ← measureReal_pi_singleton]
            rfl
    have hnorm := congrArg norm hsum_c
    simp only [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.card H₀ : ℝ) / (Nat.card R : ℝ))] at hnorm
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_))
      (by positivity)
    rw [norm_prod]
    calc ∏ k : Fin r, ‖∫ a : R, (smulAddChar (y k) χ a : ℂ) ∂ξ‖
        ≤ ∏ k : Fin r, (if ∃ h ∈ H₀, χ (y k * h) ≠ 1 then 1 - δ₀ else 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          split_ifs with hne
          · exact hδ₀ (smulAddChar (y k) χ) (by simpa [smulAddChar_apply] using hne)
          · exact (norm_integral_le_integral_norm _).trans_eq (by simp)
      _ = (1 - δ₀) ^ coordDiffCount H₀ y χ := by
          let p : Fin r → Prop := fun k ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
          have ha : (∏ k ∈ Finset.univ.filter p,
              if ∃ h ∈ H₀, χ (y k * h) ≠ 1 then 1 - δ₀ else 1) =
              (1 - δ₀) ^ (Finset.univ.filter p).card := by
            rw [← Finset.prod_const]
            exact Finset.prod_congr rfl fun _ hk ↦ ite_eq_left_iff.mpr fun h ↦
              absurd (Finset.mem_filter.mp hk).2 h
          have hb : (∏ k ∈ Finset.univ.filter (fun k ↦ ¬ p k),
              if ∃ h ∈ H₀, χ (y k * h) ≠ 1 then 1 - δ₀ else 1) = 1 :=
            Finset.prod_eq_one fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_filter.mp hk).2
          rw [ha, hb, mul_one]
          congr 1
          dsimp only [coordDiffCount]
          exact congrArg Finset.card (by ext; simp [p])
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ measureReal_nonneg hsingle r

/-! ### 2. Ideal and non-ideal decomposition of hitH0Subgroup -/

private lemma sum_choose_mul_pow_le_rpow {r K_lim q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    (∑ s ∈ (Finset.range (r + 1)).filter (· ≤ K_lim), (r.choose s : ℝ) * (q : ℝ) ^ s) ≤
      ((q : ℝ) / x) ^ K_lim * (1 + x) ^ r := by
  have hqx1 : 1 ≤ (q : ℝ) / x := by
    rw [le_div_iff₀ hx0, one_mul]; exact hx1.trans (by exact_mod_cast hq)
  have h1 : ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ K_lim), (r.choose s : ℝ) * (q : ℝ) ^ s ≤
      ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ K_lim),
        ((q : ℝ) / x) ^ K_lim * ((r.choose s : ℝ) * x ^ s) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hpow := pow_le_pow_right₀ hqx1 (Finset.mem_filter.mp hs).2
    calc (r.choose s : ℝ) * (q : ℝ) ^ s
        = ((q : ℝ) / x) ^ s * ((r.choose s : ℝ) * x ^ s) := by rw [div_pow]; field_simp [hx0.ne']
      _ ≤ ((q : ℝ) / x) ^ K_lim * ((r.choose s : ℝ) * x ^ s) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  have h2 : ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ K_lim),
        ((q : ℝ) / x) ^ K_lim * ((r.choose s : ℝ) * x ^ s) ≤
      ((q : ℝ) / x) ^ K_lim * ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * x ^ s := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)
  have hbin : ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * x ^ s = (1 + x) ^ r := by
    rw [add_comm (1 : ℝ) x, add_pow]
    refine Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]
  exact h1.trans (h2.trans_eq (by rw [hbin]))

private lemma card_ideal_hitH0_le {R : Type*} [CommRing R] [Finite R] (H₀ : AddSubgroup R)
    {r : ℕ} (M : Matrix (Fin r) (Fin r) R) (L : AddSubgroup R)
    (hideal : ∀ a : R, ∀ z ∈ L, a * z ∈ L) (S : Finset (Fin r)) :
    (Nat.card { w : Fin r → H₀ | ∃ y : Fin r → R,
        (∀ k ∉ S, y k ∈ L) ∧ M *ᵥ y = fun k ↦ (w k : R) } : ℝ) ≤
      (Nat.card R : ℝ) ^ S.card * (Nat.card ((H₀ ⊓ L : AddSubgroup R)) : ℝ) ^ r := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let _ : Fintype ((H₀ ⊓ L : AddSubgroup R)) := Fintype.ofFinite _
  let W_set := { w : Fin r → H₀ | ∃ y : Fin r → R,
    (∀ k ∉ S, y k ∈ L) ∧ M *ᵥ y = fun k ↦ (w k : R) }
  let getY : W_set → (Fin r → R) := fun w ↦ Classical.choose w.2
  let getYS : W_set → (S → R) := fun w k ↦ getY w k.1
  let repW : ∀ yS : S → R, (∃ w' : W_set, getYS w' = yS) → W_set := fun _ h ↦ Classical.choose h
  let e_fin : W_set → (S → R) × (Fin r → (H₀ ⊓ L : AddSubgroup R)) := fun w ↦
    let yS := getYS w
    let hrep : ∃ w' : W_set, getYS w' = yS := ⟨w, rfl⟩
    let w' := repW yS hrep
    let d : Fin r → (H₀ ⊓ L : AddSubgroup R) := fun k ↦
      ⟨(w.1 k : R) - (w'.1 k : R), by
        have hy_spec := Classical.choose_spec w.2
        have hy'_spec := Classical.choose_spec w'.2
        have hw'_yS : getYS w' = yS := Classical.choose_spec hrep
        refine ⟨H₀.sub_mem (w.1 k).2 (w'.1 k).2, ?_⟩
        have hsub : (w.1 k : R) - (w'.1 k : R) = (M *ᵥ (getY w - getY w')) k := by
          rw [Matrix.mulVec_sub]; change _ = (M *ᵥ getY w) k - (M *ᵥ getY w') k
          rw [congrFun hy_spec.2 k, congrFun hy'_spec.2 k]
        rw [hsub, Matrix.mulVec, dotProduct]
        refine L.sum_mem fun j _ ↦ ?_
        by_cases hj : j ∈ S
        · have h0 : (getY w - getY w') j = 0 :=
            sub_eq_zero.mpr (congrFun hw'_yS ⟨j, hj⟩).symm
          rw [h0, mul_zero]; exact L.zero_mem
        · exact hideal (M k j) (getY w j - getY w' j)
            (L.sub_mem (hy_spec.1 j hj) (hy'_spec.1 j hj))⟩
    (yS, d)
  have he_inj : Function.Injective e_fin := fun w₁ w₂ heq ↦ by
    have hyS_eq : getYS w₁ = getYS w₂ := (Prod.ext_iff.mp heq).1
    have hw'_eq : repW (getYS w₁) ⟨w₁, rfl⟩ = repW (getYS w₂) ⟨w₂, rfl⟩ := by congr 1
    refine Subtype.ext (funext fun k ↦ Subtype.ext ?_)
    have hk' := congrFun (congrArg (fun d k ↦ ((d k : (H₀ ⊓ L : AddSubgroup R)) : R))
      (Prod.ext_iff.mp heq).2) k
    dsimp only [e_fin] at hk'; rw [hw'_eq] at hk'; exact sub_left_inj.mp hk'
  have hcard_prod : (Nat.card ((S → R) × (Fin r → (H₀ ⊓ L : AddSubgroup R))) : ℝ) =
      (Nat.card R : ℝ) ^ S.card * (Nat.card ((H₀ ⊓ L : AddSubgroup R)) : ℝ) ^ r := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := S),
      Fintype.card_coe, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
    push_cast; rfl
  exact (by exact_mod_cast Nat.card_le_card_of_injective e_fin he_inj :
    (Nat.card W_set : ℝ) ≤ _).trans_eq hcard_prod

private lemma sum_filter_card_pow_eq {r m : ℕ} (q : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun S ↦ S.card ≤ m),
        q ^ S.card) =
      ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ m), (r.choose s : ℝ) * q ^ s := by
  have hpart_set : (Finset.univ : Finset (Finset (Fin r))).filter (fun S ↦ S.card ≤ m) =
      ((Finset.range (r + 1)).filter (· ≤ m)).biUnion
        (fun s ↦ Finset.powersetCard s (Finset.univ : Finset (Fin r))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hSm ↦ ⟨S.card, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), hSm⟩,
        ⟨Finset.subset_univ S, rfl⟩⟩, fun ⟨_, ⟨_, hsm⟩, hs⟩ ↦ hs.2.symm ▸ hsm⟩
  rw [hpart_set, Finset.sum_biUnion (fun s _ t _ hst ↦ Finset.disjoint_left.mpr fun u hsu htu ↦
    hst ((Finset.mem_powersetCard.mp hsu).2.symm.trans (Finset.mem_powersetCard.mp htu).2))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma card_biUnion_set_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (⋃ i ∈ insert a t, f i) = f a ∪ (⋃ i ∈ t, f i) by ext x; simp [Finset.mem_insert],
      Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def smallSubsets (r sMax : ℕ) : Finset (Finset (Fin r)) :=
  (Finset.univ : Finset (Finset (Fin r))).filter fun S ↦ S.card ≤ sMax

private noncomputable def allPsiFinset {R : Type*} [AddCommGroup R] [Finite R]
    (H₀ : AddSubgroup R) : Finset (Finset (AddChar R ℂ)) :=
  (perpChars H₀).powerset.filter fun Ψ ↦ (1 : AddChar R ℂ) ∈ Ψ

private def isIdealPsi {R : Type*} [CommRing R]
    (Ψ : Finset (AddChar R ℂ)) : Prop :=
  Ψ ≠ {(1 : AddChar R ℂ)} ∧ ∀ a : R, ∀ z ∈ perpOfChars Ψ, a * z ∈ perpOfChars Ψ

private noncomputable def caseAPsiFinset {R : Type*} [CommRing R] [Finite R]
    (H₀ : AddSubgroup R) : Finset (Finset (AddChar R ℂ)) :=
  let _ : DecidablePred (isIdealPsi (R := R)) := Classical.decPred _
  (allPsiFinset H₀).filter isIdealPsi

private noncomputable def caseBPsiFinset {R : Type*} [CommRing R] [Finite R]
    (H₀ : AddSubgroup R) : Finset (Finset (AddChar R ℂ)) :=
  let _ : DecidablePred (isIdealPsi (R := R)) := Classical.decPred _
  (allPsiFinset H₀).filter fun Ψ ↦ ¬ isIdealPsi Ψ

private noncomputable def hitH0IdealCover {R : Type*} [CommRing R] [Finite R] (H₀ : AddSubgroup R)
    {r : ℕ} (sMax : ℕ) (M : Matrix (Fin r) (Fin r) R) : Set (Fin r → H₀) :=
  { w : Fin r → H₀ | ∃ Ψ ∈ caseAPsiFinset H₀, ∃ S ∈ smallSubsets r sMax, ∃ y : Fin r → R,
      (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) }

private noncomputable def yNonIdealFinset {R : Type*} [CommRing R] [Finite R]
    (H₀ K₀ : AddSubgroup R) (r sMax epsDen : ℕ) (Ψ : Finset (AddChar R ℂ)) :
    Finset (Fin r → R) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  exact Finset.univ.filter fun y : Fin r → R ↦
    (∃ S ∈ smallSubsets r sMax,
      ∀ k ∉ S, y k ∈ (K₀ ⊓ mulSubgroupH0 H₀ (perpOfChars Ψ) : AddSubgroup R)) ∧
    (∀ χ ∈ perpChars H₀, χ ∉ Ψ → r / epsDen ≤ coordDiffCount H₀ y χ)

private noncomputable def hitH0NonIdealSet {R : Type*} [CommRing R] [Finite R]
    (H₀ K₀ : AddSubgroup R) {r : ℕ} (sMax epsDen : ℕ) (M : Matrix (Fin r) (Fin r) R) :
    Set (Fin r → H₀) :=
  { w : Fin r → H₀ | ∃ Ψ ∈ caseBPsiFinset H₀, ∃ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
      M *ᵥ y = fun k ↦ (w k : R) }

private lemma card_allPsiFinset_le {R : Type*} [AddCommGroup R] [Finite R] (H₀ : AddSubgroup R) :
    ((allPsiFinset H₀).card : ℝ) ≤ (2 : ℝ) ^ Nat.card R := by
  have hperp_le : (perpChars H₀).card ≤ Nat.card R :=
    (Nat.le_mul_of_pos_right _ Nat.card_pos).trans_eq (card_perpChars_mul_card_eq H₀)
  have h1 : (allPsiFinset H₀).card ≤ (perpChars H₀).powerset.card :=
    Finset.card_filter_le _ _
  rw [Finset.card_powerset] at h1
  exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hperp_le)

private lemma choosePowBound_le {r E qR : ℕ} (hqR_pos : 1 ≤ qR)
    (hE_base : (40 * (qR : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E) :
    (∑ s ∈ (Finset.range (r + 1)).filter (· ≤ 2 * (r / E)), (r.choose s : ℝ) * (qR : ℝ) ^ s) ≤
      (6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r := by
  have hsum_le := sum_choose_mul_pow_le_rpow (r := r) (K_lim := 2 * (r / E)) hqR_pos
    (x := (1 / 40 : ℝ)) (by norm_num) (by norm_num)
  have hcoef_le : ((qR : ℝ) / (1 / 40 : ℝ)) ^ (2 * (r / E)) ≤ (6 / 5 : ℝ) ^ r := by
    rw [show (qR : ℝ) / (1 / 40 : ℝ) = 40 * (qR : ℝ) by ring]
    calc (40 * (qR : ℝ)) ^ (2 * (r / E))
        = ((40 * (qR : ℝ)) ^ 2) ^ (r / E) := pow_mul (40 * (qR : ℝ)) 2 (r / E)
      _ ≤ ((6 / 5 : ℝ) ^ E) ^ (r / E) := pow_le_pow_left₀ (by positivity) hE_base _
      _ = (6 / 5 : ℝ) ^ (E * (r / E)) := by rw [← pow_mul]
      _ ≤ (6 / 5 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le r E)
  rw [show (1 + (1 / 40 : ℝ)) ^ r = (41 / 40 : ℝ) ^ r by norm_num] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef_le (by positivity))

private lemma card_hitH0IdealCover_le {R : Type*} [CommRing R] [Nontrivial R] [Finite R]
    (H₀ : AddSubgroup R) (h1H₀ : (1 : R) ∈ H₀) {r E : ℕ}
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (M : Matrix (Fin r) (Fin r) R) :
    (Nat.card (hitH0IdealCover H₀ (2 * (r / E)) M) : ℝ) ≤
      (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := by
  classical
  let qR := Nat.card R
  let sMax := 2 * (r / E)
  let choosePowBound : ℝ :=
    ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ sMax), (r.choose s : ℝ) * (qR : ℝ) ^ s
  have hchoose_le : choosePowBound ≤ (6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r :=
    choosePowBound_le Nat.card_pos hE_base
  have hsub_u : hitH0IdealCover H₀ sMax M ⊆ ⋃ Ψ ∈ caseAPsiFinset H₀, ⋃ S ∈ smallSubsets r sMax,
      { w : Fin r → H₀ | ∃ y : Fin r → R,
        (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) } :=
    fun _ ⟨Ψ, hΨ, S, hS, y, hy, hMy⟩ ↦
      Set.mem_iUnion₂.mpr ⟨Ψ, hΨ, Set.mem_iUnion₂.mpr ⟨S, hS, y, hy, hMy⟩⟩
  have hncard : (Nat.card (hitH0IdealCover H₀ sMax M) : ℝ) ≤
      ∑ Ψ ∈ caseAPsiFinset H₀, ∑ S ∈ smallSubsets r sMax,
        (Nat.card { w : Fin r → H₀ | ∃ y : Fin r → R,
          (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) } : ℝ) := by
    have h1 : (hitH0IdealCover H₀ sMax M).ncard ≤
        ∑ Ψ ∈ caseAPsiFinset H₀, ∑ S ∈ smallSubsets r sMax,
        { w : Fin r → H₀ | ∃ y : Fin r → R,
          (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) }.ncard :=
      (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans
        ((card_biUnion_set_le _ _).trans (Finset.sum_le_sum fun Ψ _ ↦ card_biUnion_set_le _ _))
    simpa only [Nat.card_coe_set_eq] using
      (by exact_mod_cast h1 : ((hitH0IdealCover H₀ sMax M).ncard : ℝ) ≤ _)
  have hterm : ∀ Ψ ∈ caseAPsiFinset H₀, ∑ S ∈ smallSubsets r sMax,
        (Nat.card { w : Fin r → H₀ | ∃ y : Fin r → R,
          (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) } : ℝ) ≤
      choosePowBound * ((Nat.card H₀ : ℝ) / 2) ^ r := by
    intro Ψ hΨ
    have hΨ_data : isIdealPsi Ψ := (Finset.mem_filter.mp hΨ).2
    have hΨ1 : (1 : AddChar R ℂ) ∈ Ψ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hΨ).1).2
    have hL_ne : perpOfChars Ψ ≠ ⊤ := fun htop ↦ hΨ_data.1 <| by
      ext χ; simp only [Finset.mem_singleton]
      exact ⟨fun hχ ↦ by ext z; exact (mem_perpOfChars_iff.mp (htop ▸ trivial)) χ hχ,
        fun h ↦ h ▸ hΨ1⟩
    have hinf_real : (Nat.card ((H₀ ⊓ perpOfChars Ψ : AddSubgroup R)) : ℝ) ≤
        (Nat.card H₀ : ℝ) / 2 := by
      have h : (2 : ℝ) * (Nat.card ((H₀ ⊓ perpOfChars Ψ : AddSubgroup R)) : ℝ) ≤
          (Nat.card H₀ : ℝ) := by
        exact_mod_cast two_mul_card_inf_H0_le_of_ideal h1H₀ hL_ne hΨ_data.2
      linarith
    calc ∑ S ∈ smallSubsets r sMax, (Nat.card { w : Fin r → H₀ | ∃ y : Fin r → R,
            (∀ k ∉ S, y k ∈ perpOfChars Ψ) ∧ M *ᵥ y = fun k ↦ (w k : R) } : ℝ)
        ≤ ∑ S ∈ smallSubsets r sMax, (qR : ℝ) ^ S.card * ((Nat.card H₀ : ℝ) / 2) ^ r :=
          Finset.sum_le_sum fun S _ ↦
            (card_ideal_hitH0_le H₀ M (perpOfChars Ψ) hΨ_data.2 S).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hinf_real r)
                (by positivity))
      _ = choosePowBound * ((Nat.card H₀ : ℝ) / 2) ^ r := by
          rw [← Finset.sum_mul, smallSubsets, sum_filter_card_pow_eq]
  have hcaseA_card : ((caseAPsiFinset H₀).card : ℝ) ≤ (2 : ℝ) ^ qR :=
    (by exact_mod_cast Finset.card_filter_le (allPsiFinset H₀) _ :
      ((caseAPsiFinset H₀).card : ℝ) ≤ _).trans (card_allPsiFinset_le H₀)
  calc (Nat.card (hitH0IdealCover H₀ sMax M) : ℝ)
      ≤ ∑ _ ∈ caseAPsiFinset H₀, choosePowBound * ((Nat.card H₀ : ℝ) / 2) ^ r :=
        hncard.trans (Finset.sum_le_sum hterm)
    _ = ((caseAPsiFinset H₀).card : ℝ) * (choosePowBound * ((Nat.card H₀ : ℝ) / 2) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ qR * (((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) *
          ((Nat.card H₀ : ℝ) / 2) ^ r) :=
        mul_le_mul hcaseA_card (mul_le_mul_of_nonneg_right hchoose_le (by positivity))
          (by positivity) (by positivity)
    _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ (qR + 1) * (246 / 320 : ℝ) ^ r)) *
          ((4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
        have hpow : ((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) * ((Nat.card H₀ : ℝ) / 2) ^ r =
            (246 / 320 : ℝ) ^ r * ((4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
          have heq : (6 / 5 : ℝ) * (41 / 40 : ℝ) * (1 / 2 : ℝ) = (246 / 320 : ℝ) * (4 / 5 : ℝ) := by
            norm_num
          calc ((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) * ((Nat.card H₀ : ℝ) / 2) ^ r
              = ((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) *
                  ((1 / 2 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
                rw [show (Nat.card H₀ : ℝ) / 2 = (1 / 2 : ℝ) * (Nat.card H₀ : ℝ) by ring, mul_pow]
            _ = ((6 / 5 : ℝ) * (41 / 40 : ℝ) * (1 / 2 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r := by
                rw [← mul_assoc, ← mul_pow, ← mul_pow]
            _ = ((246 / 320 : ℝ) * (4 / 5 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r := by rw [heq]
            _ = (246 / 320 : ℝ) ^ r * ((4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
                rw [mul_pow, mul_assoc]
        rw [hpow, pow_succ]; ring
    _ ≤ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr_det (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r)
        linarith

private lemma card_hitH0NonIdealSet_le_sum {R : Type*} [CommRing R] [Finite R]
    (H₀ K₀ : AddSubgroup R) {r : ℕ} (sMax epsDen : ℕ) (M : Matrix (Fin r) (Fin r) R)
    [DecidablePred fun y : Fin r → R ↦ ∀ i : Fin r, (M *ᵥ y) i ∈ H₀] :
    (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen M) : ℝ) ≤
      ∑ Ψ ∈ caseBPsiFinset H₀, ∑ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
        if ∀ i : Fin r, (M *ᵥ y) i ∈ H₀ then (1 : ℝ) else 0 := by
  classical
  let yGood : Finset (AddChar R ℂ) → Finset (Fin r → R) := fun Ψ ↦
    (yNonIdealFinset H₀ K₀ r sMax epsDen Ψ).filter fun y ↦ ∀ i : Fin r, (M *ᵥ y) i ∈ H₀
  let wOfY : (Fin r → R) → (Fin r → H₀) := fun y k ↦
    if hk : (M *ᵥ y) k ∈ H₀ then ⟨(M *ᵥ y) k, hk⟩ else 0
  have hsub : hitH0NonIdealSet H₀ K₀ sMax epsDen M ⊆
      ⋃ Ψ ∈ caseBPsiFinset H₀, ↑((yGood Ψ).image wOfY) := by
    rintro w ⟨Ψ, hΨ, y, hy, hMy⟩
    have hmem : ∀ i : Fin r, (M *ᵥ y) i ∈ H₀ := fun i ↦ by rw [congrFun hMy i]; exact (w i).2
    have hy_good : y ∈ yGood Ψ := Finset.mem_filter.mpr ⟨hy, hmem⟩
    have hw_eq : wOfY y = w := funext fun k ↦ Subtype.ext (by
      dsimp only [wOfY]; rw [dite_eq_left (hmem k)]; exact congrFun hMy k)
    exact Set.mem_iUnion₂.mpr ⟨Ψ, hΨ, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy_good, hw_eq⟩)⟩
  have h1 : (hitH0NonIdealSet H₀ K₀ sMax epsDen M).ncard ≤
      ∑ Ψ ∈ caseBPsiFinset H₀, (↑((yGood Ψ).image wOfY) : Set (Fin r → H₀)).ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (card_biUnion_set_le _ _)
  have h2 : (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen M) : ℝ) ≤
      ∑ Ψ ∈ caseBPsiFinset H₀, ((yGood Ψ).card : ℝ) := by
    have hnat : (hitH0NonIdealSet H₀ K₀ sMax epsDen M).ncard ≤
        ∑ Ψ ∈ caseBPsiFinset H₀, (yGood Ψ).card := h1.trans (Finset.sum_le_sum fun Ψ _ ↦ by
      rw [Set.ncard_coe_finset]; exact Finset.card_image_le)
    simpa only [Nat.card_coe_set_eq] using
      (by exact_mod_cast hnat : ((hitH0NonIdealSet H₀ K₀ sMax epsDen M).ncard : ℝ) ≤ _)
  refine h2.trans_eq (Finset.sum_congr rfl fun Ψ _ ↦ ?_)
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

private lemma card_yNonIdealFinset_le {R : Type*} [CommRing R] [Finite R]
    (H₀ K₀ : AddSubgroup R) (r sMax epsDen : ℕ) (Ψ : Finset (AddChar R ℂ)) :
    ((yNonIdealFinset H₀ K₀ r sMax epsDen Ψ).card : ℝ) ≤
      (∑ s ∈ (Finset.range (r + 1)).filter (· ≤ sMax), (r.choose s : ℝ) * (Nat.card R : ℝ) ^ s) *
        (Nat.card ((K₀ ⊓ mulSubgroupH0 H₀ (perpOfChars Ψ) : AddSubgroup R)) : ℝ) ^ r := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let M_Ψ := mulSubgroupH0 H₀ (perpOfChars Ψ)
  have hsub_Y : (yNonIdealFinset H₀ K₀ r sMax epsDen Ψ : Set (Fin r → R)) ⊆
      ⋃ S ∈ smallSubsets r sMax,
        { y : Fin r → R | ∀ k ∉ S, y k ∈ (K₀ ⊓ M_Ψ : AddSubgroup R) } := fun y hy ↦ by
    obtain ⟨S, hS, hyS⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    exact Set.mem_iUnion₂.mpr ⟨S, hS, hyS⟩
  have hnc : ((yNonIdealFinset H₀ K₀ r sMax epsDen Ψ).card : ℝ) ≤ ∑ S ∈ smallSubsets r sMax,
      (Nat.card { y : Fin r → R | ∀ k ∉ S, y k ∈ (K₀ ⊓ M_Ψ : AddSubgroup R) } : ℝ) := by
    have h1 : (yNonIdealFinset H₀ K₀ r sMax epsDen Ψ : Set (Fin r → R)).ncard ≤
        ∑ S ∈ smallSubsets r sMax,
          { y : Fin r → R | ∀ k ∉ S, y k ∈ (K₀ ⊓ M_Ψ : AddSubgroup R) }.ncard :=
      (Set.ncard_le_ncard hsub_Y (Set.toFinite _)).trans (card_biUnion_set_le _ _)
    rw [← Set.ncard_coe_finset]
    exact_mod_cast h1.trans_eq (Finset.sum_congr rfl fun S _ ↦ (Nat.card_coe_set_eq _).symm)
  have hS_bound : ∀ S ∈ smallSubsets r sMax,
      (Nat.card { y : Fin r → R | ∀ k ∉ S, y k ∈ (K₀ ⊓ M_Ψ : AddSubgroup R) } : ℝ) ≤
        (Nat.card R : ℝ) ^ S.card * (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) ^ r := by
    intro S _
    let _ : Fintype ((K₀ ⊓ M_Ψ : AddSubgroup R)) := Fintype.ofFinite _
    let Tset := { y : Fin r → R | ∀ k ∉ S, y k ∈ (K₀ ⊓ M_Ψ : AddSubgroup R) }
    let f : Tset → (S → R) × (Fin r → (K₀ ⊓ M_Ψ : AddSubgroup R)) := fun y ↦
      (fun k ↦ y.1 k.1, fun k ↦ if hk : k ∈ S then 0 else ⟨y.1 k, y.2 k hk⟩)
    have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦
      Subtype.ext (funext fun k ↦ by
        by_cases hk : k ∈ S
        · exact congrFun (Prod.ext_iff.mp heq).1 ⟨k, hk⟩
        · have h2 := congrFun (Prod.ext_iff.mp heq).2 k
          have h2' : (⟨y₁.1 k, y₁.2 k hk⟩ : (K₀ ⊓ M_Ψ : AddSubgroup R)) =
              ⟨y₂.1 k, y₂.2 k hk⟩ := by simpa [f, hk] using h2
          exact congrArg Subtype.val h2')
    have h1 := Nat.card_le_card_of_injective f hf_inj
    have h2 : (Nat.card ((S → R) × (Fin r → (K₀ ⊓ M_Ψ : AddSubgroup R))) : ℝ) =
        (Nat.card R : ℝ) ^ S.card * (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) ^ r := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := S),
        Fintype.card_coe, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
      push_cast; rfl
    exact (by exact_mod_cast h1 : (Nat.card Tset : ℝ) ≤ _).trans_eq h2
  calc ((yNonIdealFinset H₀ K₀ r sMax epsDen Ψ).card : ℝ)
      ≤ ∑ S ∈ smallSubsets r sMax, (Nat.card R : ℝ) ^ S.card *
          (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) ^ r :=
        hnc.trans (Finset.sum_le_sum hS_bound)
    _ = _ := by rw [← Finset.sum_mul, smallSubsets, sum_filter_card_pow_eq]

private lemma expected_hitH0NonIdealSet_le {R : Type*} [CommRing R] [Nontrivial R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup))
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    (K₀ : AddSubgroup R) (hK₀_ne : K₀ ≠ ⊤)
    {r E : ℕ}
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20) :
    let sMax := 2 * (r / E)
    let epsDen := Nat.card R * E
    let choosePowBound : ℝ :=
      ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ sMax), (r.choose s : ℝ) * (Nat.card R : ℝ) ^ s
    (∑ x : Fin r × Fin r → R, (iidMatMeasure ξ r r).real {x} *
        (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)) ≤
      (2 : ℝ) ^ Nat.card R *
        (choosePowBound * ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
  classical
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let qR := Nat.card R
  let sMax := 2 * (r / E)
  let epsDen := qR * E
  let choosePowBound : ℝ :=
    ∑ s ∈ (Finset.range (r + 1)).filter (· ≤ sMax), (r.choose s : ℝ) * (qR : ℝ) ^ s
  have hqR_real_pos : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
  have hperp_le_qR : (perpChars H₀).card ≤ qR :=
    (Nat.le_mul_of_pos_right _ Nat.card_pos).trans_eq (card_perpChars_mul_card_eq H₀)
  calc ∑ x : Fin r × Fin r → R, (iidMatMeasure ξ r r).real {x} *
        (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)
      ≤ ∑ x : Fin r × Fin r → R, (iidMatMeasure ξ r r).real {x} *
          (∑ Ψ ∈ caseBPsiFinset H₀, ∑ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
            if ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (card_hitH0NonIdealSet_le_sum H₀ K₀ sMax epsDen _)
            measureReal_nonneg
    _ = ∑ Ψ ∈ caseBPsiFinset H₀, ∑ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
          (iidMatMeasure ξ r r).real { x | ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ } := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Ψ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [measureReal_eq_sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ ≤ ∑ Ψ ∈ caseBPsiFinset H₀,
          choosePowBound * ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r := by
        refine Finset.sum_le_sum fun Ψ hΨ ↦ ?_
        have hΨ_all := (Finset.mem_filter.mp hΨ).1
        have hΨ_notA : ¬ isIdealPsi Ψ := (Finset.mem_filter.mp hΨ).2
        have hΨ1 : (1 : AddChar R ℂ) ∈ Ψ := (Finset.mem_filter.mp hΨ_all).2
        let M_Ψ := mulSubgroupH0 H₀ (perpOfChars Ψ)
        have hcard_KM : (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) * (Ψ.card : ℝ) ≤
            (qR : ℝ) / 2 := by
          by_cases hΨ_sing : Ψ = {1}
          · have htop_card : Nat.card (⊤ : AddSubgroup R) = qR :=
              Nat.card_congr (AddSubgroup.topEquiv (G := R)).toEquiv
            have hle : 2 * Nat.card K₀ ≤ qR :=
              (two_mul_card_lt_le le_top hK₀_ne).trans_eq htop_card
            have hle' : (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) ≤ (Nat.card K₀ : ℝ) := by
              exact_mod_cast AddSubgroup.card_le_of_le inf_le_left
            have hcardK : (Nat.card K₀ : ℝ) ≤ (qR : ℝ) / 2 := by
              have h : (2 : ℝ) * (Nat.card K₀ : ℝ) ≤ (qR : ℝ) := by exact_mod_cast hle
              linarith
            rw [hΨ_sing, Finset.card_singleton, Nat.cast_one, mul_one]
            exact hle'.trans hcardK
          · have hnot_ideal : ¬ ∀ a : R, ∀ z ∈ perpOfChars Ψ, a * z ∈ perpOfChars Ψ :=
              fun hideal ↦ hΨ_notA ⟨hΨ_sing, hideal⟩
            have hKM_le : 2 * Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) * Ψ.card ≤ qR :=
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
                (AddSubgroup.card_le_of_le inf_le_right))).trans
                ((Nat.mul_le_mul_right _ (two_mul_card_mulSubgroupH0_le_of_not_ideal h1H₀ hSub
                  hnot_ideal)).trans (card_perpOfChars_mul_card_le Ψ))
            have hreal : (2 : ℝ) * (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) *
                (Ψ.card : ℝ) ≤ (qR : ℝ) := by exact_mod_cast hKM_le
            linarith
        have hy_prob : ∀ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
            (iidMatMeasure ξ r r).real { x | ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ } ≤
              (((Nat.card H₀ : ℝ) / (qR : ℝ)) * ((21 / 20 : ℝ) * (Ψ.card : ℝ))) ^ r := by
          intro y hy
          have hy_spec := (Finset.mem_filter.mp hy).2.2
          refine (prob_mulVec_mem_H0_le ξ hδ₀ y).trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) r)
          have hsum_chi : ∑ χ ∈ perpChars H₀, (1 - δ₀) ^ coordDiffCount H₀ y χ ≤
              (Ψ.card : ℝ) + (qR : ℝ) * (1 - δ₀) ^ (r / epsDen) := by
            rw [← Finset.sum_filter_add_sum_filter_not (perpChars H₀) (· ∈ Ψ)
              (fun χ ↦ (1 - δ₀) ^ coordDiffCount H₀ y χ)]
            have hA : ∑ χ ∈ (perpChars H₀).filter (· ∈ Ψ), (1 - δ₀) ^ coordDiffCount H₀ y χ ≤
                (Ψ.card : ℝ) := by
              refine (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (sub_nonneg.mpr hδ₀1.le)
                (sub_le_self _ hδ₀0.le)).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_card fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
            have hB : ∑ χ ∈ (perpChars H₀).filter (· ∉ Ψ), (1 - δ₀) ^ coordDiffCount H₀ y χ ≤
                (qR : ℝ) * (1 - δ₀) ^ (r / epsDen) := by
              refine (Finset.sum_le_sum fun χ hχ ↦ pow_le_pow_of_le_one
                (sub_nonneg.mpr hδ₀1.le) (sub_le_self _ hδ₀0.le)
                (hy_spec χ (Finset.mem_filter.mp hχ).1 (Finset.mem_filter.mp hχ).2)).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hδ₀1.le) _)
              exact_mod_cast (Finset.card_filter_le _ _).trans hperp_le_qR
            exact add_le_add hA hB
          have hPsi1 : (1 : ℝ) ≤ (Ψ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hΨ1⟩
          calc ∑ χ ∈ perpChars H₀, (1 - δ₀) ^ coordDiffCount H₀ y χ
              ≤ (Ψ.card : ℝ) + (1 / 20 : ℝ) := by linarith [hr_delta]
            _ ≤ (Ψ.card : ℝ) + (1 / 20 : ℝ) * (Ψ.card : ℝ) := by linarith
            _ = (21 / 20 : ℝ) * (Ψ.card : ℝ) := by ring
        calc ∑ y ∈ yNonIdealFinset H₀ K₀ r sMax epsDen Ψ,
              (iidMatMeasure ξ r r).real { x | ∀ i : Fin r, (matOfPair x *ᵥ y) i ∈ H₀ }
            ≤ ((yNonIdealFinset H₀ K₀ r sMax epsDen Ψ).card : ℝ) *
                (((Nat.card H₀ : ℝ) / (qR : ℝ)) * ((21 / 20 : ℝ) * (Ψ.card : ℝ))) ^ r :=
              (Finset.sum_le_sum hy_prob).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (choosePowBound * (Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) ^ r) *
                (((Nat.card H₀ : ℝ) / (qR : ℝ)) * ((21 / 20 : ℝ) * (Ψ.card : ℝ))) ^ r :=
              mul_le_mul_of_nonneg_right (card_yNonIdealFinset_le H₀ K₀ r sMax epsDen Ψ)
                (by positivity)
          _ = choosePowBound *
                (((Nat.card ((K₀ ⊓ M_Ψ : AddSubgroup R)) : ℝ) * (Ψ.card : ℝ) / (qR : ℝ)) *
                  (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r := by
              rw [mul_pow, mul_pow, mul_pow, div_pow]; ring
          _ ≤ choosePowBound * (((qR : ℝ) / 2 / (qR : ℝ)) * (21 / 20 : ℝ)) ^ r *
                (Nat.card H₀ : ℝ) ^ r := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (by positivity) (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hcard_KM hqR_real_pos.le) (by norm_num)) r)
                (by positivity)) (by positivity)
          _ = choosePowBound * ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r := by
              rw [show (qR : ℝ) / 2 / (qR : ℝ) = 1 / 2 by field_simp [hqR_real_pos.ne']]
    _ = ((caseBPsiFinset H₀).card : ℝ) *
          (choosePowBound * ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ qR * (choosePowBound * ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r *
          (Nat.card H₀ : ℝ) ^ r) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (by exact_mod_cast Finset.card_filter_le (allPsiFinset H₀) _ :
          ((caseBPsiFinset H₀).card : ℝ) ≤ ((allPsiFinset H₀).card : ℝ)).trans
          (card_allPsiFinset_le H₀)

/-- Markov cardinality bound for `(W(T₀, K₀) · M) ∩ H₀^r` over i.i.d. `r × r` matrices `M`. -/
theorem prob_hitH0Subgroup_gt_le {R : Type*} [CommRing R] [Nontrivial R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup))
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ (χ : AddChar R ℂ), (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ₀)
    (K₀ : AddSubgroup R) (hK₀_ne : K₀ ≠ ⊤)
    {r E : ℕ} (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (T₀ : Finset (Fin r)) (hT₀ : T₀.card ≤ r / E) :
    (iidMatMeasure ξ r r).real
        { x | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
          (Nat.card (hitH0Subgroup H₀ (matOfPair x) T₀ K₀) : ℝ) } ≤
      (2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let qR := Nat.card R
  have hH0_pos : (0 : ℝ) < (Nat.card H₀ : ℝ) := by exact_mod_cast Nat.card_pos (α := H₀)
  let epsDen : ℕ := qR * E
  let sMax : ℕ := 2 * (r / E)
  have heps_pos : 1 ≤ epsDen := Nat.mul_pos Nat.card_pos hE_pos
  have hr_div_eps_pos : 1 ≤ r / epsDen := Nat.div_pos hr_eps heps_pos
  have hperp_le_qR : (perpChars H₀).card ≤ qR :=
    (Nat.le_mul_of_pos_right _ Nat.card_pos).trans_eq (card_perpChars_mul_card_eq H₀)
  have hqR_div_le : qR * (r / epsDen) ≤ r / E := by
    rw [Nat.le_div_iff_mul_le hE_pos]
    calc qR * (r / (qR * E)) * E = (qR * E) * (r / (qR * E)) := by ring
      _ ≤ r := Nat.mul_div_le r (qR * E)
  let psiFun : (Fin r → R) → Finset (AddChar R ℂ) := fun y ↦
    (perpChars H₀).filter fun χ ↦ coordDiffCount H₀ y χ < r / epsDen
  let S_y : (Fin r → R) → Finset (Fin r) := fun y ↦
    T₀ ∪ (psiFun y).biUnion fun χ ↦ Finset.univ.filter fun k : Fin r ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1
  have hS_y_card : ∀ y, (S_y y).card ≤ sMax := fun y ↦ by
    have h1 := Finset.card_union_le T₀
      ((psiFun y).biUnion fun χ ↦ Finset.univ.filter fun k : Fin r ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1)
    have h2 : ((psiFun y).biUnion fun χ ↦
          Finset.univ.filter fun k : Fin r ↦ ∃ h ∈ H₀, χ (y k * h) ≠ 1).card ≤
        ∑ χ ∈ psiFun y, coordDiffCount H₀ y χ :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun χ _ ↦ by
        dsimp only [coordDiffCount]; exact le_of_eq (congrArg Finset.card (by ext; simp)))
    have h3 : ∑ χ ∈ psiFun y, coordDiffCount H₀ y χ ≤ (psiFun y).card * (r / epsDen) :=
      (Finset.sum_le_sum fun χ hχ ↦ (Finset.mem_filter.mp hχ).2.le).trans_eq (by simp)
    have h4 : (psiFun y).card * (r / epsDen) ≤ qR * (r / epsDen) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hperp_le_qR)
    calc (S_y y).card
        ≤ r / E + qR * (r / epsDen) := h1.trans (Nat.add_le_add hT₀ (h2.trans (h3.trans h4)))
      _ ≤ r / E + r / E := Nat.add_le_add_left hqR_div_le _
      _ = sMax := by dsimp only [sMax]; ring
  have hS_y_mem : ∀ y, y ∈ sparseVecSubgroup T₀ K₀ → ∀ k ∉ S_y y,
      y k ∈ (K₀ ⊓ mulSubgroupH0 H₀ (perpOfChars (psiFun y)) : AddSubgroup R) := fun y hy k hk ↦
    ⟨hy k (fun h ↦ hk (Finset.mem_union_left _ h)),
      mem_mulSubgroupH0_iff.mpr fun h hh ↦ mem_perpOfChars_iff.mpr fun χ hχ ↦ by
        by_contra hne
        exact hk (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨χ, hχ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hne⟩⟩))⟩
  have hW_cover : ∀ x : Fin r × Fin r → R,
      (hitH0Subgroup H₀ (matOfPair x) T₀ K₀ : Set (Fin r → H₀)) ⊆
        hitH0IdealCover H₀ sMax (matOfPair x) ∪
          hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x) := by
    intro x w ⟨y, hy, hMy⟩
    have hΨ_mem : psiFun y ∈ allPsiFinset H₀ := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
       Finset.mem_filter.mpr
         ⟨one_mem_perpChars H₀, by rw [coordDiffCount_one]; exact hr_div_eps_pos⟩⟩
    have hS_mem : S_y y ∈ smallSubsets r sMax :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_y_card y⟩
    by_cases hA : isIdealPsi (psiFun y)
    · exact Or.inl ⟨psiFun y, Finset.mem_filter.mpr ⟨hΨ_mem, hA⟩, S_y y, hS_mem, y,
        fun k hk ↦ mulSubgroupH0_le h1H₀ (hS_y_mem y hy k hk).2, hMy⟩
    · refine Or.inr ⟨psiFun y, Finset.mem_filter.mpr ⟨hΨ_mem, hA⟩, y, ?_, hMy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨S_y y, hS_mem, hS_y_mem y hy⟩, fun χ hχ hχnot ↦ not_lt.mp fun hlt ↦
          hχnot (Finset.mem_filter.mpr ⟨hχ, hlt⟩)⟩
  have hsub_event :
      { x : Fin r × Fin r → R | (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
        (Nat.card (hitH0Subgroup H₀ (matOfPair x) T₀ K₀) : ℝ) } ⊆
      { x : Fin r × Fin r → R | (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
        (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ) } := fun x hx ↦ by
    change (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
      (Nat.card (hitH0Subgroup H₀ (matOfPair x) T₀ K₀) : ℝ) at hx
    change (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
      (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)
    have h2 := (Set.ncard_le_ncard (hW_cover x) (Set.toFinite _)).trans
      (Set.ncard_union_le (hitH0IdealCover H₀ sMax (matOfPair x))
        (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)))
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h2
    have hhit : (hitH0Subgroup H₀ (matOfPair x) T₀ K₀ : Set (Fin r → H₀)).ncard =
        Nat.card (hitH0Subgroup H₀ (matOfPair x) T₀ K₀) :=
      (Nat.card_coe_set_eq (hitH0Subgroup H₀ (matOfPair x) T₀ K₀ : Set (Fin r → H₀))).symm
    have hcard_split : (Nat.card (hitH0Subgroup H₀ (matOfPair x) T₀ K₀) : ℝ) ≤
        (Nat.card (hitH0IdealCover H₀ sMax (matOfPair x)) : ℝ) +
          (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ) := by
      exact_mod_cast hhit ▸ h2
    linarith [card_hitH0IdealCover_le H₀ h1H₀ hE_base hr_det (matOfPair x)]
  have hmarkov : (iidMatMeasure ξ r r).real
        { x : Fin r × Fin r → R | (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r <
          (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ) } ≤
      ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r)⁻¹ *
        ∑ x : Fin r × Fin r → R, (iidMatMeasure ξ r r).real {x} *
          (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ) := by
    let T_r : ℝ := (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r
    have hT_pos : 0 < T_r := by positivity
    rw [measureReal_eq_sum_filter, Finset.sum_filter]
    have hle1 : ∑ x : Fin r × Fin r → R,
          (if T_r < (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)
            then (iidMatMeasure ξ r r).real {x} else 0) ≤
        ∑ x : Fin r × Fin r → R,
          (iidMatMeasure ξ r r).real {x} *
            (T_r⁻¹ * (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hx
      · simpa using mul_le_mul_of_nonneg_left ((one_le_div hT_pos).mpr hx.le |>.trans_eq
          (div_eq_inv_mul _ _)) measureReal_nonneg
      · exact mul_nonneg measureReal_nonneg (mul_nonneg (inv_nonneg.mpr hT_pos.le)
          (Nat.cast_nonneg _))
    refine hle1.trans_eq ?_
    calc ∑ x : Fin r × Fin r → R,
          (iidMatMeasure ξ r r).real {x} *
            (T_r⁻¹ * (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ))
        = ∑ x : Fin r × Fin r → R,
            T_r⁻¹ * ((iidMatMeasure ξ r r).real {x} *
              (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = T_r⁻¹ * ∑ x : Fin r × Fin r → R,
            (iidMatMeasure ξ r r).real {x} *
              (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ) := by
          rw [← Finset.mul_sum]
  have hEWB := expected_hitH0NonIdealSet_le ξ h1H₀ hSub hδ₀0 hδ₀1 hδ₀ K₀ hK₀_ne hr_delta
  have hchoose := choosePowBound_le (r := r) Nat.card_pos hE_base
  refine (measureReal_mono hsub_event (measure_ne_top _ _)).trans (hmarkov.trans ?_)
  calc ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r)⁻¹ *
        ∑ x : Fin r × Fin r → R, (iidMatMeasure ξ r r).real {x} *
          (Nat.card (hitH0NonIdealSet H₀ K₀ sMax epsDen (matOfPair x)) : ℝ)
      ≤ ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r)⁻¹ *
          ((2 : ℝ) ^ qR *
            ((∑ s ∈ (Finset.range (r + 1)).filter (· ≤ sMax),
                (r.choose s : ℝ) * (qR : ℝ) ^ s) *
              ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left hEWB (by positivity)
    _ ≤ ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r)⁻¹ *
          ((2 : ℝ) ^ qR * (((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) *
            ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r * (Nat.card H₀ : ℝ) ^ r)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity))
            (by positivity)) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (qR + 1) * (5166 / 6400 : ℝ) ^ r := by
        have hH0r_ne : (Nat.card H₀ : ℝ) ^ r ≠ 0 := (pow_pos hH0_pos r).ne'
        have h45_ne : (4 / 5 : ℝ) ^ r ≠ 0 := (pow_pos (by norm_num) r).ne'
        have hpow_eq : ((6 / 5 : ℝ) ^ r * (41 / 40 : ℝ) ^ r) *
              ((1 / 2 : ℝ) * (21 / 20 : ℝ)) ^ r =
            (5166 / 6400 : ℝ) ^ r * (4 / 5 : ℝ) ^ r := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; norm_num
        rw [hpow_eq, pow_succ, mul_inv, mul_inv, show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
        calc (2 * ((4 / 5 : ℝ) ^ r)⁻¹ * ((Nat.card H₀ : ℝ) ^ r)⁻¹) *
              ((2 : ℝ) ^ qR * ((5166 / 6400 : ℝ) ^ r * (4 / 5 : ℝ) ^ r * (Nat.card H₀ : ℝ) ^ r))
            = (2 : ℝ) ^ qR * 2 * (5166 / 6400 : ℝ) ^ r *
                (((4 / 5 : ℝ) ^ r)⁻¹ * (4 / 5 : ℝ) ^ r) *
                (((Nat.card H₀ : ℝ) ^ r)⁻¹ * (Nat.card H₀ : ℝ) ^ r) := by ring
          _ = (2 : ℝ) ^ qR * 2 * (5166 / 6400 : ℝ) ^ r := by
              rw [inv_mul_cancel₀ h45_ne, inv_mul_cancel₀ hH0r_ne, mul_one, mul_one]

end MatrixSubgroupMarkov

end Papers.arxiv_2609_10894
