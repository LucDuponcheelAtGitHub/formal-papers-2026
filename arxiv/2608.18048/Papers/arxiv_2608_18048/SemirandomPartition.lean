module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_18048.KikuchiMatrices
public import Papers.arxiv_2608_18048.XORInstances

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Greedy Hypergraph Peeling and Odd-$k$ Induced $2$-XOR Constructions

Helper module for `SemirandomRefutation` (Theorem 4.2): greedy family peeling
(`exists_peel_family`) and the three injective, double-edge-free odd-$k$ induced $2$-XOR
constructions (`oddLeftInducedTwoXOR`, `oddRightInducedTwoXOR`, `oddPairInducedTwoXOR`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory Cslib.BitString
open scoped BigOperators ENNReal NNReal

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Elementary Helpers & Restriction of `IsSemirandomKXOR` -/

lemma isSemirandomKXOR_subset {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {n k : ℕ} {H H' : Finset (Fin k → Fin n)} (hsub : H' ⊆ H)
    {b : Ω → (Fin k → Fin n) → ℝ} (hSR : IsSemirandomKXOR P_meas H b) :
    IsSemirandomKXOR P_meas H' b := by
  obtain ⟨hP, hind, hlaw⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hP
  let f : ↥H' → ↥H := fun u ↦ ⟨u.1, hsub u.2⟩
  have hfinj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  exact (isSemirandomKXOR_def P_meas H' b).mpr ⟨hP, hind.precomp hfinj, fun U hU ↦ hlaw U (hsub hU)⟩

lemma half_le_log_two_sr : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (Real.exp (1 / 2) : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

lemma abs_pseudoExpect_xorPoly_le_card {n k R : ℕ} {H : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist R D) (hR : k ≤ R) :
    |pseudoExpect D (xorPoly H b)| ≤ (H.card : ℝ) := by
  have hpe : pseudoExpect D (xorPoly H b) =
      ∑ U ∈ H, b U * pseudoExpect D (tupleMonomial U) := by
    rw [show xorPoly H b = fun x ↦ ∑ U ∈ H, b U * tupleMonomial U x from
      funext fun x ↦ xorPoly_def H b x, pseudoExpect_sum]
    exact Finset.sum_congr rfl fun U _ ↦ pseudoExpect_smul D (b U) (tupleMonomial U)
  rw [hpe]
  calc |∑ U ∈ H, b U * pseudoExpect D (tupleMonomial U)|
      ≤ ∑ U ∈ H, |b U * pseudoExpect D (tupleMonomial U)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ H, (1 : ℝ) := by
        refine Finset.sum_le_sum fun U hU ↦ ?_
        rw [abs_mul]
        have hchi : |pseudoExpect D (tupleMonomial U)| ≤ 1 := by
          rw [show tupleMonomial U = chi ℝ (tupleParitySet U) from funext (tupleMonomial_eq_chi U)]
          exact hD.abs_pseudoExpect_chi_le_one ((card_tupleParitySet_le U).trans hR)
        nlinarith [hb U hU, abs_nonneg (b U), abs_nonneg (pseudoExpect D (tupleMonomial U))]
    _ = (H.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

lemma exp_bound_of_hlog {n k : ℕ} {δ : ℝ} (hn2 : 2 ≤ n) (hk2 : 2 ≤ k) (hδ0 : 0 < δ)
    (hlog : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18)) :
    (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 288) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_sr.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hnd18 : (2048 : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
    have hk2' : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
    have hl3 : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hlog_ge 3; linarith
    have : (16384 : ℝ) * 16 * (1 / 8 : ℝ) ≤ 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
      nlinarith
    linarith
  have hpow6 : ((n : ℝ) ^ (δ / 18)) ^ 6 ≤ (n : ℝ) ^ ((35 / 72 : ℝ) * δ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 18)) 6, ← Real.rpow_mul hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤
      n)) (by norm_num; linarith)
  have hbig : ((k : ℝ) + 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 288 := by
    have h1 : ((n : ℝ) ^ (δ / 18)) ^ 6 = ((n : ℝ) ^ (δ / 18)) ^ 5 * (n : ℝ) ^ (δ / 18) := by ring
    have h5 : (2048 : ℝ) ^ 5 ≤ ((n : ℝ) ^ (δ / 18)) ^ 5 := pow_le_pow_left₀ (by norm_num) hnd18 5
    have hkl : ((k : ℝ) + 1) * Real.log (n : ℝ) ≤ 6 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 2; linarith
      have hk3 : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 4 := by
        have hk2' : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hk4' : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
        nlinarith
      have hmul := mul_le_mul hk3 hsq (by positivity) (by positivity)
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      nlinarith [mul_le_mul_of_nonneg_right hmul hlog_pos.le]
    have hprod : 288 * (((k : ℝ) + 1) * Real.log (n : ℝ)) ≤ ((n : ℝ) ^ (δ / 18)) ^ 6 := by
      rw [h1]
      calc 288 * (((k : ℝ) + 1) * Real.log (n : ℝ))
          ≤ 288 * (6 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) := by linarith
        _ ≤ (2048 : ℝ) ^ 5 * (16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) := by
            nlinarith [mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ k) 4)
              (pow_nonneg (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ)) 3)]
        _ ≤ ((n : ℝ) ^ (δ / 18)) ^ 5 * (n : ℝ) ^ (δ / 18) :=
            mul_le_mul h5 hlog (by positivity) (by positivity)
    linarith
  have hexp : Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 288) ≤
      (n : ℝ) ^ (-(k : ℝ) - 1) := by
    conv_rhs => rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have : Real.log (n : ℝ) * (-(k : ℝ) - 1) = -(((k : ℝ) + 1) * Real.log (n : ℝ)) := by ring
    rw [this]; linarith
  calc (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 288)
      ≤ (n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (n : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]; congr 1; ring
    _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-! ### 2. Greedy Peeling and Odd-$k$ Induced $2$-XOR Constructions -/

lemma exists_peel_family {α β : Type*} [DecidableEq α]
    (inc : β → α → Prop) [∀ b a, Decidable (inc b a)] (τ : ℝ) (hτ : 0 < τ)
    (H : Finset α) (keys : Finset β) :
    ∃ (H_peel H_rem : Finset α) (picked : Finset β),
      H_peel ∪ H_rem = H ∧ Disjoint H_peel H_rem ∧ picked ⊆ keys ∧
      (picked.card : ℝ) * τ ≤ (H_peel.card : ℝ) ∧
      (∀ a ∈ H_peel, ∃ b ∈ picked, inc b a) ∧
      (∀ b ∈ keys, ((H_rem.filter fun a ↦ inc b a).card : ℝ) ≤ τ) := by
  classical
  suffices ∀ m (H : Finset α), H.card ≤ m →
      ∃ (H_peel H_rem : Finset α) (picked : Finset β),
        H_peel ∪ H_rem = H ∧ Disjoint H_peel H_rem ∧ picked ⊆ keys ∧
        (picked.card : ℝ) * τ ≤ (H_peel.card : ℝ) ∧
        (∀ a ∈ H_peel, ∃ b ∈ picked, inc b a) ∧
        (∀ b ∈ keys, ((H_rem.filter fun a ↦ inc b a).card : ℝ) ≤ τ) from
    this H.card H le_rfl
  intro m
  induction m with
  | zero =>
    intro H hH
    have h0 : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hH)
    subst h0
    refine ⟨∅, ∅, ∅, by simp, by simp, Finset.empty_subset _, by simp, by simp, ?_⟩
    intro b _; simp only [filter_empty, card_empty, CharP.cast_eq_zero]; exact hτ.le
  | succ m ih =>
    intro H hH
    by_cases hex : ∃ b ∈ keys, τ < ((H.filter fun a ↦ inc b a).card : ℝ)
    · obtain ⟨b₀, hb₀_mem, hb₀_gt⟩ := hex
      let S := H.filter fun a ↦ inc b₀ a
      have hS_sub : S ⊆ H := Finset.filter_subset _ H
      have hS_pos : 0 < S.card := by
        have : (0 : ℝ) < (S.card : ℝ) := lt_trans hτ hb₀_gt
        exact_mod_cast this
      have hsub_lt : (H \ S).card ≤ m := by
        have h1 : (H \ S).card + S.card = H.card := Finset.card_sdiff_add_card_eq_card hS_sub
        omega
      obtain ⟨Hp, Hr, pk, hunion, hdisj, hpk_sub, hcard, hcov, hrem⟩ := ih (H \ S) hsub_lt
      have hdisj_SHp : Disjoint S Hp := by
        refine Finset.disjoint_left.mpr fun a haS haHp ↦ ?_
        have ha_rem : a ∈ H \ S := hunion ▸ Finset.mem_union_left Hr haHp
        exact (Finset.mem_sdiff.mp ha_rem).2 haS
      have hdisj_SHr : Disjoint S Hr := by
        refine Finset.disjoint_left.mpr fun a haS haHr ↦ ?_
        have ha_rem : a ∈ H \ S := hunion ▸ Finset.mem_union_right Hp haHr
        exact (Finset.mem_sdiff.mp ha_rem).2 haS
      refine ⟨S ∪ Hp, Hr, insert b₀ pk, ?_, ?_, ?_, ?_, ?_, hrem⟩
      · rw [Finset.union_assoc, hunion, Finset.union_sdiff_of_subset hS_sub]
      · exact Finset.disjoint_union_left.mpr ⟨hdisj_SHr, hdisj⟩
      · exact Finset.insert_subset hb₀_mem hpk_sub
      · have hpk_le : ((insert b₀ pk).card : ℝ) ≤ (pk.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le b₀ pk
        have hcard_union : ((S ∪ Hp).card : ℝ) = (S.card : ℝ) + (Hp.card : ℝ) := by
          exact_mod_cast Finset.card_union_of_disjoint hdisj_SHp
        rw [hcard_union]
        nlinarith [mul_le_mul_of_nonneg_right hpk_le hτ.le]
      · intro a ha
        rcases Finset.mem_union.mp ha with haS | haHp
        · exact ⟨b₀, Finset.mem_insert_self b₀ pk, (Finset.mem_filter.mp haS).2⟩
        · obtain ⟨b, hb, hinc⟩ := hcov a haHp
          exact ⟨b, Finset.mem_insert_of_mem hb, hinc⟩
    · push Not at hex
      exact ⟨∅, H, ∅, by simp, by simp, Finset.empty_subset _, by simp, by simp, hex⟩

/-- Embedding of an odd-$k$ tuple `U = (S, T, i)` into a pair of variable lists `(S ++ [i], T)`
for the left-plus-last induced $2$-XOR instance. -/
def oddLeftPairEmb {n k : ℕ} (hk : Odd k) :
    (Fin k → Fin n) ↪ List (Fin n) × List (Fin n) where
  toFun U :=
    let p := (joinOddTupleEquiv hk).symm U
    (List.ofFn p.1 ++ [p.2.2], List.ofFn p.2.1)
  inj' U₁ U₂ h := by
    have hfst : List.ofFn ((joinOddTupleEquiv hk).symm U₁).1 ++
          [((joinOddTupleEquiv hk).symm U₁).2.2] =
        List.ofFn ((joinOddTupleEquiv hk).symm U₂).1 ++
          [((joinOddTupleEquiv hk).symm U₂).2.2] :=
      congrArg Prod.fst h
    have hsnd : List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1 =
        List.ofFn ((joinOddTupleEquiv hk).symm U₂).2.1 :=
      congrArg Prod.snd h
    have hlen : (List.ofFn ((joinOddTupleEquiv hk).symm U₁).1).length =
        (List.ofFn ((joinOddTupleEquiv hk).symm U₂).1).length := by simp
    have hS : ((joinOddTupleEquiv hk).symm U₁).1 = ((joinOddTupleEquiv hk).symm U₂).1 :=
      List.ofFn_injective (List.append_inj_left hfst hlen)
    have hi : ((joinOddTupleEquiv hk).symm U₁).2.2 = ((joinOddTupleEquiv hk).symm U₂).2.2 := by
      simpa using List.append_inj_right hfst hlen
    have hT : ((joinOddTupleEquiv hk).symm U₁).2.1 = ((joinOddTupleEquiv hk).symm U₂).2.1 :=
      List.ofFn_injective hsnd
    exact (joinOddTupleEquiv hk).symm.injective (Prod.ext hS (Prod.ext hT hi))

/-- Embedding of an odd-$k$ tuple `U = (S, T, i)` into a pair of variable lists `(T ++ [i], S)`
for the right-plus-last induced $2$-XOR instance. -/
def oddRightPairEmb {n k : ℕ} (hk : Odd k) :
    (Fin k → Fin n) ↪ List (Fin n) × List (Fin n) where
  toFun U :=
    let p := (joinOddTupleEquiv hk).symm U
    (List.ofFn p.2.1 ++ [p.2.2], List.ofFn p.1)
  inj' U₁ U₂ h := by
    have hfst : List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1 ++
          [((joinOddTupleEquiv hk).symm U₁).2.2] =
        List.ofFn ((joinOddTupleEquiv hk).symm U₂).2.1 ++
          [((joinOddTupleEquiv hk).symm U₂).2.2] :=
      congrArg Prod.fst h
    have hsnd : List.ofFn ((joinOddTupleEquiv hk).symm U₁).1 =
        List.ofFn ((joinOddTupleEquiv hk).symm U₂).1 :=
      congrArg Prod.snd h
    have hlen : (List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1).length =
        (List.ofFn ((joinOddTupleEquiv hk).symm U₂).2.1).length := by simp
    have hT : ((joinOddTupleEquiv hk).symm U₁).2.1 = ((joinOddTupleEquiv hk).symm U₂).2.1 :=
      List.ofFn_injective (List.append_inj_left hfst hlen)
    have hi : ((joinOddTupleEquiv hk).symm U₁).2.2 = ((joinOddTupleEquiv hk).symm U₂).2.2 := by
      simpa using List.append_inj_right hfst hlen
    have hS : ((joinOddTupleEquiv hk).symm U₁).1 = ((joinOddTupleEquiv hk).symm U₂).1 :=
      List.ofFn_injective hsnd
    exact (joinOddTupleEquiv hk).symm.injective (Prod.ext hS (Prod.ext hT hi))

/-- Embedding of an odd-$k$ tuple `U = (S, T, i)` into a pair of variable lists `(S ++ T, [i])`
for the combined-pair induced $2$-XOR instance. -/
def oddPairEmb {n k : ℕ} (hk : Odd k) :
    (Fin k → Fin n) ↪ List (Fin n) × List (Fin n) where
  toFun U :=
    let p := (joinOddTupleEquiv hk).symm U
    (List.ofFn p.1 ++ List.ofFn p.2.1, [p.2.2])
  inj' U₁ U₂ h := by
    have hfst : List.ofFn ((joinOddTupleEquiv hk).symm U₁).1 ++
          List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1 =
        List.ofFn ((joinOddTupleEquiv hk).symm U₂).1 ++
          List.ofFn ((joinOddTupleEquiv hk).symm U₂).2.1 :=
      congrArg Prod.fst h
    have hsnd : [((joinOddTupleEquiv hk).symm U₁).2.2] =
        [((joinOddTupleEquiv hk).symm U₂).2.2] :=
      congrArg Prod.snd h
    have hlen : (List.ofFn ((joinOddTupleEquiv hk).symm U₁).1).length =
        (List.ofFn ((joinOddTupleEquiv hk).symm U₂).1).length := by simp
    have hS : ((joinOddTupleEquiv hk).symm U₁).1 = ((joinOddTupleEquiv hk).symm U₂).1 :=
      List.ofFn_injective (List.append_inj_left hfst hlen)
    have hT : ((joinOddTupleEquiv hk).symm U₁).2.1 = ((joinOddTupleEquiv hk).symm U₂).2.1 :=
      List.ofFn_injective (List.append_inj_right hfst hlen)
    have hi : ((joinOddTupleEquiv hk).symm U₁).2.2 = ((joinOddTupleEquiv hk).symm U₂).2.2 := by
      simpa using hsnd
    exact (joinOddTupleEquiv hk).symm.injective (Prod.ext hS (Prod.ext hT hi))

/-- Induced $2$-XOR instance on an odd-$k$ clause set `H` obtained by pairing `(S, i)` against `T`,
using `picked` to bound the number of active `(S, i)` super-variables. -/
def oddLeftInducedTwoXOR {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H, (((joinOddTupleEquiv hk).symm U).1,
      ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    InducedTwoXOR H where
  vars := (picked.image fun p ↦ List.ofFn p.1 ++ [p.2]) ∪
    (Finset.univ.image fun T : Fin ((k - 1) / 2) → Fin n ↦ List.ofFn T)
  vars_length_le L hL := by
    rcases Finset.mem_union.mp hL with h1 | h2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
      simp; omega
    · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      simp; omega
  pairs := H.map (oddLeftPairEmb hk)
  pairs_mem_vars p hp := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hp
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hcov U hU, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  equiv :=
    (Equiv.ofBijective
      (fun u : ↥H ↦ (⟨oddLeftPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩ :
        ↥(H.map (oddLeftPairEmb hk))))
      ⟨fun _ _ h ↦ Subtype.ext ((oddLeftPairEmb hk).injective (congrArg Subtype.val h)),
       fun p ↦ by
         obtain ⟨U, hU, hp⟩ := Finset.mem_map.mp p.2
         exact ⟨⟨U, hU⟩, Subtype.ext hp⟩⟩).symm
  perm_ofFn p := by
    let g : ↥H → ↥(H.map (oddLeftPairEmb hk)) :=
      fun u ↦ ⟨oddLeftPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩
    have hbij : Function.Bijective g :=
      ⟨fun _ _ h ↦ Subtype.ext ((oddLeftPairEmb hk).injective (congrArg Subtype.val h)),
       fun q ↦ by obtain ⟨U, hU, hq⟩ := Finset.mem_map.mp q.2; exact ⟨⟨U, hU⟩, Subtype.ext hq⟩⟩
    let u := (Equiv.ofBijective g hbij).symm p
    have hp_eq : p.1 = oddLeftPairEmb hk u.1 :=
      congrArg Subtype.val ((Equiv.ofBijective g hbij).apply_symm_apply p).symm
    have hu_eq : joinOddTuple ((joinOddTupleEquiv hk).symm u.1).1
        ((joinOddTupleEquiv hk).symm u.1).2.1
        ((joinOddTupleEquiv hk).symm u.1).2.2 = u.1 := by
      rw [← joinOddTupleEquiv_apply hk]; exact (joinOddTupleEquiv hk).apply_symm_apply u.1
    rw [hp_eq]
    change List.Perm ((List.ofFn ((joinOddTupleEquiv hk).symm u.1).1 ++
        [((joinOddTupleEquiv hk).symm u.1).2.2]) ++
        List.ofFn ((joinOddTupleEquiv hk).symm u.1).2.1) (List.ofFn u.1)
    conv_rhs => rw [← hu_eq, listOfFn_joinOddTuple hk]
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- Induced $2$-XOR instance on an odd-$k$ clause set `H` obtained by pairing `(T, i)` against `S`,
using `picked` to bound the number of active `(T, i)` super-variables. -/
def oddRightInducedTwoXOR {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H, (((joinOddTupleEquiv hk).symm U).2.1,
      ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    InducedTwoXOR H where
  vars := (picked.image fun p ↦ List.ofFn p.1 ++ [p.2]) ∪
    (Finset.univ.image fun S : Fin ((k - 1) / 2) → Fin n ↦ List.ofFn S)
  vars_length_le L hL := by
    rcases Finset.mem_union.mp hL with h1 | h2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1; simp; omega
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp h2; simp; omega
  pairs := H.map (oddRightPairEmb hk)
  pairs_mem_vars p hp := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hp
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hcov U hU, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  equiv :=
    (Equiv.ofBijective
      (fun u : ↥H ↦ (⟨oddRightPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩ :
        ↥(H.map (oddRightPairEmb hk))))
      ⟨fun _ _ h ↦ Subtype.ext ((oddRightPairEmb hk).injective (congrArg Subtype.val h)),
       fun p ↦ by
         obtain ⟨U, hU, hp⟩ := Finset.mem_map.mp p.2
         exact ⟨⟨U, hU⟩, Subtype.ext hp⟩⟩).symm
  perm_ofFn p := by
    let g : ↥H → ↥(H.map (oddRightPairEmb hk)) :=
      fun u ↦ ⟨oddRightPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩
    have hbij : Function.Bijective g :=
      ⟨fun _ _ h ↦ Subtype.ext ((oddRightPairEmb hk).injective (congrArg Subtype.val h)),
       fun q ↦ by obtain ⟨U, hU, hq⟩ := Finset.mem_map.mp q.2; exact ⟨⟨U, hU⟩, Subtype.ext hq⟩⟩
    let u := (Equiv.ofBijective g hbij).symm p
    have hp_eq : p.1 = oddRightPairEmb hk u.1 :=
      congrArg Subtype.val ((Equiv.ofBijective g hbij).apply_symm_apply p).symm
    have hu_eq : joinOddTuple ((joinOddTupleEquiv hk).symm u.1).1
        ((joinOddTupleEquiv hk).symm u.1).2.1
        ((joinOddTupleEquiv hk).symm u.1).2.2 = u.1 := by
      rw [← joinOddTupleEquiv_apply hk]; exact (joinOddTupleEquiv hk).apply_symm_apply u.1
    rw [hp_eq]
    change List.Perm ((List.ofFn ((joinOddTupleEquiv hk).symm u.1).2.1 ++
        [((joinOddTupleEquiv hk).symm u.1).2.2]) ++
        List.ofFn ((joinOddTupleEquiv hk).symm u.1).1) (List.ofFn u.1)
    conv_rhs => rw [← hu_eq, listOfFn_joinOddTuple hk]
    rw [List.append_assoc]
    exact List.perm_append_comm.trans (by rw [List.append_assoc]; exact List.perm_append_comm)

/-- Induced $2$-XOR instance on an odd-$k$ clause set `H` obtained by pairing `(S, T)` against `i`,
using `picked` to bound the number of active `(S, T)` super-variables. -/
def oddPairInducedTwoXOR {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n)))
    (hcov : ∀ U ∈ H, (((joinOddTupleEquiv hk).symm U).1,
      ((joinOddTupleEquiv hk).symm U).2.1) ∈ picked) :
    InducedTwoXOR H where
  vars := (picked.image fun p ↦ List.ofFn p.1 ++ List.ofFn p.2) ∪
    (Finset.univ.image fun i : Fin n ↦ [i])
  vars_length_le L hL := by
    rcases Finset.mem_union.mp hL with h1 | h2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1; simp; omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; simp; omega
  pairs := H.map (oddPairEmb hk)
  pairs_mem_vars p hp := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hp
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hcov U hU, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  equiv :=
    (Equiv.ofBijective
      (fun u : ↥H ↦ (⟨oddPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩ :
        ↥(H.map (oddPairEmb hk))))
      ⟨fun _ _ h ↦ Subtype.ext ((oddPairEmb hk).injective (congrArg Subtype.val h)),
       fun p ↦ by
         obtain ⟨U, hU, hp⟩ := Finset.mem_map.mp p.2
         exact ⟨⟨U, hU⟩, Subtype.ext hp⟩⟩).symm
  perm_ofFn p := by
    let g : ↥H → ↥(H.map (oddPairEmb hk)) :=
      fun u ↦ ⟨oddPairEmb hk u.1, Finset.mem_map_of_mem _ u.2⟩
    have hbij : Function.Bijective g :=
      ⟨fun _ _ h ↦ Subtype.ext ((oddPairEmb hk).injective (congrArg Subtype.val h)),
       fun q ↦ by obtain ⟨U, hU, hq⟩ := Finset.mem_map.mp q.2; exact ⟨⟨U, hU⟩, Subtype.ext hq⟩⟩
    let u := (Equiv.ofBijective g hbij).symm p
    have hp_eq : p.1 = oddPairEmb hk u.1 :=
      congrArg Subtype.val ((Equiv.ofBijective g hbij).apply_symm_apply p).symm
    have hu_eq : joinOddTuple ((joinOddTupleEquiv hk).symm u.1).1
        ((joinOddTupleEquiv hk).symm u.1).2.1
        ((joinOddTupleEquiv hk).symm u.1).2.2 = u.1 := by
      rw [← joinOddTupleEquiv_apply hk]; exact (joinOddTupleEquiv hk).apply_symm_apply u.1
    rw [hp_eq]
    change List.Perm ((List.ofFn ((joinOddTupleEquiv hk).symm u.1).1 ++
        List.ofFn ((joinOddTupleEquiv hk).symm u.1).2.1) ++
        [((joinOddTupleEquiv hk).symm u.1).2.2]) (List.ofFn u.1)
    conv_rhs => rw [← hu_eq, listOfFn_joinOddTuple hk]


lemma oddLeftInducedTwoXOR_no_double_edges {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H,
      (((joinOddTupleEquiv hk).symm U).1, ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    ∀ S T : List (Fin n),
      (S, T) ∈ (oddLeftInducedTwoXOR hk hk3 H picked hcov).pairs →
      (T, S) ∉ (oddLeftInducedTwoXOR hk hk3 H picked hcov).pairs := by
  intro S T hST hTS
  obtain ⟨U₁, _, h1⟩ := Finset.mem_map.mp hST
  obtain ⟨U₂, _, h2⟩ := Finset.mem_map.mp hTS
  have hlen1 : S.length = (k - 1) / 2 + 1 := by
    have := congrArg (fun p ↦ p.1.length) h1
    change (List.ofFn ((joinOddTupleEquiv hk).symm U₁).1 ++
      [((joinOddTupleEquiv hk).symm U₁).2.2]).length = S.length at this
    simpa using this.symm
  have hlen2 : S.length = (k - 1) / 2 := by
    have := congrArg (fun p ↦ p.2.length) h2
    change (List.ofFn ((joinOddTupleEquiv hk).symm U₂).2.1).length = S.length at this
    simpa using this.symm
  omega

lemma oddLeftInducedTwoXOR_vars_card_le {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H,
      (((joinOddTupleEquiv hk).symm U).1, ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    (oddLeftInducedTwoXOR hk hk3 H picked hcov).vars.card ≤ picked.card + n ^ ((k - 1) / 2) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans_eq (by simp)))

lemma oddRightInducedTwoXOR_no_double_edges {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H,
      (((joinOddTupleEquiv hk).symm U).2.1, ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    ∀ S T : List (Fin n),
      (S, T) ∈ (oddRightInducedTwoXOR hk hk3 H picked hcov).pairs →
      (T, S) ∉ (oddRightInducedTwoXOR hk hk3 H picked hcov).pairs := by
  intro S T hST hTS
  obtain ⟨U₁, _, h1⟩ := Finset.mem_map.mp hST
  obtain ⟨U₂, _, h2⟩ := Finset.mem_map.mp hTS
  have hlen1 : S.length = (k - 1) / 2 + 1 := by
    have := congrArg (fun p ↦ p.1.length) h1
    change (List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1 ++
      [((joinOddTupleEquiv hk).symm U₁).2.2]).length = S.length at this
    simpa using this.symm
  have hlen2 : S.length = (k - 1) / 2 := by
    have := congrArg (fun p ↦ p.2.length) h2
    change (List.ofFn ((joinOddTupleEquiv hk).symm U₂).1).length = S.length at this
    simpa using this.symm
  omega

lemma oddRightInducedTwoXOR_vars_card_le {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n))
    (hcov : ∀ U ∈ H,
      (((joinOddTupleEquiv hk).symm U).2.1, ((joinOddTupleEquiv hk).symm U).2.2) ∈ picked) :
    (oddRightInducedTwoXOR hk hk3 H picked hcov).vars.card ≤ picked.card + n ^ ((k - 1) / 2) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans_eq (by simp)))

lemma oddPairInducedTwoXOR_no_double_edges {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n)))
    (hcov : ∀ U ∈ H, (((joinOddTupleEquiv hk).symm U).1,
      ((joinOddTupleEquiv hk).symm U).2.1) ∈ picked) :
    ∀ S T : List (Fin n),
      (S, T) ∈ (oddPairInducedTwoXOR hk hk3 H picked hcov).pairs →
      (T, S) ∉ (oddPairInducedTwoXOR hk hk3 H picked hcov).pairs := by
  intro S T hST hTS
  obtain ⟨U₁, _, h1⟩ := Finset.mem_map.mp hST
  obtain ⟨U₂, _, h2⟩ := Finset.mem_map.mp hTS
  have hlen1 : S.length = k - 1 := by
    have := congrArg (fun p ↦ p.1.length) h1
    change (List.ofFn ((joinOddTupleEquiv hk).symm U₁).1 ++
      List.ofFn ((joinOddTupleEquiv hk).symm U₁).2.1).length = S.length at this
    have hk2_eq : (k - 1) / 2 + (k - 1) / 2 = k - 1 := by obtain ⟨m, rfl⟩ := hk; omega
    simpa [hk2_eq] using this.symm
  have hlen2 : S.length = 1 := by
    have := congrArg (fun p ↦ p.2.length) h2
    change ([((joinOddTupleEquiv hk).symm U₂).2.2]).length = S.length at this
    simpa using this.symm
  omega

lemma oddPairInducedTwoXOR_vars_card_le {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (H : Finset (Fin k → Fin n))
    (picked : Finset ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n)))
    (hcov : ∀ U ∈ H, (((joinOddTupleEquiv hk).symm U).1,
      ((joinOddTupleEquiv hk).symm U).2.1) ∈ picked) :
    (oddPairInducedTwoXOR hk hk3 H picked hcov).vars.card ≤ picked.card + n :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_image_le.trans_eq (by simp)))

end Papers.arxiv_2608_18048
