module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, Denis Krotov, Minjia Shi,
   Wenhao Song, "Closed Expressions for the Weight Distributions of Codes Associated with
   Perfect Codes", arXiv:2605.12148v1, https://arxiv.org/abs/2605.12148v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12148.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weight Distributions of `1`-Perfect Codes and Extended Perfect Codes

This module proves the cardinality and ball-partition recurrence for binary `1`-perfect codes,
derives the Etzion–Vardy closed-form weight distributions `alphaVal` and `betaVal` under standard
Lean axioms, establishes the translate and minimum-distance characterizations of extended
`1`-perfect codes, and derives their closed-form weight distributions.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`): Section 1 (`WD_PC_AR.tex:193–195`) and Section 3
  (`WD_PC_AR.tex:579–650`: Eqs. (6)–(8) and Theorem 5).
-/

public section

namespace Papers.arxiv_2605_12148

open Function TauCeti

/-! ### 1. `1`-Perfect Code Cardinality and Ball-Partition Recurrence -/

private theorem hammingBallVolume_two_one (m : ℕ) :
    TauCeti.hammingBallVolume 2 m 1 = m + 1 := by
  rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
    TauCeti.hammingSphereVolume_def]; simp [Nat.add_comm]

private theorem add_two_le_two_pow {r : ℕ} (hr : 2 ≤ r) : r + 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n _ ih => have := @Nat.one_le_two_pow n; rw [pow_succ]; omega

/-- Every binary `1`-perfect code of length `2 ^ r - 1` (`1 ≤ r`) has cardinality
`2 ^ (2 ^ r - r - 1)`. -/
theorem natCard_eq_of_isPerfectCode_one {r : ℕ} (hr : 1 ≤ r)
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1) :
    Nat.card P = 2 ^ (2 ^ r - r - 1) := by
  have hmul := (TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hP).2
  simp only [ZMod.card, Fintype.card_fin, hammingBallVolume_two_one] at hmul
  have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hr)
  have : r < 2 ^ r := Nat.lt_two_pow_self
  rw [show 2 ^ r - 1 + 1 = 2 ^ r by omega, show 2 ^ (2 ^ r - 1) = 2 ^ (2 ^ r - r - 1) * 2 ^ r by
    rw [← pow_add, show 2 ^ r - r - 1 + r = 2 ^ r - 1 by omega]] at hmul
  exact Nat.mul_right_cancel (by omega) hmul

private theorem hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) j 1) = 1 := by
  have h : (Finset.univ.filter fun k : ι ↦ Pi.single (M := fun _ ↦ ZMod 2) j 1 k ≠ 0) = {j} := by
    ext k; by_cases hkj : k = j <;> simp [hkj]
  simpa [hammingNorm] using congr_arg Finset.card h

private theorem hammingBall_one_eq_insert_image {m : ℕ} (c : Fin m → ZMod 2) :
    TauCeti.hammingBall c 1 =
      insert c (Finset.univ.image fun j : Fin m ↦ c + Pi.single (M := fun _ ↦ ZMod 2) j 1) := by
  ext y; rw [TauCeti.mem_hammingBall, Finset.mem_insert, Finset.mem_image]
  refine ⟨fun hd ↦ (Nat.le_one_iff_eq_zero_or_eq_one.mp hd).elim
    (fun h0 ↦ Or.inl (hammingDist_eq_zero.mp h0).symm) fun h1 ↦
      let ⟨j, hj⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c y).mp h1
      Or.inr ⟨j, Finset.mem_univ j, hj.symm⟩, ?_⟩
  rintro (rfl | ⟨j, _, rfl⟩) <;>
    [simp; exact le_of_eq ((TauCeti.hammingDist_eq_one_iff_exists_single c _).mpr ⟨j, rfl⟩)]

private theorem hammingNorm_add_single_one {m : ℕ} (c : Fin m → ZMod 2) (j : Fin m) :
    hammingNorm (c + Pi.single (M := fun _ ↦ ZMod 2) j 1) =
      if c j = 0 then hammingNorm c + 1 else hammingNorm c - 1 := by
  set s : Fin m → ZMod 2 := Pi.single (M := fun _ ↦ ZMod 2) j 1
  have hrel := TauCeti.hammingNorm_add_add_two_mul_card_support_inter c s
  rw [hammingNorm_single_one] at hrel; split_ifs with hcj
  · have hemp : (Finset.univ.filter fun k : Fin m ↦ c k ≠ 0 ∧ s k ≠ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ⟨hck, hpk⟩ ↦ by
        by_cases hkj : k = j <;> [exact hck (hkj ▸ hcj); exact hpk (Pi.single_eq_of_ne hkj 1)]
    rw [hemp, Finset.card_empty] at hrel; omega
  · have hsing : (Finset.univ.filter fun k : Fin m ↦ c k ≠ 0 ∧ s k ≠ 0) = {j} := by
      ext k; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hpk⟩ ↦ by by_contra hkj; exact hpk (Pi.single_eq_of_ne hkj 1),
        by rintro rfl; exact ⟨Finset.mem_univ k, hcj, by simp [s]⟩⟩
    have : 1 ≤ hammingNorm c :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
    rw [hsing, Finset.card_singleton] at hrel; omega

private theorem card_hammingBall_one_filter_weight {m : ℕ} (c : Fin m → ZMod 2) {i : ℕ}
    (hi : i ≤ m) :
    ((TauCeti.hammingBall c 1).filter fun y ↦ hammingNorm y = i).card =
      (if i = 0 then 0 else if hammingNorm c = i - 1 then m + 1 - i else 0) +
        (if hammingNorm c = i then 1 else 0) + (if hammingNorm c = i + 1 then i + 1 else 0) := by
  rw [hammingBall_one_eq_insert_image]
  set f : Fin m → Fin m → ZMod 2 := fun j ↦ c + Pi.single (M := fun _ ↦ ZMod 2) j 1
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    by_contra hne; have hv := congr_fun (add_left_cancel h) j₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv
  have hnotmem : c ∉ (Finset.univ.image f).filter (fun y ↦ hammingNorm y = i) := fun hm ↦ by
    rcases Finset.mem_image.mp (Finset.mem_of_mem_filter c hm) with ⟨j, _, h⟩
    have hv := congr_fun h j; simp [f] at hv
  have himg : ((Finset.univ.image f).filter fun y ↦ hammingNorm y = i).card =
      (Finset.univ.filter fun j : Fin m ↦ c j = 0 ∧ hammingNorm (f j) = i).card +
        (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0 ∧ hammingNorm (f j) = i).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj,
      ← Finset.card_filter_add_card_filter_not (p := fun j ↦ c j = 0)]
    simp only [Finset.filter_filter, and_comm]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j ↦ c j = 0)
  change (Finset.univ.filter fun j : Fin m ↦ c j = 0).card + hammingNorm c = _ at htot
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have : hammingNorm c ≤ m := (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  have hz : (Finset.univ.filter fun j : Fin m ↦ c j = 0 ∧ hammingNorm (f j) = i).card =
      if i = 0 then 0 else if hammingNorm c = i - 1 then m + 1 - i else 0 := by
    rw [show (Finset.univ.filter fun j : Fin m ↦ c j = 0 ∧ hammingNorm (f j) = i) =
        if hammingNorm c + 1 = i then Finset.univ.filter (fun j : Fin m ↦ c j = 0) else ∅ by
      ext j; simp only [f, hammingNorm_add_single_one]; split_ifs <;> simp_all]
    split_ifs <;> simp_all <;> omega
  have hnz : (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0 ∧ hammingNorm (f j) = i).card =
      if hammingNorm c = i + 1 then i + 1 else 0 := by
    rw [show (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0 ∧ hammingNorm (f j) = i) =
        if hammingNorm c - 1 = i then Finset.univ.filter (fun j : Fin m ↦ c j ≠ 0) else ∅ by
      ext j; simp only [f, hammingNorm_add_single_one]; split_ifs <;> simp_all]
    have hsupp : (Finset.univ.filter fun j : Fin m ↦ c j ≠ 0).card = hammingNorm c := rfl
    split_ifs <;> [rw [hsupp]; rw [hsupp]; skip; simp] <;> omega
  rw [Finset.filter_insert]; by_cases hci : hammingNorm c = i
  · simp only [hci, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
    rw [himg, hz, hnz, hci]; split_ifs <;> omega
  · simp only [hci, ↓reduceIte]; rw [himg, hz, hnz]; omega

/-- Three-term ball-partition recurrence for the weight distribution of any binary `1`-perfect
code `P` of length `m` at weight `i ≤ m`. -/
theorem perfectCode_one_recurrence {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) {i : ℕ} (hi : i ≤ m) :
    (if i = 0 then 0 else (m + 1 - i) * P.weightDistribution (i - 1)) +
      P.weightDistribution i + (i + 1) * P.weightDistribution (i + 1) = m.choose i := by
  have hfin : P.Finite := Set.toFinite P
  rcases TauCeti.isPerfectCode_iff.mp hP with ⟨hdisj, hcov⟩
  let S : Finset (Fin m → ZMod 2) := Finset.univ.filter fun y ↦ hammingNorm y = i
  have hS_card : S.card = m.choose i := by
    rw [show S = TauCeti.hammingSphere (0 : Fin m → ZMod 2) i by
        ext y; simp [S, TauCeti.mem_hammingSphere, hammingDist_comm (0 : Fin m → ZMod 2) y],
      TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]; simp
  have hbiU : S = hfin.toFinset.biUnion fun c ↦
      (TauCeti.hammingBall c 1).filter (fun y ↦ hammingNorm y = i) := by
    ext y; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Set.Finite.mem_toFinset]
    exact ⟨fun hy ↦ let ⟨c, hc, hyc⟩ := hcov y; ⟨c, hc, hyc, hy⟩, fun ⟨_, _, _, hy⟩ ↦ hy⟩
  have hpdisj : (hfin.toFinset : Set (Fin m → ZMod 2)).PairwiseDisjoint fun c ↦
      (TauCeti.hammingBall c 1).filter (fun y ↦ hammingNorm y = i) := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hc₁ hc₂
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hc₁ hc₂ hne)
  have hsum : ∀ k a : ℕ,
      (∑ c ∈ hfin.toFinset, if hammingNorm c = k then a else 0) = a * P.weightDistribution k :=
    fun k a ↦ by rw [Set.weightDistribution_eq_card_filter hfin k, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hS_card, hbiU, Finset.card_biUnion hpdisj]
  simp_rw [card_hammingBall_one_filter_weight _ hi, Finset.sum_add_distrib]
  have hterm1 : (∑ c ∈ hfin.toFinset,
      if i = 0 then 0 else if hammingNorm c = i - 1 then m + 1 - i else 0) =
      if i = 0 then 0 else (m + 1 - i) * P.weightDistribution (i - 1) := by
    split_ifs <;> [simp; exact hsum (i - 1) (m + 1 - i)]
  rw [hterm1, show (∑ c ∈ hfin.toFinset, if hammingNorm c = i then 1 else 0) =
      P.weightDistribution i by simpa using hsum i 1, hsum (i + 1) (i + 1)]

/-! ### 2. Etzion–Vardy Closed-Form Weight Distributions -/

/-- Homogeneous three-term recurrence for the signed binomial sequence `deltaVal ν` on
`0 ≤ i ≤ 2 * ν + 1`. -/
theorem deltaVal_recurrence (ν : ℕ) {i : ℕ} (hi : i ≤ 2 * ν + 1) :
    (if i = 0 then 0 else ((2 * ν + 2 - i : ℕ) : ℤ) * deltaVal ν (i - 1)) +
      deltaVal ν i + ((i + 1 : ℕ) : ℤ) * deltaVal ν (i + 1) = 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hbin : ((ν + 1 - k : ℕ) : ℤ) * (ν.choose (k - 1) : ℤ) =
          (k : ℤ) * (ν.choose k : ℤ) := by
        have h := Nat.choose_succ_right_eq ν (k - 1)
        rw [show k - 1 + 1 = k by omega, show ν - (k - 1) = ν + 1 - k by omega] at h
        exact_mod_cast (by linarith : (ν + 1 - k) * ν.choose (k - 1) = k * ν.choose k)
      simp only [hi0, ↓reduceIte, deltaVal_def, show (k + k - 1) / 2 = k - 1 by omega,
        show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega,
        show ((2 * ν + 2 - (k + k) : ℕ) : ℤ) = 2 * ((ν + 1 - k : ℕ) : ℤ) by omega]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (split_ifs <;> first | omega | (push_cast at hbin ⊢; linarith))
    · have hbin : ((ν - k : ℕ) : ℤ) * (ν.choose k : ℤ) =
          ((k + 1 : ℕ) : ℤ) * (ν.choose (k + 1) : ℤ) := by
        have h := Nat.choose_succ_right_eq ν k
        exact_mod_cast (by linarith : (ν - k) * ν.choose k = (k + 1) * ν.choose (k + 1))
      simp only [hi0, ↓reduceIte, deltaVal_def, show (2 * k + 1 - 1) / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show ((2 * ν + 2 - (2 * k + 1) : ℕ) : ℤ) = 2 * ((ν - k : ℕ) : ℤ) + 1 by omega]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        (split_ifs <;> first | omega | (push_cast at hbin ⊢; linarith))

/-- Three-term binomial identity matching the coefficients of the `1`-perfect recurrence. -/
theorem choose_three_term_recurrence {m i : ℕ} (hi : i ≤ m) :
    (if i = 0 then 0 else (m + 1 - i) * m.choose (i - 1)) + m.choose i +
      (i + 1) * m.choose (i + 1) = (m + 1) * m.choose i := by
  rcases i with _ | k
  · simp [Nat.add_comm]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := Nat.choose_succ_right_eq m k; have h2 := Nat.choose_succ_right_eq m (k + 1)
    rw [show m + 1 - (k + 1) = m - k by omega]
    linarith [show (k + 1 + 1 + (m - (k + 1))) * m.choose (k + 1) = (m + 1) * m.choose (k + 1) by
      rw [show k + 1 + 1 + (m - (k + 1)) = m + 1 by omega]]

private theorem deltaVal_pow_eq_zero_of_lt {r' i : ℕ} (hi : 2 ^ (r' + 1) - 1 < i) :
    deltaVal (2 ^ r' - 1) i = 0 := by
  have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; have : 2 ^ (r' + 1) = 2 * 2 ^ r' := by ring
  simp [deltaVal_def, Nat.choose_eq_zero_of_lt (by omega : 2 ^ r' - 1 < i / 2)]

/-- `alphaVal r i` vanishes for `i > 2 ^ r - 1`. -/
theorem alphaVal_eq_zero_of_lt {r i : ℕ} (hi : 2 ^ r - 1 < i) : alphaVal r i = 0 := by
  rw [alphaVal_def, Nat.choose_eq_zero_of_lt hi]
  rcases r with _ | r' <;> simp [deltaVal_pow_eq_zero_of_lt, *]

/-- `betaVal r i` vanishes for `i > 2 ^ r - 1` when `1 ≤ r`. -/
theorem betaVal_eq_zero_of_lt {r i : ℕ} (hr : 1 ≤ r) (hi : 2 ^ r - 1 < i) :
    betaVal r i = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [betaVal_def, Nat.choose_eq_zero_of_lt hi]; simp [deltaVal_pow_eq_zero_of_lt hi]

private theorem linear_comb_recurrence {r : ℕ} (hr : 1 ≤ r) (c : ℚ) {i : ℕ}
    (hi : i ≤ 2 ^ r - 1) :
    let m := 2 ^ r - 1; let ν := 2 ^ (r - 1) - 1
    let g := fun k : ℕ ↦ ((m.choose k : ℚ) + c * (deltaVal ν k : ℚ)) / (2 ^ r : ℚ)
    (if i = 0 then 0 else ((2 ^ r - i : ℕ) : ℚ) * g (i - 1)) +
      g i + ((i + 1 : ℕ) : ℚ) * g (i + 1) = (m.choose i : ℚ) := by
  intro m ν g
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; have : 2 ^ (r' + 1) = 2 * 2 ^ r' := by ring
  have hmν : 2 * ν + 1 = m := by simp only [ν, m, Nat.add_sub_cancel]; omega
  have hm1 : ((m + 1 : ℕ) : ℚ) = (2 ^ (r' + 1) : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ 2 ^ (r' + 1) by omega)
  let a0 : ℚ := if i = 0 then 0 else ((m + 1 - i : ℕ) : ℚ) * (m.choose (i - 1) : ℚ)
  let d0 : ℚ := if i = 0 then 0 else ((m + 1 - i : ℕ) : ℚ) * (deltaVal ν (i - 1) : ℚ)
  have h0_eq : (if i = 0 then 0 else ((2 ^ (r' + 1) - i : ℕ) : ℚ) * g (i - 1)) =
      (a0 + c * d0) / (2 ^ (r' + 1) : ℚ) := by
    rw [show 2 ^ (r' + 1) - i = m + 1 - i by omega]
    rcases eq_or_ne i 0 with rfl | hi0 <;> simp [a0, d0, g, *]; ring
  have hch : a0 + (m.choose i : ℚ) + ((i + 1 : ℕ) : ℚ) * (m.choose (i + 1) : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (m.choose i : ℚ) := by
    have h := choose_three_term_recurrence (m := m) hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [a0, ↓reduceIte] at h ⊢; exact_mod_cast h
    · simp only [a0, hi0, ↓reduceIte] at h ⊢; exact_mod_cast h
  have hdl : d0 + (deltaVal ν i : ℚ) + ((i + 1 : ℕ) : ℚ) * (deltaVal ν (i + 1) : ℚ) = 0 := by
    have h := deltaVal_recurrence ν (i := i) (by omega)
    rw [show 2 * ν + 2 = m + 1 by omega] at h
    rcases eq_or_ne i 0 with rfl | hi0 <;> simp only [d0, *, ↓reduceIte] at h ⊢ <;>
      exact_mod_cast h
  rw [h0_eq]; simp only [g]; field_simp [show (2 ^ (r' + 1) : ℚ) ≠ 0 by positivity]
  linear_combination hch + c * hdl + (m.choose i : ℚ) * hm1

private theorem weightDistribution_eq_zero_of_forall_ne {ι : Type*} [Fintype ι]
    {S : Set (ι → ZMod 2)} {i : ℕ} (h : ∀ y ∈ S, hammingNorm y ≠ i) :
    S.weightDistribution i = 0 := by
  by_contra hne
  obtain ⟨y, hy, hwy⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite S)).mp hne
  exact h y hy hwy

private theorem weightDistribution_zero_eq_zero_of_not_isZeroedCode {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (h0 : ¬IsZeroedCode C) : C.weightDistribution 0 = 0 :=
  weightDistribution_eq_zero_of_forall_ne fun _ hx hwx ↦
    h0 (isZeroedCode_iff.mpr (hammingNorm_eq_zero.mp hwx ▸ hx))

private theorem weightDistribution_eq_of_perfect_recurrence {r : ℕ}
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1) {f : ℕ → ℚ}
    (hf0 : (P.weightDistribution 0 : ℚ) = f 0)
    (hf_rec : ∀ j ≤ 2 ^ r - 1, (if j = 0 then 0 else ((2 ^ r - j : ℕ) : ℚ) * f (j - 1)) +
      f j + ((j + 1 : ℕ) : ℚ) * f (j + 1) = ((2 ^ r - 1).choose j : ℚ))
    (hf_gt : ∀ k, 2 ^ r - 1 < k → f k = 0) (i : ℕ) :
    (P.weightDistribution i : ℚ) = f i := by
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | j
    · exact hf0
    · by_cases hj : j ≤ 2 ^ r - 1
      · have hnat := perfectCode_one_recurrence hP hj
        rw [show 2 ^ r - 1 + 1 - j = 2 ^ r - j by have := @Nat.one_le_two_pow r; omega] at hnat
        have hrecP : (if j = 0 then (0 : ℚ)
            else ((2 ^ r - j : ℕ) : ℚ) * (P.weightDistribution (j - 1) : ℚ)) +
            (P.weightDistribution j : ℚ) + ((j + 1 : ℕ) : ℚ) *
              (P.weightDistribution (j + 1) : ℚ) = ((2 ^ r - 1).choose j : ℚ) := by
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [↓reduceIte] at hnat ⊢; exact_mod_cast hnat
          · simp only [hj0, ↓reduceIte] at hnat ⊢; exact_mod_cast hnat
        have hprev : (if j = 0 then (0 : ℚ)
            else ((2 ^ r - j : ℕ) : ℚ) * (P.weightDistribution (j - 1) : ℚ)) =
            (if j = 0 then 0 else ((2 ^ r - j : ℕ) : ℚ) * f (j - 1)) := by
          split_ifs with hj0 <;> [rfl; rw [ih (j - 1) (by omega)]]
        have hcurr : (P.weightDistribution j : ℚ) = f j := ih j (by omega)
        have hrecF := hf_rec j hj
        exact mul_left_cancel₀ (by positivity : ((j + 1 : ℕ) : ℚ) ≠ 0) (by linarith)
      · have hlt : 2 ^ r - 1 < j + 1 := by omega
        rw [Set.weightDistribution_eq_zero_of_card_lt (by simpa [Fintype.card_fin] using hlt),
          hf_gt (j + 1) hlt, Nat.cast_zero]

/-- Etzion–Vardy closed-form weight distribution for any zeroed binary `1`-perfect code. -/
theorem weightDistribution_perfectCode_zeroed {r : ℕ} (hr : 2 ≤ r)
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1)
    (h0 : IsZeroedCode P) (i : ℕ) :
    (P.weightDistribution i : ℚ) = alphaVal r i := by
  refine weightDistribution_eq_of_perfect_recurrence hP ?_
    (fun j hj ↦ by
      simpa [alphaVal_def] using linear_comb_recurrence (by omega) ((2 ^ r - 1 : ℕ) : ℚ) hj)
    (fun k hk ↦ alphaVal_eq_zero_of_lt hk) i
  rw [Set.weightDistribution_zero (isZeroedCode_iff.mp h0), alphaVal_def, Nat.choose_zero_right,
    deltaVal_zero]
  have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hm1 : (1 : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) = (2 ^ r : ℚ) := by
    exact_mod_cast (by omega : 1 + (2 ^ r - 1) = 2 ^ r)
  simp only [Nat.cast_one, Int.cast_one, mul_one, hm1,
    div_self (show (2 ^ r : ℚ) ≠ 0 by positivity)]

/-- Etzion–Vardy closed-form weight distribution for any non-zeroed binary `1`-perfect code. -/
theorem weightDistribution_perfectCode_nonzeroed {r : ℕ} (hr : 2 ≤ r)
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1)
    (h0 : ¬IsZeroedCode P) (i : ℕ) :
    (P.weightDistribution i : ℚ) = betaVal r i := by
  refine weightDistribution_eq_of_perfect_recurrence hP ?_
    (fun j hj ↦ by
      simpa [betaVal_def, sub_eq_add_neg] using linear_comb_recurrence (by omega) (-1 : ℚ) hj)
    (fun k hk ↦ betaVal_eq_zero_of_lt (by omega) hk) i
  rw [weightDistribution_zero_eq_zero_of_not_isZeroedCode h0, betaVal_def, Nat.choose_zero_right,
    deltaVal_zero]; simp

/-! ### 3. Extended Perfect Code Characterizations and Closed-Form Weight Distributions -/

private def reindexPowEquiv (r : ℕ) :
    (Fin ((2 ^ r - 1) + 1) → ZMod 2) ≃ (Fin (2 ^ r) → ZMod 2) :=
  Equiv.arrowCongr (finPredSuccEquiv r) (Equiv.refl (ZMod 2))

private theorem hammingDist_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x y : β → ZMod 2) : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  simp only [hammingDist, Function.comp_apply]
  exact Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩)

private theorem hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : β → ZMod 2) : hammingNorm (x ∘ e) = hammingNorm x := by
  simpa using hammingDist_comp_equiv e x 0

private theorem zmod2_add_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  ext i; exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (x i) (y i)

private theorem wordParity_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    wordParity (Fin.snoc (α := fun _ ↦ ZMod 2) c b) = wordParity c + b := by
  simp [wordParity_def, Fin.sum_univ_castSucc]

private theorem even_evenExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    Even (hammingNorm (evenExtendWord c)) := by
  rw [← wordParity_eq_zero_iff_even, evenExtendWord_def, wordParity_snoc]
  exact CharTwo.add_self_eq_zero (wordParity c)

private theorem odd_oddExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    Odd (hammingNorm (oddExtendWord c)) := by
  rw [← wordParity_eq_one_iff_odd, oddExtendWord_def, wordParity_snoc, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

private theorem eq_snoc_of_wordParity_eq {m : ℕ} {x : Fin (m + 1) → ZMod 2} {b : ZMod 2}
    (hp : wordParity x = b) :
    x = Fin.snoc (α := fun _ ↦ ZMod 2) (punctureLastWord x)
      (wordParity (punctureLastWord x) + b) := by
  have hsnoc := Fin.snoc_init_self x; rw [← hsnoc, wordParity_snoc] at hp
  have hlast : x (Fin.last m) = wordParity (Fin.init x) + b := by
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using congr_arg (wordParity (Fin.init x) + ·) hp
  rw [punctureLastWord_def, ← hlast, hsnoc]

private theorem mem_evenExtendCode_iff_local {m : ℕ} {P : Set (Fin m → ZMod 2)}
    {y : Fin (m + 1) → ZMod 2} :
    y ∈ evenExtendCode P ↔ Even (hammingNorm y) ∧ punctureLastWord y ∈ P := by
  rw [evenExtendCode_def, Set.mem_image]
  exact ⟨fun ⟨p, hp, hy⟩ ↦ hy ▸ ⟨even_evenExtendWord p, by simpa using hp⟩,
    fun ⟨hy, hp⟩ ↦ ⟨punctureLastWord y, hp, by simpa [evenExtendWord_def] using
      (eq_snoc_of_wordParity_eq (wordParity_eq_zero_iff_even.mpr hy)).symm⟩⟩

private theorem mem_oddExtendCode_iff_local {m : ℕ} {P : Set (Fin m → ZMod 2)}
    {y : Fin (m + 1) → ZMod 2} :
    y ∈ oddExtendCode P ↔ Odd (hammingNorm y) ∧ punctureLastWord y ∈ P := by
  rw [oddExtendCode_def, Set.mem_image]
  exact ⟨fun ⟨p, hp, hy⟩ ↦ hy ▸ ⟨odd_oddExtendWord p, by simpa using hp⟩,
    fun ⟨hy, hp⟩ ↦ ⟨punctureLastWord y, hp, by simpa [oddExtendWord_def] using
      (eq_snoc_of_wordParity_eq (wordParity_eq_one_iff_odd.mpr hy)).symm⟩⟩

private theorem punctureLastWord_add_local {m : ℕ} (x y : Fin (m + 1) → ZMod 2) :
    punctureLastWord (x + y) = punctureLastWord x + punctureLastWord y := by
  ext i; simp [punctureLastWord_def, Fin.init]

private theorem codeTranslate_evenExtendCode_of_even {m : ℕ} {x : Fin (m + 1) → ZMod 2}
    (hx : Even (hammingNorm x)) (P : Set (Fin m → ZMod 2)) :
    codeTranslate x (evenExtendCode P) =
      evenExtendCode (codeTranslate (punctureLastWord x) P) := by
  ext y; rw [mem_codeTranslate, mem_evenExtendCode_iff_local, mem_evenExtendCode_iff_local,
    punctureLastWord_add_local, mem_codeTranslate, ← wordParity_eq_zero_iff_even,
    ← wordParity_eq_zero_iff_even, wordParity_add, wordParity_eq_zero_iff_even.mpr hx, zero_add]

private theorem codeTranslate_evenExtendCode_of_odd {m : ℕ} {x : Fin (m + 1) → ZMod 2}
    (hx : Odd (hammingNorm x)) (P : Set (Fin m → ZMod 2)) :
    codeTranslate x (evenExtendCode P) =
      oddExtendCode (codeTranslate (punctureLastWord x) P) := by
  ext y; rw [mem_codeTranslate, mem_evenExtendCode_iff_local, mem_oddExtendCode_iff_local,
    punctureLastWord_add_local, mem_codeTranslate, ← wordParity_eq_zero_iff_even,
    ← wordParity_eq_one_iff_odd, wordParity_add, wordParity_eq_one_iff_odd.mpr hx,
    (by decide : ∀ a : ZMod 2, 1 + a = 0 ↔ a = 1)]

private theorem isPerfectCode_codeTranslate_local {ι : Type*} [Fintype ι]
    (u : ι → ZMod 2) {P : Set (ι → ZMod 2)} {t : ℕ} (hP : TauCeti.IsPerfectCode P t) :
    TauCeti.IsPerfectCode (codeTranslate u P) t := by
  classical
  rw [TauCeti.isPerfectCode_iff_existsUnique] at hP ⊢; intro y
  rcases hP (u + y) with ⟨c, ⟨hcP, hyc⟩, huniq⟩
  refine ⟨u + c, ⟨mem_codeTranslate.mpr (by rwa [zmod2_add_cancel]), ?_⟩, fun d ⟨hd, hyd⟩ ↦ ?_⟩
  · rw [TauCeti.mem_hammingBall] at hyc ⊢
    rwa [← hammingDist_add_left_zmod2 u (u + c) y, zmod2_add_cancel]
  · rw [mem_codeTranslate] at hd
    rw [TauCeti.mem_hammingBall, ← hammingDist_add_left_zmod2 u d y] at hyd
    simpa [zmod2_add_cancel] using
      congr_arg (u + ·) (huniq (u + d) ⟨hd, TauCeti.mem_hammingBall.mpr hyd⟩)

private theorem codeTranslate_image_reindex (r : ℕ) (x : Fin (2 ^ r) → ZMod 2)
    (S : Set (Fin ((2 ^ r - 1) + 1) → ZMod 2)) :
    codeTranslate x ((fun y ↦ y ∘ (finPredSuccEquiv r).symm) '' S) =
      (fun y ↦ y ∘ (finPredSuccEquiv r).symm) '' codeTranslate (x ∘ finPredSuccEquiv r) S := by
  ext y; simp only [codeTranslate_def, Set.mem_image]; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(x ∘ finPredSuccEquiv r) + s, ⟨s, hs, rfl⟩, by ext i; simp [Function.comp_apply]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s ∘ (finPredSuccEquiv r).symm, ⟨s, hs, rfl⟩, by ext i; simp [Function.comp_apply]⟩

/-- An even translate of an extended `1`-perfect code is itself an extended `1`-perfect code. -/
theorem isEvenTranslateExtendedPerfectCode_iff {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)} :
    IsEvenTranslateExtendedPerfectCode r C ↔ IsExtendedPerfectCode r C := by
  rw [isEvenTranslateExtendedPerfectCode_def, isExtendedPerfectCode_def]
  refine ⟨?_, fun hC ↦ ⟨0, C, by simp, isExtendedPerfectCode_def r C ▸ hC,
    (codeTranslate_zero C).symm⟩⟩
  rintro ⟨x, E, hx, hE, rfl⟩; rcases isExtendedPerfectCode_def r E ▸ hE with ⟨P, hP, rfl⟩
  have hx' : Even (hammingNorm (x ∘ finPredSuccEquiv r)) := by rwa [hammingNorm_comp_equiv]
  exact ⟨codeTranslate (punctureLastWord (x ∘ finPredSuccEquiv r)) P,
    isPerfectCode_codeTranslate_local _ hP,
    by rw [codeTranslate_image_reindex, codeTranslate_evenExtendCode_of_even hx']⟩

/-- An odd translate of an extended `1`-perfect code is the odd-parity extension of a `1`-perfect
code of length `2 ^ r - 1`. -/
theorem isOddTranslateExtendedPerfectCode_iff_oddExtend {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} :
    IsOddTranslateExtendedPerfectCode r C ↔
      ∃ P : Set (Fin (2 ^ r - 1) → ZMod 2), TauCeti.IsPerfectCode P 1 ∧
        C = (fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' oddExtendCode P := by
  rw [isOddTranslateExtendedPerfectCode_def]; constructor
  · rintro ⟨x, E, hx, hE, rfl⟩; rcases isExtendedPerfectCode_def r E ▸ hE with ⟨P, hP, rfl⟩
    have hx' : Odd (hammingNorm (x ∘ finPredSuccEquiv r)) := by rwa [hammingNorm_comp_equiv]
    exact ⟨codeTranslate (punctureLastWord (x ∘ finPredSuccEquiv r)) P,
      isPerfectCode_codeTranslate_local _ hP,
      by rw [codeTranslate_image_reindex, codeTranslate_evenExtendCode_of_odd hx']⟩
  · rintro ⟨P, hP, rfl⟩
    let x' : Fin ((2 ^ r - 1) + 1) → ZMod 2 :=
      Pi.single (M := fun _ ↦ ZMod 2) (Fin.last (2 ^ r - 1)) 1
    have hx'_odd : Odd (hammingNorm x') := by simp [x', hammingNorm_single_one]
    have hx_odd : Odd (hammingNorm (x' ∘ (finPredSuccEquiv r).symm)) := by
      rwa [hammingNorm_comp_equiv]
    have hcomp : (x' ∘ (finPredSuccEquiv r).symm) ∘ finPredSuccEquiv r = x' := by ext i; simp
    have hinit : punctureLastWord x' = 0 := by
      ext i; simp [x', punctureLastWord_def, Fin.init, Fin.castSucc_ne_last]
    refine ⟨x' ∘ (finPredSuccEquiv r).symm, (fun x ↦ x ∘ (finPredSuccEquiv r).symm) ''
      evenExtendCode P, hx_odd, isExtendedPerfectCode_def r _ ▸ ⟨P, hP, rfl⟩, ?_⟩
    rw [codeTranslate_image_reindex, hcomp, codeTranslate_evenExtendCode_of_odd hx'_odd, hinit,
      codeTranslate_zero]

private theorem hammingDist_snoc_local {m : ℕ} (c₁ c₂ : Fin m → ZMod 2) (b₁ b₂ : ZMod 2) :
    hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) c₁ b₁) (Fin.snoc (α := fun _ ↦ ZMod 2) c₂ b₂) =
      hammingDist c₁ c₂ + if b₁ = b₂ then 0 else 1 := by
  have hsum : (∑ i : Fin (m + 1), if Fin.snoc (α := fun _ ↦ ZMod 2) c₁ b₁ i ≠
        Fin.snoc (α := fun _ ↦ ZMod 2) c₂ b₂ i then (1 : ℕ) else 0) =
      (∑ i : Fin m, if c₁ i ≠ c₂ i then (1 : ℕ) else 0) + if b₁ ≠ b₂ then 1 else 0 := by
    rw [Fin.sum_univ_castSucc]; simp
  simp only [hammingDist, Finset.card_filter] at *; split_ifs with hb <;> simp_all

private theorem hammingNorm_snoc_local {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ ZMod 2) c b) =
      hammingNorm c + if b = 0 then 0 else 1 := by
  have h0 : Fin.snoc (α := fun _ ↦ ZMod 2) (0 : Fin m → ZMod 2) 0 = 0 := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  simpa [h0] using hammingDist_snoc_local c 0 b 0

private theorem even_hammingDist_of_even_word {ι : Type*} [Fintype ι] {u v : ι → ZMod 2}
    (hu : Even (hammingNorm u)) (hv : Even (hammingNorm v)) : Even (hammingDist u v) := by
  rw [show hammingDist u v = hammingNorm (u + v) by
    simp only [hammingDist, hammingNorm, Pi.add_apply]; congr 1; ext i
    simp [(by decide : ∀ a b : ZMod 2, (a ≠ b) ↔ (a + b ≠ 0))],
    ← wordParity_eq_zero_iff_even, wordParity_add, wordParity_eq_zero_iff_even.mpr hu,
    wordParity_eq_zero_iff_even.mpr hv, add_zero]

/-- Intrinsic cardinality, parity, and minimum-distance characterization of extended `1`-perfect
codes of length `2 ^ r` (`2 ≤ r`). -/
theorem isExtendedPerfectCode_iff_even_minDist {r : ℕ} (hr : 2 ≤ r)
    {E : Set (Fin (2 ^ r) → ZMod 2)} :
    IsExtendedPerfectCode r E ↔
      Nat.card E = 2 ^ (2 ^ r - r - 1) ∧ (∀ c ∈ E, Even (hammingNorm c)) ∧
        4 ≤ E.hammingMinDist := by
  rw [isExtendedPerfectCode_def]; have hr2 : r + 2 ≤ 2 ^ r := add_two_le_two_pow hr
  have : 2 ≤ 2 ^ (2 ^ r - r - 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hcardP := natCard_eq_of_isPerfectCode_one (by omega : 1 ≤ r) hP
    have hcardE : Nat.card ((fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P) =
        2 ^ (2 ^ r - r - 1) := by
      change Nat.card (reindexPowEquiv r '' evenExtendCode P) = _
      rw [Nat.card_image_of_injective (reindexPowEquiv r).injective, natCard_evenExtendCode,
        hcardP]
    refine ⟨hcardE, Set.forall_mem_image.mpr fun x hx ↦
      (hammingNorm_comp_equiv (finPredSuccEquiv r).symm x).symm ▸
        (mem_evenExtendCode_iff_local.mp hx).1, ?_⟩
    have hPn : P.Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (Nat.card_coe_set_eq P ▸ by omega)
    have hEn : ((fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P).Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (Nat.card_coe_set_eq _ ▸ by omega)
    have hminP : P.hammingMinDist = 3 :=
      hP.hammingMinDist_eq hPn (by simp only [Fintype.card_fin]; omega)
    rw [Set.le_hammingMinDist_iff hEn, evenExtendCode_def]
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩ hne
    have hdP : 3 ≤ hammingDist p₁ p₂ := hminP ▸ Set.hammingMinDist_le hp₁ hp₂ fun h ↦
      hne (congr_arg (fun x ↦ x ∘ (finPredSuccEquiv r).symm) (congr_arg evenExtendWord h))
    rw [hammingDist_comp_equiv]
    have hd_ext : hammingDist p₁ p₂ ≤ hammingDist (evenExtendWord p₁) (evenExtendWord p₂) := by
      rw [evenExtendWord_def, evenExtendWord_def, hammingDist_snoc_local]; omega
    rcases even_hammingDist_of_even_word (even_evenExtendWord p₁) (even_evenExtendWord p₂)
      with ⟨k, hk⟩; omega
  · rintro ⟨hcardE, hevE, hminE⟩
    let E' : Set (Fin ((2 ^ r - 1) + 1) → ZMod 2) := (reindexPowEquiv r).symm '' E
    let P : Set (Fin (2 ^ r - 1) → ZMod 2) := punctureLastWord '' E'
    have hE'_ev : ∀ x ∈ E', Even (hammingNorm x) := Set.forall_mem_image.mpr fun c hcE ↦
      (hammingNorm_comp_equiv (finPredSuccEquiv r) c).symm ▸ hevE c hcE
    have hE'_eq : evenExtendCode P = E' := by
      ext x; rw [mem_evenExtendCode_iff_local]
      refine ⟨fun ⟨hx_ev, y, hy, hinit⟩ ↦ ?_, fun hx ↦ ⟨hE'_ev x hx, x, hx, rfl⟩⟩
      have hx_s := eq_snoc_of_wordParity_eq (wordParity_eq_zero_iff_even.mpr hx_ev)
      have hy_s := eq_snoc_of_wordParity_eq (wordParity_eq_zero_iff_even.mpr (hE'_ev y hy))
      rwa [hx_s, ← hinit, ← hy_s]
    have hE_img : E = (fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P := by
      rw [hE'_eq]; change E = reindexPowEquiv r '' ((reindexPowEquiv r).symm '' E)
      rw [Set.image_image]; simp
    have hcardP : Nat.card P = 2 ^ (2 ^ r - r - 1) := by
      rw [← natCard_evenExtendCode, hE'_eq,
        Nat.card_image_of_injective (reindexPowEquiv r).symm.injective, hcardE]
    have hPn : P.Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (Nat.card_coe_set_eq P ▸ by omega)
    have hmem : ∀ p ∈ P, reindexPowEquiv r (evenExtendWord p) ∈ E := fun p hp ↦
      hE_img ▸ ⟨evenExtendWord p, evenExtendCode_def P ▸ ⟨p, hp, rfl⟩, rfl⟩
    have hminP : 3 ≤ P.hammingMinDist := by
      rw [Set.le_hammingMinDist_iff hPn]; intro p₁ hp₁ p₂ hp₂ hp_ne
      have hd4 := le_trans hminE (Set.hammingMinDist_le (hmem p₁ hp₁) (hmem p₂ hp₂)
        fun h ↦ hp_ne (evenExtendWord_injective ((reindexPowEquiv r).injective h)))
      change 4 ≤ hammingDist (evenExtendWord p₁ ∘ _) (evenExtendWord p₂ ∘ _) at hd4
      rw [hammingDist_comp_equiv, evenExtendWord_def, evenExtendWord_def,
        hammingDist_snoc_local] at hd4
      split_ifs at hd4 <;> omega
    refine ⟨P, TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mpr
      ⟨TauCeti.pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hminP, ?_⟩,
      hE_img⟩
    simp only [ZMod.card, Fintype.card_fin, hammingBallVolume_two_one, hcardP,
      Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add,
      show 2 ^ r - r - 1 + r = 2 ^ r - 1 by omega]

/-- Intrinsic cardinality, parity, and minimum-distance characterization of odd translates of
extended `1`-perfect codes of length `2 ^ r` (`2 ≤ r`). -/
theorem isOddTranslateExtendedPerfectCode_iff_odd_minDist {r : ℕ} (hr : 2 ≤ r)
    {E : Set (Fin (2 ^ r) → ZMod 2)} :
    IsOddTranslateExtendedPerfectCode r E ↔
      Nat.card E = 2 ^ (2 ^ r - r - 1) ∧ (∀ c ∈ E, Odd (hammingNorm c)) ∧
        4 ≤ E.hammingMinDist := by
  let u₀ : Fin (2 ^ r) → ZMod 2 :=
    Pi.single (M := fun _ ↦ ZMod 2) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ 1
  have hu₀_odd : Odd (hammingNorm u₀) := by simp [u₀, hammingNorm_single_one]
  have hu₀_par : wordParity u₀ = 1 := wordParity_eq_one_iff_odd.mpr hu₀_odd
  have hu₀_self : u₀ + u₀ = 0 := by ext i; exact CharTwo.add_self_eq_zero (u₀ i)
  have hiff : IsOddTranslateExtendedPerfectCode r E ↔
      IsExtendedPerfectCode r (codeTranslate u₀ E) := by
    refine ⟨fun h ↦ ?_, fun htr ↦ isOddTranslateExtendedPerfectCode_def r E ▸
      ⟨u₀, _, hu₀_odd, htr, by rw [codeTranslate_codeTranslate, hu₀_self, codeTranslate_zero]⟩⟩
    rcases isOddTranslateExtendedPerfectCode_def r E ▸ h with ⟨x, E₀, hx, hE₀, rfl⟩
    rw [← isEvenTranslateExtendedPerfectCode_iff, isEvenTranslateExtendedPerfectCode_def]
    refine ⟨u₀ + x, E₀, ?_, hE₀, codeTranslate_codeTranslate u₀ x E₀⟩
    rw [← wordParity_eq_zero_iff_even, wordParity_add, hu₀_par,
      wordParity_eq_one_iff_odd.mpr hx]; decide
  have hmin : (codeTranslate u₀ E).hammingMinDist = E.hammingMinDist :=
    codeTranslate_def u₀ E ▸
      Set.hammingMinDist_image (u₀ + ·) (fun x _ y _ _ ↦ hammingDist_add_left_zmod2 u₀ x y)
  have hpar :
      (∀ y ∈ codeTranslate u₀ E, Even (hammingNorm y)) ↔ ∀ c ∈ E, Odd (hammingNorm c) := by
    simp only [← wordParity_eq_zero_iff_even, ← wordParity_eq_one_iff_odd, codeTranslate_def,
      Set.forall_mem_image, wordParity_add, hu₀_par,
      (by decide : ∀ a : ZMod 2, 1 + a = 0 ↔ a = 1)]
  rw [hiff, isExtendedPerfectCode_iff_even_minDist hr, natCard_codeTranslate, hpar, hmin]

private theorem weightDistribution_image_extend {m : ℕ} (P : Set (Fin m → ZMod 2))
    (f : (Fin m → ZMod 2) → Fin (m + 1) → ZMod 2) (hf_inj : Function.Injective f) {i : ℕ}
    (hi_pos : 0 < i)
    (hiff : ∀ p, hammingNorm (f p) = i ↔ hammingNorm p = i ∨ hammingNorm p = i - 1) :
    (f '' P).weightDistribution i = P.weightDistribution i + P.weightDistribution (i - 1) := by
  have hfinP : P.Finite := Set.toFinite P; have hfinF : (f '' P).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfinF, Set.weightDistribution_eq_card_filter hfinP,
    Set.weightDistribution_eq_card_filter hfinP,
    show hfinF.toFinset = hfinP.toFinset.image f by ext y; simp,
    Finset.filter_image, Finset.card_image_of_injective _ hf_inj,
    show (hfinP.toFinset.filter fun p ↦ hammingNorm (f p) = i) =
      (hfinP.toFinset.filter fun p ↦ hammingNorm p = i) ∪
        (hfinP.toFinset.filter fun p ↦ hammingNorm p = i - 1) by ext p; simp [hiff, and_or_left],
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]

private theorem weightDistribution_evenExtendCode_of_even_pos_local {m : ℕ}
    (P : Set (Fin m → ZMod 2)) {i : ℕ} (hi_ev : Even i) (hi_pos : 0 < i) :
    (evenExtendCode P).weightDistribution i =
      P.weightDistribution i + P.weightDistribution (i - 1) := by
  rw [evenExtendCode_def]
  refine weightDistribution_image_extend P evenExtendWord evenExtendWord_injective hi_pos
    fun p ↦ ?_
  rw [evenExtendWord_def, hammingNorm_snoc_local]
  rcases Nat.even_or_odd (hammingNorm p) with hp_ev | hp_od
  · simp only [wordParity_eq_zero_iff_even.mpr hp_ev, ↓reduceIte, add_zero]
    rcases hi_ev with ⟨k, rfl⟩; rcases hp_ev with ⟨l, hl⟩; omega
  · simp only [wordParity_eq_one_iff_odd.mpr hp_od, one_ne_zero, ↓reduceIte]
    rcases hi_ev with ⟨k, rfl⟩; rcases hp_od with ⟨l, hl⟩; omega

private theorem weightDistribution_oddExtendCode_of_odd_local {m : ℕ} (P : Set (Fin m → ZMod 2))
    {i : ℕ} (hi_od : Odd i) :
    (oddExtendCode P).weightDistribution i =
      P.weightDistribution i + P.weightDistribution (i - 1) := by
  rw [oddExtendCode_def]
  refine weightDistribution_image_extend P oddExtendWord oddExtendWord_injective hi_od.pos
    fun p ↦ ?_
  rw [oddExtendWord_def, hammingNorm_snoc_local]
  rcases Nat.even_or_odd (hammingNorm p) with hp_ev | hp_od
  · simp only [wordParity_eq_zero_iff_even.mpr hp_ev, show (0 + 1 : ZMod 2) ≠ 0 by decide,
      ↓reduceIte]
    rcases hi_od with ⟨k, rfl⟩; rcases hp_ev with ⟨l, hl⟩; omega
  · simp only [wordParity_eq_one_iff_odd.mpr hp_od, show (1 + 1 : ZMod 2) = 0 by decide,
      ↓reduceIte, add_zero]
    rcases hi_od with ⟨k, rfl⟩; rcases hp_od with ⟨l, hl⟩; omega

private theorem choose_two_pow_succ (r k : ℕ) :
    (2 ^ r).choose (k + 1) = (2 ^ r - 1).choose (k + 1) + (2 ^ r - 1).choose k := by
  simpa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.add_comm] using
    Nat.choose_succ_succ (2 ^ r - 1) k

/-- Consecutive sum `alphaVal r i + alphaVal r (i - 1)` for `0 < i` via Pascal's identity. -/
theorem alphaVal_add_pred {r i : ℕ} (hi_pos : 0 < i) :
    alphaVal r i + alphaVal r (i - 1) =
      (((2 ^ r).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
        ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
        (2 ^ r : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [alphaVal_def, choose_two_pow_succ, Nat.add_sub_cancel, Nat.cast_add]; ring

/-- Consecutive sum `betaVal r i + betaVal r (i - 1)` for `0 < i` via Pascal's identity. -/
theorem betaVal_add_pred {r i : ℕ} (hi_pos : 0 < i) :
    betaVal r i + betaVal r (i - 1) =
      (((2 ^ r).choose i : ℚ) -
        ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
        (2 ^ r : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [betaVal_def, choose_two_pow_succ, Nat.add_sub_cancel, Nat.cast_add]; ring

private theorem isZeroedCode_image_reindex_evenExtendCode {r : ℕ}
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} :
    IsZeroedCode ((fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P) ↔
      IsZeroedCode P := by
  have h0' : punctureLastWord (0 : Fin ((2 ^ r - 1) + 1) → ZMod 2) = 0 := by
    rw [punctureLastWord_def]; rfl
  simp only [isZeroedCode_iff, Set.mem_image]
  refine ⟨fun ⟨x, hx, h0⟩ ↦ ?_, fun h0 ↦
    ⟨0, mem_evenExtendCode_iff_local.mpr ⟨by simp, by simpa [h0'] using h0⟩, rfl⟩⟩
  obtain rfl : x = 0 := by ext k; simpa using congr_fun h0 (finPredSuccEquiv r k)
  simpa [h0'] using (mem_evenExtendCode_iff_local.mp hx).2

private theorem weightDistribution_image_reindexPowEquiv (r : ℕ)
    (S : Set (Fin ((2 ^ r - 1) + 1) → ZMod 2)) (w : ℕ) :
    ((fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' S).weightDistribution w =
      S.weightDistribution w :=
  TauCeti.weightDistribution_image S (reindexPowEquiv r)
    (fun x ↦ hammingNorm_comp_equiv (finPredSuccEquiv r).symm x) w

/-- Closed-form weight distribution of any zeroed extended `1`-perfect code of length `2 ^ r`. -/
theorem thm_wd_extended_perfect_zeroed {r : ℕ} (hr : 2 ≤ r)
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsExtendedPerfectCode r C) (h0 : IsZeroedCode C) :
    C.weightDistribution 0 = 1 ∧ (∀ i, Odd i → C.weightDistribution i = 0) ∧
      ∀ i, Even i → 0 < i →
        (C.weightDistribution i : ℚ) = alphaVal r i + alphaVal r (i - 1) ∧
          (C.weightDistribution i : ℚ) = (((2 ^ r).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
            ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
            (2 ^ r : ℚ) := by
  rcases isExtendedPerfectCode_def r C ▸ hC with ⟨P, hP, rfl⟩
  have h0P : IsZeroedCode P := isZeroedCode_image_reindex_evenExtendCode.mp h0
  refine ⟨Set.weightDistribution_zero (isZeroedCode_iff.mp h0), fun i hi ↦ ?_, fun i he hp ↦ ?_⟩
  · rw [weightDistribution_image_reindexPowEquiv]
    exact weightDistribution_eq_zero_of_forall_ne fun y hy hwy ↦
      (Nat.not_even_iff_odd.mpr hi) (hwy ▸ (mem_evenExtendCode_iff_local.mp hy).1)
  · rw [weightDistribution_image_reindexPowEquiv,
      weightDistribution_evenExtendCode_of_even_pos_local P he hp, Nat.cast_add,
      weightDistribution_perfectCode_zeroed hr hP h0P i,
      weightDistribution_perfectCode_zeroed hr hP h0P (i - 1)]
    exact ⟨rfl, alphaVal_add_pred hp⟩

/-- Closed-form weight distribution of any odd translate of an extended `1`-perfect code. -/
theorem thm_wd_extended_perfect_odd_translate {r : ℕ} (hr : 2 ≤ r)
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsOddTranslateExtendedPerfectCode r C) :
    (∀ i, Even i → C.weightDistribution i = 0) ∧
      ∀ i, Odd i →
        (C.weightDistribution i : ℚ) = (((2 ^ r).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
          ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
          (2 ^ r : ℚ) ∧
          (C.weightDistribution i : ℚ) = ((2 ^ r).choose i : ℚ) / (2 ^ r : ℚ) := by
  rcases isOddTranslateExtendedPerfectCode_iff_oddExtend.mp hC with ⟨P, hP, rfl⟩
  refine ⟨fun i hi ↦ ?_, fun i hi_od ↦ ?_⟩
  · rw [weightDistribution_image_reindexPowEquiv]
    exact weightDistribution_eq_zero_of_forall_ne fun y hy hwy ↦
      (Nat.not_even_iff_odd.mpr (hwy ▸ (mem_oddExtendCode_iff_local.mp hy).1)) hi
  · have hdelta0 :
        (deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) = 0 := by
      exact_mod_cast deltaVal_add_pred_of_odd (2 ^ (r - 1) - 1) hi_od
    rw [weightDistribution_image_reindexPowEquiv,
      weightDistribution_oddExtendCode_of_odd_local P hi_od, Nat.cast_add]
    by_cases h0P : IsZeroedCode P
    · rw [weightDistribution_perfectCode_zeroed hr hP h0P i,
        weightDistribution_perfectCode_zeroed hr hP h0P (i - 1), alphaVal_add_pred hi_od.pos]
      exact ⟨rfl, by rw [hdelta0]; ring⟩
    · rw [weightDistribution_perfectCode_nonzeroed hr hP h0P i,
        weightDistribution_perfectCode_nonzeroed hr hP h0P (i - 1), betaVal_add_pred hi_od.pos,
        hdelta0]
      constructor <;> ring

/-- Closed-form weight distribution of any even non-zeroed extended `1`-perfect code. -/
theorem thm_wd_extended_perfect_even_nonzeroed {r : ℕ} (hr : 2 ≤ r)
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsExtendedPerfectCode r C) (h0 : ¬IsZeroedCode C) :
    (∀ i, Odd i → C.weightDistribution i = 0) ∧ C.weightDistribution 0 = 0 ∧
      ∀ i, Even i → 0 < i →
        (C.weightDistribution i : ℚ) = betaVal r i + betaVal r (i - 1) ∧
          (C.weightDistribution i : ℚ) = (((2 ^ r).choose i : ℚ) -
            ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) + (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) /
            (2 ^ r : ℚ) := by
  rcases isExtendedPerfectCode_def r C ▸ hC with ⟨P, hP, rfl⟩
  have h0P : ¬IsZeroedCode P := fun hp ↦ h0 (isZeroedCode_image_reindex_evenExtendCode.mpr hp)
  refine ⟨fun i hi ↦ ?_, weightDistribution_zero_eq_zero_of_not_isZeroedCode h0, fun i he hp ↦ ?_⟩
  · rw [weightDistribution_image_reindexPowEquiv]
    exact weightDistribution_eq_zero_of_forall_ne fun y hy hwy ↦
      (Nat.not_even_iff_odd.mpr hi) (hwy ▸ (mem_evenExtendCode_iff_local.mp hy).1)
  · rw [weightDistribution_image_reindexPowEquiv,
      weightDistribution_evenExtendCode_of_even_pos_local P he hp, Nat.cast_add,
      weightDistribution_perfectCode_nonzeroed hr hP h0P i,
      weightDistribution_perfectCode_nonzeroed hr hP h0P (i - 1)]
    exact ⟨rfl, betaVal_add_pred hp⟩

end Papers.arxiv_2605_12148
