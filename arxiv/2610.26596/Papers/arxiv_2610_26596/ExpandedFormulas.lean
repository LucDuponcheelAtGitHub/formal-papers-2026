module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26596.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expanded Binomial Excursion Formulas for Jump Pairs `(+6, -q)` and `(+7, -q)`

Explicit ordinary-binomial formulas for weak (`n ≥ 0`) and strict (`n ≥ 1`) rational Dyck excursion
counts across all jump pairs `+6` and `-q` (`1 ≤ q < 6`) and `+7` and `-q` (`1 ≤ q < 7`), together
with greatest-common-divisor walk-cardinality normalizations for `(6, 2)`, `(6, 3)`, and `(6, 4)`,
proved under standard Lean axioms from the shifted binomial convolution identities of
`arXiv:2610.26596v1`.

## Main declarations

- `Papers.arxiv_2610_26596.weakExcursionCount_6_1`, `strictExcursionCount_6_1`,
  `weakExcursionCount_6_2`, `strictExcursionCount_6_2`, `weakExcursionCount_6_3`,
  `strictExcursionCount_6_3`, `weakExcursionCount_6_4`, `strictExcursionCount_6_4`,
  `weakExcursionCount_6_5`, `strictExcursionCount_6_5`: expanded weak and strict binomial excursion
  identities for jump pairs `(+6, -q)` with `1 ≤ q ≤ 5`.
- `Papers.arxiv_2610_26596.weakExcursionCount_7_1`, `strictExcursionCount_7_1`,
  `weakExcursionCount_7_2`, `strictExcursionCount_7_2`, `weakExcursionCount_7_3`,
  `strictExcursionCount_7_3`, `weakExcursionCount_7_4`, `strictExcursionCount_7_4`,
  `weakExcursionCount_7_5`, `strictExcursionCount_7_5`, `weakExcursionCount_7_6`,
  `strictExcursionCount_7_6`: expanded weak and strict binomial excursion identities for jump pairs
  `(+7, -q)` with `1 ≤ q ≤ 6`.

## Source correspondence

- Appendix A:
  - `\label{eqexpanded9}`, `\label{eqexpanded10}`: `weakExcursionCount_6_1`,
    `strictExcursionCount_6_1`
  - `\label{eqexpanded11}`, `\label{eqexpanded12}`: `weakExcursionCount_6_2`,
    `strictExcursionCount_6_2`
  - `\label{eqexpanded13}`, `\label{eqexpanded14}`: `weakExcursionCount_6_3`,
    `strictExcursionCount_6_3`
  - `\label{eqexpanded15}`, `\label{eqexpanded16}`: `weakExcursionCount_6_4`,
    `strictExcursionCount_6_4`
  - `\label{eqexpanded17}`, `\label{eqexpanded18}`: `weakExcursionCount_6_5`,
    `strictExcursionCount_6_5`
  - `\label{eqexpanded19}`, `\label{eqexpanded20}`: `weakExcursionCount_7_1`,
    `strictExcursionCount_7_1`
  - `\label{eqexpanded21}`, `\label{eqexpanded22}`: `weakExcursionCount_7_2`,
    `strictExcursionCount_7_2`
  - `\label{eqexpanded23}`, `\label{eqexpanded24}`: `weakExcursionCount_7_3`,
    `strictExcursionCount_7_3`
  - `\label{eqexpanded25}`, `\label{eqexpanded26}`: `weakExcursionCount_7_4`,
    `strictExcursionCount_7_4`
  - `\label{eqexpanded27}`, `\label{eqexpanded28}`: `weakExcursionCount_7_5`,
    `strictExcursionCount_7_5`
  - `\label{eqexpanded29}`, `\label{eqexpanded30}`: `weakExcursionCount_7_6`,
    `strictExcursionCount_7_6`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

/-! ### Executable Partition-List Reduction and Tuple-Product Unrolling -/

private def factProdAux : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | r + 1, l => factProdAux r l * (l.count (r + 1)).factorial

private theorem icc_one_succ (q : ℕ) :
    Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem prod_icc_count_eq_factProdAux (q : ℕ) (l : List ℕ) :
    (∏ r ∈ Finset.Icc 1 q, (l.count r).factorial) = factProdAux q l := by
  induction q with
  | zero => simp [factProdAux]
  | succ q ih => rw [icc_one_succ, Finset.prod_insert (by simp), ih, mul_comm]; rfl

private theorem partMultFactProd_eq_factProdAux {q : ℕ} (μ : Nat.Partition q) :
    partMultFactProd μ = factProdAux q (partList μ) := by
  rw [partMultFactProd_def, ← prod_icc_count_eq_factProdAux]
  refine Finset.prod_congr rfl fun r _ ↦ congrArg Nat.factorial ?_
  rw [partMult_def, ← Multiset.sort_eq μ.parts (· ≥ ·), Multiset.coe_count, partList_def]

private theorem factProdAux_singleton (q c : ℕ) : factProdAux q [c] = 1 := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [factProdAux, ih, one_mul]; by_cases h : c = q + 1 <;> simp [h]

private def listDeltaShift (p q : ℕ) (σ : ℤ) (l : List ℕ) : ℕ :=
  (l.map (fun r ↦ kResidue p q r σ)).sum / q

private theorem fin_sum_list_get_nat (l : List ℕ) (f : ℕ → ℕ) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change (∑ j : Fin (tl.length + 1), f ((a :: tl).get j)) = (List.map f (a :: tl)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]; rfl

private theorem deltaShift_eq_listDeltaShift (p : ℕ) {q : ℕ} (μ : Nat.Partition q) (σ : ℤ) :
    deltaShift p q μ σ = listDeltaShift p q σ (partList μ) := by
  rw [deltaShift_def, listDeltaShift, ← fin_sum_list_get_nat (partList μ)]; rfl

private noncomputable def binomFactor (p q r : ℕ) (σ : ℤ) (m : ℕ) : ℚ :=
  let K := (((p + q : ℕ) : ℤ) * (m : ℤ) + aOffset p q r σ).toNat
  (K.choose (q * m + kResidue p q r σ) : ℚ) / (K : ℚ)

private noncomputable def listTupleSum (p q n : ℕ) (σ : ℤ) (l : List ℕ) : ℚ :=
  ∑ v ∈ tupleSumInt l.length ((n : ℤ) - (listDeltaShift p q σ l : ℤ)),
    ∏ j : Fin l.length, binomFactor p q (l.get j) σ (v j)

private noncomputable def weakListTerm (p q n : ℕ) (l : List ℕ) : ℚ :=
  ((-1 : ℚ) ^ (l.length - 1) / (factProdAux q l : ℚ)) * listTupleSum p q n 1 l

private noncomputable def strictListTerm (p q n : ℕ) (l : List ℕ) : ℚ :=
  (1 / (factProdAux q l : ℚ)) * listTupleSum p q n (-1) l

private theorem weakExcursionCount_eq_list_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (n : ℕ) :
    (weakExcursionCount p q n : ℚ) = ((sortedPartitions q).map (weakListTerm p q n)).sum := by
  rw [weakExcursionCount_eq_shifted_binomial hp hq hpq n,
    ← sum_partition_eq_sum_sortedPartitions q (weakListTerm p q n)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only [weakListTerm, listTupleSum, binomFactor]
  rw [partMultFactProd_eq_factProdAux μ, deltaShift_eq_listDeltaShift p μ 1]; rfl

private theorem strictExcursionCount_eq_list_sum {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) = ((sortedPartitions q).map (strictListTerm p q n)).sum := by
  rw [strictExcursionCount_eq_shifted_binomial hp hq hpq hn,
    ← sum_partition_eq_sum_sortedPartitions q (strictListTerm p q n)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only [strictListTerm, listTupleSum, binomFactor]
  rw [partMultFactProd_eq_factProdAux μ, deltaShift_eq_listDeltaShift p μ (-1)]; rfl

private theorem tupleSumInt_one_natCast (n : ℕ) : tupleSumInt 1 (n : ℤ) = {fun _ ↦ n} := by
  ext v; rw [mem_tupleSumInt, Finset.mem_singleton, Fin.sum_univ_one]
  exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ Int.ofNat.inj h, fun h ↦ by rw [h]⟩

private theorem binomFactor_eq_nat {p q r h a k : ℕ} {σ : ℤ} (hh : p + q = h)
    (hk : kResidue p q r σ = k) (ha : aOffset p q r σ = (a : ℤ)) (m : ℕ) :
    binomFactor p q r σ m = ((h * m + a).choose (q * m + k) : ℚ) / ((h * m + a : ℕ) : ℚ) := by
  dsimp only [binomFactor]
  have hK : (((p + q : ℕ) : ℤ) * (m : ℤ) + aOffset p q r σ).toNat = h * m + a := by
    rw [hh, ha, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  rw [hK, hk]

private theorem weakListTerm_singleton {p q : ℕ} (h n : ℕ) (hq : 0 < q := by decide)
    (hpq : Nat.Coprime p q := by decide) (hh : p + q = h := by decide) :
    weakListTerm p q n [q] = (((h * n + 1).choose (q * n) : ℚ) / ((h * n + 1 : ℕ) : ℚ)) := by
  have hk : kResidue p q q 1 = 0 := kResidue_eq_of_lt_dvd hpq hq ⟨1, by ring⟩
  have ha : aOffset p q q 1 = (1 : ℕ) := by
    rw [aOffset_def, hk, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_one,
      Int.ediv_self (Nat.cast_ne_zero.mpr hq.ne')]
  have hdel : listDeltaShift p q 1 [q] = 0 := by simp [listDeltaShift, hk]
  have hbf := binomFactor_eq_nat hh hk ha n; rw [add_zero] at hbf
  simp only [weakListTerm, listTupleSum, factProdAux_singleton, List.length_singleton,
    Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, hdel, Nat.cast_zero, sub_zero,
    tupleSumInt_one_natCast, Finset.sum_singleton, Fin.prod_univ_one]
  exact hbf

private theorem strictListTerm_singleton {p q n : ℕ} (h : ℕ) (hn : 1 ≤ n)
    (hp : 0 < p := by decide) (hq : 0 < q := by decide) (hh : p + q = h := by decide) :
    strictListTerm p q n [q] = (((h * n - 1).choose (q * n) : ℚ) / ((h * n - 1 : ℕ) : ℚ)) := by
  have hk : kResidue p q q (-1) = 0 := kResidue_self_neg_one p q
  have ha : aOffset p q q (-1) = -1 := aOffset_self_neg_one p hq
  have hdel : listDeltaShift p q (-1) [q] = 0 := by simp [listDeltaShift]
  have hpos : 1 ≤ h * n := Nat.mul_pos (by omega) hn
  have hK : (((p + q : ℕ) : ℤ) * (n : ℤ) + aOffset p q q (-1)).toNat = h * n - 1 := by
    rw [hh, ha, (show (h : ℤ) * (n : ℤ) + (-1) = ((h * n - 1 : ℕ) : ℤ) by omega),
      Int.toNat_natCast]
  simp only [strictListTerm, listTupleSum, factProdAux_singleton, List.length_singleton,
    Nat.cast_one, div_one, one_mul, hdel, Nat.cast_zero, sub_zero, tupleSumInt_one_natCast,
    Finset.sum_singleton, Fin.prod_univ_one]
  change binomFactor p q q (-1) n = _
  dsimp only [binomFactor]; rw [hK, hk, add_zero]

private theorem weakExcursionCount_one {p : ℕ} (h n : ℕ) (hp : 0 < p := by decide)
    (hh : p + 1 = h := by decide) :
    (weakExcursionCount p 1 n : ℚ) = (((h * n + 1).choose n : ℚ) / ((h * n + 1 : ℕ) : ℚ)) := by
  have h1 : sortedPartitions 1 = [[1]] := rfl
  rw [weakExcursionCount_eq_list_sum hp Nat.zero_lt_one (Nat.coprime_one_right p) n, h1,
    List.map_singleton, List.sum_singleton,
    weakListTerm_singleton h n Nat.zero_lt_one (Nat.coprime_one_right p) hh, one_mul]

private theorem strictExcursionCount_one {p n : ℕ} (h : ℕ) (hn : 1 ≤ n) (hp : 0 < p := by decide)
    (hh : p + 1 = h := by decide) :
    (strictExcursionCount p 1 n : ℚ) = (((h * n - 1).choose n : ℚ) / ((h * n - 1 : ℕ) : ℚ)) := by
  have h1 : sortedPartitions 1 = [[1]] := rfl
  rw [strictExcursionCount_eq_list_sum hp Nat.zero_lt_one (Nat.coprime_one_right p) hn, h1,
    List.map_singleton, List.sum_singleton,
    strictListTerm_singleton h hn hp Nat.zero_lt_one hh, one_mul]

private def FactorSpec (p q h r : ℕ) (σ : ℤ) (a k : ℕ) : Prop :=
  kResidue p q r σ = k ∧
    ∀ m : ℕ, binomFactor p q r σ m =
      ((h * m + a).choose (q * m + k) : ℚ) / ((h * m + a : ℕ) : ℚ)

private theorem mk_factorSpec {p q h r a k : ℕ} {σ : ℤ}
    (hpq : Nat.Coprime p q := by decide) (hh : p + q = h := by decide)
    (hk_lt : k < q := by decide)
    (hdvd : ((p : ℤ) * (k : ℤ) + σ * (r : ℤ)) % (q : ℤ) = 0 := by decide)
    (ha_eq : ((h : ℤ) * (k : ℤ) + σ * (r : ℤ)) / (q : ℤ) = (a : ℤ) := by decide) :
    FactorSpec p q h r σ a k :=
  let hk := kResidue_eq_of_lt_dvd hpq hk_lt (Int.dvd_iff_emod_eq_zero.mpr hdvd)
  ⟨hk, binomFactor_eq_nat hh hk (by rw [aOffset_def, hh, hk, ha_eq])⟩

private theorem fin_prod_two (f : Fin 2 → ℚ) : (∏ j : Fin 2, f j) = f 0 * f 1 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]; rfl

private theorem fin_prod_three (f : Fin 3 → ℚ) : (∏ j : Fin 3, f j) = f 0 * f 1 * f 2 := by
  rw [Fin.prod_univ_castSucc, fin_prod_two]; rfl

private theorem fin_prod_four (f : Fin 4 → ℚ) : (∏ j : Fin 4, f j) = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_castSucc, fin_prod_three]; rfl

private theorem fin_prod_five (f : Fin 5 → ℚ) :
    (∏ j : Fin 5, f j) = f 0 * f 1 * f 2 * f 3 * f 4 := by
  rw [Fin.prod_univ_castSucc, fin_prod_four]; rfl

private theorem fin_prod_six (f : Fin 6 → ℚ) :
    (∏ j : Fin 6, f j) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [Fin.prod_univ_castSucc, fin_prod_five]; rfl

private theorem listTupleSum_two {p q h n r₀ r₁ a₀ k₀ a₁ k₁ : ℕ} {σ : ℤ} (δ : ℤ)
    (f₀ : FactorSpec p q h r₀ σ a₀ k₀) (f₁ : FactorSpec p q h r₁ σ a₁ k₁)
    (hδ : (((k₀ + k₁) / q : ℕ) : ℤ) = δ := by decide) :
    listTupleSum p q n σ [r₀, r₁] =
      ∑ v ∈ tupleSumInt 2 ((n : ℤ) - δ),
        (((h * v 0 + a₀).choose (q * v 0 + k₀) : ℚ) / ((h * v 0 + a₀ : ℕ) : ℚ)) *
          (((h * v 1 + a₁).choose (q * v 1 + k₁) : ℚ) / ((h * v 1 + a₁ : ℕ) : ℚ)) := by
  have hdel : (listDeltaShift p q σ [r₀, r₁] : ℤ) = δ := by
    simp only [listDeltaShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      f₀.1, f₁.1, hδ]
  simp only [listTupleSum, List.length_cons, List.length_nil, hdel]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [fin_prod_two]
  change binomFactor p q r₀ σ (v 0) * binomFactor p q r₁ σ (v 1) = _; rw [f₀.2, f₁.2]

private theorem listTupleSum_three {p q h n r₀ r₁ r₂ a₀ k₀ a₁ k₁ a₂ k₂ : ℕ} {σ : ℤ} (δ : ℤ)
    (f₀ : FactorSpec p q h r₀ σ a₀ k₀) (f₁ : FactorSpec p q h r₁ σ a₁ k₁)
    (f₂ : FactorSpec p q h r₂ σ a₂ k₂)
    (hδ : (((k₀ + (k₁ + k₂)) / q : ℕ) : ℤ) = δ := by decide) :
    listTupleSum p q n σ [r₀, r₁, r₂] =
      ∑ v ∈ tupleSumInt 3 ((n : ℤ) - δ),
        (((h * v 0 + a₀).choose (q * v 0 + k₀) : ℚ) / ((h * v 0 + a₀ : ℕ) : ℚ)) *
          (((h * v 1 + a₁).choose (q * v 1 + k₁) : ℚ) / ((h * v 1 + a₁ : ℕ) : ℚ)) *
          (((h * v 2 + a₂).choose (q * v 2 + k₂) : ℚ) / ((h * v 2 + a₂ : ℕ) : ℚ)) := by
  have hdel : (listDeltaShift p q σ [r₀, r₁, r₂] : ℤ) = δ := by
    simp only [listDeltaShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      f₀.1, f₁.1, f₂.1, hδ]
  simp only [listTupleSum, List.length_cons, List.length_nil, hdel]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [fin_prod_three]
  change binomFactor p q r₀ σ (v 0) * binomFactor p q r₁ σ (v 1) * binomFactor p q r₂ σ (v 2) = _
  rw [f₀.2, f₁.2, f₂.2]

private theorem listTupleSum_four {p q h n r₀ r₁ r₂ r₃ a₀ k₀ a₁ k₁ a₂ k₂ a₃ k₃ : ℕ} {σ : ℤ}
    (δ : ℤ) (f₀ : FactorSpec p q h r₀ σ a₀ k₀) (f₁ : FactorSpec p q h r₁ σ a₁ k₁)
    (f₂ : FactorSpec p q h r₂ σ a₂ k₂) (f₃ : FactorSpec p q h r₃ σ a₃ k₃)
    (hδ : (((k₀ + (k₁ + (k₂ + k₃))) / q : ℕ) : ℤ) = δ := by decide) :
    listTupleSum p q n σ [r₀, r₁, r₂, r₃] =
      ∑ v ∈ tupleSumInt 4 ((n : ℤ) - δ),
        (((h * v 0 + a₀).choose (q * v 0 + k₀) : ℚ) / ((h * v 0 + a₀ : ℕ) : ℚ)) *
          (((h * v 1 + a₁).choose (q * v 1 + k₁) : ℚ) / ((h * v 1 + a₁ : ℕ) : ℚ)) *
          (((h * v 2 + a₂).choose (q * v 2 + k₂) : ℚ) / ((h * v 2 + a₂ : ℕ) : ℚ)) *
          (((h * v 3 + a₃).choose (q * v 3 + k₃) : ℚ) / ((h * v 3 + a₃ : ℕ) : ℚ)) := by
  have hdel : (listDeltaShift p q σ [r₀, r₁, r₂, r₃] : ℤ) = δ := by
    simp only [listDeltaShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      f₀.1, f₁.1, f₂.1, f₃.1, hδ]
  simp only [listTupleSum, List.length_cons, List.length_nil, hdel]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [fin_prod_four]
  change binomFactor p q r₀ σ (v 0) * binomFactor p q r₁ σ (v 1) *
    binomFactor p q r₂ σ (v 2) * binomFactor p q r₃ σ (v 3) = _
  rw [f₀.2, f₁.2, f₂.2, f₃.2]

private theorem listTupleSum_five {p q h n r₀ r₁ r₂ r₃ r₄ a₀ k₀ a₁ k₁ a₂ k₂ a₃ k₃ a₄ k₄ : ℕ}
    {σ : ℤ} (δ : ℤ) (f₀ : FactorSpec p q h r₀ σ a₀ k₀) (f₁ : FactorSpec p q h r₁ σ a₁ k₁)
    (f₂ : FactorSpec p q h r₂ σ a₂ k₂) (f₃ : FactorSpec p q h r₃ σ a₃ k₃)
    (f₄ : FactorSpec p q h r₄ σ a₄ k₄)
    (hδ : (((k₀ + (k₁ + (k₂ + (k₃ + k₄)))) / q : ℕ) : ℤ) = δ := by decide) :
    listTupleSum p q n σ [r₀, r₁, r₂, r₃, r₄] =
      ∑ v ∈ tupleSumInt 5 ((n : ℤ) - δ),
        (((h * v 0 + a₀).choose (q * v 0 + k₀) : ℚ) / ((h * v 0 + a₀ : ℕ) : ℚ)) *
          (((h * v 1 + a₁).choose (q * v 1 + k₁) : ℚ) / ((h * v 1 + a₁ : ℕ) : ℚ)) *
          (((h * v 2 + a₂).choose (q * v 2 + k₂) : ℚ) / ((h * v 2 + a₂ : ℕ) : ℚ)) *
          (((h * v 3 + a₃).choose (q * v 3 + k₃) : ℚ) / ((h * v 3 + a₃ : ℕ) : ℚ)) *
          (((h * v 4 + a₄).choose (q * v 4 + k₄) : ℚ) / ((h * v 4 + a₄ : ℕ) : ℚ)) := by
  have hdel : (listDeltaShift p q σ [r₀, r₁, r₂, r₃, r₄] : ℤ) = δ := by
    simp only [listDeltaShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      f₀.1, f₁.1, f₂.1, f₃.1, f₄.1, hδ]
  simp only [listTupleSum, List.length_cons, List.length_nil, hdel]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [fin_prod_five]
  change binomFactor p q r₀ σ (v 0) * binomFactor p q r₁ σ (v 1) *
    binomFactor p q r₂ σ (v 2) * binomFactor p q r₃ σ (v 3) * binomFactor p q r₄ σ (v 4) = _
  rw [f₀.2, f₁.2, f₂.2, f₃.2, f₄.2]

private theorem listTupleSum_six {p q h n r₀ a₀ k₀ : ℕ} {σ : ℤ} (δ : ℤ)
    (f₀ : FactorSpec p q h r₀ σ a₀ k₀)
    (hδ : (((k₀ + (k₀ + (k₀ + (k₀ + (k₀ + k₀))))) / q : ℕ) : ℤ) = δ := by decide) :
    listTupleSum p q n σ [r₀, r₀, r₀, r₀, r₀, r₀] =
      ∑ v ∈ tupleSumInt 6 ((n : ℤ) - δ),
        (((h * v 0 + a₀).choose (q * v 0 + k₀) : ℚ) / ((h * v 0 + a₀ : ℕ) : ℚ)) *
          (((h * v 1 + a₀).choose (q * v 1 + k₀) : ℚ) / ((h * v 1 + a₀ : ℕ) : ℚ)) *
          (((h * v 2 + a₀).choose (q * v 2 + k₀) : ℚ) / ((h * v 2 + a₀ : ℕ) : ℚ)) *
          (((h * v 3 + a₀).choose (q * v 3 + k₀) : ℚ) / ((h * v 3 + a₀ : ℕ) : ℚ)) *
          (((h * v 4 + a₀).choose (q * v 4 + k₀) : ℚ) / ((h * v 4 + a₀ : ℕ) : ℚ)) *
          (((h * v 5 + a₀).choose (q * v 5 + k₀) : ℚ) / ((h * v 5 + a₀ : ℕ) : ℚ)) := by
  have hdel : (listDeltaShift p q σ [r₀, r₀, r₀, r₀, r₀, r₀] : ℤ) = δ := by
    simp only [listDeltaShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      f₀.1, hδ]
  simp only [listTupleSum, List.length_cons, List.length_nil, hdel]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [fin_prod_six]
  change binomFactor p q r₀ σ (v 0) * binomFactor p q r₀ σ (v 1) *
    binomFactor p q r₀ σ (v 2) * binomFactor p q r₀ σ (v 3) *
    binomFactor p q r₀ σ (v 4) * binomFactor p q r₀ σ (v 5) = _
  rw [f₀.2, f₀.2, f₀.2, f₀.2, f₀.2, f₀.2]

private theorem weakTerm_coef {q : ℕ} {l : List ℕ} (z : ℕ) (n : ℕ) {p : ℕ}
    (hz : factProdAux q l = z := by rfl) :
    weakListTerm p q n l =
      ((-1 : ℚ) ^ (l.length - 1) / (z : ℚ)) * listTupleSum p q n 1 l := by
  rw [weakListTerm, hz]

private theorem strictTerm_coef {q : ℕ} {l : List ℕ} (z : ℕ) (n : ℕ) {p : ℕ}
    (hz : factProdAux q l = z := by rfl) :
    strictListTerm p q n l = (1 / (z : ℚ)) * listTupleSum p q n (-1) l := by
  rw [strictListTerm, hz]

/-! ### Expanded Formulas for Steps `+6` and `-q` (`1 ≤ q ≤ 5`) -/

/-- Explicit binomial formula for weak excursions of size `n` with jumps `+6` and `-1`. -/
theorem weakExcursionCount_6_1 (n : ℕ) :
    (weakExcursionCount 6 1 n : ℚ) = (((7 * n + 1).choose n : ℚ) / ((7 * n + 1 : ℕ) : ℚ)) :=
  weakExcursionCount_one 7 n

/-- Explicit binomial formula for strict excursions of size `n ≥ 1` with jumps `+6` and `-1`. -/
theorem strictExcursionCount_6_1 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 6 1 n : ℚ) = (((7 * n - 1).choose n : ℚ) / ((7 * n - 1 : ℕ) : ℚ)) :=
  strictExcursionCount_one 7 hn

/-- Normalization to `(+3, -1)` and explicit binomial formula for weak excursions of size `n` with
jumps `+6` and `-2` (length `4 * n`). -/
theorem weakExcursionCount_6_2 (n : ℕ) :
    (Fintype.card { w : JumpWalk 6 2 (4 * n) // IsWeakExcursion w } : ℚ) =
        (weakExcursionCount 3 1 n : ℚ) ∧
      (weakExcursionCount 3 1 n : ℚ) = (((4 * n + 1).choose n : ℚ) / ((4 * n + 1 : ℕ) : ℚ)) :=
  ⟨by exact_mod_cast card_weakExcursion_6_2_eq n, weakExcursionCount_one 4 n⟩

/-- Normalization to `(+3, -1)` and explicit binomial formula for strict excursions of size `n ≥ 1`
with jumps `+6` and `-2` (length `4 * n`). -/
theorem strictExcursionCount_6_2 {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card { w : JumpWalk 6 2 (4 * n) // IsStrictExcursion w } : ℚ) =
        (strictExcursionCount 3 1 n : ℚ) ∧
      (strictExcursionCount 3 1 n : ℚ) = (((4 * n - 1).choose n : ℚ) / ((4 * n - 1 : ℕ) : ℚ)) :=
  ⟨by exact_mod_cast card_strictExcursion_6_2_eq n, strictExcursionCount_one 4 hn⟩

/-- Normalization to `(+2, -1)` and explicit binomial formula for weak excursions of size `n` with
jumps `+6` and `-3` (length `3 * n`). -/
theorem weakExcursionCount_6_3 (n : ℕ) :
    (Fintype.card { w : JumpWalk 6 3 (3 * n) // IsWeakExcursion w } : ℚ) =
        (weakExcursionCount 2 1 n : ℚ) ∧
      (weakExcursionCount 2 1 n : ℚ) = (((3 * n + 1).choose n : ℚ) / ((3 * n + 1 : ℕ) : ℚ)) :=
  ⟨by exact_mod_cast card_weakExcursion_6_3_eq n, weakExcursionCount_one 3 n⟩

/-- Normalization to `(+2, -1)` and explicit binomial formula for strict excursions of size `n ≥ 1`
with jumps `+6` and `-3` (length `3 * n`). -/
theorem strictExcursionCount_6_3 {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card { w : JumpWalk 6 3 (3 * n) // IsStrictExcursion w } : ℚ) =
        (strictExcursionCount 2 1 n : ℚ) ∧
      (strictExcursionCount 2 1 n : ℚ) = (((3 * n - 1).choose n : ℚ) / ((3 * n - 1 : ℕ) : ℚ)) :=
  ⟨by exact_mod_cast card_strictExcursion_6_3_eq n, strictExcursionCount_one 3 hn⟩

/-- Normalization to `(+3, -2)` and explicit two-partition binomial formula for weak excursions of
size `n` with jumps `+6` and `-4` (length `5 * n`). -/
theorem weakExcursionCount_6_4 (n : ℕ) :
    (Fintype.card { w : JumpWalk 6 4 (5 * n) // IsWeakExcursion w } : ℚ) =
        (weakExcursionCount 3 2 n : ℚ) ∧
      (weakExcursionCount 3 2 n : ℚ) =
        (((5 * n + 1).choose (2 * n) : ℚ) / ((5 * n + 1 : ℕ) : ℚ)) -
          (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
            (((5 * v 0 + 3).choose (2 * v 0 + 1) : ℚ) / ((5 * v 0 + 3 : ℕ) : ℚ)) *
              (((5 * v 1 + 3).choose (2 * v 1 + 1) : ℚ) / ((5 * v 1 + 3 : ℕ) : ℚ))) := by
  refine ⟨by exact_mod_cast card_weakExcursion_6_4_eq n, ?_⟩
  have hpart : sortedPartitions 2 = [[2], [1, 1]] := rfl
  have f1 : FactorSpec 3 2 5 1 1 3 1 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 5 n, weakTerm_coef 2 n, listTupleSum_two 1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_ofNat]; ring

/-- Normalization to `(+3, -2)` and explicit two-partition binomial formula for strict excursions of
size `n ≥ 1` with jumps `+6` and `-4` (length `5 * n`). -/
theorem strictExcursionCount_6_4 {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card { w : JumpWalk 6 4 (5 * n) // IsStrictExcursion w } : ℚ) =
        (strictExcursionCount 3 2 n : ℚ) ∧
      (strictExcursionCount 3 2 n : ℚ) =
        (((5 * n - 1).choose (2 * n) : ℚ) / ((5 * n - 1 : ℕ) : ℚ)) +
          (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
            (((5 * v 0 + 2).choose (2 * v 0 + 1) : ℚ) / ((5 * v 0 + 2 : ℕ) : ℚ)) *
              (((5 * v 1 + 2).choose (2 * v 1 + 1) : ℚ) / ((5 * v 1 + 2 : ℕ) : ℚ))) := by
  refine ⟨by exact_mod_cast card_strictExcursion_6_4_eq n, ?_⟩
  have hpart : sortedPartitions 2 = [[2], [1, 1]] := rfl
  have f1 : FactorSpec 3 2 5 1 (-1) 2 1 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 5 hn, strictTerm_coef 2 n, listTupleSum_two 1 f1 f1]
  simp only [Nat.cast_ofNat]

/-- Explicit seven-partition binomial formula for weak excursions of size `n` with jumps `+6` and
`-5` (length `11 * n`). -/
theorem weakExcursionCount_6_5 (n : ℕ) :
    (weakExcursionCount 6 5 n : ℚ) =
      (((11 * n + 1).choose (5 * n) : ℚ) / ((11 * n + 1 : ℕ) : ℚ)) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 3).choose (5 * v 0 + 1) : ℚ) / ((11 * v 0 + 3 : ℕ) : ℚ)) *
            (((11 * v 1 + 9).choose (5 * v 1 + 4) : ℚ) / ((11 * v 1 + 9 : ℕ) : ℚ))) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 5).choose (5 * v 0 + 2) : ℚ) / ((11 * v 0 + 5 : ℕ) : ℚ)) *
            (((11 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((11 * v 1 + 7 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((11 * v 0 + 5).choose (5 * v 0 + 2) : ℚ) / ((11 * v 0 + 5 : ℕ) : ℚ)) *
            (((11 * v 1 + 9).choose (5 * v 1 + 4) : ℚ) / ((11 * v 1 + 9 : ℕ) : ℚ)) *
            (((11 * v 2 + 9).choose (5 * v 2 + 4) : ℚ) / ((11 * v 2 + 9 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((11 * v 0 + 7).choose (5 * v 0 + 3) : ℚ) / ((11 * v 0 + 7 : ℕ) : ℚ)) *
            (((11 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((11 * v 1 + 7 : ℕ) : ℚ)) *
            (((11 * v 2 + 9).choose (5 * v 2 + 4) : ℚ) / ((11 * v 2 + 9 : ℕ) : ℚ))) -
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 3),
          (((11 * v 0 + 7).choose (5 * v 0 + 3) : ℚ) / ((11 * v 0 + 7 : ℕ) : ℚ)) *
            (((11 * v 1 + 9).choose (5 * v 1 + 4) : ℚ) / ((11 * v 1 + 9 : ℕ) : ℚ)) *
            (((11 * v 2 + 9).choose (5 * v 2 + 4) : ℚ) / ((11 * v 2 + 9 : ℕ) : ℚ)) *
            (((11 * v 3 + 9).choose (5 * v 3 + 4) : ℚ) / ((11 * v 3 + 9 : ℕ) : ℚ))) +
        (1 / 120) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 4),
          (((11 * v 0 + 9).choose (5 * v 0 + 4) : ℚ) / ((11 * v 0 + 9 : ℕ) : ℚ)) *
            (((11 * v 1 + 9).choose (5 * v 1 + 4) : ℚ) / ((11 * v 1 + 9 : ℕ) : ℚ)) *
            (((11 * v 2 + 9).choose (5 * v 2 + 4) : ℚ) / ((11 * v 2 + 9 : ℕ) : ℚ)) *
            (((11 * v 3 + 9).choose (5 * v 3 + 4) : ℚ) / ((11 * v 3 + 9 : ℕ) : ℚ)) *
            (((11 * v 4 + 9).choose (5 * v 4 + 4) : ℚ) / ((11 * v 4 + 9 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 5 =
      [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] := rfl
  have f4 : FactorSpec 6 5 11 4 1 3 1 := mk_factorSpec
  have f3 : FactorSpec 6 5 11 3 1 5 2 := mk_factorSpec
  have f2 : FactorSpec 6 5 11 2 1 7 3 := mk_factorSpec
  have f1 : FactorSpec 6 5 11 1 1 9 4 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 11 n, weakTerm_coef 1 n, listTupleSum_two 1 f4 f1,
    weakTerm_coef 1 n, listTupleSum_two 1 f3 f2, weakTerm_coef 2 n, listTupleSum_three 2 f3 f1 f1,
    weakTerm_coef 2 n, listTupleSum_three 2 f2 f2 f1,
    weakTerm_coef 6 n, listTupleSum_four 3 f2 f1 f1 f1,
    weakTerm_coef 120 n, listTupleSum_five 4 f1 f1 f1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit seven-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+6`
and `-5` (length `11 * n`). -/
theorem strictExcursionCount_6_5 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 6 5 n : ℚ) =
      (((11 * n - 1).choose (5 * n) : ℚ) / ((11 * n - 1 : ℕ) : ℚ)) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 8).choose (5 * v 0 + 4) : ℚ) / ((11 * v 0 + 8 : ℕ) : ℚ)) *
            (((11 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((11 * v 1 + 2 : ℕ) : ℚ))) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 6).choose (5 * v 0 + 3) : ℚ) / ((11 * v 0 + 6 : ℕ) : ℚ)) *
            (((11 * v 1 + 4).choose (5 * v 1 + 2) : ℚ) / ((11 * v 1 + 4 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((11 * v 0 + 6).choose (5 * v 0 + 3) : ℚ) / ((11 * v 0 + 6 : ℕ) : ℚ)) *
            (((11 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((11 * v 1 + 2 : ℕ) : ℚ)) *
            (((11 * v 2 + 2).choose (5 * v 2 + 1) : ℚ) / ((11 * v 2 + 2 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((11 * v 0 + 4).choose (5 * v 0 + 2) : ℚ) / ((11 * v 0 + 4 : ℕ) : ℚ)) *
            (((11 * v 1 + 4).choose (5 * v 1 + 2) : ℚ) / ((11 * v 1 + 4 : ℕ) : ℚ)) *
            (((11 * v 2 + 2).choose (5 * v 2 + 1) : ℚ) / ((11 * v 2 + 2 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 1),
          (((11 * v 0 + 4).choose (5 * v 0 + 2) : ℚ) / ((11 * v 0 + 4 : ℕ) : ℚ)) *
            (((11 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((11 * v 1 + 2 : ℕ) : ℚ)) *
            (((11 * v 2 + 2).choose (5 * v 2 + 1) : ℚ) / ((11 * v 2 + 2 : ℕ) : ℚ)) *
            (((11 * v 3 + 2).choose (5 * v 3 + 1) : ℚ) / ((11 * v 3 + 2 : ℕ) : ℚ))) +
        (1 / 120) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 1),
          (((11 * v 0 + 2).choose (5 * v 0 + 1) : ℚ) / ((11 * v 0 + 2 : ℕ) : ℚ)) *
            (((11 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((11 * v 1 + 2 : ℕ) : ℚ)) *
            (((11 * v 2 + 2).choose (5 * v 2 + 1) : ℚ) / ((11 * v 2 + 2 : ℕ) : ℚ)) *
            (((11 * v 3 + 2).choose (5 * v 3 + 1) : ℚ) / ((11 * v 3 + 2 : ℕ) : ℚ)) *
            (((11 * v 4 + 2).choose (5 * v 4 + 1) : ℚ) / ((11 * v 4 + 2 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 5 =
      [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] := rfl
  have f4 : FactorSpec 6 5 11 4 (-1) 8 4 := mk_factorSpec
  have f3 : FactorSpec 6 5 11 3 (-1) 6 3 := mk_factorSpec
  have f2 : FactorSpec 6 5 11 2 (-1) 4 2 := mk_factorSpec
  have f1 : FactorSpec 6 5 11 1 (-1) 2 1 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 11 hn, strictTerm_coef 1 n, listTupleSum_two 1 f4 f1,
    strictTerm_coef 1 n, listTupleSum_two 1 f3 f2,
    strictTerm_coef 2 n, listTupleSum_three 1 f3 f1 f1,
    strictTerm_coef 2 n, listTupleSum_three 1 f2 f2 f1,
    strictTerm_coef 6 n, listTupleSum_four 1 f2 f1 f1 f1,
    strictTerm_coef 120 n, listTupleSum_five 1 f1 f1 f1 f1 f1]
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring

/-! ### Expanded Formulas for Steps `+7` and `-q` (`1 ≤ q ≤ 6`) -/

/-- Explicit binomial formula for weak excursions of size `n` with jumps `+7` and `-1`. -/
theorem weakExcursionCount_7_1 (n : ℕ) :
    (weakExcursionCount 7 1 n : ℚ) = (((8 * n + 1).choose n : ℚ) / ((8 * n + 1 : ℕ) : ℚ)) :=
  weakExcursionCount_one 8 n

/-- Explicit binomial formula for strict excursions of size `n ≥ 1` with jumps `+7` and `-1`. -/
theorem strictExcursionCount_7_1 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 1 n : ℚ) = (((8 * n - 1).choose n : ℚ) / ((8 * n - 1 : ℕ) : ℚ)) :=
  strictExcursionCount_one 8 hn

/-- Explicit two-partition binomial formula for weak excursions of size `n` with jumps `+7` and `-2`
(length `9 * n`). -/
theorem weakExcursionCount_7_2 (n : ℕ) :
    (weakExcursionCount 7 2 n : ℚ) =
      (((9 * n + 1).choose (2 * n) : ℚ) / ((9 * n + 1 : ℕ) : ℚ)) -
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((9 * v 0 + 5).choose (2 * v 0 + 1) : ℚ) / ((9 * v 0 + 5 : ℕ) : ℚ)) *
            (((9 * v 1 + 5).choose (2 * v 1 + 1) : ℚ) / ((9 * v 1 + 5 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 2 = [[2], [1, 1]] := rfl
  have f1 : FactorSpec 7 2 9 1 1 5 1 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 9 n, weakTerm_coef 2 n, listTupleSum_two 1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_ofNat]; ring

/-- Explicit two-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+7`
and `-2` (length `9 * n`). -/
theorem strictExcursionCount_7_2 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 2 n : ℚ) =
      (((9 * n - 1).choose (2 * n) : ℚ) / ((9 * n - 1 : ℕ) : ℚ)) +
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((9 * v 0 + 4).choose (2 * v 0 + 1) : ℚ) / ((9 * v 0 + 4 : ℕ) : ℚ)) *
            (((9 * v 1 + 4).choose (2 * v 1 + 1) : ℚ) / ((9 * v 1 + 4 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 2 = [[2], [1, 1]] := rfl
  have f1 : FactorSpec 7 2 9 1 (-1) 4 1 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 9 hn, strictTerm_coef 2 n, listTupleSum_two 1 f1 f1]
  simp only [Nat.cast_ofNat]

/-- Explicit three-partition binomial formula for weak excursions of size `n` with jumps `+7` and
`-3` (length `10 * n`). -/
theorem weakExcursionCount_7_3 (n : ℕ) :
    (weakExcursionCount 7 3 n : ℚ) =
      (((10 * n + 1).choose (3 * n) : ℚ) / ((10 * n + 1 : ℕ) : ℚ)) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((10 * v 0 + 4).choose (3 * v 0 + 1) : ℚ) / ((10 * v 0 + 4 : ℕ) : ℚ)) *
            (((10 * v 1 + 7).choose (3 * v 1 + 2) : ℚ) / ((10 * v 1 + 7 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((10 * v 0 + 7).choose (3 * v 0 + 2) : ℚ) / ((10 * v 0 + 7 : ℕ) : ℚ)) *
            (((10 * v 1 + 7).choose (3 * v 1 + 2) : ℚ) / ((10 * v 1 + 7 : ℕ) : ℚ)) *
            (((10 * v 2 + 7).choose (3 * v 2 + 2) : ℚ) / ((10 * v 2 + 7 : ℕ) : ℚ))) := by
  have f2 : FactorSpec 7 3 10 2 1 4 1 := mk_factorSpec
  have f1 : FactorSpec 7 3 10 1 1 7 2 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, sortedPartitions_three]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 10 n, weakTerm_coef 1 n, listTupleSum_two 1 f2 f1,
    weakTerm_coef 6 n, listTupleSum_three 2 f1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit three-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+7`
and `-3` (length `10 * n`). -/
theorem strictExcursionCount_7_3 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 3 n : ℚ) =
      (((10 * n - 1).choose (3 * n) : ℚ) / ((10 * n - 1 : ℕ) : ℚ)) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((10 * v 0 + 6).choose (3 * v 0 + 2) : ℚ) / ((10 * v 0 + 6 : ℕ) : ℚ)) *
            (((10 * v 1 + 3).choose (3 * v 1 + 1) : ℚ) / ((10 * v 1 + 3 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((10 * v 0 + 3).choose (3 * v 0 + 1) : ℚ) / ((10 * v 0 + 3 : ℕ) : ℚ)) *
            (((10 * v 1 + 3).choose (3 * v 1 + 1) : ℚ) / ((10 * v 1 + 3 : ℕ) : ℚ)) *
            (((10 * v 2 + 3).choose (3 * v 2 + 1) : ℚ) / ((10 * v 2 + 3 : ℕ) : ℚ))) := by
  have f2 : FactorSpec 7 3 10 2 (-1) 6 2 := mk_factorSpec
  have f1 : FactorSpec 7 3 10 1 (-1) 3 1 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn,
    sortedPartitions_three]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 10 hn, strictTerm_coef 1 n, listTupleSum_two 1 f2 f1,
    strictTerm_coef 6 n, listTupleSum_three 1 f1 f1 f1]
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit five-partition binomial formula for weak excursions of size `n` with jumps `+7` and
`-4` (length `11 * n`). -/
theorem weakExcursionCount_7_4 (n : ℕ) :
    (weakExcursionCount 7 4 n : ℚ) =
      (((11 * n + 1).choose (4 * n) : ℚ) / ((11 * n + 1 : ℕ) : ℚ)) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 9).choose (4 * v 0 + 3) : ℚ) / ((11 * v 0 + 9 : ℕ) : ℚ)) *
            (((11 * v 1 + 3).choose (4 * v 1 + 1) : ℚ) / ((11 * v 1 + 3 : ℕ) : ℚ))) -
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 6).choose (4 * v 0 + 2) : ℚ) / ((11 * v 0 + 6 : ℕ) : ℚ)) *
            (((11 * v 1 + 6).choose (4 * v 1 + 2) : ℚ) / ((11 * v 1 + 6 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((11 * v 0 + 6).choose (4 * v 0 + 2) : ℚ) / ((11 * v 0 + 6 : ℕ) : ℚ)) *
            (((11 * v 1 + 3).choose (4 * v 1 + 1) : ℚ) / ((11 * v 1 + 3 : ℕ) : ℚ)) *
            (((11 * v 2 + 3).choose (4 * v 2 + 1) : ℚ) / ((11 * v 2 + 3 : ℕ) : ℚ))) -
        (1 / 24) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 1),
          (((11 * v 0 + 3).choose (4 * v 0 + 1) : ℚ) / ((11 * v 0 + 3 : ℕ) : ℚ)) *
            (((11 * v 1 + 3).choose (4 * v 1 + 1) : ℚ) / ((11 * v 1 + 3 : ℕ) : ℚ)) *
            (((11 * v 2 + 3).choose (4 * v 2 + 1) : ℚ) / ((11 * v 2 + 3 : ℕ) : ℚ)) *
            (((11 * v 3 + 3).choose (4 * v 3 + 1) : ℚ) / ((11 * v 3 + 3 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 4 = [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := rfl
  have f3 : FactorSpec 7 4 11 3 1 9 3 := mk_factorSpec
  have f2 : FactorSpec 7 4 11 2 1 6 2 := mk_factorSpec
  have f1 : FactorSpec 7 4 11 1 1 3 1 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 11 n, weakTerm_coef 1 n, listTupleSum_two 1 f3 f1,
    weakTerm_coef 2 n, listTupleSum_two 1 f2 f2, weakTerm_coef 2 n, listTupleSum_three 1 f2 f1 f1,
    weakTerm_coef 24 n, listTupleSum_four 1 f1 f1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit five-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+7`
and `-4` (length `11 * n`). -/
theorem strictExcursionCount_7_4 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 4 n : ℚ) =
      (((11 * n - 1).choose (4 * n) : ℚ) / ((11 * n - 1 : ℕ) : ℚ)) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 2).choose (4 * v 0 + 1) : ℚ) / ((11 * v 0 + 2 : ℕ) : ℚ)) *
            (((11 * v 1 + 8).choose (4 * v 1 + 3) : ℚ) / ((11 * v 1 + 8 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((11 * v 0 + 5).choose (4 * v 0 + 2) : ℚ) / ((11 * v 0 + 5 : ℕ) : ℚ)) *
            (((11 * v 1 + 5).choose (4 * v 1 + 2) : ℚ) / ((11 * v 1 + 5 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((11 * v 0 + 5).choose (4 * v 0 + 2) : ℚ) / ((11 * v 0 + 5 : ℕ) : ℚ)) *
            (((11 * v 1 + 8).choose (4 * v 1 + 3) : ℚ) / ((11 * v 1 + 8 : ℕ) : ℚ)) *
            (((11 * v 2 + 8).choose (4 * v 2 + 3) : ℚ) / ((11 * v 2 + 8 : ℕ) : ℚ))) +
        (1 / 24) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 3),
          (((11 * v 0 + 8).choose (4 * v 0 + 3) : ℚ) / ((11 * v 0 + 8 : ℕ) : ℚ)) *
            (((11 * v 1 + 8).choose (4 * v 1 + 3) : ℚ) / ((11 * v 1 + 8 : ℕ) : ℚ)) *
            (((11 * v 2 + 8).choose (4 * v 2 + 3) : ℚ) / ((11 * v 2 + 8 : ℕ) : ℚ)) *
            (((11 * v 3 + 8).choose (4 * v 3 + 3) : ℚ) / ((11 * v 3 + 8 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 4 = [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := rfl
  have f3 : FactorSpec 7 4 11 3 (-1) 2 1 := mk_factorSpec
  have f2 : FactorSpec 7 4 11 2 (-1) 5 2 := mk_factorSpec
  have f1 : FactorSpec 7 4 11 1 (-1) 8 3 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 11 hn, strictTerm_coef 1 n, listTupleSum_two 1 f3 f1,
    strictTerm_coef 2 n, listTupleSum_two 1 f2 f2,
    strictTerm_coef 2 n, listTupleSum_three 2 f2 f1 f1,
    strictTerm_coef 24 n, listTupleSum_four 3 f1 f1 f1 f1]
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit seven-partition binomial formula for weak excursions of size `n` with jumps `+7` and
`-5` (length `12 * n`). -/
theorem weakExcursionCount_7_5 (n : ℕ) :
    (weakExcursionCount 7 5 n : ℚ) =
      (((12 * n + 1).choose (5 * n) : ℚ) / ((12 * n + 1 : ℕ) : ℚ)) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((12 * v 0 + 8).choose (5 * v 0 + 3) : ℚ) / ((12 * v 0 + 8 : ℕ) : ℚ)) *
            (((12 * v 1 + 5).choose (5 * v 1 + 2) : ℚ) / ((12 * v 1 + 5 : ℕ) : ℚ))) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((12 * v 0 + 3).choose (5 * v 0 + 1) : ℚ) / ((12 * v 0 + 3 : ℕ) : ℚ)) *
            (((12 * v 1 + 10).choose (5 * v 1 + 4) : ℚ) / ((12 * v 1 + 10 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((12 * v 0 + 3).choose (5 * v 0 + 1) : ℚ) / ((12 * v 0 + 3 : ℕ) : ℚ)) *
            (((12 * v 1 + 5).choose (5 * v 1 + 2) : ℚ) / ((12 * v 1 + 5 : ℕ) : ℚ)) *
            (((12 * v 2 + 5).choose (5 * v 2 + 2) : ℚ) / ((12 * v 2 + 5 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((12 * v 0 + 10).choose (5 * v 0 + 4) : ℚ) / ((12 * v 0 + 10 : ℕ) : ℚ)) *
            (((12 * v 1 + 10).choose (5 * v 1 + 4) : ℚ) / ((12 * v 1 + 10 : ℕ) : ℚ)) *
            (((12 * v 2 + 5).choose (5 * v 2 + 2) : ℚ) / ((12 * v 2 + 5 : ℕ) : ℚ))) -
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 2),
          (((12 * v 0 + 10).choose (5 * v 0 + 4) : ℚ) / ((12 * v 0 + 10 : ℕ) : ℚ)) *
            (((12 * v 1 + 5).choose (5 * v 1 + 2) : ℚ) / ((12 * v 1 + 5 : ℕ) : ℚ)) *
            (((12 * v 2 + 5).choose (5 * v 2 + 2) : ℚ) / ((12 * v 2 + 5 : ℕ) : ℚ)) *
            (((12 * v 3 + 5).choose (5 * v 3 + 2) : ℚ) / ((12 * v 3 + 5 : ℕ) : ℚ))) +
        (1 / 120) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 2),
          (((12 * v 0 + 5).choose (5 * v 0 + 2) : ℚ) / ((12 * v 0 + 5 : ℕ) : ℚ)) *
            (((12 * v 1 + 5).choose (5 * v 1 + 2) : ℚ) / ((12 * v 1 + 5 : ℕ) : ℚ)) *
            (((12 * v 2 + 5).choose (5 * v 2 + 2) : ℚ) / ((12 * v 2 + 5 : ℕ) : ℚ)) *
            (((12 * v 3 + 5).choose (5 * v 3 + 2) : ℚ) / ((12 * v 3 + 5 : ℕ) : ℚ)) *
            (((12 * v 4 + 5).choose (5 * v 4 + 2) : ℚ) / ((12 * v 4 + 5 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 5 =
      [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] := rfl
  have f4 : FactorSpec 7 5 12 4 1 8 3 := mk_factorSpec
  have f3 : FactorSpec 7 5 12 3 1 3 1 := mk_factorSpec
  have f2 : FactorSpec 7 5 12 2 1 10 4 := mk_factorSpec
  have f1 : FactorSpec 7 5 12 1 1 5 2 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 12 n, weakTerm_coef 1 n, listTupleSum_two 1 f4 f1,
    weakTerm_coef 1 n, listTupleSum_two 1 f3 f2, weakTerm_coef 2 n, listTupleSum_three 1 f3 f1 f1,
    weakTerm_coef 2 n, listTupleSum_three 2 f2 f2 f1,
    weakTerm_coef 6 n, listTupleSum_four 2 f2 f1 f1 f1,
    weakTerm_coef 120 n, listTupleSum_five 2 f1 f1 f1 f1 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit seven-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+7`
and `-5` (length `12 * n`). -/
theorem strictExcursionCount_7_5 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 5 n : ℚ) =
      (((12 * n - 1).choose (5 * n) : ℚ) / ((12 * n - 1 : ℕ) : ℚ)) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((12 * v 0 + 4).choose (5 * v 0 + 2) : ℚ) / ((12 * v 0 + 4 : ℕ) : ℚ)) *
            (((12 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((12 * v 1 + 7 : ℕ) : ℚ))) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((12 * v 0 + 9).choose (5 * v 0 + 4) : ℚ) / ((12 * v 0 + 9 : ℕ) : ℚ)) *
            (((12 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((12 * v 1 + 2 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((12 * v 0 + 9).choose (5 * v 0 + 4) : ℚ) / ((12 * v 0 + 9 : ℕ) : ℚ)) *
            (((12 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((12 * v 1 + 7 : ℕ) : ℚ)) *
            (((12 * v 2 + 7).choose (5 * v 2 + 3) : ℚ) / ((12 * v 2 + 7 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((12 * v 0 + 2).choose (5 * v 0 + 1) : ℚ) / ((12 * v 0 + 2 : ℕ) : ℚ)) *
            (((12 * v 1 + 2).choose (5 * v 1 + 1) : ℚ) / ((12 * v 1 + 2 : ℕ) : ℚ)) *
            (((12 * v 2 + 7).choose (5 * v 2 + 3) : ℚ) / ((12 * v 2 + 7 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 2),
          (((12 * v 0 + 2).choose (5 * v 0 + 1) : ℚ) / ((12 * v 0 + 2 : ℕ) : ℚ)) *
            (((12 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((12 * v 1 + 7 : ℕ) : ℚ)) *
            (((12 * v 2 + 7).choose (5 * v 2 + 3) : ℚ) / ((12 * v 2 + 7 : ℕ) : ℚ)) *
            (((12 * v 3 + 7).choose (5 * v 3 + 3) : ℚ) / ((12 * v 3 + 7 : ℕ) : ℚ))) +
        (1 / 120) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 3),
          (((12 * v 0 + 7).choose (5 * v 0 + 3) : ℚ) / ((12 * v 0 + 7 : ℕ) : ℚ)) *
            (((12 * v 1 + 7).choose (5 * v 1 + 3) : ℚ) / ((12 * v 1 + 7 : ℕ) : ℚ)) *
            (((12 * v 2 + 7).choose (5 * v 2 + 3) : ℚ) / ((12 * v 2 + 7 : ℕ) : ℚ)) *
            (((12 * v 3 + 7).choose (5 * v 3 + 3) : ℚ) / ((12 * v 3 + 7 : ℕ) : ℚ)) *
            (((12 * v 4 + 7).choose (5 * v 4 + 3) : ℚ) / ((12 * v 4 + 7 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 5 =
      [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] := rfl
  have f4 : FactorSpec 7 5 12 4 (-1) 4 2 := mk_factorSpec
  have f3 : FactorSpec 7 5 12 3 (-1) 9 4 := mk_factorSpec
  have f2 : FactorSpec 7 5 12 2 (-1) 2 1 := mk_factorSpec
  have f1 : FactorSpec 7 5 12 1 (-1) 7 3 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 12 hn, strictTerm_coef 1 n, listTupleSum_two 1 f4 f1,
    strictTerm_coef 1 n, listTupleSum_two 1 f3 f2,
    strictTerm_coef 2 n, listTupleSum_three 2 f3 f1 f1,
    strictTerm_coef 2 n, listTupleSum_three 1 f2 f2 f1,
    strictTerm_coef 6 n, listTupleSum_four 2 f2 f1 f1 f1,
    strictTerm_coef 120 n, listTupleSum_five 3 f1 f1 f1 f1 f1]
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit eleven-partition binomial formula for weak excursions of size `n` with jumps `+7` and
`-6` (length `13 * n`). -/
theorem weakExcursionCount_7_6 (n : ℕ) :
    (weakExcursionCount 7 6 n : ℚ) =
      (((13 * n + 1).choose (6 * n) : ℚ) / ((13 * n + 1 : ℕ) : ℚ)) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 3).choose (6 * v 0 + 1) : ℚ) / ((13 * v 0 + 3 : ℕ) : ℚ)) *
            (((13 * v 1 + 11).choose (6 * v 1 + 5) : ℚ) / ((13 * v 1 + 11 : ℕ) : ℚ))) -
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 5).choose (6 * v 0 + 2) : ℚ) / ((13 * v 0 + 5 : ℕ) : ℚ)) *
            (((13 * v 1 + 9).choose (6 * v 1 + 4) : ℚ) / ((13 * v 1 + 9 : ℕ) : ℚ))) -
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 7).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 7 : ℕ) : ℚ)) *
            (((13 * v 1 + 7).choose (6 * v 1 + 3) : ℚ) / ((13 * v 1 + 7 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((13 * v 0 + 5).choose (6 * v 0 + 2) : ℚ) / ((13 * v 0 + 5 : ℕ) : ℚ)) *
            (((13 * v 1 + 11).choose (6 * v 1 + 5) : ℚ) / ((13 * v 1 + 11 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ))) +
        (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((13 * v 0 + 7).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 7 : ℕ) : ℚ)) *
            (((13 * v 1 + 9).choose (6 * v 1 + 4) : ℚ) / ((13 * v 1 + 9 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 2),
          (((13 * v 0 + 9).choose (6 * v 0 + 4) : ℚ) / ((13 * v 0 + 9 : ℕ) : ℚ)) *
            (((13 * v 1 + 9).choose (6 * v 1 + 4) : ℚ) / ((13 * v 1 + 9 : ℕ) : ℚ)) *
            (((13 * v 2 + 9).choose (6 * v 2 + 4) : ℚ) / ((13 * v 2 + 9 : ℕ) : ℚ))) -
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 3),
          (((13 * v 0 + 7).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 7 : ℕ) : ℚ)) *
            (((13 * v 1 + 11).choose (6 * v 1 + 5) : ℚ) / ((13 * v 1 + 11 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ)) *
            (((13 * v 3 + 11).choose (6 * v 3 + 5) : ℚ) / ((13 * v 3 + 11 : ℕ) : ℚ))) -
        (1 / 4) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 3),
          (((13 * v 0 + 9).choose (6 * v 0 + 4) : ℚ) / ((13 * v 0 + 9 : ℕ) : ℚ)) *
            (((13 * v 1 + 9).choose (6 * v 1 + 4) : ℚ) / ((13 * v 1 + 9 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ)) *
            (((13 * v 3 + 11).choose (6 * v 3 + 5) : ℚ) / ((13 * v 3 + 11 : ℕ) : ℚ))) +
        (1 / 24) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 4),
          (((13 * v 0 + 9).choose (6 * v 0 + 4) : ℚ) / ((13 * v 0 + 9 : ℕ) : ℚ)) *
            (((13 * v 1 + 11).choose (6 * v 1 + 5) : ℚ) / ((13 * v 1 + 11 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ)) *
            (((13 * v 3 + 11).choose (6 * v 3 + 5) : ℚ) / ((13 * v 3 + 11 : ℕ) : ℚ)) *
            (((13 * v 4 + 11).choose (6 * v 4 + 5) : ℚ) / ((13 * v 4 + 11 : ℕ) : ℚ))) -
        (1 / 720) * (∑ v ∈ tupleSumInt 6 ((n : ℤ) - 5),
          (((13 * v 0 + 11).choose (6 * v 0 + 5) : ℚ) / ((13 * v 0 + 11 : ℕ) : ℚ)) *
            (((13 * v 1 + 11).choose (6 * v 1 + 5) : ℚ) / ((13 * v 1 + 11 : ℕ) : ℚ)) *
            (((13 * v 2 + 11).choose (6 * v 2 + 5) : ℚ) / ((13 * v 2 + 11 : ℕ) : ℚ)) *
            (((13 * v 3 + 11).choose (6 * v 3 + 5) : ℚ) / ((13 * v 3 + 11 : ℕ) : ℚ)) *
            (((13 * v 4 + 11).choose (6 * v 4 + 5) : ℚ) / ((13 * v 4 + 11 : ℕ) : ℚ)) *
            (((13 * v 5 + 11).choose (6 * v 5 + 5) : ℚ) / ((13 * v 5 + 11 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 6 =
      [[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
        [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]] := rfl
  have f5 : FactorSpec 7 6 13 5 1 3 1 := mk_factorSpec
  have f4 : FactorSpec 7 6 13 4 1 5 2 := mk_factorSpec
  have f3 : FactorSpec 7 6 13 3 1 7 3 := mk_factorSpec
  have f2 : FactorSpec 7 6 13 2 1 9 4 := mk_factorSpec
  have f1 : FactorSpec 7 6 13 1 1 11 5 := mk_factorSpec
  rw [weakExcursionCount_eq_list_sum (by decide) (by decide) (by decide) n, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [weakListTerm_singleton 13 n, weakTerm_coef 1 n, listTupleSum_two 1 f5 f1,
    weakTerm_coef 1 n, listTupleSum_two 1 f4 f2, weakTerm_coef 2 n, listTupleSum_three 2 f4 f1 f1,
    weakTerm_coef 2 n, listTupleSum_two 1 f3 f3, weakTerm_coef 1 n, listTupleSum_three 2 f3 f2 f1,
    weakTerm_coef 6 n, listTupleSum_four 3 f3 f1 f1 f1,
    weakTerm_coef 6 n, listTupleSum_three 2 f2 f2 f2,
    weakTerm_coef 4 n, listTupleSum_four 3 f2 f2 f1 f1,
    weakTerm_coef 24 n, listTupleSum_five 4 f2 f1 f1 f1 f1,
    weakTerm_coef 720 n, listTupleSum_six 5 f1]
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Explicit eleven-partition binomial formula for strict excursions of size `n ≥ 1` with jumps `+7`
and `-6` (length `13 * n`). -/
theorem strictExcursionCount_7_6 {n : ℕ} (hn : 1 ≤ n) :
    (strictExcursionCount 7 6 n : ℚ) =
      (((13 * n - 1).choose (6 * n) : ℚ) / ((13 * n - 1 : ℕ) : ℚ)) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 10).choose (6 * v 0 + 5) : ℚ) / ((13 * v 0 + 10 : ℕ) : ℚ)) *
            (((13 * v 1 + 2).choose (6 * v 1 + 1) : ℚ) / ((13 * v 1 + 2 : ℕ) : ℚ))) +
        (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 8).choose (6 * v 0 + 4) : ℚ) / ((13 * v 0 + 8 : ℕ) : ℚ)) *
            (((13 * v 1 + 4).choose (6 * v 1 + 2) : ℚ) / ((13 * v 1 + 4 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 2 ((n : ℤ) - 1),
          (((13 * v 0 + 6).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 6 : ℕ) : ℚ)) *
            (((13 * v 1 + 6).choose (6 * v 1 + 3) : ℚ) / ((13 * v 1 + 6 : ℕ) : ℚ))) +
        (1 / 2) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((13 * v 0 + 8).choose (6 * v 0 + 4) : ℚ) / ((13 * v 0 + 8 : ℕ) : ℚ)) *
            (((13 * v 1 + 2).choose (6 * v 1 + 1) : ℚ) / ((13 * v 1 + 2 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ))) +
        (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((13 * v 0 + 6).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 6 : ℕ) : ℚ)) *
            (((13 * v 1 + 4).choose (6 * v 1 + 2) : ℚ) / ((13 * v 1 + 4 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 3 ((n : ℤ) - 1),
          (((13 * v 0 + 4).choose (6 * v 0 + 2) : ℚ) / ((13 * v 0 + 4 : ℕ) : ℚ)) *
            (((13 * v 1 + 4).choose (6 * v 1 + 2) : ℚ) / ((13 * v 1 + 4 : ℕ) : ℚ)) *
            (((13 * v 2 + 4).choose (6 * v 2 + 2) : ℚ) / ((13 * v 2 + 4 : ℕ) : ℚ))) +
        (1 / 6) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 1),
          (((13 * v 0 + 6).choose (6 * v 0 + 3) : ℚ) / ((13 * v 0 + 6 : ℕ) : ℚ)) *
            (((13 * v 1 + 2).choose (6 * v 1 + 1) : ℚ) / ((13 * v 1 + 2 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ)) *
            (((13 * v 3 + 2).choose (6 * v 3 + 1) : ℚ) / ((13 * v 3 + 2 : ℕ) : ℚ))) +
        (1 / 4) * (∑ v ∈ tupleSumInt 4 ((n : ℤ) - 1),
          (((13 * v 0 + 4).choose (6 * v 0 + 2) : ℚ) / ((13 * v 0 + 4 : ℕ) : ℚ)) *
            (((13 * v 1 + 4).choose (6 * v 1 + 2) : ℚ) / ((13 * v 1 + 4 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ)) *
            (((13 * v 3 + 2).choose (6 * v 3 + 1) : ℚ) / ((13 * v 3 + 2 : ℕ) : ℚ))) +
        (1 / 24) * (∑ v ∈ tupleSumInt 5 ((n : ℤ) - 1),
          (((13 * v 0 + 4).choose (6 * v 0 + 2) : ℚ) / ((13 * v 0 + 4 : ℕ) : ℚ)) *
            (((13 * v 1 + 2).choose (6 * v 1 + 1) : ℚ) / ((13 * v 1 + 2 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ)) *
            (((13 * v 3 + 2).choose (6 * v 3 + 1) : ℚ) / ((13 * v 3 + 2 : ℕ) : ℚ)) *
            (((13 * v 4 + 2).choose (6 * v 4 + 1) : ℚ) / ((13 * v 4 + 2 : ℕ) : ℚ))) +
        (1 / 720) * (∑ v ∈ tupleSumInt 6 ((n : ℤ) - 1),
          (((13 * v 0 + 2).choose (6 * v 0 + 1) : ℚ) / ((13 * v 0 + 2 : ℕ) : ℚ)) *
            (((13 * v 1 + 2).choose (6 * v 1 + 1) : ℚ) / ((13 * v 1 + 2 : ℕ) : ℚ)) *
            (((13 * v 2 + 2).choose (6 * v 2 + 1) : ℚ) / ((13 * v 2 + 2 : ℕ) : ℚ)) *
            (((13 * v 3 + 2).choose (6 * v 3 + 1) : ℚ) / ((13 * v 3 + 2 : ℕ) : ℚ)) *
            (((13 * v 4 + 2).choose (6 * v 4 + 1) : ℚ) / ((13 * v 4 + 2 : ℕ) : ℚ)) *
            (((13 * v 5 + 2).choose (6 * v 5 + 1) : ℚ) / ((13 * v 5 + 2 : ℕ) : ℚ))) := by
  have hpart : sortedPartitions 6 =
      [[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
        [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]] := rfl
  have f5 : FactorSpec 7 6 13 5 (-1) 10 5 := mk_factorSpec
  have f4 : FactorSpec 7 6 13 4 (-1) 8 4 := mk_factorSpec
  have f3 : FactorSpec 7 6 13 3 (-1) 6 3 := mk_factorSpec
  have f2 : FactorSpec 7 6 13 2 (-1) 4 2 := mk_factorSpec
  have f1 : FactorSpec 7 6 13 1 (-1) 2 1 := mk_factorSpec
  rw [strictExcursionCount_eq_list_sum (by decide) (by decide) (by decide) hn, hpart]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [strictListTerm_singleton 13 hn, strictTerm_coef 1 n, listTupleSum_two 1 f5 f1,
    strictTerm_coef 1 n, listTupleSum_two 1 f4 f2,
    strictTerm_coef 2 n, listTupleSum_three 1 f4 f1 f1,
    strictTerm_coef 2 n, listTupleSum_two 1 f3 f3,
    strictTerm_coef 1 n, listTupleSum_three 1 f3 f2 f1,
    strictTerm_coef 6 n, listTupleSum_four 1 f3 f1 f1 f1,
    strictTerm_coef 6 n, listTupleSum_three 1 f2 f2 f2,
    strictTerm_coef 4 n, listTupleSum_four 1 f2 f2 f1 f1,
    strictTerm_coef 24 n, listTupleSum_five 1 f2 f1 f1 f1 f1,
    strictTerm_coef 720 n, listTupleSum_six 1 f1]
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring

end Papers.arxiv_2610_26596
