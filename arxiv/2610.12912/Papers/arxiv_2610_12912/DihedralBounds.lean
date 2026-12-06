module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.AsymptoticCriteria

import PaperLib.Combinatorics.SimpleGraph.IrregularIndepSet

/-!
# Dihedral Group Forbiddance Bounds and Analytic Dominance Threshold

Formalization of the small dihedral balance edge cases and Section 6.1 analytic bounds of Amit et
al., *Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`), under standard
Lean axioms:

1. **Small balanced dihedral groups**: `DihedralGroup 1` and `DihedralGroup 2` have every element
   self-inverse and are therefore balanced (`IsBalancedGroup`).
2. **Center cardinality, involution count, and eventual dominance**: exact parity formulas for
   `centerCard (DihedralGroup k)` (`k ≥ 3`) and `involutionCount (DihedralGroup k)` (`k ≥ 1`),
   yielding sequential product dominance of `DihedralGroup` via `mptq_asymptotic_criteria`.
3. **Sharpened dihedral double-product forbiddance bound**: for `k ≥ 3` and `g ≠ h` in
   `DihedralGroup k`, `(forbPPDigraph (DihedralGroup k) g h).merrifieldSimmonsIndex` is at most
   `(9 / 7) * 19 ^ (|D_k| / 6)` by bounding reflection centralizers by `4` and factoring
   distinct-rotation forbiddance into rotation and reflection subdigraphs.
4. **Explicit upper envelope `dihedralUpperBoundU` and threshold `k ≥ 61`**: explicit bounds on
   `forbPPSum + forbQQSum`, `2 ^ (2 * k) - balancedCount`, `momentSum 2`, and `momentSum 1` for
   `DihedralGroup k`, establishing the ratio dominance inequality and unconditional product
   dominance `IsProductDominant (DihedralGroup k)` for all `k ≥ 61`.

## Main declarations

- Small balanced edge cases: `isBalancedGroup_dihedralGroup_one`,
  `isBalancedGroup_dihedralGroup_two`.
- Group statistics and eventual dominance: `centerCard_dihedralGroup`,
  `involutionCount_dihedralGroup`, `isProductDominant_eventually_dihedralGroup_of_tendsto`,
  `isProductDominant_eventually_dihedralGroup`.
- Dihedral double-product bound: `card_centralizer_dihedralGroup_sr_le_four`,
  `forbPPDigraph_merrifieldSimmonsIndex_dihedral_le`.
- Explicit moment bounds and `k ≥ 61` dominance: `dihedralUpperBoundU`, `dihedralUpperBoundU_def`,
  `dihedralUpperBoundU_pos`, `forbPP_add_forbQQ_dihedral_le`,
  `two_pow_sub_balancedCount_dihedral_le`, `momentSum_two_dihedral_le`,
  `momentSum_one_dihedral_ge`, `dihedral_dom_ineq_of_ge_61`,
  `isProductDominant_dihedralGroup_of_ge_61`.
- Concrete witnesses: `dihedral_four_forbPP_witness`, `dihedral_61_62_productDominant_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 1.1 (`line 180`): `isBalancedGroup_dihedralGroup_one`,
  `isBalancedGroup_dihedralGroup_two`.
- Section 6.1 (`lines 941-946`, `980-986`): `centerCard_dihedralGroup`,
  `involutionCount_dihedralGroup`, `isProductDominant_eventually_dihedralGroup_of_tendsto`,
  `isProductDominant_eventually_dihedralGroup`.
- Section 6.1, `\label{lem:dihedral_PP}`:
  `card_centralizer_dihedralGroup_sr_le_four`,
  `forbPPDigraph_merrifieldSimmonsIndex_dihedral_le`.
- Section 6.1, `\label{thm:dihedralgroups}` (`\label{eq:dihedral_Uk}`,
  `lines 978-1014`): `dihedralUpperBoundU`, `forbPP_add_forbQQ_dihedral_le`,
  `two_pow_sub_balancedCount_dihedral_le`, `momentSum_two_dihedral_le`,
  `momentSum_one_dihedral_ge`, `dihedral_dom_ineq_of_ge_61`,
  `isProductDominant_dihedralGroup_of_ge_61`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

open scoped Finset

/-! ### 1. Small balanced dihedral groups -/

section SmallBalanced

/-- Every element of `DihedralGroup 1` equals its own inverse, so `DihedralGroup 1` is balanced. -/
theorem isBalancedGroup_dihedralGroup_one : IsBalancedGroup (DihedralGroup 1) :=
  (isBalancedGroup_of_forall_isBalancedProdQuot (DihedralGroup 1) <|
    isBalancedProdQuot_of_forall_inv_eq_self fun
      | .r i => congrArg DihedralGroup.r (Subsingleton.elim (-i) i)
      | .sr i => DihedralGroup.inv_sr i).2.2

/-- Every element of `DihedralGroup 2` equals its own inverse, so `DihedralGroup 2` is balanced. -/
theorem isBalancedGroup_dihedralGroup_two : IsBalancedGroup (DihedralGroup 2) :=
  (isBalancedGroup_of_forall_isBalancedProdQuot (DihedralGroup 2) <|
    isBalancedProdQuot_of_forall_inv_eq_self fun
      | .r i => by fin_cases i <;> rfl
      | .sr i => DihedralGroup.inv_sr i).2.2

end SmallBalanced

/-! ### 2. Exact center cardinality, involution count, and sequential dominance -/

section StatisticsAndAsymptotics

private lemma zmod_add_self_eq_zero_mem {k : ℕ} [NeZero k] {x : ZMod k} (hx : x + x = 0) :
    x = 0 ∨ x = ((k / 2 : ℕ) : ZMod k) := by
  rcases (ZMod.neg_eq_self_iff x).mp (neg_eq_iff_add_eq_zero.mpr hx) with rfl | hval
  · exact Or.inl rfl
  · exact Or.inr ((ZMod.natCast_zmod_val x).symm.trans (by rw [show x.val = k / 2 by omega]))

private lemma orderOf_dihedral_r_eq_two_iff {k : ℕ} (x : ZMod k) :
    orderOf (DihedralGroup.r x) = 2 ↔ x + x = 0 ∧ x ≠ 0 := by
  constructor
  · intro hord
    have hsq : (DihedralGroup.r x) ^ 2 = 1 := hord ▸ pow_orderOf_eq_one _
    have hne1 : DihedralGroup.r x ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
    rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq] at hsq
    exact ⟨hsq, fun hx0 ↦ hne1 (hx0 ▸ DihedralGroup.r_zero)⟩
  · rintro ⟨hadd, hne0⟩
    refine orderOf_eq_prime ?_ (fun h ↦ hne0 (DihedralGroup.r.inj (DihedralGroup.one_def ▸ h)))
    rw [sq, DihedralGroup.r_mul_r, hadd, DihedralGroup.r_zero]

/-- For `k ≥ 3`, the center of `DihedralGroup k` has cardinality `2` when `k` is even and `1`
when `k` is odd. -/
theorem centerCard_dihedralGroup {k : ℕ} (hk : 3 ≤ k) :
    centerCard (DihedralGroup k) = if Even k then 2 else 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [centerCard_def]
  split_ifs with hev
  · rw [DihedralGroup.center_eq_closure_of_even_ne_two hev (by omega), Nat.card_zpowers,
      DihedralGroup.orderOf_r]
    obtain ⟨m, hm⟩ := hev
    have hval : ((k / 2 : ℕ) : ZMod k).val = m := by
      rw [show k / 2 = m by omega]; exact ZMod.val_natCast_of_lt (by omega)
    rw [hval, Nat.gcd_eq_right ⟨2, by omega⟩, show k = 2 * m by omega]
    exact Nat.mul_div_left 2 (by omega)
  · rw [DihedralGroup.center_eq_bot_of_odd_ne_one (Nat.not_even_iff_odd.mp hev) (by omega),
      Subgroup.card_bot]

/-- For every `k ≥ 1` (`[NeZero k]`), `DihedralGroup k` has `k + 1` involutions when `k` is even
and `k` involutions when `k` is odd. -/
theorem involutionCount_dihedralGroup (k : ℕ) [NeZero k] :
    involutionCount (DihedralGroup k) = if Even k then k + 1 else k := by
  classical
  rw [involutionCount_def, ← Fintype.card_subtype]
  let e : {g : DihedralGroup k // orderOf g = 2} ≃
      {x : ZMod k // x + x = 0 ∧ x ≠ 0} ⊕ ZMod k :=
    { toFun := fun ⟨g, hg⟩ ↦ match g, hg with
        | .r x, hx => Sum.inl ⟨x, (orderOf_dihedral_r_eq_two_iff x).mp hx⟩
        | .sr y, _ => Sum.inr y
      invFun := fun
        | Sum.inl ⟨x, hx⟩ => ⟨.r x, (orderOf_dihedral_r_eq_two_iff x).mpr hx⟩
        | Sum.inr y => ⟨.sr y, DihedralGroup.orderOf_sr y⟩
      left_inv := fun ⟨g, _⟩ ↦ by cases g <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨x, _⟩ | y <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, ZMod.card, Fintype.card_subtype]
  have hrot : #{x : ZMod k | x + x = 0 ∧ x ≠ 0} = if Even k then 1 else 0 := by
    split_ifs with hev
    · obtain ⟨m, hm⟩ := hev
      have hk_pos : 0 < k := NeZero.pos k
      have hsing : (Finset.univ : Finset (ZMod k)).filter (fun x ↦ x + x = 0 ∧ x ≠ 0) =
          {(m : ZMod k)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hadd, hne0⟩ ↦ ?_, ?_⟩
        · rcases zmod_add_self_eq_zero_mem hadd with rfl | hhalf
          · exact False.elim (hne0 rfl)
          · rw [hhalf, show k / 2 = m by omega]
        · rintro rfl
          refine ⟨by rw [← Nat.cast_add, ← hm, ZMod.natCast_self], fun h0 ↦ ?_⟩
          have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m k).mp h0)
          omega
      rw [hsing, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hadd, hne0⟩
      exact hne0 ((ZMod.add_self_eq_zero_iff_eq_zero (Nat.not_even_iff_odd.mp hev)).mp hadd)
  rw [hrot]
  split_ifs <;> omega

/-- Along any sequence `k_n → ∞` of positive integers, `DihedralGroup (k n)` is eventually
product-dominant via `mptq_asymptotic_criteria` (`Z_{k_n} = o(T_{k_n})`). -/
theorem isProductDominant_eventually_dihedralGroup_of_tendsto {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    ∀ᶠ n in Filter.atTop, IsProductDominant (DihedralGroup (k n)) := by
  let G : ℕ → Type := fun n ↦ DihedralGroup (k n)
  have hcard : Filter.Tendsto (fun n ↦ Fintype.card (G n)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hk b
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp only [G]; rw [DihedralGroup.card]; have := hN n hn; omega
  refine (mptq_asymptotic_criteria hcard).1 (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / c)
  refine Filter.Eventually.mono (hk (Filter.Ici_mem_atTop (max 3 M))) fun n hn ↦ ?_
  have hk3 : 3 ≤ k n := (le_max_left 3 M).trans hn
  have hZ_le : centerCard (G n) ≤ 2 := by
    dsimp only [G]; rw [centerCard_dihedralGroup hk3]; split_ifs <;> omega
  have hT_ge : M ≤ involutionCount (G n) := by
    refine ((le_max_right 3 M).trans hn).trans ?_
    dsimp only [G]; rw [involutionCount_dihedralGroup (k n)]; split_ifs <;> omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hZ_r : (centerCard (G n) : ℝ) ≤ 2 := by exact_mod_cast hZ_le
  have hT_r : (M : ℝ) ≤ (involutionCount (G n) : ℝ) := by exact_mod_cast hT_ge
  exact hZ_r.trans (((div_lt_iff₀' hc).mp hM).le.trans (mul_le_mul_of_nonneg_left hT_r hc.le))

/-- Sufficiently large dihedral groups `DihedralGroup (k + 1)` are product-dominant, proved
directly from `mptq_asymptotic_criteria` using `Z_k = o(T_k)`. -/
theorem isProductDominant_eventually_dihedralGroup :
    ∀ᶠ k in Filter.atTop, IsProductDominant (DihedralGroup (k + 1)) :=
  isProductDominant_eventually_dihedralGroup_of_tendsto
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)

end StatisticsAndAsymptotics

/-! ### 3. Sharpened dihedral double-product forbiddance bound -/

section DihedralPPBound

private lemma rpow_seven_quarter_le_nineteen_sixth :
    (7 : ℝ) ^ ((1 : ℝ) / 4) ≤ (19 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h12 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 12 ≤ ((19 : ℝ) ^ ((1 : ℝ) / 6)) ^ 12 := by
    rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 12, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((19 : ℝ) ^ ((1 : ℝ) / 6)) 12, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h12

private lemma rpow_seven_div_four_le_rpow_nineteen_div_six {x : ℝ} (hx : 0 ≤ x) :
    (7 : ℝ) ^ (x / 4) ≤ (19 : ℝ) ^ (x / 6) := by
  rw [show x / 4 = ((1 : ℝ) / 4) * x by ring, show x / 6 = ((1 : ℝ) / 6) * x by ring,
    Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) rpow_seven_quarter_le_nineteen_sixth hx

/-- In `DihedralGroup k` (`[NeZero k]`), the centralizer of any reflection `DihedralGroup.sr i`
has cardinality at most `4`. -/
theorem card_centralizer_dihedralGroup_sr_le_four {k : ℕ} [NeZero k] (i : ZMod k) :
    Nat.card (Subgroup.centralizer ({DihedralGroup.sr i} : Set (DihedralGroup k))) ≤ 4 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let h2 : ZMod k := ((k / 2 : ℕ) : ZMod k)
  let S4 : Finset (DihedralGroup k) :=
    {DihedralGroup.r 0, DihedralGroup.r h2, DihedralGroup.sr i, DihedralGroup.sr (i + h2)}
  have hsub : (Finset.univ.filter fun z : DihedralGroup k ↦
      z ∈ Subgroup.centralizer ({DihedralGroup.sr i} : Set (DihedralGroup k))) ⊆ S4 := by
    intro z hz
    have hcomm : DihedralGroup.sr i * z = z * DihedralGroup.sr i :=
      (Subgroup.mem_centralizer_iff.mp (Finset.mem_filter.mp hz).2) _ (Set.mem_singleton _)
    simp only [S4, Finset.mem_insert, Finset.mem_singleton]
    rcases z with x | y
    · rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hcomm
      have hneg : x = -x := add_left_cancel (a := i) (by simpa [sub_eq_add_neg] using hcomm)
      rcases zmod_add_self_eq_zero_mem (eq_neg_iff_add_eq_zero.mp hneg) with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (congrArg DihedralGroup.r hx))
    · rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq] at hcomm
      have hneg : y - i = -(y - i) := by rw [neg_sub]; exact hcomm
      rcases zmod_add_self_eq_zero_mem (eq_neg_iff_add_eq_zero.mp hneg) with hy0 | hyh
      · rw [sub_eq_zero.mp hy0]; exact Or.inr (Or.inr (Or.inl rfl))
      · have hy : y = i + h2 := by rw [← add_sub_cancel i y, hyh]
        exact Or.inr (Or.inr (Or.inr (congrArg DihedralGroup.sr hy)))
  have hcard4 : S4.card ≤ 4 := by
    dsimp only [S4]
    calc
      ({DihedralGroup.r 0, DihedralGroup.r h2, DihedralGroup.sr i,
          DihedralGroup.sr (i + h2)} : Finset (DihedralGroup k)).card
        ≤ ({DihedralGroup.r h2, DihedralGroup.sr i,
            DihedralGroup.sr (i + h2)} : Finset (DihedralGroup k)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({DihedralGroup.sr i, DihedralGroup.sr (i + h2)} : Finset (DihedralGroup k)).card +
            1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({DihedralGroup.sr (i + h2)} : Finset (DihedralGroup k)).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  exact (Finset.card_le_card hsub).trans hcard4

private lemma forbProdDigraph_dihedral_sr_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : ZMod k) :
    ((forbProdDigraph (DihedralGroup k) (DihedralGroup.sr i)).merrifieldSimmonsIndex : ℝ) ≤
      (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) := by
  have hN4 : 4 ≤ Fintype.card (DihedralGroup k) := by rw [DihedralGroup.card]; omega
  have hle := forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le
    (card_centralizer_dihedralGroup_sr_le_four i) hN4
  have hsqrt4 : (Real.sqrt 3) ^ 4 = (9 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have h7sub : (7 : ℝ) ^ (((Fintype.card (DihedralGroup k) - 4 : ℕ) : ℝ) / 4) =
      (7 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 4) / 7 := by
    rw [Nat.cast_sub hN4,
      show ((Fintype.card (DihedralGroup k) : ℝ) - (4 : ℕ)) / 4 =
        (Fintype.card (DihedralGroup k) : ℝ) / 4 - 1 by push_cast; ring,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  calc
    ((forbProdDigraph (DihedralGroup k) (DihedralGroup.sr i)).merrifieldSimmonsIndex : ℝ)
      ≤ (Real.sqrt 3) ^ 4 *
          (7 : ℝ) ^ (((Fintype.card (DihedralGroup k) - 4 : ℕ) : ℝ) / 4) := hle
    _ = (9 / 7 : ℝ) * (7 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 4) := by
        rw [hsqrt4, h7sub]; ring
    _ ≤ (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left
          (rpow_seven_div_four_le_rpow_nineteen_div_six (Nat.cast_nonneg _)) (by norm_num)

private def dihedralReflPPDigraph {k : ℕ} (a b : ZMod k) : Digraph (ZMod k) where
  Adj x y := y - x = a ∨ y - x = b

private lemma dihedralReflPPDigraph_merrifieldSimmonsIndex_le {k : ℕ} [NeZero k] {a b : ZMod k}
    (hab : a ≠ b) :
    ((dihedralReflPPDigraph a b).merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((k : ℝ) / 6) := by
  classical
  let D : Digraph (ZMod k) := dihedralReflPPDigraph a b
  by_cases h0 : a = 0 ∨ b = 0
  · have hind : D.indepFinsets = {∅} := by
      ext I
      simp only [Digraph.mem_indepFinsets, Finset.mem_singleton, D, dihedralReflPPDigraph]
      refine ⟨fun hI ↦ ?_, fun h ↦ h ▸ by simp⟩
      ext x
      simp only [Finset.notMem_empty, iff_false]
      exact fun hx ↦ hI hx hx (by rcases h0 with rfl | rfl <;> simp)
    rw [Digraph.merrifieldSimmonsIndex_def, hind, Finset.card_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  · push Not at h0
    rcases h0 with ⟨ha0, hb0⟩
    have hloop : D.IsLoopless := by
      rw [Digraph.isLoopless_iff]
      intro x hadj
      simp only [D, dihedralReflPPDigraph, sub_self] at hadj
      exact hadj.elim (fun h ↦ ha0 h.symm) (fun h ↦ hb0 h.symm)
    let Γ : SimpleGraph (ZMod k) := D.toSimpleGraphInclusive
    have hΓ_adj : ∀ x y : ZMod k,
        Γ.Adj x y ↔ y = x + a ∨ y = x - a ∨ y = x + b ∨ y = x - b := by
      intro x y
      simp only [Γ, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D,
        dihedralReflPPDigraph]
      have h1 : y - x = a ↔ y = x + a := ⟨fun h ↦ by rw [← h, add_sub_cancel],
        fun h ↦ by rw [h, add_sub_cancel_left]⟩
      have h2 : y - x = b ↔ y = x + b := ⟨fun h ↦ by rw [← h, add_sub_cancel],
        fun h ↦ by rw [h, add_sub_cancel_left]⟩
      have h3 : x - y = a ↔ y = x - a := ⟨fun h ↦ by rw [← h, sub_sub_cancel],
        fun h ↦ by rw [h, sub_sub_cancel]⟩
      have h4 : x - y = b ↔ y = x - b := ⟨fun h ↦ by rw [← h, sub_sub_cancel],
        fun h ↦ by rw [h, sub_sub_cancel]⟩
      rw [h1, h2, h3, h4]
      refine ⟨fun ⟨_, hor⟩ ↦ by tauto, fun hor ↦ ⟨?_, by tauto⟩⟩
      rintro rfl
      rcases hor with h | h | h | h
      · exact ha0 (add_eq_left.mp h.symm)
      · exact ha0 (sub_eq_self.mp h.symm)
      · exact hb0 (add_eq_left.mp h.symm)
      · exact hb0 (sub_eq_self.mp h.symm)
    have hnbhd : ∀ x : ZMod k, Γ.neighborFinset x = {x + a, x - a, x + b, x - b} := fun x ↦ by
      ext y; rw [SimpleGraph.mem_neighborFinset, hΓ_adj]; simp
    have hdeg : ∀ x : ZMod k, 2 ≤ Γ.degree x ∧ Γ.degree x ≤ 4 := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd x]
      refine ⟨?_, ?_⟩
      · have hne : x + a ≠ x + b := fun heq ↦ hab (add_left_cancel heq)
        have hpair : ({x + a, x + b} : Finset (ZMod k)) ⊆ {x + a, x - a, x + b, x - b} := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hpair)
      · calc
          ({x + a, x - a, x + b, x - b} : Finset (ZMod k)).card
            ≤ ({x - a, x + b, x - b} : Finset (ZMod k)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x + b, x - b} : Finset (ZMod k)).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({x - b} : Finset (ZMod k)).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
    change (D.merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((k : ℝ) / 6)
    rw [hloop.merrifieldSimmonsIndex_eq_toSimpleGraphInclusive]
    have hsssz := SimpleGraph.merrifieldSimmonsIndex_le_rpow_nineteen_div_six (G := Γ) hdeg
    rwa [ZMod.card] at hsssz

private def isDihedralRot {k : ℕ} : DihedralGroup k → Bool
  | .r _ => true
  | .sr _ => false

private lemma forbPPDigraph_dihedral_r_r_eq_mul {k : ℕ} [NeZero k] (a b : ZMod k) :
    (forbPPDigraph (DihedralGroup k) (DihedralGroup.r a)
        (DihedralGroup.r b)).merrifieldSimmonsIndex =
      (forbPPDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)
        (Multiplicative.ofAdd b)).merrifieldSimmonsIndex *
        (dihedralReflPPDigraph a b).merrifieldSimmonsIndex := by
  classical
  let D := forbPPDigraph (DihedralGroup k) (DihedralGroup.r a) (DihedralGroup.r b)
  let P : Bool → Set (DihedralGroup k) := fun t ↦ {z | isDihedralRot z = t}
  have hpart := D.merrifieldSimmonsIndex_eq_prod_of_partition P
    (fun z ↦ ⟨isDihedralRot z, rfl⟩)
    (fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ hne (hz1.symm.trans hz2))
    (fun b₁ b₂ hne u v hu hv hadj ↦ by
      rcases u with x | y <;> rcases v with x' | y'
      · exact hne (hu.symm.trans hv)
      · simp [D, forbPPDigraph_adj] at hadj
      · simp [D, forbPPDigraph_adj] at hadj
      · exact hne (hu.symm.trans hv))
  rw [Fintype.prod_bool] at hpart
  let isoRot : (forbPPDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)
      (Multiplicative.ofAdd b)).Iso (D.induce (P true)) :=
    { toFun := fun x ↦ ⟨DihedralGroup.r (Multiplicative.toAdd x), rfl⟩
      invFun := fun z ↦ match z.1, z.2 with
        | DihedralGroup.r x, _ => Multiplicative.ofAdd x
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with x | y
        · rfl
        · exact False.elim (Bool.false_ne_true hz)
      map_rel_iff' := fun {x y} ↦ by
        change (D.induce (P true)).Adj ⟨DihedralGroup.r (Multiplicative.toAdd x), rfl⟩
            ⟨DihedralGroup.r (Multiplicative.toAdd y), rfl⟩ ↔
          (forbPPDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)
            (Multiplicative.ofAdd b)).Adj x y
        rw [Digraph.induce_adj, forbPPDigraph_adj, forbPPDigraph_adj, DihedralGroup.r_mul_r,
          DihedralGroup.r.injEq, DihedralGroup.r.injEq]
        have hiff : ∀ c : ZMod k,
            Multiplicative.toAdd x + Multiplicative.toAdd y = c ↔
              x * y = Multiplicative.ofAdd c := fun c ↦
          ⟨fun h ↦ by rw [← h, ofAdd_add, ofAdd_toAdd, ofAdd_toAdd],
            fun h ↦ by rw [← toAdd_ofAdd c, ← h, toAdd_mul]⟩
        rw [hiff a, hiff b] }
  let isoRefl : (dihedralReflPPDigraph a b).Iso (D.induce (P false)) :=
    { toFun := fun x ↦ ⟨DihedralGroup.sr x, rfl⟩
      invFun := fun z ↦ match z.1, z.2 with
        | DihedralGroup.sr y, _ => y
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with x | y
        · exact False.elim (Bool.false_ne_true hz.symm)
        · rfl
      map_rel_iff' := fun {x y} ↦ by
        simp [Digraph.induce_adj, D, forbPPDigraph_adj, dihedralReflPPDigraph] }
  rw [hpart, ← isoRot.merrifieldSimmonsIndex_eq, ← isoRefl.merrifieldSimmonsIndex_eq]

/-- Sharpened double-product forbiddance bound on `DihedralGroup k`: for `k ≥ 3` and `g ≠ h` in
`DihedralGroup k`, `(i(F_{PP}(g, h)) : ℝ) ≤ (9 / 7) * 19 ^ (|D_k| / 6)`. -/
theorem forbPPDigraph_merrifieldSimmonsIndex_dihedral_le {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {g h : DihedralGroup k} (hne : g ≠ h) :
    ((forbPPDigraph (DihedralGroup k) g h).merrifieldSimmonsIndex : ℝ) ≤
      (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) := by
  rcases g with a | i
  · rcases h with b | j
    · have hab : a ≠ b := fun heq ↦ hne (congrArg DihedralGroup.r heq)
      have hab_mul : (Multiplicative.ofAdd a : Multiplicative (ZMod k)) ≠
          Multiplicative.ofAdd b := fun heq ↦ hab (Multiplicative.ofAdd.injective heq)
      have hrot : ((forbPPDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)
          (Multiplicative.ofAdd b)).merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((k : ℝ) / 6) := by
        have hc := forbPPDigraph_merrifieldSimmonsIndex_le_of_commGroup hab_mul
        rw [Fintype.card_multiplicative, ZMod.card] at hc
        exact hc.trans (rpow_seven_div_four_le_rpow_nineteen_div_six (Nat.cast_nonneg k))
      have hrefl := dihedralReflPPDigraph_merrifieldSimmonsIndex_le hab
      have hprod := congrArg (Nat.cast (R := ℝ)) (forbPPDigraph_dihedral_r_r_eq_mul a b)
      push_cast at hprod
      rw [hprod]
      calc
        ((forbPPDigraph (Multiplicative (ZMod k)) (Multiplicative.ofAdd a)
              (Multiplicative.ofAdd b)).merrifieldSimmonsIndex : ℝ) *
            ((dihedralReflPPDigraph a b).merrifieldSimmonsIndex : ℝ)
          ≤ (19 : ℝ) ^ ((k : ℝ) / 6) * (19 : ℝ) ^ ((k : ℝ) / 6) :=
            mul_le_mul hrot hrefl (Nat.cast_nonneg _) (by positivity)
        _ = (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) := by
            rw [← Real.rpow_add (by norm_num), DihedralGroup.card, Nat.cast_mul, Nat.cast_ofNat]
            congr 1; ring
        _ ≤ (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) := by
            have hnn : 0 ≤ (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) := by positivity
            linarith
    · have hmin : ((forbPPDigraph (DihedralGroup k) (DihedralGroup.r a)
          (DihedralGroup.sr j)).merrifieldSimmonsIndex : ℝ) ≤
          ((forbProdDigraph (DihedralGroup k) (DihedralGroup.sr j)).merrifieldSimmonsIndex : ℝ) :=
        Nat.cast_le.mpr
          ((forbPPDigraph_merrifieldSimmonsIndex_le_min _ _).trans (min_le_right _ _))
      exact hmin.trans (forbProdDigraph_dihedral_sr_le hk j)
  · have hmin : ((forbPPDigraph (DihedralGroup k) (DihedralGroup.sr i)
        h).merrifieldSimmonsIndex : ℝ) ≤
        ((forbProdDigraph (DihedralGroup k) (DihedralGroup.sr i)).merrifieldSimmonsIndex : ℝ) :=
      Nat.cast_le.mpr
        ((forbPPDigraph_merrifieldSimmonsIndex_le_min _ _).trans (min_le_left _ _))
    exact hmin.trans (forbProdDigraph_dihedral_sr_le hk i)

end DihedralPPBound

/-! ### 4. Explicit upper envelope `dihedralUpperBoundU` and dominance for `k ≥ 61` -/

section AnalyticThreshold

/-- The explicit single-forbiddance upper envelope
`U_k := (T_k + Z_k) * (√3) ^ (2 * k) + (4 * k - T_k - Z_k) * 1.68 ^ (2 * k)` for
`DihedralGroup k`. -/
noncomputable def dihedralUpperBoundU (k : ℕ) [NeZero k] : ℝ :=
  ((involutionCount (DihedralGroup k) : ℝ) + (centerCard (DihedralGroup k) : ℝ)) *
      (Real.sqrt 3) ^ (2 * k) +
    (4 * (k : ℝ) - (involutionCount (DihedralGroup k) : ℝ) -
      (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k)

/-- Definitional unfolding of `dihedralUpperBoundU`. -/
lemma dihedralUpperBoundU_def (k : ℕ) [NeZero k] :
    dihedralUpperBoundU k =
      ((involutionCount (DihedralGroup k) : ℝ) + (centerCard (DihedralGroup k) : ℝ)) *
          (Real.sqrt 3) ^ (2 * k) +
        (4 * (k : ℝ) - (involutionCount (DihedralGroup k) : ℝ) -
          (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k) := by rfl

/-- `dihedralUpperBoundU k` is strictly positive for every `k ≥ 1` (`[NeZero k]`). -/
theorem dihedralUpperBoundU_pos (k : ℕ) [NeZero k] : 0 < dihedralUpperBoundU k := by
  rw [dihedralUpperBoundU_def]
  have hT_le : (involutionCount (DihedralGroup k) : ℝ) ≤ 2 * (k : ℝ) := by
    have hlt := (involutionCount_lt_card (DihedralGroup k)).le
    rw [DihedralGroup.card] at hlt; exact_mod_cast hlt
  have hZ_le : (centerCard (DihedralGroup k) : ℝ) ≤ 2 * (k : ℝ) := by
    have hle := centerCard_le_card (DihedralGroup k)
    rw [DihedralGroup.card] at hle; exact_mod_cast hle
  have hZ_pos : (0 : ℝ) < (centerCard (DihedralGroup k) : ℝ) :=
    Nat.cast_pos.mpr (one_le_centerCard (DihedralGroup k))
  have hT_nn : (0 : ℝ) ≤ (involutionCount (DihedralGroup k) : ℝ) := Nat.cast_nonneg _
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt 3) ^ (2 * k) :=
    pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  have h1 : 0 < ((involutionCount (DihedralGroup k) : ℝ) + (centerCard (DihedralGroup k) : ℝ)) *
      (Real.sqrt 3) ^ (2 * k) := mul_pos (by linarith) hsqrt_pos
  have h2 : 0 ≤ (4 * (k : ℝ) - (involutionCount (DihedralGroup k) : ℝ) -
      (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private lemma forbQuotSum_add_forbProdSum_dihedral_le (k : ℕ) [NeZero k] :
    forbQuotSum (DihedralGroup k) + forbProdSum (DihedralGroup k) ≤ dihedralUpperBoundU k := by
  obtain ⟨_, hQ⟩ := sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds (DihedralGroup k)
  obtain ⟨_, hP⟩ := sum_forbProdDigraph_merrifieldSimmonsIndex_bounds (DihedralGroup k)
  rw [← forbQuotSum_def] at hQ
  rw [← forbProdSum_def] at hP
  have h7_le : (7 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 4) ≤
      (1.68 : ℝ) ^ Fintype.card (DihedralGroup k) := by
    rw [show (Fintype.card (DihedralGroup k) : ℝ) / 4 =
        ((1 : ℝ) / 4) * (Fintype.card (DihedralGroup k) : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) rpow_seven_quarter_lt.le _
  have hT_sub_nn : 0 ≤ (Fintype.card (DihedralGroup k) : ℝ) -
      (involutionCount (DihedralGroup k) : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (involutionCount_lt_card _).le)
  have hmul := mul_le_mul_of_nonneg_left h7_le hT_sub_nn
  have hQ1 : forbQuotSum (DihedralGroup k) ≤
      (involutionCount (DihedralGroup k) : ℝ) * (Real.sqrt 3) ^ Fintype.card (DihedralGroup k) +
        ((Fintype.card (DihedralGroup k) : ℝ) - (involutionCount (DihedralGroup k) : ℝ)) *
          (1.68 : ℝ) ^ Fintype.card (DihedralGroup k) := by linarith
  rw [DihedralGroup.card, Nat.cast_mul, Nat.cast_ofNat] at hQ1 hP
  rw [dihedralUpperBoundU_def]
  linarith

/-- Combined double-forbiddance sum bound on `DihedralGroup k` (`k ≥ 3`):
`PP(D_k) + QQ(D_k) ≤ (16 / 7) * (2 * k) * (2 * k - 1) * 19 ^ (2 * k / 6)`. -/
theorem forbPP_add_forbQQ_dihedral_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    forbPPSum (DihedralGroup k) + forbQQSum (DihedralGroup k) ≤
      (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
  have hoff_card : ((Finset.univ : Finset (DihedralGroup k)).offDiag.card : ℝ) =
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) := by
    have hle : 2 * k ≤ (2 * k) * (2 * k) := Nat.le_mul_self (2 * k)
    rw [Finset.offDiag_card, Finset.card_univ, DihedralGroup.card, Nat.cast_sub hle]
    push_cast; ring
  have hPP : forbPPSum (DihedralGroup k) ≤
      (9 / 7 : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1)) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
    rw [forbPPSum_def]
    calc
      ∑ p ∈ (Finset.univ : Finset (DihedralGroup k)).offDiag,
          ((forbPPDigraph (DihedralGroup k) p.1 p.2).merrifieldSimmonsIndex : ℝ)
        ≤ ∑ _p ∈ (Finset.univ : Finset (DihedralGroup k)).offDiag,
            (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) :=
          Finset.sum_le_sum fun p hp ↦
            forbPPDigraph_merrifieldSimmonsIndex_dihedral_le hk (Finset.mem_offDiag.mp hp).2.2
      _ = (9 / 7 : ℝ) * ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1)) *
            (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, hoff_card, DihedralGroup.card, Nat.cast_mul,
              Nat.cast_ofNat]; ring
  have hQQ : forbQQSum (DihedralGroup k) ≤
      ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1)) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
    rw [forbQQSum_def]
    calc
      ∑ p ∈ (Finset.univ : Finset (DihedralGroup k)).offDiag,
          ((forbQQDigraph (DihedralGroup k) p.1 p.2).merrifieldSimmonsIndex : ℝ)
        ≤ ∑ _p ∈ (Finset.univ : Finset (DihedralGroup k)).offDiag,
            (19 : ℝ) ^ ((Fintype.card (DihedralGroup k) : ℝ) / 6) :=
          Finset.sum_le_sum fun p hp ↦
            forbQQDigraph_merrifieldSimmonsIndex_le (Finset.mem_offDiag.mp hp).2.2
      _ = ((2 * (k : ℝ)) * (2 * (k : ℝ) - 1)) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, hoff_card, DihedralGroup.card, Nat.cast_mul,
              Nat.cast_ofNat]
  linarith

/-- Union-bound estimate `2 ^ (2 * k) - B(D_k) ≤ dihedralUpperBoundU k` for unbalanced subsets of
`DihedralGroup k`. -/
theorem two_pow_sub_balancedCount_dihedral_le (k : ℕ) [NeZero k] :
    ((2 ^ (2 * k) - balancedCount (DihedralGroup k) : ℕ) : ℝ) ≤ dihedralUpperBoundU k := by
  have h := two_pow_sub_balancedCount_le (DihedralGroup k)
  rw [DihedralGroup.card] at h
  exact h.trans (forbQuotSum_add_forbProdSum_dihedral_le k)

/-- Explicit second-moment upper bound on `DihedralGroup k` (`k ≥ 3`):
`M_2(D_k) ≤ U_k + (16 / 7) * (2 * k) * (2 * k - 1) * 19 ^ (2 * k / 6)`. -/
theorem momentSum_two_dihedral_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (momentSum (DihedralGroup k) 2 : ℝ) ≤
      dihedralUpperBoundU k +
        (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) := by
  have hm2 := momentSum_two_cast_le (DihedralGroup k)
  have hQP := forbQuotSum_add_forbProdSum_dihedral_le k
  have hPPQQ := forbPP_add_forbQQ_dihedral_le hk
  linarith

/-- Explicit first-moment lower bound on `DihedralGroup k`:
`(T_k - Z_k) * (√3) ^ (2 * k) - (2 * k - Z_k) * 1.68 ^ (2 * k) ≤ M_1(D_k)`. -/
theorem momentSum_one_dihedral_ge (k : ℕ) [NeZero k] :
    ((involutionCount (DihedralGroup k) : ℝ) - (centerCard (DihedralGroup k) : ℝ)) *
        (Real.sqrt 3) ^ (2 * k) -
      (2 * (k : ℝ) - (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k) ≤
      (momentSum (DihedralGroup k) 1 : ℝ) := by
  obtain ⟨hQ_low, _⟩ := sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds (DihedralGroup k)
  obtain ⟨_, hP_up⟩ := sum_forbProdDigraph_merrifieldSimmonsIndex_bounds (DihedralGroup k)
  rw [← forbQuotSum_def, DihedralGroup.card] at hQ_low
  rw [← forbProdSum_def, DihedralGroup.card, Nat.cast_mul, Nat.cast_ofNat] at hP_up
  rw [momentSum_one_cast_eq]
  linarith

private lemma rpow_nineteen_two_mul_div_six_le (k : ℕ) :
    (19 : ℝ) ^ ((2 * (k : ℝ)) / 6) ≤ (3 : ℝ) ^ k * (0.89 : ℝ) ^ k := by
  have h3_base : (19 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 * (0.89 : ℝ) := by
    have h3 : ((19 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (3 * (0.89 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((19 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h3
  rw [show (2 * (k : ℝ)) / 6 = ((1 : ℝ) / 3) * (k : ℝ) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h3_base k

private lemma pow_r_and_s_bounds :
    (0.9408 : ℝ) ^ 61 < (0.0245 : ℝ) ∧ (0.9408 : ℝ) ^ 62 < (0.0228 : ℝ) ∧
      (0.89 : ℝ) ^ 61 < (0.00085 : ℝ) ∧ (0.89 : ℝ) ^ 62 < (0.00075 : ℝ) := by
  have hr15 : (0.9408 : ℝ) ^ 15 < (0.4004 : ℝ) := by norm_num
  have hs15 : (0.89 : ℝ) ^ 15 < (0.175 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (0.9408 : ℝ) ^ 61 = ((0.9408 : ℝ) ^ 15) ^ 4 * (0.9408 : ℝ) := by ring
      _ < (0.4004 : ℝ) ^ 4 * (0.9408 : ℝ) := by gcongr
      _ < (0.0245 : ℝ) := by norm_num
  · calc (0.9408 : ℝ) ^ 62 = ((0.9408 : ℝ) ^ 15) ^ 4 * (0.9408 : ℝ) ^ 2 := by ring
      _ < (0.4004 : ℝ) ^ 4 * (0.9408 : ℝ) ^ 2 := by gcongr
      _ < (0.0228 : ℝ) := by norm_num
  · calc (0.89 : ℝ) ^ 61 = ((0.89 : ℝ) ^ 15) ^ 4 * (0.89 : ℝ) := by ring
      _ < (0.175 : ℝ) ^ 4 * (0.89 : ℝ) := by gcongr
      _ < (0.00085 : ℝ) := by norm_num
  · calc (0.89 : ℝ) ^ 62 = ((0.89 : ℝ) ^ 15) ^ 4 * (0.89 : ℝ) ^ 2 := by ring
      _ < (0.175 : ℝ) ^ 4 * (0.89 : ℝ) ^ 2 := by gcongr
      _ < (0.00075 : ℝ) := by norm_num

private lemma mul_pow_s_antitone {k₀ k : ℕ} (hk₀ : 61 ≤ k₀) (hk : k₀ ≤ k) :
    (k : ℝ) * (0.89 : ℝ) ^ k ≤ (k₀ : ℝ) * (0.89 : ℝ) ^ k₀ := by
  refine Nat.le_induction le_rfl (fun m hm ih ↦ ?_) k hk
  have hm_ge : (61 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hk₀.trans hm)
  have hstep : ((m + 1 : ℕ) : ℝ) * (0.89 : ℝ) ^ (m + 1) ≤ (m : ℝ) * (0.89 : ℝ) ^ m := by
    rw [Nat.cast_add_one, pow_succ' (0.89 : ℝ) m, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hstep.trans ih

private lemma scaled_dom_ineq {S L U V l u v : ℝ} (hS : 0 < S) (hU : 0 < U) (hV : 0 ≤ V)
    (hl : 0 < l) (hu : 0 ≤ u) (hL : l * S ≤ L) (hU_le : U ≤ u * S) (hV_le : V ≤ v * S)
    (hstrict : (1 / 2 : ℝ) * (u * (u + v)) < l ^ 2) :
    0 < L ∧ (1 : ℝ) / 2 < L ^ 2 / (U * (U + V)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hl hS) hL
  refine ⟨hL_pos, (lt_div_iff₀ (mul_pos hU (add_pos_of_pos_of_nonneg hU hV))).mpr ?_⟩
  have hden : U * (U + V) ≤ (u * (u + v)) * S ^ 2 := by
    calc U * (U + V) ≤ (u * S) * ((u + v) * S) :=
          mul_le_mul hU_le (by linarith) (add_nonneg hU.le hV) (mul_nonneg hu hS.le)
      _ = (u * (u + v)) * S ^ 2 := by ring
  have hnum : l ^ 2 * S ^ 2 ≤ L ^ 2 := by
    calc l ^ 2 * S ^ 2 = (l * S) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (mul_nonneg hl.le hS.le) hL 2
  calc (1 : ℝ) / 2 * (U * (U + V)) ≤ (1 / 2 : ℝ) * ((u * (u + v)) * S ^ 2) :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
    _ = ((1 / 2 : ℝ) * (u * (u + v))) * S ^ 2 := by ring
    _ < l ^ 2 * S ^ 2 := mul_lt_mul_of_pos_right hstrict (sq_pos_of_pos hS)
    _ ≤ L ^ 2 := hnum

private lemma dihedral_num_pos_and_dom_ineq_of_ge_61 {k : ℕ} [NeZero k] (hk : 61 ≤ k) :
    0 < ((involutionCount (DihedralGroup k) : ℝ) - (centerCard (DihedralGroup k) : ℝ)) *
          (Real.sqrt 3) ^ (2 * k) -
        (2 * (k : ℝ) - (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k) ∧
      (1 : ℝ) / 2 <
        (((involutionCount (DihedralGroup k) : ℝ) - (centerCard (DihedralGroup k) : ℝ)) *
            (Real.sqrt 3) ^ (2 * k) -
          (2 * (k : ℝ) - (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k)) ^ 2 /
          (dihedralUpperBoundU k *
            (dihedralUpperBoundU k +
              (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
                (19 : ℝ) ^ ((2 * (k : ℝ)) / 6))) := by
  have hk3 : 3 ≤ k := by omega
  have hsqrt_pow : (Real.sqrt 3) ^ (2 * k) = (3 : ℝ) ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  have h168_pow : (1.68 : ℝ) ^ (2 * k) = (3 : ℝ) ^ k * (0.9408 : ℝ) ^ k := by
    rw [pow_mul, show (1.68 : ℝ) ^ 2 = 3 * (0.9408 : ℝ) by norm_num, mul_pow]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set S : ℝ := (k : ℝ) * (3 : ℝ) ^ k
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  set L : ℝ := ((involutionCount (DihedralGroup k) : ℝ) - (centerCard (DihedralGroup k) : ℝ)) *
      (Real.sqrt 3) ^ (2 * k) -
    (2 * (k : ℝ) - (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k)
  set U : ℝ := dihedralUpperBoundU k
  set V : ℝ :=
    (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * (19 : ℝ) ^ ((2 * (k : ℝ)) / 6)
  have hU_pos : 0 < U := dihedralUpperBoundU_pos k
  have hk61_r : (61 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_nn : 0 ≤ V := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    (by linarith)) (by positivity)
  have hV_le_gen : V ≤ ((64 / 7 : ℝ) * ((k : ℝ) * (0.89 : ℝ) ^ k)) * S := by
    calc V ≤ (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ)) * ((3 : ℝ) ^ k * (0.89 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (rpow_nineteen_two_mul_div_six_le k) (by positivity) (by positivity)
      _ = ((64 / 7 : ℝ) * ((k : ℝ) * (0.89 : ℝ) ^ k)) * S := by dsimp only [S]; ring
  obtain ⟨hr61, hr62, hs61, hs62⟩ := pow_r_and_s_bounds
  by_cases hev : Even k
  · have hk62 : 62 ≤ k := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exfalso; exact (by decide : ¬ Even 61) hev
      · omega
    have hinv_le : 1 / (k : ℝ) ≤ 1 / 62 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk62)
    have hr_le : (0.9408 : ℝ) ^ k ≤ (0.0228 : ℝ) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hk62).trans hr62.le
    have hks_le : (k : ℝ) * (0.89 : ℝ) ^ k ≤ 62 * (0.00075 : ℝ) :=
      (mul_pow_s_antitone (by decide) hk62).trans
        (mul_le_mul_of_nonneg_left hs62.le (by norm_num))
    have hZ_even : centerCard (DihedralGroup k) = 2 := by
      rw [centerCard_dihedralGroup hk3]; split_ifs; rfl
    have hT_even : involutionCount (DihedralGroup k) = k + 1 := by
      rw [involutionCount_dihedralGroup k]; split_ifs; rfl
    have hL_eq : L = ((1 - 1 / (k : ℝ)) - (2 - 2 / (k : ℝ)) * (0.9408 : ℝ) ^ k) * S := by
      dsimp only [L, S]
      rw [hZ_even, hT_even, hsqrt_pow, h168_pow]; push_cast; field_simp [hk_pos.ne']; ring
    have hU_eq : U = ((1 + 3 / (k : ℝ)) + (3 - 3 / (k : ℝ)) * (0.9408 : ℝ) ^ k) * S := by
      dsimp only [U, S]
      rw [dihedralUpperBoundU_def, hZ_even, hT_even, hsqrt_pow, h168_pow]
      push_cast; field_simp [hk_pos.ne']; ring
    have h2sub : (2 - 2 / (k : ℝ)) * (0.9408 : ℝ) ^ k ≤ 2 * (0.9408 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (sub_le_self 2 (by positivity)) (by positivity)
    have h3sub : (3 - 3 / (k : ℝ)) * (0.9408 : ℝ) ^ k ≤ 3 * (0.9408 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (sub_le_self 3 (by positivity)) (by positivity)
    have h3div : 3 / (k : ℝ) ≤ 3 / 62 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hk62)
    refine scaled_dom_ineq hS_pos hU_pos hV_nn
      (l := (61 / 62 : ℝ) - 2 * (0.0228 : ℝ)) (u := (65 / 62 : ℝ) + 3 * (0.0228 : ℝ))
      (v := (64 / 7 : ℝ) * (62 * (0.00075 : ℝ)))
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · rw [hL_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
    · rw [hU_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
    · exact hV_le_gen.trans (mul_le_mul_of_nonneg_right (by gcongr) hS_pos.le)
  · have hinv_le : 1 / (k : ℝ) ≤ 1 / 61 := one_div_le_one_div_of_le (by norm_num) hk61_r
    have hr_le : (0.9408 : ℝ) ^ k ≤ (0.0245 : ℝ) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans hr61.le
    have hks_le : (k : ℝ) * (0.89 : ℝ) ^ k ≤ 61 * (0.00085 : ℝ) :=
      (mul_pow_s_antitone (by decide) hk).trans
        (mul_le_mul_of_nonneg_left hs61.le (by norm_num))
    have hZ_odd : centerCard (DihedralGroup k) = 1 := by
      rw [centerCard_dihedralGroup hk3]; split_ifs; rfl
    have hT_odd : involutionCount (DihedralGroup k) = k := by
      rw [involutionCount_dihedralGroup k]; split_ifs; rfl
    have hL_eq : L = ((1 - 1 / (k : ℝ)) - (2 - 1 / (k : ℝ)) * (0.9408 : ℝ) ^ k) * S := by
      dsimp only [L, S]
      rw [hZ_odd, hT_odd, hsqrt_pow, h168_pow]; push_cast; field_simp [hk_pos.ne']
    have hU_eq : U = ((1 + 1 / (k : ℝ)) + (3 - 1 / (k : ℝ)) * (0.9408 : ℝ) ^ k) * S := by
      dsimp only [U, S]
      rw [dihedralUpperBoundU_def, hZ_odd, hT_odd, hsqrt_pow, h168_pow]
      push_cast; field_simp [hk_pos.ne']; ring
    have h2sub : (2 - 1 / (k : ℝ)) * (0.9408 : ℝ) ^ k ≤ 2 * (0.9408 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (sub_le_self 2 (by positivity)) (by positivity)
    have h3sub : (3 - 1 / (k : ℝ)) * (0.9408 : ℝ) ^ k ≤ 3 * (0.9408 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (sub_le_self 3 (by positivity)) (by positivity)
    refine scaled_dom_ineq hS_pos hU_pos hV_nn
      (l := (60 / 61 : ℝ) - 2 * (0.0245 : ℝ)) (u := (62 / 61 : ℝ) + 3 * (0.0245 : ℝ))
      (v := (64 / 7 : ℝ) * (61 * (0.00085 : ℝ)))
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · rw [hL_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
    · rw [hU_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
    · exact hV_le_gen.trans (mul_le_mul_of_nonneg_right (by gcongr) hS_pos.le)

/-- Analytic threshold inequality on `DihedralGroup k` for all `k ≥ 61`:
`1 / 2 < ((T_k - Z_k) * (√3) ^ (2 * k) - (2 * k - Z_k) * 1.68 ^ (2 * k)) ^ 2 /
  (U_k * (U_k + (16 / 7) * (2 * k) * (2 * k - 1) * 19 ^ (2 * k / 6)))`. -/
theorem dihedral_dom_ineq_of_ge_61 {k : ℕ} [NeZero k] (hk : 61 ≤ k) :
    (1 : ℝ) / 2 <
      (((involutionCount (DihedralGroup k) : ℝ) - (centerCard (DihedralGroup k) : ℝ)) *
          (Real.sqrt 3) ^ (2 * k) -
        (2 * (k : ℝ) - (centerCard (DihedralGroup k) : ℝ)) * (1.68 : ℝ) ^ (2 * k)) ^ 2 /
        (dihedralUpperBoundU k *
          (dihedralUpperBoundU k +
            (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
              (19 : ℝ) ^ ((2 * (k : ℝ)) / 6))) :=
  (dihedral_num_pos_and_dom_ineq_of_ge_61 hk).2

private lemma unbal_and_momentSum_two_pos_of_momentSum_one_pos {G : Type*} [Group G] [Fintype G]
    (hm1 : 0 < momentSum G 1) :
    0 < ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) := by
  classical
  have hex : ∃ A : Finset G, prodQuotDiff A ≠ 0 := by
    by_contra h; push Not at h
    have h0 : momentSum G 1 = 0 := by
      rw [momentSum_def]; exact Finset.sum_eq_zero fun A _ ↦ by rw [pow_one, h A]
    omega
  obtain ⟨A, hA⟩ := hex
  have hunbal : 0 < 2 ^ Fintype.card G - balancedCount G := by
    rw [two_pow_sub_balancedCount_eq]
    rcases isMPTQ_or_isMQTP_or_isBalancedProdQuot A with hmptq | hmqtp | hbal
    · have : 0 < mptqCount G := by
        rw [mptqCount_def, Finset.card_pos]
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hmptq⟩⟩
      omega
    · have : 0 < mqtpCount G := by
        rw [mqtpCount_def, Finset.card_pos]
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hmqtp⟩⟩
      omega
    · exact False.elim (hA ((prodQuotDiff_eq_zero_iff A).mpr hbal))
  have hm2_pos : (0 : ℤ) < momentSum G 2 := by
    rw [momentSum_def]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hA)
      (Finset.single_le_sum (fun B _ ↦ sq_nonneg (prodQuotDiff B)) (Finset.mem_univ A))
  exact mul_pos (Nat.cast_pos.mpr hunbal) (Int.cast_pos.mpr hm2_pos)

/-- Every dihedral group `DihedralGroup k` with `k ≥ 61` is product-dominant, concluded via
`dom_ineq` from the explicit analytic moment inequality `dihedral_dom_ineq_of_ge_61`. -/
theorem isProductDominant_dihedralGroup_of_ge_61 {k : ℕ} [NeZero k] (hk : 61 ≤ k) :
    IsProductDominant (DihedralGroup k) := by
  obtain ⟨hL_pos, hdom_u⟩ := dihedral_num_pos_and_dom_ineq_of_ge_61 hk
  have hm1_ge := momentSum_one_dihedral_ge k
  have hm1_pos : 0 < momentSum (DihedralGroup k) 1 := Int.cast_pos.mp (hL_pos.trans_le hm1_ge)
  have hden_pos := unbal_and_momentSum_two_pos_of_momentSum_one_pos hm1_pos
  have hunbal_le : ((2 ^ Fintype.card (DihedralGroup k) -
      balancedCount (DihedralGroup k) : ℕ) : ℝ) ≤ dihedralUpperBoundU k := by
    rw [DihedralGroup.card]; exact two_pow_sub_balancedCount_dihedral_le k
  have hm2_le := momentSum_two_dihedral_le (k := k) (by omega)
  have hm2_nn : 0 ≤ (momentSum (DihedralGroup k) 2 : ℝ) := by
    have hz : (0 : ℤ) ≤ momentSum (DihedralGroup k) 2 := by
      rw [momentSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact_mod_cast hz
  have hden_le : ((2 ^ Fintype.card (DihedralGroup k) -
        balancedCount (DihedralGroup k) : ℕ) : ℝ) * (momentSum (DihedralGroup k) 2 : ℝ) ≤
      dihedralUpperBoundU k *
        (dihedralUpperBoundU k +
          (16 / 7 : ℝ) * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
            (19 : ℝ) ^ ((2 * (k : ℝ)) / 6)) :=
    mul_le_mul hunbal_le hm2_le hm2_nn (dihedralUpperBoundU_pos k).le
  have hnum_le := pow_le_pow_left₀ hL_pos.le hm1_ge 2
  have hineq : (1 : ℝ) / 2 < (momentSum (DihedralGroup k) 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card (DihedralGroup k) - balancedCount (DihedralGroup k) : ℕ) : ℝ) *
        (momentSum (DihedralGroup k) 2 : ℝ)) :=
    hdom_u.trans_le (div_le_div₀ (sq_nonneg _) hnum_le hden_pos hden_le)
  exact (dom_ineq hineq).1 hm1_pos

end AnalyticThreshold

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

section Witnesses

/-- Concrete witness on `DihedralGroup 4` (`|D_4| = 8`, even `k = 4 ≥ 3`) verifying
`centerCard = 2`, `involutionCount = 5`, and both cases of
`forbPPDigraph_merrifieldSimmonsIndex_dihedral_le` (reflection pair `r 1 ≠ sr 0` and
distinct-rotation pair `r 1 ≠ r 2`). -/
theorem dihedral_four_forbPP_witness :
    centerCard (DihedralGroup 4) = 2 ∧
      involutionCount (DihedralGroup 4) = 5 ∧
      ((forbPPDigraph (DihedralGroup 4) (DihedralGroup.r 1)
          (DihedralGroup.sr 0)).merrifieldSimmonsIndex : ℝ) ≤
        (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup 4) : ℝ) / 6) ∧
      ((forbPPDigraph (DihedralGroup 4) (DihedralGroup.r 1)
          (DihedralGroup.r 2)).merrifieldSimmonsIndex : ℝ) ≤
        (9 / 7 : ℝ) * (19 : ℝ) ^ ((Fintype.card (DihedralGroup 4) : ℝ) / 6) := by
  have hZ : centerCard (DihedralGroup 4) = 2 := by
    rw [centerCard_dihedralGroup (by decide)]; decide
  have hT : involutionCount (DihedralGroup 4) = 5 := by
    rw [involutionCount_dihedralGroup 4]; decide
  exact ⟨hZ, hT,
    forbPPDigraph_merrifieldSimmonsIndex_dihedral_le (by decide) (by decide),
    forbPPDigraph_merrifieldSimmonsIndex_dihedral_le (by decide) (by decide)⟩

/-- Boundary witnesses for `isProductDominant_dihedralGroup_of_ge_61` at both the odd threshold
`k = 61` (`Z_61 = 1`, `T_61 = 61`) and the even threshold `k = 62` (`Z_62 = 2`, `T_62 = 63`). -/
theorem dihedral_61_62_productDominant_witness :
    centerCard (DihedralGroup 61) = 1 ∧
      involutionCount (DihedralGroup 61) = 61 ∧
      IsProductDominant (DihedralGroup 61) ∧
      centerCard (DihedralGroup 62) = 2 ∧
      involutionCount (DihedralGroup 62) = 63 ∧
      IsProductDominant (DihedralGroup 62) := by
  have hZ61 : centerCard (DihedralGroup 61) = 1 := by
    rw [centerCard_dihedralGroup (by decide)]; decide
  have hT61 : involutionCount (DihedralGroup 61) = 61 := by
    rw [involutionCount_dihedralGroup 61]; decide
  have hZ62 : centerCard (DihedralGroup 62) = 2 := by
    rw [centerCard_dihedralGroup (by decide)]; decide
  have hT62 : involutionCount (DihedralGroup 62) = 63 := by
    rw [involutionCount_dihedralGroup 62]; decide
  exact ⟨hZ61, hT61, isProductDominant_dihedralGroup_of_ge_61 (by decide),
    hZ62, hT62, isProductDominant_dihedralGroup_of_ge_61 (by decide)⟩

end Witnesses

end Papers.arxiv_2610_12912
