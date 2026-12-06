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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_12912.DominanceInequality
public import Papers.arxiv_2610_12912.SecondMoment

/-!
# Asymptotic Dominance Criteria via Single- and Double-Forbiddance Sums

Formalization of Section 5 and Section 1.2 of
Amit et al., *Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`),
expressing the moment-inequality ingredients `(M_1, M_2, 2^{|G|} - B)` in terms of the single- and
double-forbiddance sums `forbProdSum`, `forbQuotSum`, `forbPPSum`, and
`forbQQSum`, formulating the `(u, v)` polynomial criterion `uvCriterionPoly`, deriving
explicit quantitative ratio-threshold criteria for both product and quotient dominance, and proving
the sequential `o(1)` asymptotic dominance criteria `\label{thm:mptqresult}`.

## Main declarations

- Real error-decay limit: `tendsto_pow_three_mul_div_sqrt_three`.
- Forbiddance sums and criterion polynomial:
  `forbProdSum`, `forbQuotSum`, `forbPPSum`, `forbQQSum`,
  `uvCriterionPoly`, with `*_def`, `*_nonneg`, and `*_pos` lemmas.
- Moment and balance bounds:
  `momentSum_one_cast_eq`, `momentSum_two_cast_le`,
  `two_pow_sub_balancedCount_le`.
- `(u, v)` dominance criterion:
  `uvCriterionPoly_pos_iff_mul`, `uvCriterionPoly_strictAntiOn_left`,
  `uvCriterionPoly_strictAntiOn_right`, `uvCriterionPoly_antitone`,
  `uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one`,
  `isProductDominant_of_forbSums_mul`, `isQuotientDominant_of_forbSums_mul`,
  `isProductDominant_of_uvCriterion`, `isQuotientDominant_of_uvCriterion`,
  `uvCriterion_dominance`.
- Explicit asymptotic bounds and odd-order center-square reduction:
  `forbQuotSum_explicit_bounds`, `forbProdSum_explicit_bounds`,
  `forbPPSum_add_forbQQSum_le`, `odd_card_of_involutionCount_eq_zero`,
  `squareCentralCount_eq_centerCard_of_involutionCount_eq_zero`,
  `rpow_sqrt_three_squareCentral_div_center_le_card`.
- Quantitative threshold and sequential dominance theorems:
  `isProductDominant_of_ratio_threshold`, `isQuotientDominant_of_ratio_threshold`,
  `isProductDominant_eventually_of_isLittleO`,
  `isQuotientDominant_eventually_of_isLittleO`, `mptq_asymptotic_criteria`.
- Concrete non-vacuity and joint-satisfiability witnesses:
  `uvCriterionPoly_witness`, `dihedral_513_ratio_threshold_witness`,
  `multiplicative_zmod_1025_ratio_threshold_witness`,
  `dihedral_mptq_eventually_witness`, `odd_cyclic_mptq_eventually_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 1.2:
  `isProductDominant_eventually_of_isLittleO`,
  `isQuotientDominant_eventually_of_isLittleO`, `mptq_asymptotic_criteria`.
- Section 5:
  - `\label{lem:PQPPQQ}` (`\label{eq:M1_in_terms}`–`\label{eq:B_in_terms}`):
    `momentSum_one_cast_eq`, `momentSum_two_cast_le`,
    `two_pow_sub_balancedCount_le`.
  - `\label{lem:uv_criterion}`:
    `uvCriterionPoly`, `uvCriterionPoly_pos_iff_mul`,
    `uvCriterionPoly_strictAntiOn_left`, `uvCriterionPoly_strictAntiOn_right`,
    `uvCriterionPoly_antitone`, `uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one`,
    `isProductDominant_of_forbSums_mul`, `isQuotientDominant_of_forbSums_mul`,
    `isProductDominant_of_uvCriterion`, `isQuotientDominant_of_uvCriterion`,
    `uvCriterion_dominance`.
  - `\label{eq:Q_explicit}`, `\label{eq:sqrt3_le_N}`:
    `forbQuotSum_explicit_bounds`, `forbProdSum_explicit_bounds`,
    `forbPPSum_add_forbQQSum_le`, `tendsto_pow_three_mul_div_sqrt_three`,
    `rpow_sqrt_three_squareCentral_div_center_le_card`.
  - `\label{eq:case1_u}`–`\label{eq:case2_v}`:
    `isProductDominant_of_ratio_threshold`, `isQuotientDominant_of_ratio_threshold`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset


/-- Exponential decay of the error bound `N ^ 3 * (1.68 / √3) ^ N` as `N → ∞`. -/
theorem tendsto_pow_three_mul_div_sqrt_three :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ N)
      Filter.atTop (nhds 0) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt_sqrt : (1.68 : ℝ) < Real.sqrt 3 := by
    have hsq : (1.68 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) hsq
  have hr_nonneg : 0 ≤ (1.68 : ℝ) / Real.sqrt 3 := div_nonneg (by norm_num) hsqrt_pos.le
  have hr_lt_one : (1.68 : ℝ) / Real.sqrt 3 < 1 := (div_lt_one hsqrt_pos).mpr hlt_sqrt
  exact tendsto_pow_const_mul_const_pow_of_lt_one 3 hr_nonneg hr_lt_one



section ForbiddanceSums

variable (G : Type*) [Group G] [Fintype G]

/-- The single-product forbiddance sum `P(G) := ∑ g : G, i(F_P(g))` over a finite group `G`. -/
noncomputable def forbProdSum : ℝ :=
  ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ)

/-- Definitional unfolding of `forbProdSum`. -/
lemma forbProdSum_def :
    forbProdSum G = ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) := rfl

/-- `forbProdSum G` is nonnegative. -/
theorem forbProdSum_nonneg : 0 ≤ forbProdSum G :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `forbProdSum G` is strictly positive, since `1 ∈ G` and every digraph has `i(D) ≥ 1`. -/
theorem forbProdSum_pos : 0 < forbProdSum G :=
  Finset.sum_pos
    (fun _ _ ↦ Nat.cast_pos.mpr (Digraph.one_le_merrifieldSimmonsIndex _))
    ⟨1, Finset.mem_univ 1⟩

/-- The single-quotient forbiddance sum `Q(G) := ∑ g : G, i(F_Q(g))` over a finite group `G`. -/
noncomputable def forbQuotSum : ℝ :=
  ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ)

/-- Definitional unfolding of `forbQuotSum`. -/
lemma forbQuotSum_def :
    forbQuotSum G = ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) := rfl

/-- `forbQuotSum G` is nonnegative. -/
theorem forbQuotSum_nonneg : 0 ≤ forbQuotSum G :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `forbQuotSum G` is strictly positive, since `1 ∈ G` and every digraph has `i(D) ≥ 1`. -/
theorem forbQuotSum_pos : 0 < forbQuotSum G :=
  Finset.sum_pos
    (fun _ _ ↦ Nat.cast_pos.mpr (Digraph.one_le_merrifieldSimmonsIndex _))
    ⟨1, Finset.mem_univ 1⟩

/-- The off-diagonal double-product forbiddance sum `PP(G) := ∑ g ≠ h, i(F_{PP}(g, h))`. -/
noncomputable def forbPPSum : ℝ :=
  ∑ p ∈ (Finset.univ : Finset G).offDiag,
    ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ)

/-- Definitional unfolding of `forbPPSum`. -/
lemma forbPPSum_def :
    forbPPSum G =
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        ((forbPPDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := rfl

/-- `forbPPSum G` is nonnegative. -/
theorem forbPPSum_nonneg : 0 ≤ forbPPSum G :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The off-diagonal double-quotient forbiddance sum `QQ(G) := ∑ g ≠ h, i(F_{QQ}(g, h))`. -/
noncomputable def forbQQSum : ℝ :=
  ∑ p ∈ (Finset.univ : Finset G).offDiag,
    ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ)

/-- Definitional unfolding of `forbQQSum`. -/
lemma forbQQSum_def :
    forbQQSum G =
      ∑ p ∈ (Finset.univ : Finset G).offDiag,
        ((forbQQDigraph G p.1 p.2).merrifieldSimmonsIndex : ℝ) := rfl

/-- `forbQQSum G` is nonnegative. -/
theorem forbQQSum_nonneg : 0 ≤ forbQQSum G :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

end ForbiddanceSums

/-- The quadratic dominance criterion polynomial `f(u, v) := u ^ 2 - 6 * u + 1 - v * (1 + u)`. -/
def uvCriterionPoly (u v : ℝ) : ℝ := u ^ 2 - 6 * u + 1 - v * (1 + u)

/-- Definitional unfolding of `uvCriterionPoly`. -/
lemma uvCriterionPoly_def (u v : ℝ) :
    uvCriterionPoly u v = u ^ 2 - 6 * u + 1 - v * (1 + u) := rfl

section MomentsAndCriterion

/-- Exact first-moment identity in terms of forbiddance sums: `M_1(G) = Q(G) - P(G)`. -/
theorem momentSum_one_cast_eq (G : Type*) [Group G] [Fintype G] :
    (momentSum G 1 : ℝ) = forbQuotSum G - forbProdSum G := by
  have h := congrArg (Int.cast (R := ℝ)) (momentSum_one_eq G)
  push_cast at h
  rw [h, Finset.sum_sub_distrib, forbQuotSum_def, forbProdSum_def]

/-- Second-moment upper bound in terms of single- and double-forbiddance sums:
`M_2(G) ≤ Q(G) + P(G) + QQ(G) + PP(G)`. -/
theorem momentSum_two_cast_le (G : Type*) [Group G] [Fintype G] :
    (momentSum G 2 : ℝ) ≤ forbQuotSum G + forbProdSum G + forbQQSum G + forbPPSum G := by
  have h := momentSum_two_le_offDiag G
  rw [← forbProdSum_def, ← forbQuotSum_def, ← forbPPSum_def, ← forbQQSum_def] at h
  linarith

/-- Union-bound upper estimate for unbalanced subsets: `2 ^ |G| - B(G) ≤ Q(G) + P(G)`. -/
theorem two_pow_sub_balancedCount_le (G : Type*) [Group G] [Fintype G] :
    ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) ≤ forbQuotSum G + forbProdSum G := by
  classical
  have hbal_eq : 2 ^ Fintype.card G - balancedCount G =
      #{A : Finset G | ¬ IsBalancedProdQuot A} := by
    rw [balancedCount_def]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset G)))
      (p := fun A : Finset G ↦ IsBalancedProdQuot A)
    rw [Finset.card_univ, Fintype.card_finset] at hpart
    omega
  let sP : G → Finset (Finset G) := fun g ↦ Finset.univ.filter fun A : Finset G ↦ g ∉ (prodSet A)
  let sQ : G → Finset (Finset G) := fun g ↦ Finset.univ.filter fun A : Finset G ↦ g ∉ (quotSet A)
  have hsub : (Finset.univ.filter fun A : Finset G ↦ ¬ IsBalancedProdQuot A) ⊆
      (Finset.univ.biUnion sP) ∪ (Finset.univ.biUnion sQ) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, sP, sQ] at hnot
    push Not at hnot
    have hprod : (prodSet A) = Finset.univ := Finset.eq_univ_iff_forall.mpr hnot.1
    have hquot : (quotSet A) = Finset.univ := Finset.eq_univ_iff_forall.mpr hnot.2
    exact hA.2 ((isBalancedProdQuot_iff A).mpr (by rw [hprod, hquot]))
  have hcard : 2 ^ Fintype.card G - balancedCount G ≤
      (∑ g : G, (forbProdDigraph G g).merrifieldSimmonsIndex) +
        (∑ g : G, (forbQuotDigraph G g).merrifieldSimmonsIndex) := by
    rw [hbal_eq]
    calc
      #{A : Finset G | ¬ IsBalancedProdQuot A}
        ≤ ((Finset.univ.biUnion sP) ∪ (Finset.univ.biUnion sQ)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.biUnion sP).card + (Finset.univ.biUnion sQ).card :=
            Finset.card_union_le _ _
      _ ≤ (∑ g : G, (sP g).card) + (∑ g : G, (sQ g).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = (∑ g : G, (forbProdDigraph G g).merrifieldSimmonsIndex) +
            (∑ g : G, (forbQuotDigraph G g).merrifieldSimmonsIndex) := by
            congr 1 <;> exact Finset.sum_congr rfl fun g _ ↦
              by first
                | exact (forbProdDigraph_merrifieldSimmonsIndex_eq g).symm
                | exact (forbQuotDigraph_merrifieldSimmonsIndex_eq g).symm
  have hcast : ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) ≤
      ((∑ g : G, (forbProdDigraph G g).merrifieldSimmonsIndex : ℕ) : ℝ) +
        ((∑ g : G, (forbQuotDigraph G g).merrifieldSimmonsIndex : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hcast
  rw [← forbProdSum_def, ← forbQuotSum_def] at hcast
  linarith

/-- Equivalence between `0 < uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q)` and the
product-form dominance inequality `(Q + P) * (Q + P + PP + QQ) < 2 * (Q - P) ^ 2` when `0 ≤ P, Q`
and `P ≠ Q`. -/
theorem uvCriterionPoly_pos_iff_mul {P Q PP QQ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P ≠ Q) :
    0 < uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q) ↔
      (Q + P) * (Q + P + PP + QQ) < 2 * (Q - P) ^ 2 := by
  have hX_pos : 0 < max P Q := by
    rcases lt_trichotomy P Q with h | h | h
    · rw [max_eq_right h.le]; exact hP.trans_lt h
    · exact False.elim (hPQ h)
    · rw [max_eq_left h.le]; exact hQ.trans_lt h
  have hX_ne : max P Q ≠ 0 := hX_pos.ne'
  have hmul_id : uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q) * (max P Q) ^ 2 =
      2 * (Q - P) ^ 2 - (Q + P) * (Q + P + PP + QQ) := by
    rw [uvCriterionPoly_def]
    rcases le_total P Q with hle | hle
    · have hQ_ne : Q ≠ 0 := by rwa [max_eq_right hle] at hX_ne
      rw [min_eq_left hle, max_eq_right hle]
      field_simp
      ring
    · have hP_ne : P ≠ 0 := by rwa [max_eq_left hle] at hX_ne
      rw [min_eq_right hle, max_eq_left hle]
      field_simp
      ring
  rw [← mul_pos_iff_of_pos_right (sq_pos_of_pos hX_pos), hmul_id, sub_pos]

/-- Strict decreasingness of `u ↦ uvCriterionPoly u v` on `[0, 3)` for every `0 ≤ v`. -/
theorem uvCriterionPoly_strictAntiOn_left {v : ℝ} (hv : 0 ≤ v) :
    StrictAntiOn (fun u ↦ uvCriterionPoly u v) (Set.Ico 0 3) := by
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  rw [Set.mem_Ico] at hu₁ hu₂
  dsimp only
  rw [uvCriterionPoly_def, uvCriterionPoly_def]
  have hdiff :
      (u₁ ^ 2 - 6 * u₁ + 1 - v * (1 + u₁)) - (u₂ ^ 2 - 6 * u₂ + 1 - v * (1 + u₂)) =
        (u₂ - u₁) * (6 - (u₁ + u₂) + v) := by
    ring
  have hpos : 0 < (u₂ - u₁) * (6 - (u₁ + u₂) + v) :=
    mul_pos (sub_pos.mpr hu₁₂) (by linarith)
  linarith

/-- Strict decreasingness of `v ↦ uvCriterionPoly u v` on `[0, ∞)` for every `0 ≤ u`. -/
theorem uvCriterionPoly_strictAntiOn_right {u : ℝ} (hu : 0 ≤ u) :
    StrictAntiOn (uvCriterionPoly u) (Set.Ici 0) := by
  intro v₁ _ v₂ _ hv₁₂
  rw [uvCriterionPoly_def, uvCriterionPoly_def]
  have hdiff :
      (u ^ 2 - 6 * u + 1 - v₁ * (1 + u)) - (u ^ 2 - 6 * u + 1 - v₂ * (1 + u)) =
        (v₂ - v₁) * (1 + u) := by
    ring
  have hpos : 0 < (v₂ - v₁) * (1 + u) :=
    mul_pos (sub_pos.mpr hv₁₂) (by linarith)
  linarith

/-- Antitonicity of `uvCriterionPoly` on `[0, 3) × [0, ∞)`. -/
theorem uvCriterionPoly_antitone {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ < 3) (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ ≤ v₂) :
    uvCriterionPoly u₂ v₂ ≤ uvCriterionPoly u₁ v₁ := by
  rw [uvCriterionPoly_def, uvCriterionPoly_def]
  have hdiff :
      (u₁ ^ 2 - 6 * u₁ + 1 - v₁ * (1 + u₁)) - (u₂ ^ 2 - 6 * u₂ + 1 - v₂ * (1 + u₂)) =
        (v₂ - v₁) * (1 + u₁) + (u₂ - u₁) * (6 - (u₁ + u₂) + v₂) := by
    ring
  have h1 : 0 ≤ (v₂ - v₁) * (1 + u₁) := mul_nonneg (sub_nonneg.mpr hv₁₂) (by linarith)
  have h2 : 0 ≤ (u₂ - u₁) * (6 - (u₁ + u₂) + v₂) :=
    mul_nonneg (sub_nonneg.mpr hu₁₂) (by linarith)
  linarith

/-- Linear sufficient condition for positivity of `uvCriterionPoly`: if `u ≤ 1`, `0 ≤ v`,
and `6 * u + 2 * v < 1`, then `0 < uvCriterionPoly u v`. -/
theorem uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one {u v : ℝ}
    (hu : u ≤ 1) (hv : 0 ≤ v) (h : 6 * u + 2 * v < 1) :
    0 < uvCriterionPoly u v := by
  rw [uvCriterionPoly_def]
  have hid : u ^ 2 - 6 * u + 1 - v * (1 + u) = (1 - 6 * u - 2 * v) + u ^ 2 + v * (1 - u) := by
    ring
  have h1 : 0 < 1 - 6 * u - 2 * v := by linarith
  have h2 : 0 ≤ u ^ 2 := sq_nonneg u
  have h3 : 0 ≤ v * (1 - u) := mul_nonneg hv (sub_nonneg.mpr hu)
  linarith

private lemma dom_ineq_mul_of_forbSums_mul {G : Type*} [Group G] [Fintype G]
    (hineq : (forbQuotSum G + forbProdSum G) *
        (forbQuotSum G + forbProdSum G + forbPPSum G + forbQQSum G) <
      2 * (forbQuotSum G - forbProdSum G) ^ 2) :
    ((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2) <
      2 * (momentSum G 1) ^ 2 := by
  have hbal_le : balancedCount G ≤ 2 ^ Fintype.card G := by
    have hpart := mptqCount_add_mqtpCount_add_balancedCount G
    omega
  have hsub_cast : ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) =
      (2 : ℝ) ^ Fintype.card G - (balancedCount G : ℝ) := by
    rw [Nat.cast_sub hbal_le, Nat.cast_pow, Nat.cast_ofNat]
  have hm2_nonneg : (0 : ℝ) ≤ (momentSum G 2 : ℝ) := by
    have hm2z : (0 : ℤ) ≤ momentSum G 2 := by
      rw [momentSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact_mod_cast hm2z
  have hmul_le : ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) ≤
      (forbQuotSum G + forbProdSum G) *
        (forbQuotSum G + forbProdSum G + forbQQSum G + forbPPSum G) :=
    mul_le_mul (two_pow_sub_balancedCount_le G) (momentSum_two_cast_le G) hm2_nonneg
      (add_nonneg (forbQuotSum_nonneg G) (forbProdSum_nonneg G))
  have hlt_real : ((2 : ℝ) ^ Fintype.card G - (balancedCount G : ℝ)) * (momentSum G 2 : ℝ) <
      2 * (momentSum G 1 : ℝ) ^ 2 := by
    rw [← hsub_cast, momentSum_one_cast_eq G]
    linarith
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  exact hlt_real

/-- Direct product-dominance criterion from forbiddance sums: if `P(G) < Q(G)` and
`(Q(G) + P(G)) * (Q(G) + P(G) + PP(G) + QQ(G)) < 2 * (Q(G) - P(G)) ^ 2`, then `G` is
product-dominant. -/
theorem isProductDominant_of_forbSums_mul {G : Type*} [Group G] [Fintype G]
    (hlt : forbProdSum G < forbQuotSum G)
    (hineq : (forbQuotSum G + forbProdSum G) *
        (forbQuotSum G + forbProdSum G + forbPPSum G + forbQQSum G) <
      2 * (forbQuotSum G - forbProdSum G) ^ 2) :
    IsProductDominant G := by
  have hm1 : 0 < momentSum G 1 := by
    rw [← Int.cast_pos (R := ℝ), momentSum_one_cast_eq]
    linarith
  exact isProductDominant_of_dom_ineq_mul hm1 (dom_ineq_mul_of_forbSums_mul hineq)

/-- Direct quotient-dominance criterion from forbiddance sums: if `Q(G) < P(G)` and
`(Q(G) + P(G)) * (Q(G) + P(G) + PP(G) + QQ(G)) < 2 * (Q(G) - P(G)) ^ 2`, then `G` is
quotient-dominant. -/
theorem isQuotientDominant_of_forbSums_mul {G : Type*} [Group G] [Fintype G]
    (hlt : forbQuotSum G < forbProdSum G)
    (hineq : (forbQuotSum G + forbProdSum G) *
        (forbQuotSum G + forbProdSum G + forbPPSum G + forbQQSum G) <
      2 * (forbQuotSum G - forbProdSum G) ^ 2) :
    IsQuotientDominant G := by
  have hm1 : momentSum G 1 < 0 := by
    rw [← Int.cast_lt_zero (R := ℝ), momentSum_one_cast_eq]
    linarith
  exact isQuotientDominant_of_dom_ineq_mul hm1 (dom_ineq_mul_of_forbSums_mul hineq)

/-- Product-dominance case of the `(u, v)` criterion: if `P(G) < Q(G)` and
`0 < uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q)`, then `G` is product-dominant. -/
theorem isProductDominant_of_uvCriterion {G : Type*} [Group G] [Fintype G]
    (hlt : forbProdSum G < forbQuotSum G)
    (huv : 0 < uvCriterionPoly
      (min (forbProdSum G) (forbQuotSum G) / max (forbProdSum G) (forbQuotSum G))
      ((forbPPSum G + forbQQSum G) / max (forbProdSum G) (forbQuotSum G))) :
    IsProductDominant G :=
  isProductDominant_of_forbSums_mul hlt
    ((uvCriterionPoly_pos_iff_mul (forbProdSum_nonneg G) (forbQuotSum_nonneg G) hlt.ne).mp huv)

/-- Quotient-dominance case of the `(u, v)` criterion: if `Q(G) < P(G)` and
`0 < uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q)`, then `G` is quotient-dominant. -/
theorem isQuotientDominant_of_uvCriterion {G : Type*} [Group G] [Fintype G]
    (hlt : forbQuotSum G < forbProdSum G)
    (huv : 0 < uvCriterionPoly
      (min (forbProdSum G) (forbQuotSum G) / max (forbProdSum G) (forbQuotSum G))
      ((forbPPSum G + forbQQSum G) / max (forbProdSum G) (forbQuotSum G))) :
    IsQuotientDominant G :=
  isQuotientDominant_of_forbSums_mul hlt
    ((uvCriterionPoly_pos_iff_mul (forbProdSum_nonneg G) (forbQuotSum_nonneg G) hlt.ne').mp huv)

/-- Combined `(u, v)` dominance criterion: when
`0 < uvCriterionPoly (min P Q / max P Q) ((PP + QQ) / max P Q)`, `P(G) < Q(G)` implies product
dominance and `Q(G) < P(G)` implies quotient dominance. -/
theorem uvCriterion_dominance {G : Type*} [Group G] [Fintype G]
    (huv : 0 < uvCriterionPoly
      (min (forbProdSum G) (forbQuotSum G) / max (forbProdSum G) (forbQuotSum G))
      ((forbPPSum G + forbQQSum G) / max (forbProdSum G) (forbQuotSum G))) :
    (forbProdSum G < forbQuotSum G → IsProductDominant G) ∧
      (forbQuotSum G < forbProdSum G → IsQuotientDominant G) :=
  ⟨fun hlt ↦ isProductDominant_of_uvCriterion hlt huv,
    fun hlt ↦ isQuotientDominant_of_uvCriterion hlt huv⟩

end MomentsAndCriterion

section ExplicitBounds

/-- Explicit exponential bounds on `forbQuotSum`:
`T * √3 ^ |G| ≤ Q(G) ≤ T * √3 ^ |G| + |G| * 1.68 ^ |G|`. -/
theorem forbQuotSum_explicit_bounds (G : Type*) [Group G] [Fintype G] :
    (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G ≤ forbQuotSum G ∧
      forbQuotSum G ≤
        (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
          (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
  obtain ⟨hlow, hup⟩ := sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds G
  rw [← forbQuotSum_def] at hlow hup
  refine ⟨hlow, hup.trans ?_⟩
  have h7_le : (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) ≤ (1.68 : ℝ) ^ Fintype.card G := by
    rw [show (Fintype.card G : ℝ) / 4 = ((1 : ℝ) / 4) * (Fintype.card G : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) rpow_seven_quarter_lt.le _
  have hsub_le : (Fintype.card G : ℝ) - (involutionCount G : ℝ) ≤ (Fintype.card G : ℝ) :=
    sub_le_self _ (Nat.cast_nonneg _)
  have hmul : ((Fintype.card G : ℝ) - (involutionCount G : ℝ)) *
      (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) ≤
      (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G :=
    mul_le_mul hsub_le h7_le (by positivity) (Nat.cast_nonneg _)
  linarith

/-- Explicit exponential bounds on `forbProdSum`:
`Z * √3 ^ (|G| - R / Z) ≤ P(G) ≤ Z * √3 ^ |G| + |G| * 1.68 ^ |G|`. -/
theorem forbProdSum_explicit_bounds (G : Type*) [Group G] [Fintype G] :
    (centerCard G : ℝ) *
        (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - (squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      forbProdSum G ∧
      forbProdSum G ≤
        (centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
          (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
  obtain ⟨hlow, hup⟩ := sum_forbProdDigraph_merrifieldSimmonsIndex_bounds G
  rw [← forbProdSum_def] at hlow hup
  refine ⟨hlow, hup.trans ?_⟩
  have hsub_le : (Fintype.card G : ℝ) - (centerCard G : ℝ) ≤ (Fintype.card G : ℝ) :=
    sub_le_self _ (Nat.cast_nonneg _)
  have hmul : ((Fintype.card G : ℝ) - (centerCard G : ℝ)) * (1.68 : ℝ) ^ Fintype.card G ≤
      (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G :=
    mul_le_mul_of_nonneg_right hsub_le (by positivity)
  linarith

/-- Explicit exponential upper bound for the combined double-forbiddance sum:
`PP(G) + QQ(G) ≤ 2 * |G| ^ 2 * 1.68 ^ |G|`. -/
theorem forbPPSum_add_forbQQSum_le (G : Type*) [Group G] [Fintype G] :
    forbPPSum G + forbQQSum G ≤ 2 * (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G := by
  have hoff_card : ((Finset.univ : Finset G).offDiag.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
    have hnat : (Finset.univ : Finset G).offDiag.card ≤ Fintype.card G ^ 2 := by
      rw [Finset.offDiag_card, Finset.card_univ, sq]
      exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hbound : ∀ F : G → G → Digraph G,
      (∀ p ∈ (Finset.univ : Finset G).offDiag,
        ((F p.1 p.2).merrifieldSimmonsIndex : ℝ) ≤ (1.68 : ℝ) ^ Fintype.card G) →
      (∑ p ∈ (Finset.univ : Finset G).offDiag, ((F p.1 p.2).merrifieldSimmonsIndex : ℝ)) ≤
        (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G := fun F hF ↦
    calc
      ∑ p ∈ (Finset.univ : Finset G).offDiag, ((F p.1 p.2).merrifieldSimmonsIndex : ℝ)
        ≤ ∑ _p ∈ (Finset.univ : Finset G).offDiag, (1.68 : ℝ) ^ Fintype.card G :=
          Finset.sum_le_sum hF
      _ = ((Finset.univ : Finset G).offDiag.card : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
  have hPP : forbPPSum G ≤ (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G := by
    rw [forbPPSum_def]
    exact hbound (forbPPDigraph G) fun p hp ↦
      (forbPPDigraph_merrifieldSimmonsIndex_lt (Finset.mem_offDiag.mp hp).2.2).le
  have hQQ : forbQQSum G ≤ (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G := by
    rw [forbQQSum_def]
    exact hbound (forbQQDigraph G) fun p hp ↦
      (forbQQDigraph_merrifieldSimmonsIndex_lt (Finset.mem_offDiag.mp hp).2.2).le
  linarith

/-- A finite group with no elements of order `2` has odd cardinality, by Cauchy's theorem. -/
theorem odd_card_of_involutionCount_eq_zero {G : Type*} [Group G] [Fintype G]
    (hT : involutionCount G = 0) : Odd (Fintype.card G) := by
  classical
  have hno2 : ∀ g : G, orderOf g ≠ 2 := by
    rw [involutionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hT
    exact fun g ↦ hT (Finset.mem_univ g)
  have hndvd : ¬ 2 ∣ Fintype.card G := by
    intro hdvd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    exact hno2 g hg
  exact Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)

/-- If a finite group `G` has no involutions (`involutionCount G = 0`), then every element whose
square is central is itself central, so `squareCentralCount G = centerCard G`. -/
theorem squareCentralCount_eq_centerCard_of_involutionCount_eq_zero {G : Type*} [Group G]
    [Fintype G] (hT : involutionCount G = 0) : squareCentralCount G = centerCard G := by
  have hodd : Odd (Fintype.card G) := odd_card_of_involutionCount_eq_zero hT
  have hquot_odd : Odd (Nat.card (G ⧸ Subgroup.center G)) := by
    have hdvd : Nat.card (G ⧸ Subgroup.center G) ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact (Subgroup.center G).card_quotient_dvd_card
    exact hodd.of_dvd_nat hdvd
  have hmem_iff : ∀ x : G, x ^ 2 ∈ Subgroup.center G ↔ x ∈ Subgroup.center G := by
    intro x
    refine ⟨fun hx2 ↦ ?_, fun hx ↦ by rw [sq]; exact (Subgroup.center G).mul_mem hx hx⟩
    let q : G ⧸ Subgroup.center G := QuotientGroup.mk x
    have hq2 : q ^ 2 = 1 := by
      change QuotientGroup.mk (x ^ 2) = 1
      exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr hx2
    have hdvd2 : orderOf q ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hq2
    have hq_odd : Odd (orderOf q) := hquot_odd.of_dvd_nat (orderOf_dvd_natCard q)
    have hq1 : orderOf q = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
      · exact h1
      · rw [h2] at hq_odd
        exact False.elim (Nat.not_odd_iff_even.mpr even_two hq_odd)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hq1)
  rw [squareCentralCount_def, centerCard_def]
  exact Nat.card_congr
    { toFun := fun g ↦ ⟨g.1, (hmem_iff g.1).mp g.2⟩
      invFun := fun g ↦ ⟨g.1, (hmem_iff g.1).mpr g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bounds `√3 ^ (R / Z) ≤ |G|` whenever `|G| ≥ 2` and `T * √3 ^ (R / Z) ≤ Z`. -/
theorem rpow_sqrt_three_squareCentral_div_center_le_card {G : Type*} [Group G] [Fintype G]
    (hN : 2 ≤ Fintype.card G)
    (hle : (involutionCount G : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      (centerCard G : ℝ)) :
    (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤ (Fintype.card G : ℝ) := by
  by_cases hT : involutionCount G = 0
  · have hRZ := squareCentralCount_eq_centerCard_of_involutionCount_eq_zero hT
    have hZ_ne : (centerCard G : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_centerCard G)).ne'
    rw [hRZ, div_self hZ_ne, Real.rpow_one]
    have hsqrt_le : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hN_real : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hN
    exact hsqrt_le.trans hN_real
  · have hT_ge : (1 : ℝ) ≤ (involutionCount G : ℝ) := by
      have hpos : 1 ≤ involutionCount G := Nat.pos_of_ne_zero hT
      exact_mod_cast hpos
    have hrpow_nonneg : 0 ≤ (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) :=
      Real.rpow_nonneg (Real.sqrt_nonneg 3) _
    have hstep : (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
        (involutionCount G : ℝ) *
          (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hT_ge hrpow_nonneg
    have hZ_le : (centerCard G : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast centerCard_le_card G
    exact hstep.trans (hle.trans hZ_le)

end ExplicitBounds

section AsymptoticCriteria

/-- Uniform quantitative product-dominance criterion: if `12 * Z(G) ≤ T(G)` and
`20 * |G| ^ 3 * (1.68 / √3) ^ |G| < 1`, then `G` is product-dominant. -/
theorem isProductDominant_of_ratio_threshold {G : Type*} [Group G] [Fintype G]
    (hZT : 12 * (centerCard G : ℝ) ≤ (involutionCount G : ℝ))
    (heps : 20 * ((Fintype.card G : ℝ) ^ 3 *
      ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G) < 1) :
    IsProductDominant G := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_pow_pos : 0 < (Real.sqrt 3) ^ Fintype.card G := pow_pos hsqrt_pos _
  have hN_ge : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hZ_ge : (1 : ℝ) ≤ (centerCard G : ℝ) := by exact_mod_cast one_le_centerCard G
  have hT_pos : (0 : ℝ) < (involutionCount G : ℝ) := by linarith
  have hT_ge : (1 : ℝ) ≤ (involutionCount G : ℝ) := by linarith
  obtain ⟨hQ_low, _⟩ := forbQuotSum_explicit_bounds G
  obtain ⟨_, hP_up⟩ := forbProdSum_explicit_bounds G
  have hPPQQ := forbPPSum_add_forbQQSum_le G
  have hQ_pos : 0 < forbQuotSum G :=
    lt_of_lt_of_le (mul_pos hT_pos hsqrt_pow_pos) hQ_low
  let eps : ℝ := (Fintype.card G : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G
  have heps_def : eps = (Fintype.card G : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G :=
    rfl
  have hN_le_cub : (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by nlinarith
  have hN2_le_cub : (Fintype.card G : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) ^ 3 := by nlinarith
  have hU : forbProdSum G / forbQuotSum G ≤ 1 / 12 + eps := by
    have hZ_div_T : (centerCard G : ℝ) / (involutionCount G : ℝ) ≤ 1 / 12 :=
      (div_le_iff₀ hT_pos).mpr (by linarith)
    have hN_div_T : (Fintype.card G : ℝ) / (involutionCount G : ℝ) ≤ (Fintype.card G : ℝ) :=
      div_le_self (by positivity) hT_ge
    have hN_pow_le : (Fintype.card G : ℝ) * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G ≤
        eps := by
      rw [heps_def]
      exact mul_le_mul_of_nonneg_right hN_le_cub (by positivity)
    calc
      forbProdSum G / forbQuotSum G
        ≤ ((centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
              (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) /
            ((involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G) :=
          div_le_div₀ (by positivity) hP_up (mul_pos hT_pos hsqrt_pow_pos) hQ_low
      _ = (centerCard G : ℝ) / (involutionCount G : ℝ) +
            ((Fintype.card G : ℝ) / (involutionCount G : ℝ)) *
              ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G := by
          rw [add_div, mul_div_mul_right _ _ hsqrt_pow_pos.ne',
            mul_div_mul_comm, div_pow]
      _ ≤ 1 / 12 + (Fintype.card G : ℝ) * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G :=
          add_le_add hZ_div_T (mul_le_mul_of_nonneg_right hN_div_T (by positivity))
      _ ≤ 1 / 12 + eps := add_le_add le_rfl hN_pow_le
  have hV : (forbPPSum G + forbQQSum G) / forbQuotSum G ≤ 2 * eps := by
    have hQ_ge_pow : (Real.sqrt 3) ^ Fintype.card G ≤ forbQuotSum G := by
      have h1 : (Real.sqrt 3) ^ Fintype.card G ≤
          (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G := by
        simpa using mul_le_mul_of_nonneg_right hT_ge hsqrt_pow_pos.le
      exact h1.trans hQ_low
    calc
      (forbPPSum G + forbQQSum G) / forbQuotSum G
        ≤ (2 * (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G) /
            (Real.sqrt 3) ^ Fintype.card G :=
          div_le_div₀ (by positivity) hPPQQ hsqrt_pow_pos hQ_ge_pow
      _ = 2 * ((Fintype.card G : ℝ) ^ 2 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G) := by
          rw [mul_div_assoc, div_pow, mul_assoc]
      _ ≤ 2 * eps := by
          rw [heps_def]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hN2_le_cub (by positivity)) (by norm_num)
  have hv_nonneg : 0 ≤ (forbPPSum G + forbQQSum G) / forbQuotSum G :=
    div_nonneg (add_nonneg (forbPPSum_nonneg G) (forbQQSum_nonneg G)) hQ_pos.le
  have hlin : 6 * (forbProdSum G / forbQuotSum G) +
      2 * ((forbPPSum G + forbQQSum G) / forbQuotSum G) < 1 := by
    linarith
  have hu_lt_one : forbProdSum G / forbQuotSum G < 1 := by linarith
  have hPQ : forbProdSum G < forbQuotSum G := (div_lt_one hQ_pos).mp hu_lt_one
  have huv_pos : 0 < uvCriterionPoly
      (min (forbProdSum G) (forbQuotSum G) / max (forbProdSum G) (forbQuotSum G))
      ((forbPPSum G + forbQQSum G) / max (forbProdSum G) (forbQuotSum G)) := by
    rw [min_eq_left hPQ.le, max_eq_right hPQ.le]
    exact uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one hu_lt_one.le hv_nonneg hlin
  exact isProductDominant_of_uvCriterion hPQ huv_pos

/-- Uniform quantitative quotient-dominance criterion: if `2 ≤ |G|`,
`12 * T(G) * √3 ^ (R(G) / Z(G)) ≤ Z(G)`, and `20 * |G| ^ 3 * (1.68 / √3) ^ |G| < 1`, then `G` is
quotient-dominant. -/
theorem isQuotientDominant_of_ratio_threshold {G : Type*} [Group G] [Fintype G]
    (hN : 2 ≤ Fintype.card G)
    (hTZ : 12 * ((involutionCount G : ℝ) *
      (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ))) ≤ (centerCard G : ℝ))
    (heps : 20 * ((Fintype.card G : ℝ) ^ 3 *
      ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G) < 1) :
    IsQuotientDominant G := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_pow_pos : 0 < (Real.sqrt 3) ^ Fintype.card G := pow_pos hsqrt_pos _
  have hN_ge : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by linarith
  have hZ_ge : (1 : ℝ) ≤ (centerCard G : ℝ) := by exact_mod_cast one_le_centerCard G
  have hZ_pos : (0 : ℝ) < (centerCard G : ℝ) := by linarith
  have hr_pos : 0 < (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) :=
    Real.rpow_pos_of_pos hsqrt_pos _
  have hTZ_le1 : (involutionCount G : ℝ) *
      (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤ (centerCard G : ℝ) :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hr_pos.le) (by norm_num)) hTZ
  have hr_le_N : (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      (Fintype.card G : ℝ) :=
    rpow_sqrt_three_squareCentral_div_center_le_card hN hTZ_le1
  let W : ℝ := (centerCard G : ℝ) *
    (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - (squareCentralCount G : ℝ) / (centerCard G : ℝ))
  have hW_eq : W = (centerCard G : ℝ) * ((Real.sqrt 3) ^ Fintype.card G /
      (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ))) := by
    dsimp only [W]; rw [Real.rpow_sub hsqrt_pos, Real.rpow_natCast]
  have hW_pos : 0 < W := mul_pos hZ_pos (Real.rpow_pos_of_pos hsqrt_pos _)
  have hW_low : (Real.sqrt 3) ^ Fintype.card G / (Fintype.card G : ℝ) ≤ W := by
    rw [hW_eq]
    have hdiv := div_le_div_of_nonneg_left hsqrt_pow_pos.le hr_pos hr_le_N
    have hmul : (Real.sqrt 3) ^ Fintype.card G /
          (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
        (centerCard G : ℝ) * ((Real.sqrt 3) ^ Fintype.card G /
          (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ))) := by
      simpa using mul_le_mul_of_nonneg_right hZ_ge (div_nonneg hsqrt_pow_pos.le hr_pos.le)
    exact hdiv.trans hmul
  have hW_low_pos : 0 < (Real.sqrt 3) ^ Fintype.card G / (Fintype.card G : ℝ) :=
    div_pos hsqrt_pow_pos hN_pos
  obtain ⟨_, hQ_up⟩ := forbQuotSum_explicit_bounds G
  obtain ⟨hP_low, _⟩ := forbProdSum_explicit_bounds G
  have hPPQQ := forbPPSum_add_forbQQSum_le G
  change W ≤ forbProdSum G at hP_low
  have hP_pos : 0 < forbProdSum G := hW_pos.trans_le hP_low
  let eps : ℝ := (Fintype.card G : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G
  have heps_def : eps = (Fintype.card G : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G :=
    rfl
  have hN2_le_cub : (Fintype.card G : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) ^ 3 := by nlinarith
  have hU : forbQuotSum G / forbProdSum G ≤ 1 / 12 + eps := by
    have hterm1 : ((involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G) / W ≤ 1 / 12 := by
      rw [hW_eq]
      have heq : ((involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G) /
          ((centerCard G : ℝ) * ((Real.sqrt 3) ^ Fintype.card G /
            (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ)))) =
          ((involutionCount G : ℝ) *
            (Real.sqrt 3) ^ ((squareCentralCount G : ℝ) / (centerCard G : ℝ))) /
            (centerCard G : ℝ) := by
        field_simp [hsqrt_pow_pos.ne', hZ_pos.ne', hr_pos.ne']
      rw [heq, div_le_div_iff₀ hZ_pos (by norm_num)]
      linarith
    have hterm2 : ((Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) / W ≤ eps := by
      calc
        ((Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) / W
          ≤ ((Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) /
              ((Real.sqrt 3) ^ Fintype.card G / (Fintype.card G : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hW_low_pos hW_low
        _ = (Fintype.card G : ℝ) ^ 2 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card G := by
            rw [div_div_eq_mul_div, div_pow]
            ring
        _ ≤ eps := by
            rw [heps_def]
            gcongr
    calc
      forbQuotSum G / forbProdSum G
        ≤ ((involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
            (Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) / W :=
          div_le_div₀ (by positivity) hQ_up hW_pos hP_low
      _ = ((involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G) / W +
            ((Fintype.card G : ℝ) * (1.68 : ℝ) ^ Fintype.card G) / W := add_div _ _ _
      _ ≤ 1 / 12 + eps := add_le_add hterm1 hterm2
  have hV : (forbPPSum G + forbQQSum G) / forbProdSum G ≤ 2 * eps := by
    calc
      (forbPPSum G + forbQQSum G) / forbProdSum G
        ≤ (2 * (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G) / W :=
          div_le_div₀ (by positivity) hPPQQ hW_pos hP_low
      _ ≤ (2 * (Fintype.card G : ℝ) ^ 2 * (1.68 : ℝ) ^ Fintype.card G) /
            ((Real.sqrt 3) ^ Fintype.card G / (Fintype.card G : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hW_low_pos hW_low
      _ = 2 * eps := by
          rw [heps_def, div_div_eq_mul_div, div_pow]
          ring
  have hv_nonneg : 0 ≤ (forbPPSum G + forbQQSum G) / forbProdSum G :=
    div_nonneg (add_nonneg (forbPPSum_nonneg G) (forbQQSum_nonneg G)) hP_pos.le
  have hlin : 6 * (forbQuotSum G / forbProdSum G) +
      2 * ((forbPPSum G + forbQQSum G) / forbProdSum G) < 1 := by
    linarith
  have hu_lt_one : forbQuotSum G / forbProdSum G < 1 := by linarith
  have hQP : forbQuotSum G < forbProdSum G := (div_lt_one hP_pos).mp hu_lt_one
  have huv_pos : 0 < uvCriterionPoly
      (min (forbProdSum G) (forbQuotSum G) / max (forbProdSum G) (forbQuotSum G))
      ((forbPPSum G + forbQQSum G) / max (forbProdSum G) (forbQuotSum G)) := by
    rw [min_eq_right hQP.le, max_eq_left hQP.le]
    exact uvCriterionPoly_pos_of_six_mul_add_two_mul_lt_one hu_lt_one.le hv_nonneg hlin
  exact isQuotientDominant_of_uvCriterion hQP huv_pos

private lemma eventually_err_threshold_lt {G : ℕ → Type*} [∀ k, Fintype (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop) :
    ∀ᶠ k in Filter.atTop,
      20 * ((Fintype.card (G k) : ℝ) ^ 3 *
        ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (G k)) < 1 := by
  have heps_tend : Filter.Tendsto
      (fun k ↦ (Fintype.card (G k) : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (G k))
      Filter.atTop (nhds 0) :=
    tendsto_pow_three_mul_div_sqrt_three.comp hcard
  have heps_ev0 : ∀ᶠ k in Filter.atTop,
      (Fintype.card (G k) : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (G k) < 1 / 20 :=
    heps_tend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  exact heps_ev0.mono fun k hk ↦ by linarith

/-- Asymptotic product-dominance criterion: if `|G_k| → ∞` and `Z(G_k) = o(T(G_k))`, then `G_k` is
eventually product-dominant. -/
theorem isProductDominant_eventually_of_isLittleO {G : ℕ → Type*} [∀ k, Group (G k)]
    [∀ k, Fintype (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop)
    (hZT : (fun k ↦ (centerCard (G k) : ℝ)) =o[Filter.atTop]
      (fun k ↦ (involutionCount (G k) : ℝ))) :
    ∀ᶠ k in Filter.atTop, IsProductDominant (G k) := by
  have hZT_ev : ∀ᶠ k in Filter.atTop, 12 * (centerCard (G k) : ℝ) ≤ (involutionCount (G k) : ℝ) :=
    (hZT.def (by norm_num : (0 : ℝ) < 1 / 12)).mono fun k hk ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
      linarith
  exact (hZT_ev.and (eventually_err_threshold_lt hcard)).mono fun k ⟨h1, h2⟩ ↦
    isProductDominant_of_ratio_threshold h1 h2

/-- Asymptotic quotient-dominance criterion: if `|G_k| → ∞` and
`T(G_k) * √3 ^ (R(G_k) / Z(G_k)) = o(Z(G_k))`, then `G_k` is eventually quotient-dominant. -/
theorem isQuotientDominant_eventually_of_isLittleO {G : ℕ → Type*} [∀ k, Group (G k)]
    [∀ k, Fintype (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop)
    (hTZ : (fun k ↦ (involutionCount (G k) : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount (G k) : ℝ) / (centerCard (G k) : ℝ))) =o[Filter.atTop]
      (fun k ↦ (centerCard (G k) : ℝ))) :
    ∀ᶠ k in Filter.atTop, IsQuotientDominant (G k) := by
  have hN_ev : ∀ᶠ k in Filter.atTop, 2 ≤ Fintype.card (G k) :=
    hcard (Filter.Ici_mem_atTop 2)
  have hTZ_ev : ∀ᶠ k in Filter.atTop,
      12 * ((involutionCount (G k) : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount (G k) : ℝ) / (centerCard (G k) : ℝ))) ≤
      (centerCard (G k) : ℝ) :=
    (hTZ.def (by norm_num : (0 : ℝ) < 1 / 12)).mono fun k hk ↦ by
      have hnn : 0 ≤ (involutionCount (G k) : ℝ) *
          (Real.sqrt 3) ^ ((squareCentralCount (G k) : ℝ) / (centerCard (G k) : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg 3) _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
      linarith
  exact (hN_ev.and (hTZ_ev.and (eventually_err_threshold_lt hcard))).mono fun k ⟨h1, h2, h3⟩ ↦
    isQuotientDominant_of_ratio_threshold h1 h2 h3

/-- Combined asymptotic dominance criteria: for any sequence of finite groups `G_k` with
`|G_k| → ∞`, `Z(G_k) = o(T(G_k))` implies eventual product dominance and
`T(G_k) * √3 ^ (R(G_k) / Z(G_k)) = o(Z(G_k))` implies eventual quotient dominance. -/
theorem mptq_asymptotic_criteria {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, Fintype (G k)]
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop) :
    ((fun k ↦ (centerCard (G k) : ℝ)) =o[Filter.atTop]
        (fun k ↦ (involutionCount (G k) : ℝ)) →
      ∀ᶠ k in Filter.atTop, IsProductDominant (G k)) ∧
    ((fun k ↦ (involutionCount (G k) : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount (G k) : ℝ) / (centerCard (G k) : ℝ))) =o[Filter.atTop]
        (fun k ↦ (centerCard (G k) : ℝ)) →
      ∀ᶠ k in Filter.atTop, IsQuotientDominant (G k)) :=
  ⟨fun hZT ↦ isProductDominant_eventually_of_isLittleO hcard hZT,
    fun hTZ ↦ isQuotientDominant_eventually_of_isLittleO hcard hTZ⟩

end AsymptoticCriteria

section Witnesses

private lemma odd_dihedral_centerCard_eq_one {n : ℕ} (hn_ge : 3 ≤ n) (hodd : Odd n) :
    centerCard (DihedralGroup n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [centerCard_def]
  have hsub : Subgroup.center (DihedralGroup n) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    rcases x with i | i
    · have hcomm := hx (DihedralGroup.sr 0)
      rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub] at hcomm
      have hieq : i = -i := by
        have := congrArg (fun d ↦ match d with | DihedralGroup.sr k => k | _ => 0) hcomm
        simpa using this
      have h2i : (2 : ZMod n) * i = 0 := by
        rw [two_mul]; nth_rw 2 [hieq]; exact add_neg_cancel i
      have hunit : IsUnit (2 : ZMod n) :=
        (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
      have hi0 : i = 0 := hunit.mul_right_eq_zero.mp h2i
      subst hi0
      rfl
    · have hcomm := hx (DihedralGroup.r 1)
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hcomm
      have hieq : i - 1 = i + 1 := by
        have := congrArg (fun d ↦ match d with | DihedralGroup.sr k => k | _ => 0) hcomm
        simpa using this
      have h2z : (2 : ZMod n) = 0 := by
        have hneg : (-1 : ZMod n) = 1 :=
          add_left_cancel (a := i) (by simpa [sub_eq_add_neg] using hieq)
        rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg, hneg]
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2z
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
  rw [hsub]
  simp

private lemma dihedral_involutionCount_ge {n : ℕ} [NeZero n] :
    n ≤ involutionCount (DihedralGroup n) := by
  classical
  rw [involutionCount_def]
  let emb : ZMod n ↪ DihedralGroup n := ⟨DihedralGroup.sr, fun _ _ h ↦ by injection h⟩
  have hsub : Finset.univ.map emb ⊆
      Finset.univ.filter (fun g : DihedralGroup n ↦ orderOf g = 2) := by
    intro g hg
    rw [Finset.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change orderOf (DihedralGroup.sr i) = 2
    refine orderOf_eq_prime ?_ (fun h1 ↦ by
      rw [DihedralGroup.one_def] at h1
      injection h1)
    rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, ZMod.card] at hle

private lemma odd_cyclic_involutionCount_eq_zero {n : ℕ} [NeZero n] (hodd : Odd n) :
    involutionCount (Multiplicative (ZMod n)) = 0 := by
  classical
  rw [involutionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _ hg
  have hdvd : 2 ∣ n := by
    have hd := orderOf_dvd_card (x := g)
    rw [Fintype.card_multiplicative, ZMod.card, hg] at hd
    exact hd
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd)) hodd

private lemma err_threshold_lt_of_mem_Icc {N : ℕ} (hlo : 1024 ≤ N) (hhi : N ≤ 1026) :
    20 * ((N : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ N) < 1 := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hq2 : ((1.68 : ℝ) / Real.sqrt 3) ^ 2 = (0.9408 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq_le1 : (1.68 : ℝ) / Real.sqrt 3 ≤ 1 :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) (by rw [hq2]; norm_num)
  have hq1024 : ((1.68 : ℝ) / Real.sqrt 3) ^ 1024 < (0.38 : ℝ) ^ 32 := by
    rw [show (1024 : ℕ) = 2 * (16 * 32) by decide, pow_mul, hq2, pow_mul]
    exact pow_lt_pow_left₀ (by norm_num : (0.9408 : ℝ) ^ 16 < 0.38) (by positivity) (by decide)
  have h038 : (0.38 : ℝ) ^ 32 < (0.021 : ℝ) ^ 8 := by
    rw [show (32 : ℕ) = 4 * 8 by decide, pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
  have hqN : ((1.68 : ℝ) / Real.sqrt 3) ^ N < (0.021 : ℝ) ^ 8 :=
    (pow_le_pow_of_le_one (by positivity) hq_le1 hlo).trans_lt (hq1024.trans h038)
  have hN3 : (N : ℝ) ^ 3 ≤ (1026 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast hhi) 3
  calc
    20 * ((N : ℝ) ^ 3 * ((1.68 : ℝ) / Real.sqrt 3) ^ N)
      < 20 * ((N : ℝ) ^ 3 * (0.021 : ℝ) ^ 8) := by gcongr
    _ ≤ 20 * ((1026 : ℝ) ^ 3 * (0.021 : ℝ) ^ 8) := by gcongr
    _ < 1 := by norm_num

/-- Concrete numerical positivity witness for `uvCriterionPoly`. -/
theorem uvCriterionPoly_witness :
    0 < uvCriterionPoly (1 / 12) (1 / 12) ∧ 0 < uvCriterionPoly (1 / 7) 0 := by
  rw [uvCriterionPoly_def, uvCriterionPoly_def]
  norm_num

/-- Non-abelian joint-satisfiability witness for `isProductDominant_of_ratio_threshold`:
`DihedralGroup 513` (`|G| = 1026`, `Z = 1`, `T ≥ 513`) satisfies all quantitative threshold
hypotheses and is therefore product-dominant. -/
theorem dihedral_513_ratio_threshold_witness :
    12 * (centerCard (DihedralGroup 513) : ℝ) ≤ (involutionCount (DihedralGroup 513) : ℝ) ∧
      20 * ((Fintype.card (DihedralGroup 513) : ℝ) ^ 3 *
        ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (DihedralGroup 513)) < 1 ∧
      IsProductDominant (DihedralGroup 513) := by
  have hZ : centerCard (DihedralGroup 513) = 1 :=
    odd_dihedral_centerCard_eq_one (by decide) ⟨256, by decide⟩
  have hT : 513 ≤ involutionCount (DihedralGroup 513) := dihedral_involutionCount_ge
  have hZT : 12 * (centerCard (DihedralGroup 513) : ℝ) ≤
      (involutionCount (DihedralGroup 513) : ℝ) := by
    rw [hZ, Nat.cast_one]
    have hT_r : (513 : ℝ) ≤ (involutionCount (DihedralGroup 513) : ℝ) := by exact_mod_cast hT
    linarith
  have heps : 20 * ((Fintype.card (DihedralGroup 513) : ℝ) ^ 3 *
      ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (DihedralGroup 513)) < 1 := by
    rw [DihedralGroup.card]
    exact err_threshold_lt_of_mem_Icc (by decide) (by decide)
  exact ⟨hZT, heps, isProductDominant_of_ratio_threshold hZT heps⟩

/-- Abelian odd-order joint-satisfiability witness for
`isQuotientDominant_of_ratio_threshold`: `Multiplicative (ZMod 1025)` (`|G| = 1025`,
`T = 0`) satisfies all quantitative threshold hypotheses and is therefore quotient-dominant. -/
theorem multiplicative_zmod_1025_ratio_threshold_witness :
    2 ≤ Fintype.card (Multiplicative (ZMod 1025)) ∧
      12 * ((involutionCount (Multiplicative (ZMod 1025)) : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount (Multiplicative (ZMod 1025)) : ℝ) /
          (centerCard (Multiplicative (ZMod 1025)) : ℝ))) ≤
        (centerCard (Multiplicative (ZMod 1025)) : ℝ) ∧
      20 * ((Fintype.card (Multiplicative (ZMod 1025)) : ℝ) ^ 3 *
        ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (Multiplicative (ZMod 1025))) < 1 ∧
      IsQuotientDominant (Multiplicative (ZMod 1025)) := by
  have hN : 2 ≤ Fintype.card (Multiplicative (ZMod 1025)) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    decide
  have hT : involutionCount (Multiplicative (ZMod 1025)) = 0 :=
    odd_cyclic_involutionCount_eq_zero ⟨512, by decide⟩
  have hTZ : 12 * ((involutionCount (Multiplicative (ZMod 1025)) : ℝ) *
      (Real.sqrt 3) ^ ((squareCentralCount (Multiplicative (ZMod 1025)) : ℝ) /
        (centerCard (Multiplicative (ZMod 1025)) : ℝ))) ≤
      (centerCard (Multiplicative (ZMod 1025)) : ℝ) := by
    rw [hT]
    simp [Nat.cast_nonneg]
  have heps : 20 * ((Fintype.card (Multiplicative (ZMod 1025)) : ℝ) ^ 3 *
      ((1.68 : ℝ) / Real.sqrt 3) ^ Fintype.card (Multiplicative (ZMod 1025))) < 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact err_threshold_lt_of_mem_Icc (by decide) (by decide)
  exact ⟨hN, hTZ, heps, isQuotientDominant_of_ratio_threshold hN hTZ heps⟩

/-- Sequential witness for `mptq_asymptotic_criteria` part (i): odd dihedral groups
`DihedralGroup (2 * k + 3)` are eventually product-dominant. -/
theorem dihedral_mptq_eventually_witness :
    ∀ᶠ k in Filter.atTop, IsProductDominant (DihedralGroup (2 * k + 3)) := by
  let G : ℕ → Type := fun k ↦ DihedralGroup (2 * k + 3)
  have hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop := by
    simp only [G, DihedralGroup.card]
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hZT : (fun k ↦ (centerCard (G k) : ℝ)) =o[Filter.atTop]
      (fun k ↦ (involutionCount (G k) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hZ : centerCard (G k) = 1 :=
      odd_dihedral_centerCard_eq_one (by omega) ⟨k + 1, by omega⟩
    have hT : 2 * k + 3 ≤ involutionCount (G k) := dihedral_involutionCount_ge
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), hZ,
      Nat.cast_one]
    have hK_lt : 1 / c < (2 * k + 3 : ℝ) := by
      have hk_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hc_le : 1 ≤ c * (2 * k + 3 : ℝ) := (div_lt_iff₀' hc).mp hK_lt |>.le
    have hT_r : (2 * k + 3 : ℝ) ≤ (involutionCount (G k) : ℝ) := by exact_mod_cast hT
    exact hc_le.trans (mul_le_mul_of_nonneg_left hT_r hc.le)
  exact (mptq_asymptotic_criteria hcard).1 hZT

/-- Sequential witness for `mptq_asymptotic_criteria` part (ii): odd cyclic groups
`Multiplicative (ZMod (2 * k + 3))` are eventually quotient-dominant. -/
theorem odd_cyclic_mptq_eventually_witness :
    ∀ᶠ k in Filter.atTop, IsQuotientDominant (Multiplicative (ZMod (2 * k + 3))) := by
  let G : ℕ → Type := fun k ↦ Multiplicative (ZMod (2 * k + 3))
  have hcard : Filter.Tendsto (fun k ↦ Fintype.card (G k)) Filter.atTop Filter.atTop := by
    simp only [G, Fintype.card_multiplicative, ZMod.card]
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hTZ : (fun k ↦ (involutionCount (G k) : ℝ) *
        (Real.sqrt 3) ^ ((squareCentralCount (G k) : ℝ) / (centerCard (G k) : ℝ))) =o[Filter.atTop]
      (fun k ↦ (centerCard (G k) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hT : involutionCount (G k) = 0 := odd_cyclic_involutionCount_eq_zero ⟨k + 1, by omega⟩
    rw [hT]
    simp only [Nat.cast_zero, zero_mul, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  exact (mptq_asymptotic_criteria hcard).2 hTZ

end Witnesses

end Papers.arxiv_2610_12912
