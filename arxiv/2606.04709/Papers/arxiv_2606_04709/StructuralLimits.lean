module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Sensitivity

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Structural Limits, Mean-Field Log-Odds, and Heterogeneous Steepness (§4.5)

Formalization of Section 4.5 (`prop:no_global_eq`, `prop:mean_field`, `prop:affine_limit`,
`rem:nonuniform_lambda`) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene
Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with
Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **No global equivalence & mean-field log-odds (`prop:no_global_eq`, `prop:mean_field`)**:
  `properSubsets`, `mem_properSubsets_iff`, `logOddsLambda`, `logOddsLambda_zero`,
  `prodSigmoid_eq_sigmoid_sub_logOddsLambda`, `strictConvexOn_logOddsLambda`,
  `RegulatoryNetwork.prodReg_eq_sigmoid_sub_logOddsLambda`,
  `RegulatoryNetwork.logit_prodReg_eq_sub_logOddsLambda`,
  `RegulatoryNetwork.shiftedWgtReg_neg_eq_prodReg_at_criticalPoint_iff`,
  `RegulatoryNetwork.no_global_constant_equivalence`.
- **Affine single-sigmoid limit (`prop:affine_limit`)**:
  `RegulatoryNetwork.no_affine_single_sigmoid_match`.
- **Heterogeneous steepness (`rem:nonuniform_lambda`)**:
  `hetScaledInput`, `regulatorsOf`, `hetProdReg`, `hetBcwReg`,
  `hetProdReg_sub_hetBcwReg_eq`, `het_slope_ratio_at_criticalPoint`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Proposition 6, Eq. (40)–(41) (`journal_paper.tex:1805–1858`):
  `properSubsets`, `logOddsLambda`, `strictConvexOn_logOddsLambda`,
  `RegulatoryNetwork.no_global_constant_equivalence`.
- Proposition 7, Eq. (42) (`journal_paper.tex:1867–1897`):
  `prodSigmoid_eq_sigmoid_sub_logOddsLambda`,
  `RegulatoryNetwork.prodReg_eq_sigmoid_sub_logOddsLambda`,
  `RegulatoryNetwork.logit_prodReg_eq_sub_logOddsLambda`,
  `RegulatoryNetwork.shiftedWgtReg_neg_eq_prodReg_at_criticalPoint_iff`, `logOddsLambda_zero`.
- Proposition 8, Eq. (43) (`journal_paper.tex:1917–1944`):
  `RegulatoryNetwork.no_affine_single_sigmoid_match`.
- Remark 6 (`journal_paper.tex:1961–1974`): `hetScaledInput`, `regulatorsOf`, `hetProdReg`,
  `hetBcwReg`, `hetProdReg_sub_hetBcwReg_eq`, `het_slope_ratio_at_criticalPoint`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

section StructuralLimits

private lemma two_pow_sub_one_pos4 {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm]

/-- Proper subsets `T ⊂neq s` of a finite set `s` (including `∅`, excluding `s`). -/
@[nolint defsWithUnderscore]
noncomputable def properSubsets {ι : Type*} (s : Finset ι) : Finset (Finset ι) := by
  classical exact s.powerset.erase s

@[simp, grind =]
theorem mem_properSubsets_iff {ι : Type*} {s T : Finset ι} :
    T ∈ properSubsets s ↔ T ⊆ s ∧ T ≠ s := by
  classical simp [properSubsets, Finset.mem_powerset, and_comm]

/-- Mean-field log-sum-exp functional `Λ_s(u) = log ∑_{T ⊂neq s} exp(∑_{j ∈ T} u_j)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logOddsLambda {ι : Type*} (s : Finset ι) (u : ι → ℝ) : ℝ :=
  Real.log (∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, u j))

lemma logOddsLambda_def {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    logOddsLambda s u = Real.log (∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, u j)) := rfl

/-- Evaluation at `u = 0`: `Λ_s(0) = log(2 ^ |s| - 1)`. -/
@[simp, grind =]
theorem logOddsLambda_zero {ι : Type*} (s : Finset ι) :
    logOddsLambda s 0 = Real.log ((2 : ℝ) ^ s.card - 1) := by
  classical
  rw [logOddsLambda_def]
  have hsum : (∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, (0 : ι → ℝ) j)) =
      ((properSubsets s).card : ℝ) := by
    simp
  have hcard : (properSubsets s).card + 1 = 2 ^ s.card := by
    have hmem : s ∈ s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
    have hc := Finset.card_erase_add_one hmem
    rw [Finset.card_powerset] at hc
    exact hc
  have hcast : ((properSubsets s).card : ℝ) = (2 : ℝ) ^ s.card - 1 := by
    have hpow : (2 : ℝ) ^ s.card = ((properSubsets s).card : ℝ) + 1 := by
      exact_mod_cast hcard.symm
    linarith
  rw [hsum, hcast]

private lemma sum_properSubsets_exp_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) :
    0 < ∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, u j) := by
  have hempty : (∅ : Finset ι) ∈ properSubsets s :=
    mem_properSubsets_iff.mpr ⟨Finset.empty_subset s, hs.ne_empty.symm⟩
  exact Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le) ⟨∅, hempty, by simp⟩

/-- Exact log-odds product identity: for nonempty `s`,
`∏_{j ∈ s} σ(u_j) = σ(∑_{j ∈ s} u_j - Λ_s(u))`. -/
theorem prodSigmoid_eq_sigmoid_sub_logOddsLambda {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (u : ι → ℝ) :
    prodSigmoid s u = Real.sigmoid ((∑ j ∈ s, u j) - logOddsLambda s u) := by
  classical
  have hsum_pos := sum_properSubsets_exp_pos hs u
  have hs_mem : s ∈ s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  have hpow_split : (∏ j ∈ s, (1 + Real.exp (u j))) =
      (∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, u j)) + Real.exp (∑ j ∈ s, u j) := by
    calc (∏ j ∈ s, (1 + Real.exp (u j)))
        = ∑ T ∈ s.powerset, Real.exp (∑ j ∈ T, u j) := by
          rw [Finset.prod_one_add]
          exact Finset.sum_congr rfl fun T _ ↦ (Real.exp_sum T u).symm
      _ = Real.exp (∑ j ∈ s, u j) + ∑ T ∈ s.powerset.erase s, Real.exp (∑ j ∈ T, u j) :=
          (Finset.add_sum_erase s.powerset _ hs_mem).symm
      _ = (∑ T ∈ properSubsets s, Real.exp (∑ j ∈ T, u j)) + Real.exp (∑ j ∈ s, u j) := by
          rw [properSubsets, add_comm]
  rw [prodSigmoid_eq_exp_div, hpow_split, Real.sigmoid_def, neg_sub, Real.exp_sub,
    logOddsLambda_def, Real.exp_log hsum_pos]
  have hexp_pos : 0 < Real.exp (∑ j ∈ s, u j) := Real.exp_pos _
  field_simp [hexp_pos.ne', (add_pos hsum_pos hexp_pos).ne']
  ring

/-- Strict convexity of `Λ_m(u) = log ∑_{T ⊂neq [m]} exp(u_T)` on `ℝ^m` whenever `m ≥ 2`
(`prop:no_global_eq`, `boyd2004convex`). -/
theorem strictConvexOn_logOddsLambda {m : ℕ} (hm : 2 ≤ m) :
    StrictConvexOn ℝ Set.univ (fun u : Fin m → ℝ ↦ logOddsLambda Finset.univ u) := by
  classical
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let S : (Fin m → ℝ) → ℝ := fun w ↦ ∑ T ∈ properSubsets Finset.univ, Real.exp (∑ j ∈ T, w j)
  have hSu : 0 < S u := sum_properSubsets_exp_pos hne u
  have hSv : 0 < S v := sum_properSubsets_exp_pos hne v
  have hSav : 0 < S (a • u + b • v) := sum_properSubsets_exp_pos hne (a • u + b • v)
  let x : Finset (Fin m) → ℝ := fun T ↦ Real.exp (∑ j ∈ T, u j) / S u
  let y : Finset (Fin m) → ℝ := fun T ↦ Real.exp (∑ j ∈ T, v j) / S v
  have hterm_le : ∀ T ∈ properSubsets (Finset.univ : Finset (Fin m)),
      Real.exp (∑ j ∈ T, (a • u + b • v) j) / (S u ^ a * S v ^ b) ≤ a * x T + b * y T := by
    intro T _
    have hx0 : 0 ≤ x T := div_nonneg (Real.exp_pos _).le hSu.le
    have hy0 : 0 ≤ y T := div_nonneg (Real.exp_pos _).le hSv.le
    have hgm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx0 hy0 hab
    have hpow : x T ^ a * y T ^ b =
        Real.exp (∑ j ∈ T, (a • u + b • v) j) / (S u ^ a * S v ^ b) := by
      have harg : (∑ j ∈ T, (a • u + b • v) j) =
          a * (∑ j ∈ T, u j) + b * (∑ j ∈ T, v j) := by
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [harg, Real.exp_add]
      simp only [x, y]
      rw [Real.div_rpow (Real.exp_pos _).le hSu.le, Real.div_rpow (Real.exp_pos _).le hSv.le,
        ← Real.exp_mul, ← Real.exp_mul, mul_comm (∑ j ∈ T, u j) a, mul_comm (∑ j ∈ T, v j) b]
      ring
    rwa [hpow] at hgm
  have hex : ∃ T₀ ∈ properSubsets (Finset.univ : Finset (Fin m)),
      Real.exp (∑ j ∈ T₀, (a • u + b • v) j) / (S u ^ a * S v ^ b) < a * x T₀ + b * y T₀ := by
    have hdiff_j : ∃ j : Fin m, u j ≠ v j := by
      by_contra h
      push Not at h
      exact huv (funext h)
    obtain ⟨j, hj⟩ := hdiff_j
    have h0mem : (∅ : Finset (Fin m)) ∈ properSubsets Finset.univ :=
      mem_properSubsets_iff.mpr ⟨Finset.empty_subset _, hne.ne_empty.symm⟩
    have hjmem : ({j} : Finset (Fin m)) ∈ properSubsets Finset.univ := by
      refine mem_properSubsets_iff.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      omega
    by_cases h0eq : x ∅ = y ∅
    · refine ⟨{j}, hjmem, ?_⟩
      have hSuv : S u = S v := by
        have h1 : (1 : ℝ) / S u = 1 / S v := by simpa [x, y] using h0eq
        have h2 := congrArg Inv.inv h1
        simpa using h2
      have hxy_ne : x {j} ≠ y {j} := by
        intro heq
        simp only [x, y, Finset.sum_singleton, hSuv] at heq
        have h3 : Real.exp (u j) = Real.exp (v j) := by
          have := congrArg (· * S v) heq
          simpa [div_mul_cancel₀ _ hSv.ne'] using this
        exact hj (Real.exp_injective h3)
      have hx0 : 0 ≤ x {j} := div_nonneg (Real.exp_pos _).le hSu.le
      have hy0 : 0 ≤ y {j} := div_nonneg (Real.exp_pos _).le hSv.le
      have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ha hb hx0 hy0 hab).mpr hxy_ne
      have hpow : x {j} ^ a * y {j} ^ b =
          Real.exp (∑ k ∈ ({j} : Finset (Fin m)), (a • u + b • v) k) / (S u ^ a * S v ^ b) := by
        have harg : (∑ k ∈ ({j} : Finset (Fin m)), (a • u + b • v) k) =
            a * (∑ k ∈ ({j} : Finset (Fin m)), u k) +
              b * (∑ k ∈ ({j} : Finset (Fin m)), v k) := by
          simp [smul_eq_mul]
        rw [harg, Real.exp_add]
        simp only [x, y]
        rw [Real.div_rpow (Real.exp_pos _).le hSu.le, Real.div_rpow (Real.exp_pos _).le hSv.le,
          ← Real.exp_mul, ← Real.exp_mul, mul_comm (∑ k ∈ _, u k) a, mul_comm (∑ k ∈ _, v k) b]
        ring
      rwa [hpow] at hlt
    · refine ⟨∅, h0mem, ?_⟩
      have hx0 : 0 ≤ x ∅ := div_nonneg (Real.exp_pos _).le hSu.le
      have hy0 : 0 ≤ y ∅ := div_nonneg (Real.exp_pos _).le hSv.le
      have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ha hb hx0 hy0 hab).mpr h0eq
      have hpow : x ∅ ^ a * y ∅ ^ b =
          Real.exp (∑ j ∈ (∅ : Finset (Fin m)), (a • u + b • v) j) / (S u ^ a * S v ^ b) := by
        simp only [x, y, Finset.sum_empty, Real.exp_zero]
        rw [Real.div_rpow zero_le_one hSu.le, Real.div_rpow zero_le_one hSv.le,
          Real.one_rpow, Real.one_rpow]
        ring
      rwa [hpow] at hlt
  have hsum_lt : (∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)),
      Real.exp (∑ j ∈ T, (a • u + b • v) j) / (S u ^ a * S v ^ b)) <
      ∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)), (a * x T + b * y T) :=
    Finset.sum_lt_sum hterm_le hex
  have hrhs : (∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)), (a * x T + b * y T)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx1 : ∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)), x T = 1 := by
      simp only [x, ← Finset.sum_div]; exact div_self hSu.ne'
    have hy1 : ∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)), y T = 1 := by
      simp only [y, ← Finset.sum_div]; exact div_self hSv.ne'
    rw [hx1, hy1]; linarith
  have hlhs : (∑ T ∈ properSubsets (Finset.univ : Finset (Fin m)),
      Real.exp (∑ j ∈ T, (a • u + b • v) j) / (S u ^ a * S v ^ b)) =
      S (a • u + b • v) / (S u ^ a * S v ^ b) := by
    rw [← Finset.sum_div]
  rw [hlhs, hrhs, div_lt_one (mul_pos (Real.rpow_pos_of_pos hSu a) (Real.rpow_pos_of_pos hSv b))]
    at hsum_lt
  have hlog := Real.log_lt_log hSav hsum_lt
  rw [Real.log_mul (Real.rpow_pos_of_pos hSu a).ne' (Real.rpow_pos_of_pos hSv b).ne',
    Real.log_rpow hSu, Real.log_rpow hSv] at hlog
  simpa only [logOddsLambda_def, S, smul_eq_mul] using hlog

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Mean-field representation (`prop:mean_field`) for `RegulatoryNetwork`:
under `IsUnitMagnitude` and `m_i ≥ 1`, `f_i^{prod}(x) = σ(λ S_i(x) - Λ_i(u))`. -/
theorem prodReg_eq_sigmoid_sub_logOddsLambda (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 1 ≤ G.inDegree i) (x : Fin n → ℝ) :
    G.prodReg i x =
      Real.sigmoid (G.lam * G.weightedSum i x -
        logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x)) := by
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rwa [← inDegree_def])
  rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i x, ← prodSigmoid_def,
    prodSigmoid_eq_sigmoid_sub_logOddsLambda hs, G.lam_mul_weightedSum_eq_sum_scaledInput]

/-- Exact log-odds formula (`prop:mean_field`):
`log(f_i^{prod}(x) / (1 - f_i^{prod}(x))) = λ S_i(x) - Λ_i(u)`. -/
theorem logit_prodReg_eq_sub_logOddsLambda (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 1 ≤ G.inDegree i) (x : Fin n → ℝ) :
    Real.log (G.prodReg i x / (1 - G.prodReg i x)) =
      G.lam * G.weightedSum i x -
        logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x) := by
  rw [G.prodReg_eq_sigmoid_sub_logOddsLambda hunit hm x]
  exact Real.log_sigmoid_div_one_sub _

/-- Unique constant mean-field replacement matching `prodReg` at critical points (`prop:mean_field`,
`eq:mean_field_replace`): `σ(λ S_i(x) - c) = f_i^{prod}(x)` at a critical point `x` iff
`c = Λ_i(0) = log(2^{m_i} - 1)` (recovering `f_i^{wgt,bc}`). -/
theorem shiftedWgtReg_neg_eq_prodReg_at_criticalPoint_iff {i : Fin n} (hm : 1 ≤ G.inDegree i)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) (c : ℝ) :
    Real.sigmoid (G.lam * G.weightedSum i x - c) = G.prodReg i x ↔
      c = logOddsLambda (G.regulators i) 0 := by
  rw [sub_eq_add_neg, ← G.shiftedWgtReg_def i (-c) x,
    G.shiftedWgtReg_eq_prodReg_at_criticalPoint_iff hm hx (-c), logOddsLambda_zero, inDegree_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-existence of state-independent global equivalence (`prop:no_global_eq`, `eq:no_global`):
under `IsUnitMagnitude`, `m_i ≥ 2`, and `λ > 0`, there is no constant `b : ℝ` with
`σ(λ S_i(x) + λ b) = f_i^{prod}(x)` for all `x : Fin n → ℝ`; moreover, `b = G.bcwBias i` is the
unique constant matching `f_i^{prod}` at critical points. -/
theorem no_global_constant_equivalence (hunit : G.IsUnitMagnitude) {i : Fin n}
    (hm : 2 ≤ G.inDegree i) (hlam : 0 < G.lam) :
    (¬ ∃ b : ℝ, ∀ x : Fin n → ℝ,
        Real.sigmoid (G.lam * G.weightedSum i x + G.lam * b) = G.prodReg i x) ∧
      (∀ {x : Fin n → ℝ}, G.IsCriticalPointAt i x → ∀ b : ℝ,
        Real.sigmoid (G.lam * G.weightedSum i x + G.lam * b) = G.prodReg i x ↔
          b = G.bcwBias i) := by
  have hm1 : 1 ≤ G.inDegree i := by omega
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rwa [← inDegree_def])
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    have heq_log : ∀ x : Fin n → ℝ,
        G.lam * b = -logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x) := by
      intro x
      have h1 := congrArg (fun y ↦ Real.log (y / (1 - y))) (hb x)
      rw [Real.log_sigmoid_div_one_sub, G.logit_prodReg_eq_sub_logOddsLambda hunit hm1 x] at h1
      linarith
    let x₀ : Fin n → ℝ := G.criticalPointConfig i
    let x₁ : Fin n → ℝ := fun j ↦
      G.θ i j + (if 0 < G.w i j then 1 / G.lam else -(1 / G.lam))
    have hu0 : ∀ j ∈ G.regulators i, G.scaledInput i j x₀ = 0 := fun j _ ↦ by
      simp [x₀]
    have hu1 : ∀ j ∈ G.regulators i, G.scaledInput i j x₁ = 1 := fun j hj ↦ by
      have hwabs : |G.w i j| = 1 := hunit i j (G.mem_regulators_iff.mp hj)
      rw [scaledInput_apply]
      dsimp only [x₁]
      rw [add_sub_cancel_left]
      rcases lt_or_gt_of_ne (G.mem_regulators_iff.mp hj) with hneg | hpos
      · have hw : G.w i j = -1 := by rw [abs_of_neg hneg] at hwabs; linarith
        have hnot : ¬ (0 : ℝ) < -1 := by norm_num
        rw [hw]
        simp only [hnot, ↓reduceIte]
        field_simp [hlam.ne']
      · have hw : G.w i j = 1 := by rwa [abs_of_pos hpos] at hwabs
        have hpos1 : (0 : ℝ) < 1 := by norm_num
        rw [hw]
        simp only [hpos1, ↓reduceIte]
        field_simp [hlam.ne']
    have hL0 : logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x₀) =
        logOddsLambda (G.regulators i) 0 := by
      rw [logOddsLambda_def, logOddsLambda_def]
      congr 1
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub := (mem_properSubsets_iff.mp hT).1
      have he : (∑ j ∈ T, G.scaledInput i j x₀) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hu0 j (hsub hj)
      have he0 : (∑ j ∈ T, (0 : Fin n → ℝ) j) = 0 := by simp
      rw [he, he0]
    have hL1 : logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x₁) =
        Real.log (∑ T ∈ properSubsets (G.regulators i), Real.exp (T.card : ℝ)) := by
      rw [logOddsLambda_def]
      congr 1
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub := (mem_properSubsets_iff.mp hT).1
      rw [Finset.sum_congr rfl fun j hj ↦ hu1 j (hsub hj), Finset.sum_const, nsmul_eq_mul, mul_one]
    have heq_01 : logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x₀) =
        logOddsLambda (G.regulators i) (fun j ↦ G.scaledInput i j x₁) := by
      linarith [heq_log x₀, heq_log x₁]
    rw [hL0, logOddsLambda_zero (G.regulators i), hL1] at heq_01
    have hsum0 : (2 : ℝ) ^ (G.regulators i).card - 1 =
        ∑ _T ∈ properSubsets (G.regulators i), (1 : ℝ) := by
      have hcard : (properSubsets (G.regulators i)).card + 1 = 2 ^ (G.regulators i).card := by
        have hc := Finset.card_erase_add_one (Finset.mem_powerset.mpr
          (Finset.Subset.rfl : G.regulators i ⊆ G.regulators i))
        simpa [properSubsets] using hc
      have hcast : ((properSubsets (G.regulators i)).card : ℝ) =
          (2 : ℝ) ^ (G.regulators i).card - 1 := by
        have hpow : (2 : ℝ) ^ (G.regulators i).card =
            ((properSubsets (G.regulators i)).card : ℝ) + 1 := by exact_mod_cast hcard.symm
        linarith
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcast]
    have hpos0 : 0 < (2 : ℝ) ^ (G.regulators i).card - 1 :=
      two_pow_sub_one_pos4 (by rwa [← inDegree_def])
    obtain ⟨j₀, hj₀⟩ := hs
    have hsing : ({j₀} : Finset (Fin n)) ∈ properSubsets (G.regulators i) := by
      refine mem_properSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hj₀, fun heq ↦ ?_⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton, ← inDegree_def] at hc
      omega
    have hstrict : (∑ _T ∈ properSubsets (G.regulators i), (1 : ℝ)) <
        ∑ T ∈ properSubsets (G.regulators i), Real.exp (T.card : ℝ) :=
      Finset.sum_lt_sum (fun _ _ ↦ Real.one_le_exp (Nat.cast_nonneg _))
        ⟨{j₀}, hsing, by simp [Real.one_lt_exp_iff]⟩
    rw [← hsum0] at hstrict
    have hlog_lt := Real.log_lt_log hpos0 hstrict
    linarith
  · intro x hx b
    rw [← G.shiftedWgtReg_def i (G.lam * b) x,
      G.shiftedWgtReg_eq_prodReg_at_criticalPoint_iff hm1 hx (G.lam * b), bcwBias_def]
    exact ⟨fun h ↦ by
        have := congrArg (· / G.lam) h
        simpa [mul_div_cancel_left₀ b hlam.ne'] using this,
      fun h ↦ by rw [h, mul_div_cancel₀ _ hlam.ne']⟩

/-- Structural limit of affine single-sigmoid approximations
(`prop:affine_limit`, `eq:affine_match`): for `m_i ≥ 2` and `λ ≠ 0`, no affine function
`Φ(x) = c₀ + ∑_j c_j (x_j - θ_{ij})` produces a single-sigmoid map `F(x) = σ(Φ(x))` matching
`prodReg i`, its first partials, and its second partials at a critical point. -/
theorem no_affine_single_sigmoid_match {i : Fin n} (hm : 2 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) (c₀ : ℝ) (c : Fin n → ℝ) :
    let F : (Fin n → ℝ) → ℝ := fun y ↦ Real.sigmoid (c₀ + ∑ j, c j * (y j - G.θ i j))
    ¬ (F x = G.prodReg i x ∧
        (∀ l ∈ G.regulators i,
          (fderiv ℝ F x) (Pi.single l 1) = (fderiv ℝ (G.prodReg i) x) (Pi.single l 1)) ∧
        (∀ l ∈ G.regulators i, secondPartialAt F l x = secondPartialAt (G.prodReg i) l x)) := by
  intro F ⟨hval, hslopes, hcurv⟩
  have hs : (G.regulators i).Nonempty := Finset.card_pos.mp (by rw [← inDegree_def]; omega)
  obtain ⟨l, hl⟩ := hs
  have hPhi_zero : c₀ + ∑ j, c j * (x j - G.θ i j) =
      c₀ + ∑ j ∈ Finset.univ \ G.regulators i, c j * (x j - G.θ i j) := by
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ (G.regulators i))]
    have hzero : (∑ j ∈ G.regulators i, c j * (x j - G.θ i j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hx j hj, sub_self, mul_zero]
    rw [hzero, add_zero]
  set k0 : ℝ := c₀ + ∑ j ∈ Finset.univ \ G.regulators i, c j * (x j - G.θ i j)
  have hk0_eq : c₀ + ∑ j, c j * (x j - G.θ i j) = k0 := hPhi_zero
  have hsig_val : Real.sigmoid k0 = (1 / 2 : ℝ) ^ G.inDegree i := by
    simpa [F, hk0_eq, G.prodReg_at_criticalPoint hx] using hval
  have hk0_ne : Real.sigmoid k0 ≠ 1 / 2 := by
    rw [hsig_val]
    have hpow_lt : (1 / 2 : ℝ) ^ G.inDegree i < (1 / 2 : ℝ) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
  have hF_upd : ∀ t : ℝ, F (Function.update x l t) =
      Real.sigmoid (c l * t + (k0 - c l * x l)) := fun t ↦ by
    simp only [F]
    congr 1
    have hsum : (∑ j, c j * (Function.update x l t j - G.θ i j)) =
        (∑ j, c j * (x j - G.θ i j)) + c l * (t - x l) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * (Function.update x l t j - G.θ i j))
        (Finset.mem_univ l), Function.update_self]
      have hrest : (∑ j ∈ Finset.univ.erase l, c j * (Function.update x l t j - G.θ i j)) =
          ∑ j ∈ Finset.univ.erase l, c j * (x j - G.θ i j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * (x j - G.θ i j))
        (Finset.mem_univ l)]
      ring
    rw [hsum]
    have hk : k0 = c₀ + ∑ j, c j * (x j - G.θ i j) := hk0_eq.symm
    linarith
  have hF_diff : DifferentiableAt ℝ F x := by
    have hcd : ContDiff ℝ 1 F :=
      (contDiff_sigmoid.of_le le_top).comp (contDiff_const.add
        (ContDiff.sum fun j _ ↦
          contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).sub contDiff_const)))
    exact hcd.differentiable (by simp) x
  have hderiv_F : (fderiv ℝ F x) (Pi.single l 1) =
      c l * (Real.sigmoid k0 * (1 - Real.sigmoid k0)) := by
    rw [fderiv_apply_single_eq_deriv_update hF_diff l, funext hF_upd]
    have hlin : HasDerivAt (fun t : ℝ ↦ c l * t + (k0 - c l * x l)) (c l) (x l) := by
      simpa using ((hasDerivAt_id (x l)).const_mul (c l)).add_const (k0 - c l * x l)
    have hcomp := (Real.hasDerivAt_sigmoid (c l * x l + (k0 - c l * x l))).comp (x l) hlin
    rw [show (fun t : ℝ ↦ Real.sigmoid (c l * t + (k0 - c l * x l))) =
        Real.sigmoid ∘ (fun t : ℝ ↦ c l * t + (k0 - c l * x l)) from rfl, hcomp.deriv,
      show c l * x l + (k0 - c l * x l) = k0 by ring]
    ring
  have hcl_ne : c l ≠ 0 := by
    intro h0
    have hslope := hslopes l hl
    rw [hderiv_F, h0, zero_mul, G.fderiv_prodReg_apply_single_at_criticalPoint hl hx] at hslope
    have hsgn : (if 0 < G.w i l then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hpow : (2 : ℝ) ^ (G.inDegree i + 1) ≠ 0 := by positivity
    exact div_ne_zero (mul_ne_zero hsgn hlam) hpow hslope.symm
  have hcurv_l := hcurv l hl
  rw [secondPartialAt_def, funext hF_upd, iteratedDeriv_two_sigmoid_affine,
    G.secondPartialAt_prodReg_at_criticalPoint i l hx,
    show c l * x l + (k0 - c l * x l) = k0 by ring] at hcurv_l
  have hs0 : Real.sigmoid k0 ≠ 0 := (Real.sigmoid_pos k0).ne'
  have hs1 : 1 - Real.sigmoid k0 ≠ 0 := (sub_pos.mpr (Real.sigmoid_lt_one k0)).ne'
  rcases mul_eq_zero.mp hcurv_l with h12 | hmid
  · rcases mul_eq_zero.mp h12 with hcl2 | hs0'
    · rcases mul_eq_zero.mp hcl2 with hclsq | hs'
      · rw [sq, mul_self_eq_zero] at hclsq; exact hcl_ne hclsq
      · exact hs0 hs'
    · exact hs1 hs0'
  · exact hk0_ne (by linarith)

end RegulatoryNetwork

/-! ### 4. Extension to Heterogeneous Steepness (`rem:nonuniform_lambda`) -/

section HeterogeneousSteepness

/-- Heterogeneous scaled regulator input `u_j = w_{ij} λ_{ij} (x_j - θ_{ij})`. -/
@[nolint defsWithUnderscore]
def hetScaledInput {n : ℕ} (w lamMat θ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  w i j * lamMat i j * (x j - θ i j)

/-- Active regulators `regulatorsOf w i = {j : w_{ij} ≠ 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def regulatorsOf {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ w i j ≠ 0

/-- Heterogeneous product-of-logistics
`∏_{j ∈ regulatorsOf w i} σ(w_{ij} λ_{ij} (x_j - θ_{ij}))`. -/
@[nolint defsWithUnderscore]
noncomputable def hetProdReg {n : ℕ} (w lamMat θ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  prodSigmoid (regulatorsOf w i) fun j ↦ hetScaledInput w lamMat θ i j x

/-- Heterogeneous bias-corrected weighted formulation
`σ((∑_{j ∈ regulatorsOf w i} u_j) - log(2^{m_i} - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def hetBcwReg {n : ℕ} (w lamMat θ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  Real.sigmoid ((∑ j ∈ regulatorsOf w i, hetScaledInput w lamMat θ i j x) -
    Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1))

/-- Exact algebraic discrepancy identity (`thm:algebraic_identity`) holds verbatim for
heterogeneous steepnesses `λ_{ij}`. -/
theorem hetProdReg_sub_hetBcwReg_eq {n : ℕ} (w lamMat θ : Matrix (Fin n) (Fin n) ℝ) {i : Fin n}
    (hs : (regulatorsOf w i).Nonempty) (x : Fin n → ℝ) :
    let u := fun j ↦ hetScaledInput w lamMat θ i j x
    let U := ∑ j ∈ regulatorsOf w i, u j
    hetProdReg w lamMat θ i x - hetBcwReg w lamMat θ i x =
      -(Real.exp U *
          ∑ T ∈ properNonemptySubsets (regulatorsOf w i), (Real.exp (∑ j ∈ T, u j) - 1)) /
        ((∏ j ∈ regulatorsOf w i, (1 + Real.exp (u j))) *
          (((2 : ℝ) ^ (regulatorsOf w i).card - 1) + Real.exp U)) :=
  prodSigmoid_sub_bcw_eq hs fun j ↦ hetScaledInput w lamMat θ i j x

/-- Critical-point slope ratio under heterogeneous steepness (`rem:nonuniform_lambda`):
along `x_l` at `x_j = θ_{ij}` (`j ∈ regulatorsOf w i`), the `hetBcwReg` to `hetProdReg` derivative
ratio with respect to `x_l` is `2 - 2 ^ (1 - m_i)` with `λ_{il}` replacing `λ`. -/
theorem het_slope_ratio_at_criticalPoint {n : ℕ} (w lamMat θ : Matrix (Fin n) (Fin n) ℝ)
    {i l : Fin n} (hl : l ∈ regulatorsOf w i) (hwl : |w i l| = 1) (hlam : lamMat i l ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ j ∈ regulatorsOf w i, x j = θ i j) :
    deriv (fun t ↦ hetProdReg w lamMat θ i (Function.update x l t)) (x l) =
        w i l * lamMat i l / (2 : ℝ) ^ ((regulatorsOf w i).card + 1) ∧
      deriv (fun t ↦ hetBcwReg w lamMat θ i (Function.update x l t)) (x l) =
        w i l * lamMat i l * ((2 : ℝ) ^ (regulatorsOf w i).card - 1) /
          (4 : ℝ) ^ (regulatorsOf w i).card ∧
      |deriv (fun t ↦ hetBcwReg w lamMat θ i (Function.update x l t)) (x l)| /
        |deriv (fun t ↦ hetProdReg w lamMat θ i (Function.update x l t)) (x l)| =
          slopeRatio (regulatorsOf w i).card := by
  have hm : 1 ≤ (regulatorsOf w i).card := Finset.card_pos.mpr ⟨l, hl⟩
  have hp_fn : (fun t ↦ hetProdReg w lamMat θ i (Function.update x l t)) = fun t ↦
      Real.sigmoid (w i l * lamMat i l * (t - θ i l)) *
        (1 / 2 : ℝ) ^ ((regulatorsOf w i).card - 1) := by
    ext t
    rw [hetProdReg, prodSigmoid_def, ← Finset.mul_prod_erase (regulatorsOf w i) _ hl,
      hetScaledInput, Function.update_self]
    congr 1
    rw [← Finset.card_erase_of_mem hl, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hetScaledInput, Function.update_of_ne (Finset.ne_of_mem_erase hj),
      hx j (Finset.mem_of_mem_erase hj), sub_self, mul_zero, Real.sigmoid_zero]; norm_num
  have hb_fn : (fun t ↦ hetBcwReg w lamMat θ i (Function.update x l t)) = fun t ↦
      Real.sigmoid (w i l * lamMat i l * (t - θ i l) -
        Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1)) := by
    ext t
    rw [hetBcwReg, ← Finset.add_sum_erase (regulatorsOf w i) _ hl, hetScaledInput,
      Function.update_self]
    have h0 : (∑ j ∈ (regulatorsOf w i).erase l,
        hetScaledInput w lamMat θ i j (Function.update x l t)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hetScaledInput, Function.update_of_ne (Finset.ne_of_mem_erase hj),
          hx j (Finset.mem_of_mem_erase hj), sub_self, mul_zero]
    rw [h0, add_zero]
  have hp_lin : HasDerivAt (fun t : ℝ ↦ w i l * lamMat i l * (t - θ i l))
      (w i l * lamMat i l) (x l) := by
    simpa using ((hasDerivAt_id (x l)).sub_const (θ i l)).const_mul (w i l * lamMat i l)
  have hp_d : HasDerivAt
      (fun t ↦ Real.sigmoid (w i l * lamMat i l * (t - θ i l)) *
        (1 / 2 : ℝ) ^ ((regulatorsOf w i).card - 1))
      (Real.sigmoid (w i l * lamMat i l * (x l - θ i l)) *
          (1 - Real.sigmoid (w i l * lamMat i l * (x l - θ i l))) * (w i l * lamMat i l) *
        (1 / 2 : ℝ) ^ ((regulatorsOf w i).card - 1)) (x l) :=
    ((Real.hasDerivAt_sigmoid (w i l * lamMat i l * (x l - θ i l))).comp (x l)
      hp_lin).mul_const ((1 / 2 : ℝ) ^ ((regulatorsOf w i).card - 1))
  have hb_lin : HasDerivAt
      (fun t : ℝ ↦ w i l * lamMat i l * (t - θ i l) -
        Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1))
      (w i l * lamMat i l) (x l) := hp_lin.sub_const _
  have hb_d := (Real.hasDerivAt_sigmoid (w i l * lamMat i l * (x l - θ i l) -
    Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1))).comp (x l) hb_lin
  have hp_val : deriv (fun t ↦ hetProdReg w lamMat θ i (Function.update x l t)) (x l) =
      w i l * lamMat i l / (2 : ℝ) ^ ((regulatorsOf w i).card + 1) := by
    rw [hp_fn, hp_d.deriv, hx l hl, sub_self, mul_zero, Real.sigmoid_zero]
    have hsplit : (regulatorsOf w i).card + 1 = 2 + ((regulatorsOf w i).card - 1) := by omega
    rw [hsplit, pow_add, one_div_pow]
    have h2ne : (2 : ℝ) ^ ((regulatorsOf w i).card - 1) ≠ 0 := by positivity
    field_simp [h2ne]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (regulatorsOf w i).card - 1 := two_pow_sub_one_pos4 hm
  have hsig : Real.sigmoid (-Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1)) =
      1 / (2 : ℝ) ^ (regulatorsOf w i).card := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_log hpos, one_div]; ring_nf
  have hb_val : deriv (fun t ↦ hetBcwReg w lamMat θ i (Function.update x l t)) (x l) =
      w i l * lamMat i l * ((2 : ℝ) ^ (regulatorsOf w i).card - 1) /
        (4 : ℝ) ^ (regulatorsOf w i).card := by
    rw [hb_fn, show (fun t : ℝ ↦ Real.sigmoid (w i l * lamMat i l * (t - θ i l) -
        Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1))) =
        Real.sigmoid ∘ (fun t : ℝ ↦ w i l * lamMat i l * (t - θ i l) -
          Real.log ((2 : ℝ) ^ (regulatorsOf w i).card - 1)) from rfl,
      hb_d.deriv, hx l hl, sub_self, mul_zero, zero_sub, hsig]
    have h4 : (4 : ℝ) ^ (regulatorsOf w i).card = ((2 : ℝ) ^ (regulatorsOf w i).card) ^ 2 := by
      rw [← pow_mul, mul_comm (regulatorsOf w i).card 2, pow_mul]; norm_num
    have h2ne : (2 : ℝ) ^ (regulatorsOf w i).card ≠ 0 := by positivity
    rw [h4]
    field_simp [h2ne]
  refine ⟨hp_val, hb_val, ?_⟩
  rw [hp_val, hb_val, abs_div, abs_div, abs_mul, abs_mul, hwl, one_mul,
    abs_of_nonneg hpos.le,
    abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (regulatorsOf w i).card),
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((regulatorsOf w i).card + 1)),
    slopeRatio_eq_div hm]
  have h4eq : (4 : ℝ) ^ (regulatorsOf w i).card = ((2 : ℝ) ^ (regulatorsOf w i).card) ^ 2 := by
    rw [← pow_mul, mul_comm (regulatorsOf w i).card 2, pow_mul]; norm_num
  have h2eq : (2 : ℝ) ^ ((regulatorsOf w i).card + 1) =
      2 * (2 : ℝ) ^ (regulatorsOf w i).card := by
    rw [pow_succ']
  rw [h4eq, h2eq]
  have hlamabs : |lamMat i l| ≠ 0 := abs_ne_zero.mpr hlam
  have h2ne : (2 : ℝ) ^ (regulatorsOf w i).card ≠ 0 := by positivity
  field_simp [hlamabs, h2ne]

end HeterogeneousSteepness

end StructuralLimits

end Papers.arxiv_2606_04709
