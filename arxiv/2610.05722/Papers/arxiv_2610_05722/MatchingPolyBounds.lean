module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.ModMatchingPoly

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heilmann–Lieb Spectral Bound, Cavity Parameters, and Matching Positivity

Formalization of the Heilmann–Lieb spectral bound, cavity constants and their algebraic,
differential, and asymptotic properties, and matching-polynomial positivity and cavity lower bounds
from Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning
forests of regular graphs* (`arXiv:2610.05722`), Section 2.

## Main declarations

- **Heilmann–Lieb spectral bound**:
  `Papers.«arxiv-2610.05722».im_eq_zero_of_aeval_matchingPoly_eq_zero`,
  `Papers.«arxiv-2610.05722».abs_le_two_sqrt_of_isRoot_matchingPoly`,
  `Papers.«arxiv-2610.05722».norm_le_two_sqrt_of_aeval_matchingPoly_eq_zero`.
- **Cavity parameters, identities, derivatives, and limits**:
  `Papers.«arxiv-2610.05722».spectralDomainConst`, `Papers.«arxiv-2610.05722».cavityY`,
  `Papers.«arxiv-2610.05722».cavityQ`, `Papers.«arxiv-2610.05722».cavityH`,
  `Papers.«arxiv-2610.05722».cavityG`, `Papers.«arxiv-2610.05722».treeLimitA`,
  `Papers.«arxiv-2610.05722».sqrt_two_mul_pred_lt_cavityY`,
  `Papers.«arxiv-2610.05722».two_lt_cavityY`, `Papers.«arxiv-2610.05722».cavityY_pos`,
  `Papers.«arxiv-2610.05722».cavityY_sq_sub_two_pos`,
  `Papers.«arxiv-2610.05722».eq_cavityY_add_div`, `Papers.«arxiv-2610.05722».cavityQ_pos`,
  `Papers.«arxiv-2610.05722».cavityQ_lt_inv_pred`, `Papers.«arxiv-2610.05722».cavityQ_lt_one`,
  `Papers.«arxiv-2610.05722».mul_cavityQ_lt_one`, `Papers.«arxiv-2610.05722».cavityH_pos`,
  `Papers.«arxiv-2610.05722».cavityH_eq_inv`, `Papers.«arxiv-2610.05722».cavityG_pos`,
  `Papers.«arxiv-2610.05722».cavityG_eq_inv`,
  `Papers.«arxiv-2610.05722».two_mul_cavityH_div_cavityQ`,
  `Papers.«arxiv-2610.05722».treeLimitA_pos`,
  `Papers.«arxiv-2610.05722».spectralDomainConst_lt_add_one`,
  `Papers.«arxiv-2610.05722».cavityY_rplus`, `Papers.«arxiv-2610.05722».cavityQ_rplus`,
  `Papers.«arxiv-2610.05722».treeLimitA_rplus`, `Papers.«arxiv-2610.05722».hasDerivAt_cavityY`,
  `Papers.«arxiv-2610.05722».hasDerivAt_cavityQ`,
  `Papers.«arxiv-2610.05722».hasDerivAt_log_treeLimitA`,
  `Papers.«arxiv-2610.05722».tendsto_cavityY_div_atTop`,
  `Papers.«arxiv-2610.05722».tendsto_treeLimitA_div_atTop`.
- **Positivity and cavity lower bound**:
  `Papers.«arxiv-2610.05722».modMatchingPoly_pos_of_maxDegree_le`,
  `Papers.«arxiv-2610.05722».cavityY_le_modMatchingPoly_div_induce`.
- **Spectral and cavity witnesses**:
  `Papers.«arxiv-2610.05722».abs_le_two_sqrt_top_fin_three`,
  `Papers.«arxiv-2610.05722».modMatchingPoly_pos_top_fin_three`,
  `Papers.«arxiv-2610.05722».cavityY_le_modMatchingPoly_div_induce_top_fin_three`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`), Section 2:
- lines 806–827: spectral domain and cavity parameters (`spectralDomainConst`, `cavityY`, `cavityQ`,
  `cavityH`, `cavityG`, `treeLimitA`);
- lines 829–841: `hasDerivAt_cavityY`, `hasDerivAt_cavityQ`, `hasDerivAt_log_treeLimitA`,
  `tendsto_treeLimitA_div_atTop`;
- lines 843–888: `modMatchingPoly_pos_of_maxDegree_le`, `cavityY_le_modMatchingPoly_div_induce`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_subtype_ne_pair {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) : Fintype.card {w : V | w ≠ u ∧ w ≠ v} = Fintype.card V - 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v) (fun w ↦ by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega

/-! ### 1. Heilmann–Lieb Real-Rootedness and Spectral Bound -/

section HeilmannLiebBound

private def induceErasePairIso {V : Type*} (G : SimpleGraph V) (v u : V) (huv : u ≠ v) :
    (G.induce {w : V | w ≠ v}).induce {w : {w : V | w ≠ v} | w ≠ ⟨u, huv⟩} ≃g
      G.induce {w : V | w ≠ v ∧ w ≠ u} where
  toFun w := ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩
  invFun w := ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma maxDegree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : V → Prop) [Fintype {w : V | P w}]
    [DecidableRel (G.induce {w : V | P w}).Adj] :
    (G.induce {w : V | P w}).maxDegree ≤ G.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans ?_ (G.degree_le_maxDegree v.1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ (G.mem_neighborFinset _ _).mpr
    (((G.induce _).mem_neighborFinset _ _).mp hu)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_ne_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hvu : G.Adj v u)
    [DecidableRel (G.induce {w : V | w ≠ v}).Adj] :
    (G.induce {w : V | w ≠ v}).degree ⟨u, hvu.ne.symm⟩ ≤ G.degree u - 1 := by
  have hle : (G.induce {w : V | w ≠ v}).degree ⟨u, hvu.ne.symm⟩ ≤
      #((G.neighborFinset u).erase v) := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_erase.mpr ⟨w.2,
      (G.mem_neighborFinset _ _).mpr (((G.induce _).mem_neighborFinset _ _).mp hw)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
    card_neighborFinset_eq_degree] at hle

private lemma heilmannLieb_pos_and_div_ge :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → ∀ {z : ℕ}, 2 ≤ z → G.maxDegree ≤ z →
        ∀ {x : ℝ}, 2 * Real.sqrt ((z : ℝ) - 1) < x →
          0 < G.matchingPoly.eval x ∧
            ∀ v : V, G.degree v ≤ z - 1 →
              (x + Real.sqrt (x ^ 2 - 4 * ((z : ℝ) - 1))) / 2 ≤
                G.matchingPoly.eval x / (G.induce {w : V | w ≠ v}).matchingPoly.eval x := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro V _ _ G _ hn z hz hΔ x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      refine ⟨?_, fun v ↦ (IsEmpty.false v).elim⟩
      have hpoly : G.matchingPoly = 1 := by rw [matchingPoly_eq_sum_edgeMatchingCount, hn]; simp
      rw [hpoly, Polynomial.eval_one]; exact zero_lt_one
    · have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
      have hx_pos : 0 < x := lt_trans (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))) hx
      have hx_sq : 4 * ((z : ℝ) - 1) < x ^ 2 := by
        have h1 := pow_lt_pow_left₀ hx (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      have hdisc_pos : 0 < x ^ 2 - 4 * ((z : ℝ) - 1) := sub_pos.mpr hx_sq
      let a : ℝ := (x + Real.sqrt (x ^ 2 - 4 * ((z : ℝ) - 1))) / 2
      have hsqrt1 : 1 ≤ Real.sqrt ((z : ℝ) - 1) := Real.one_le_sqrt.mpr (by linarith)
      have ha_gt1 : 1 < a := by
        have hsq_pos := Real.sqrt_pos.mpr hdisc_pos; dsimp [a]; linarith
      have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
      have ha_id : x - ((z : ℝ) - 1) / a = a := by
        have hsq : (2 * a - x) ^ 2 = x ^ 2 - 4 * ((z : ℝ) - 1) := by
          dsimp [a]; rw [show 2 * ((x + Real.sqrt (x ^ 2 - 4 * ((z : ℝ) - 1))) / 2) - x =
              Real.sqrt (x ^ 2 - 4 * ((z : ℝ) - 1)) by ring, Real.sq_sqrt hdisc_pos.le]
        field_simp [ha_pos.ne']; linarith
      have hdiv_ge_sub : ∀ v : V,
          0 < (G.induce {w : V | w ≠ v}).matchingPoly.eval x ∧ x - (G.degree v : ℝ) / a ≤
              G.matchingPoly.eval x / (G.induce {w : V | w ≠ v}).matchingPoly.eval x := by
        intro v; let Gv := G.induce {w : V | w ≠ v}
        have hcv : Fintype.card {w : V | w ≠ v} < n := by rw [card_subtype_ne v, hn]; omega
        obtain ⟨hGv_pos, hGv_div⟩ := ih _ hcv Gv rfl hz ((maxDegree_induce_le G _).trans hΔ) hx
        refine ⟨hGv_pos, ?_⟩
        have heval := congrArg (Polynomial.eval x)
          (G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v)
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, eval_finset_sum] at heval
        have hterm : ∀ u ∈ G.neighborFinset v,
            (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.eval x / Gv.matchingPoly.eval x ≤
              1 / a := by
          intro u hu; have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          have huv : u ≠ v := hvu.ne.symm; let Gvu := G.induce {w : V | w ≠ v ∧ w ≠ u}
          have hcvu : Fintype.card {w : V | w ≠ v ∧ w ≠ u} < n := by
            rw [card_subtype_ne_pair huv.symm, hn]; omega
          have hGvu_pos : 0 < Gvu.matchingPoly.eval x :=
            (ih _ hcvu Gvu rfl hz ((maxDegree_induce_le G _).trans hΔ) hx).1
          have hdeg_u : Gv.degree ⟨u, huv⟩ ≤ z - 1 := by
            have h1 : Gv.degree ⟨u, huv⟩ ≤ G.degree u - 1 := degree_induce_ne_lt G hvu
            have h2 : G.degree u ≤ z := (G.degree_le_maxDegree u).trans hΔ; omega
          have hratio : a ≤ Gv.matchingPoly.eval x / Gvu.matchingPoly.eval x := by
            dsimp [a, Gv, Gvu]; rw [← Iso.matchingPoly_eq (induceErasePairIso G v u huv)]
            exact hGv_div ⟨u, huv⟩ hdeg_u
          rw [div_le_div_iff₀ hGv_pos ha_pos, one_mul]; linarith [(le_div_iff₀ hGvu_pos).mp hratio]
        have hsum_le : ∑ u ∈ G.neighborFinset v,
            (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.eval x / Gv.matchingPoly.eval x ≤
            (G.degree v : ℝ) / a := (Finset.sum_le_sum hterm).trans_eq (by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div])
        have hdiv_eq : G.matchingPoly.eval x / Gv.matchingPoly.eval x =
            x - ∑ u ∈ G.neighborFinset v,
              (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly.eval x / Gv.matchingPoly.eval x := by
          rw [heval, sub_div, mul_div_cancel_right₀ _ hGv_pos.ne']
          simp only [div_eq_mul_inv, Finset.sum_mul]
        linarith
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ hn_pos)
      refine ⟨?_, fun v hv ↦ ?_⟩
      · obtain ⟨hGv₀_pos, hdiv₀⟩ := hdiv_ge_sub v₀
        have h1 : (G.degree v₀ : ℝ) / a ≤ (z : ℝ) / a := div_le_div_of_nonneg_right
          (by exact_mod_cast (G.degree_le_maxDegree v₀).trans hΔ) ha_pos.le
        have h2 : 0 < a - 1 / a := by linarith [(div_lt_one ha_pos).mpr ha_gt1]
        exact (div_pos_iff_of_pos_right hGv₀_pos).mp
          (by linarith [show x - (z : ℝ) / a = a - 1 / a by linear_combination ha_id])
      · obtain ⟨_, hdiv⟩ := hdiv_ge_sub v
        have hv_le : (G.degree v : ℝ) ≤ (z : ℝ) - 1 := by
          have h2 : (G.degree v : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast hv
          rwa [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one] at h2
        change a ≤ G.matchingPoly.eval x / (G.induce {w : V | w ≠ v}).matchingPoly.eval x
        linarith [div_le_div_of_nonneg_right hv_le ha_pos.le]

private lemma matchingPoly_eval_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : ℝ) :
    G.matchingPoly.eval (-x) = (-1 : ℝ) ^ Fintype.card V * G.matchingPoly.eval x := by
  rw [G.matchingPoly_eq_sum_edgeMatchingCount, eval_finset_sum, eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht2 : 2 * t ≤ Fintype.card V := by rw [Finset.mem_range] at ht; omega
  have hneg : (-1 : ℝ) ^ (Fintype.card V - 2 * t) = (-1 : ℝ) ^ Fintype.card V := by
    nth_rw 2 [show Fintype.card V = (Fintype.card V - 2 * t) + 2 * t by omega]
    rw [pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [neg_eq_neg_one_mul x, mul_pow, hneg]; ring

/-- Every complex root of `G.matchingPoly` is real. -/
theorem im_eq_zero_of_aeval_matchingPoly_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {z : ℂ} (hz : Polynomial.aeval z G.matchingPoly = 0) : z.im = 0 :=
  by_contra fun hne ↦ G.aeval_matchingPoly_ne_zero_of_im_ne_zero hne hz

/-- **Heilmann–Lieb spectral bound**: if `2 ≤ G.maxDegree`, then every real root `θ` of
`G.matchingPoly` satisfies `|θ| ≤ 2 * √(Δ - 1)`. -/
theorem abs_le_two_sqrt_of_isRoot_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : 2 ≤ G.maxDegree) {θ : ℝ}
    (hθ : G.matchingPoly.IsRoot θ) : |θ| ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1) := by
  by_contra hlt; push Not at hlt
  have hpos := (heilmannLieb_pos_and_div_ge (Fintype.card V) G rfl hΔ le_rfl hlt).1
  rw [Polynomial.IsRoot.def] at hθ
  rcases le_or_gt 0 θ with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg, hθ] at hpos; exact lt_irrefl 0 hpos
  · rw [abs_of_neg hneg] at hlt
    have hpos' := (heilmannLieb_pos_and_div_ge (Fintype.card V) G rfl hΔ le_rfl hlt).1
    have hneg_eval := matchingPoly_eval_neg G (-θ); rw [neg_neg, hθ] at hneg_eval
    rcases mul_eq_zero.mp hneg_eval.symm with hpow | hev
    · exact pow_ne_zero _ (by norm_num) hpow
    · linarith

/-- Complex form of the Heilmann–Lieb spectral bound: if `2 ≤ G.maxDegree`, then every complex
root `z` of `G.matchingPoly` satisfies `‖z‖ ≤ 2 * √(Δ - 1)`. -/
theorem norm_le_two_sqrt_of_aeval_matchingPoly_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : 2 ≤ G.maxDegree) {z : ℂ}
    (hz : Polynomial.aeval z G.matchingPoly = 0) :
    ‖z‖ ≤ 2 * Real.sqrt ((G.maxDegree : ℝ) - 1) := by
  have him : z.im = 0 := im_eq_zero_of_aeval_matchingPoly_eq_zero hz
  have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hroot : G.matchingPoly.IsRoot z.re := by
    rw [Polynomial.IsRoot.def]
    have h0 : (algebraMap ℝ ℂ) (G.matchingPoly.eval z.re) = 0 := by
      change (algebraMap ℝ ℂ) (G.matchingPoly.eval₂ (RingHom.id ℝ) z.re) = 0
      rw [Polynomial.hom_eval₂, RingHom.comp_id, Complex.coe_algebraMap, ← hz_real]
      simpa only [Polynomial.aeval_def] using hz
    exact Complex.ofReal_eq_zero.mp (by simpa using h0)
  rw [hz_real, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le_two_sqrt_of_isRoot_matchingPoly hΔ hroot

end HeilmannLiebBound

/-! ### 2. Cavity Parameters, Algebraic Identities, Derivatives, and Limits -/

section CavityParameters

/-- Spectral domain threshold `2 * √(2 * (z - 1))` for degree parameter `z`. -/
noncomputable def spectralDomainConst (z : ℕ) : ℝ := 2 * Real.sqrt (2 * ((z : ℝ) - 1))

/-- Definitional unfolding of `spectralDomainConst`. -/
theorem spectralDomainConst_def (z : ℕ) :
    spectralDomainConst z = 2 * Real.sqrt (2 * ((z : ℝ) - 1)) := by rfl

/-- Cavity parameter `y(x) = (x + √(x^2 - 8(z - 1))) / 2`. -/
noncomputable def cavityY (z : ℕ) (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1))) / 2

/-- Definitional unfolding of `cavityY`. -/
theorem cavityY_def (z : ℕ) (x : ℝ) :
    cavityY z x = (x + Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1))) / 2 := by rfl

/-- Cavity parameter `q(x) = 2 / y(x)^2`. -/
noncomputable def cavityQ (z : ℕ) (x : ℝ) : ℝ := 2 / (cavityY z x) ^ 2

/-- Definitional unfolding of `cavityQ`. -/
theorem cavityQ_def (z : ℕ) (x : ℝ) : cavityQ z x = 2 / (cavityY z x) ^ 2 := by rfl

/-- Cavity parameter `h(x) = 1 / y(x)`. -/
noncomputable def cavityH (z : ℕ) (x : ℝ) : ℝ := 1 / cavityY z x

/-- Definitional unfolding of `cavityH`. -/
theorem cavityH_def (z : ℕ) (x : ℝ) : cavityH z x = 1 / cavityY z x := by rfl

/-- Cavity parameter `g(x) = y(x) / (y(x)^2 - 2)`. -/
noncomputable def cavityG (z : ℕ) (x : ℝ) : ℝ := cavityY z x / ((cavityY z x) ^ 2 - 2)

/-- Definitional unfolding of `cavityG`. -/
theorem cavityG_def (z : ℕ) (x : ℝ) :
    cavityG z x = cavityY z x / ((cavityY z x) ^ 2 - 2) := by rfl

/-- Tree limit expression `\mathcal{A}_z(x) = y(x)^{z - 1} / (y(x)^2 - 2)^{z/2 - 1}`. -/
noncomputable def treeLimitA (z : ℕ) (x : ℝ) : ℝ :=
  (cavityY z x) ^ (z - 1) / ((cavityY z x) ^ 2 - 2) ^ ((z : ℝ) / 2 - 1)

/-- Definitional unfolding of `treeLimitA`. -/
theorem treeLimitA_def (z : ℕ) (x : ℝ) :
    treeLimitA z x = (cavityY z x) ^ (z - 1) / ((cavityY z x) ^ 2 - 2) ^ ((z : ℝ) / 2 - 1) := by
  rfl

private lemma spectral_disc_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < x ^ 2 - 8 * ((z : ℝ) - 1) := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hx' : 2 * Real.sqrt (2 * ((z : ℝ) - 1)) < x := hx
  have hsq := pow_lt_pow_left₀ hx' (by positivity) (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq; linarith

/-- Under `3 ≤ z` and `spectralDomainConst z < x`, we have `√(2(z - 1)) < cavityY z x`. -/
theorem sqrt_two_mul_pred_lt_cavityY {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : Real.sqrt (2 * ((z : ℝ) - 1)) < cavityY z x := by
  have hdisc := Real.sqrt_pos.mpr (spectral_disc_pos hz hx)
  have hx' : 2 * Real.sqrt (2 * ((z : ℝ) - 1)) < x := hx; rw [cavityY_def]; linarith

/-- Under `3 ≤ z` and `spectralDomainConst z < x`, we have `2 < cavityY z x`. -/
theorem two_lt_cavityY {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    2 < cavityY z x := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  exact lt_of_le_of_lt (Real.le_sqrt_of_sq_le (by norm_num; linarith))
    (sqrt_two_mul_pred_lt_cavityY hz hx)

/-- Positivity of `cavityY z x` on the spectral domain. -/
theorem cavityY_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < cavityY z x := lt_trans zero_lt_two (two_lt_cavityY hz hx)

/-- Positivity of `(cavityY z x)^2 - 2` on the spectral domain. -/
theorem cavityY_sq_sub_two_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < (cavityY z x) ^ 2 - 2 := by have hy := two_lt_cavityY hz hx; nlinarith

/-- Fundamental quadratic identity `x = y + 2(z - 1)/y`. -/
theorem eq_cavityY_add_div {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    x = cavityY z x + 2 * ((z : ℝ) - 1) / cavityY z x := by
  have hsq : (2 * cavityY z x - x) ^ 2 = x ^ 2 - 8 * ((z : ℝ) - 1) := by
    rw [cavityY_def, show 2 * ((x + Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1))) / 2) - x =
        Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) by ring, Real.sq_sqrt (spectral_disc_pos hz hx).le]
  field_simp [(cavityY_pos hz hx).ne']; linarith

/-- Positivity of `cavityQ z x` on the spectral domain. -/
theorem cavityQ_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < cavityQ z x := by
  rw [cavityQ_def]; exact div_pos zero_lt_two (pow_pos (cavityY_pos hz hx) 2)

/-- Upper bound `cavityQ z x < 1 / (z - 1)` on the spectral domain. -/
theorem cavityQ_lt_inv_pred {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    cavityQ z x < 1 / ((z : ℝ) - 1) := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have h1 := pow_lt_pow_left₀ (sqrt_two_mul_pred_lt_cavityY hz hx) (Real.sqrt_nonneg _)
    (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt (by linarith)] at h1
  rw [cavityQ_def, div_lt_div_iff₀ (pow_pos (cavityY_pos hz hx) 2) (by linarith)]; linarith

/-- Upper bound `cavityQ z x < 1` on the spectral domain. -/
theorem cavityQ_lt_one {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    cavityQ z x < 1 := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  exact lt_trans (cavityQ_lt_inv_pred hz hx) ((div_lt_one (by linarith)).mpr (by linarith))

/-- Product bound `(z - 1) * cavityQ z x < 1` on the spectral domain. -/
theorem mul_cavityQ_lt_one {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    ((z : ℝ) - 1) * cavityQ z x < 1 := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  calc ((z : ℝ) - 1) * cavityQ z x < ((z : ℝ) - 1) * (1 / ((z : ℝ) - 1)) :=
        mul_lt_mul_of_pos_left (cavityQ_lt_inv_pred hz hx) hz_pos
    _ = 1 := mul_one_div_cancel hz_pos.ne'

/-- Positivity of `cavityH z x` on the spectral domain. -/
theorem cavityH_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < cavityH z x := by rw [cavityH_def]; exact div_pos zero_lt_one (cavityY_pos hz hx)

/-- Self-consistent cavity equation `h = 1 / (x - 2(z - 1)h)`. -/
theorem cavityH_eq_inv {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    cavityH z x = 1 / (x - 2 * ((z : ℝ) - 1) * cavityH z x) := by
  rw [cavityH_def, show x - 2 * ((z : ℝ) - 1) * (1 / cavityY z x) = cavityY z x by
    linear_combination eq_cavityY_add_div hz hx]

/-- Positivity of `cavityG z x` on the spectral domain. -/
theorem cavityG_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < cavityG z x := by
  rw [cavityG_def]; exact div_pos (cavityY_pos hz hx) (cavityY_sq_sub_two_pos hz hx)

/-- Root cavity formula `g = 1 / (x - 2zh)`. -/
theorem cavityG_eq_inv {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    cavityG z x = 1 / (x - 2 * (z : ℝ) * cavityH z x) := by
  have hy_pos := cavityY_pos hz hx; rw [cavityG_def, cavityH_def]
  have hden : x - 2 * (z : ℝ) * (1 / cavityY z x) = ((cavityY z x) ^ 2 - 2) / cavityY z x := by
    nth_rw 1 [eq_cavityY_add_div hz hx]; field_simp [hy_pos.ne']; ring
  rw [hden, one_div_div]

/-- Ratio identity `2h / q = y`. -/
theorem two_mul_cavityH_div_cavityQ {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : 2 * cavityH z x / cavityQ z x = cavityY z x := by
  rw [cavityH_def, cavityQ_def]; field_simp [(cavityY_pos hz hx).ne']

/-- Positivity of `treeLimitA z x` on the spectral domain. -/
theorem treeLimitA_pos {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    0 < treeLimitA z x := by
  rw [treeLimitA_def]
  exact div_pos (pow_pos (cavityY_pos hz hx) _)
    (Real.rpow_pos_of_pos (cavityY_sq_sub_two_pos hz hx) _)

/-- For `4 ≤ z`, `z + 1` lies strictly in the spectral domain `spectralDomainConst z < z + 1`. -/
theorem spectralDomainConst_lt_add_one {z : ℕ} (hz : 4 ≤ z) :
    spectralDomainConst z < (z : ℝ) + 1 := by
  rw [spectralDomainConst_def]; have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
  have hsqrt : Real.sqrt (2 * ((z : ℝ) - 1)) < ((z : ℝ) + 1) / 2 :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  linarith

/-- Exact value `cavityY z (z + 1) = z - 1` for `4 ≤ z`. -/
theorem cavityY_rplus {z : ℕ} (hz : 4 ≤ z) : cavityY z ((z : ℝ) + 1) = (z : ℝ) - 1 := by
  have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
  rw [cavityY_def, show ((z : ℝ) + 1) ^ 2 - 8 * ((z : ℝ) - 1) = ((z : ℝ) - 3) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]; ring

/-- Exact value `cavityQ z (z + 1) = 2 / (z - 1)^2` for `4 ≤ z`. -/
theorem cavityQ_rplus {z : ℕ} (hz : 4 ≤ z) :
    cavityQ z ((z : ℝ) + 1) = 2 / ((z : ℝ) - 1) ^ 2 := by rw [cavityQ_def, cavityY_rplus hz]

/-- Exact value `\mathcal{A}_z(z + 1) = (z - 1)^{z - 1} / (z^2 - 2z - 1)^{z/2 - 1}` for `4 ≤ z`. -/
theorem treeLimitA_rplus {z : ℕ} (hz : 4 ≤ z) :
    treeLimitA z ((z : ℝ) + 1) =
      ((z : ℝ) - 1) ^ (z - 1) / ((z : ℝ) ^ 2 - 2 * (z : ℝ) - 1) ^ ((z : ℝ) / 2 - 1) := by
  rw [treeLimitA_def, cavityY_rplus hz,
    show ((z : ℝ) - 1) ^ 2 - 2 = (z : ℝ) ^ 2 - 2 * (z : ℝ) - 1 by ring]

/-- Derivative of `cavityY z` at `x`: `y'(x) = 1 / (1 - (z - 1) q(x))`. -/
theorem hasDerivAt_cavityY {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    HasDerivAt (cavityY z) (1 / (1 - ((z : ℝ) - 1) * cavityQ z x)) x := by
  have hdisc := spectral_disc_pos hz hx; have hy_pos := cavityY_pos hz hx
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) := Real.sqrt_pos.mpr hdisc
  have hd_inner : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 8 * ((z : ℝ) - 1)) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (8 * ((z : ℝ) - 1)))
  have hd_y : HasDerivAt (cavityY z)
      ((1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)))) / 2) x := by
    convert ((hasDerivAt_id' x).fun_add (hd_inner.sqrt hdisc.ne')).div_const 2; rw [cavityY_def]
  have hD' : Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) =
      cavityY z x * (1 - ((z : ℝ) - 1) * cavityQ z x) := by
    have hD : Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) = 2 * cavityY z x - x := by
      rw [cavityY_def]; ring
    rw [hD, cavityQ_def]; nth_rw 2 [eq_cavityY_add_div hz hx]; field_simp [hy_pos.ne']; ring
  have hden_ne : 1 - ((z : ℝ) - 1) * cavityQ z x ≠ 0 := (sub_pos.mpr (mul_cavityQ_lt_one hz hx)).ne'
  have hval : (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)))) / 2 =
      1 / (1 - ((z : ℝ) - 1) * cavityQ z x) := by
    calc (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)))) / 2
        = (Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) + x) /
            (2 * Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1))) := by field_simp [hsqrt_pos.ne']
      _ = cavityY z x / Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) := by
          rw [cavityY_def]; field_simp [hsqrt_pos.ne']; ring
      _ = 1 / (1 - ((z : ℝ) - 1) * cavityQ z x) := by rw [hD']; field_simp [hy_pos.ne', hden_ne]
  exact hval ▸ hd_y

/-- Derivative of `cavityQ z` at `x`: `q'(x) = -4 / (y(x)^3 * (1 - (z - 1) q(x)))`. -/
theorem hasDerivAt_cavityQ {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    HasDerivAt (cavityQ z) (-4 / ((cavityY z x) ^ 3 * (1 - ((z : ℝ) - 1) * cavityQ z x))) x := by
  have hy_pos := cavityY_pos hz hx
  have hden_ne : 1 - ((z : ℝ) - 1) * cavityQ z x ≠ 0 := (sub_pos.mpr (mul_cavityQ_lt_one hz hx)).ne'
  convert (((hasDerivAt_cavityY hz hx).fun_pow 2).inv
      (pow_ne_zero 2 hy_pos.ne')).const_mul 2 using 1
  · ext s; simp [cavityQ_def, div_eq_mul_inv]
  · simp [Nat.cast_ofNat]; field_simp [hy_pos.ne', hden_ne]; ring

/-- Logarithmic derivative of `treeLimitA z` at `x`: `(d/dx) log \mathcal{A}_z(x) = g(x)`. -/
theorem hasDerivAt_log_treeLimitA {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    HasDerivAt (fun s ↦ Real.log (treeLimitA z s)) (cavityG z x) x := by
  have hy_pos := cavityY_pos hz hx; have hy2_pos := cavityY_sq_sub_two_pos hz hx
  have hden_ne : 1 - ((z : ℝ) - 1) * cavityQ z x ≠ 0 := (sub_pos.mpr (mul_cavityQ_lt_one hz hx)).ne'
  let F : ℝ → ℝ := fun s ↦
    ((z : ℝ) - 1) * Real.log (cavityY z s) - ((z : ℝ) / 2 - 1) * Real.log ((cavityY z s) ^ 2 - 2)
  have hev : (fun s ↦ Real.log (treeLimitA z s)) =ᶠ[nhds x] F := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun s hs ↦ ?_
    have hys := cavityY_pos hz hs; have hy2s := cavityY_sq_sub_two_pos hz hs
    simp only [F, treeLimitA_def]
    rw [Real.log_div (pow_pos hys _).ne' (Real.rpow_pos_of_pos hy2s _).ne',
      Real.log_pow, Real.log_rpow hy2s, Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
  have hd_y := hasDerivAt_cavityY hz hx
  have hd_y2 : HasDerivAt (fun s ↦ (cavityY z s) ^ 2 - 2)
      (2 * cavityY z x * (1 / (1 - ((z : ℝ) - 1) * cavityQ z x))) x := by
    simpa using (hd_y.fun_pow 2).sub_const 2
  have hd_F := ((hd_y.log hy_pos.ne').const_mul ((z : ℝ) - 1)).sub
    ((hd_y2.log hy2_pos.ne').const_mul ((z : ℝ) / 2 - 1))
  have hval : ((z : ℝ) - 1) * ((1 / (1 - ((z : ℝ) - 1) * cavityQ z x)) / cavityY z x) -
      ((z : ℝ) / 2 - 1) * ((2 * cavityY z x * (1 / (1 - ((z : ℝ) - 1) * cavityQ z x))) /
        ((cavityY z x) ^ 2 - 2)) = cavityG z x := by
    have hnum : ((z : ℝ) - 1) * (cavityY z x ^ 2 - 2) - ((z : ℝ) / 2 - 1) * (2 * cavityY z x ^ 2) =
        cavityY z x ^ 2 * (1 - ((z : ℝ) - 1) * cavityQ z x) := by
      rw [cavityQ_def]; field_simp [hy_pos.ne']; ring
    rw [cavityG_def]; field_simp [hden_ne, hy_pos.ne', hy2_pos.ne']; linear_combination hnum
  exact (hval ▸ hd_F).congr_of_eventuallyEq hev

/-- Asymptotic ratio `cavityY z s / s → 1` as `s → ∞`. -/
theorem tendsto_cavityY_div_atTop {z : ℕ} :
    Filter.Tendsto (fun s : ℝ ↦ cavityY z s / s) Filter.atTop (nhds 1) := by
  have hev : (fun s : ℝ ↦ cavityY z s / s) =ᶠ[Filter.atTop]
      fun s : ℝ ↦ (1 + Real.sqrt (1 - 8 * ((z : ℝ) - 1) / s ^ 2)) / 2 := by
    refine (Filter.eventually_gt_atTop 0).mono fun s hs ↦ ?_
    have hsqrt : Real.sqrt (s ^ 2 - 8 * ((z : ℝ) - 1)) / s =
        Real.sqrt (1 - 8 * ((z : ℝ) - 1) / s ^ 2) := by
      rw [show s ^ 2 - 8 * ((z : ℝ) - 1) = s ^ 2 * (1 - 8 * ((z : ℝ) - 1) / s ^ 2) by
          field_simp [hs.ne'],
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_div_cancel_left₀ _ hs.ne']
    simp only [cavityY_def]
    calc (s + Real.sqrt (s ^ 2 - 8 * ((z : ℝ) - 1))) / 2 / s
        = (s / s + Real.sqrt (s ^ 2 - 8 * ((z : ℝ) - 1)) / s) / 2 := by ring
      _ = (1 + Real.sqrt (1 - 8 * ((z : ℝ) - 1) / s ^ 2)) / 2 := by rw [div_self hs.ne', hsqrt]
  have hsq : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      ((Filter.eventually_ge_atTop 1).mono fun s (hs : 1 ≤ s) ↦ by dsimp; nlinarith)
      Filter.tendsto_id
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds (x := 8 * ((z : ℝ) - 1)) |>.div_atTop hsq)).sqrt
  rw [sub_zero, Real.sqrt_one] at h1
  have hlim : Filter.Tendsto (fun s : ℝ ↦ (1 + Real.sqrt (1 - 8 * ((z : ℝ) - 1) / s ^ 2)) / 2)
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).div_const 2
  exact hlim.congr' hev.symm

/-- Asymptotic ratio `\mathcal{A}_z(s) / s → 1` as `s → ∞`. -/
theorem tendsto_treeLimitA_div_atTop {z : ℕ} (hz : 3 ≤ z) :
    Filter.Tendsto (fun s : ℝ ↦ treeLimitA z s / s) Filter.atTop (nhds 1) := by
  have hy_div := tendsto_cavityY_div_atTop (z := z)
  have hy_atTop : Filter.Tendsto (cavityY z) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ((Filter.eventually_gt_atTop
      (spectralDomainConst z)).mono fun s hs ↦ ?_) (Filter.tendsto_id.atTop_div_const zero_lt_two)
    dsimp; rw [cavityY_def]; linarith [Real.sqrt_nonneg (s ^ 2 - 8 * ((z : ℝ) - 1))]
  have hsq_y : Filter.Tendsto (fun s : ℝ ↦ (cavityY z s) ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop
      ((hy_atTop.eventually (Filter.eventually_ge_atTop 1)).mono fun s hs ↦ ?_) hy_atTop
    dsimp at hs ⊢; nlinarith
  have hbase : Filter.Tendsto (fun s : ℝ ↦ (cavityY z s) ^ 2 / ((cavityY z s) ^ 2 - 2))
      Filter.atTop (nhds 1) := by
    have hev : (fun s : ℝ ↦ (1 - 2 / (cavityY z s) ^ 2)⁻¹) =ᶠ[Filter.atTop]
        fun s : ℝ ↦ (cavityY z s) ^ 2 / ((cavityY z s) ^ 2 - 2) :=
      (Filter.eventually_gt_atTop (spectralDomainConst z)).mono fun s hs ↦ by
        field_simp [(cavityY_pos hz hs).ne', (cavityY_sq_sub_two_pos hz hs).ne']
    have hdiv1 : Filter.Tendsto (fun s : ℝ ↦ (1 - 2 / (cavityY z s) ^ 2)⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop hsq_y)).inv₀ (by norm_num)
    exact hdiv1.congr' hev
  have hc : ContinuousAt (fun u : ℝ ↦ u ^ ((z : ℝ) / 2 - 1)) 1 :=
    ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)
  have hrpow : Filter.Tendsto
      (fun s : ℝ ↦ ((cavityY z s) ^ 2 / ((cavityY z s) ^ 2 - 2)) ^ ((z : ℝ) / 2 - 1))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.one_rpow] using hc.tendsto.comp hbase
  have hev_eq : (fun s : ℝ ↦ (cavityY z s / s) *
        ((cavityY z s) ^ 2 / ((cavityY z s) ^ 2 - 2)) ^ ((z : ℝ) / 2 - 1)) =ᶠ[Filter.atTop]
      fun s : ℝ ↦ treeLimitA z s / s := by
    refine ((Filter.eventually_gt_atTop (spectralDomainConst z)).and
      (Filter.eventually_gt_atTop 0)).mono fun s ⟨hs, hs0⟩ ↦ ?_
    have hy := cavityY_pos hz hs; have hy2 := cavityY_sq_sub_two_pos hz hs
    have hpow_rpow : (cavityY z s) ^ (z - 2) = ((cavityY z s) ^ 2) ^ ((z : ℝ) / 2 - 1) := by
      rw [← Real.rpow_natCast (cavityY z s) (z - 2), ← Real.rpow_natCast (cavityY z s) 2,
        ← Real.rpow_mul hy.le, Nat.cast_sub (by omega : 2 ≤ z)]; congr 1; norm_num; ring
    have hpow : (cavityY z s) ^ (z - 1) = cavityY z s * (cavityY z s) ^ (z - 2) := by
      rw [show z - 1 = (z - 2) + 1 by omega]; ring
    simp only [treeLimitA_def]
    rw [Real.div_rpow (sq_nonneg _) hy2.le, ← hpow_rpow, hpow]; field_simp [hs0.ne', hy.ne']
  have hprod : Filter.Tendsto (fun s : ℝ ↦ (cavityY z s / s) *
        ((cavityY z s) ^ 2 / ((cavityY z s) ^ 2 - 2)) ^ ((z : ℝ) / 2 - 1))
      Filter.atTop (nhds (1 * 1)) := hy_div.mul hrpow
  rw [one_mul] at hprod; exact hprod.congr' hev_eq

end CavityParameters

/-! ### 3. Positivity and Cavity Lower Bound for `M_G(x)` -/

section MatchingPositive

private lemma spectralDomain_div_sqrt_two {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : 2 * Real.sqrt ((z : ℝ) - 1) < x / Real.sqrt 2 := by
  have hs_pos : 0 < Real.sqrt 2 := by positivity
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  rw [lt_div_iff₀ hs_pos, show 2 * Real.sqrt ((z : ℝ) - 1) * Real.sqrt 2 =
      2 * (Real.sqrt ((z : ℝ) - 1) * Real.sqrt 2) by ring,
    ← Real.sqrt_mul (by linarith), mul_comm ((z : ℝ) - 1) 2]
  exact hx

/-- Positivity of `M_G(x)` on the spectral domain `x > 2√(2(z - 1))` for every graph `G` with
`G.maxDegree ≤ z` (`3 ≤ z`). -/
theorem modMatchingPoly_pos_of_maxDegree_le {V : Type*} [Fintype V] {z : ℕ} (hz : 3 ≤ z)
    {x : ℝ} (hx : spectralDomainConst z < x) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ z) : 0 < modMatchingPoly G x := by
  classical
  have hpos := (heilmannLieb_pos_and_div_ge (Fintype.card V) G rfl (by omega : 2 ≤ z) hΔ
    (spectralDomain_div_sqrt_two hz hx)).1
  rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly]
  exact mul_pos (pow_pos (by positivity) _) hpos

/-- Cavity lower bound `cavityY z x ≤ M_G(x) / M_{G - v}(x)` whenever `3 ≤ z`,
`spectralDomainConst z < x`, `G.maxDegree ≤ z`, and `G.degree v ≤ z - 1`. -/
theorem cavityY_le_modMatchingPoly_div_induce {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ z) {v : V} (hd : G.degree v ≤ z - 1) :
    cavityY z x ≤ modMatchingPoly G x / modMatchingPoly (G.induce {w : V | w ≠ v}) x := by
  have hs_pos : 0 < Real.sqrt 2 := by positivity
  have hs0 : Real.sqrt 2 ≠ 0 := hs_pos.ne'
  have hdiv := (heilmannLieb_pos_and_div_ge (Fintype.card V) G rfl
    (by omega : 2 ≤ z) hΔ (spectralDomain_div_sqrt_two hz hx)).2 v hd
  have hsqrt_id : Real.sqrt 2 * Real.sqrt ((x / Real.sqrt 2) ^ 2 - 4 * ((z : ℝ) - 1)) =
      Real.sqrt (x ^ 2 - 8 * ((z : ℝ) - 1)) := by
    rw [← Real.sqrt_mul (by norm_num), mul_sub, div_pow, Real.sq_sqrt (by norm_num)]; congr 1; ring
  have hy_eq : cavityY z x = Real.sqrt 2 * ((x / Real.sqrt 2 +
      Real.sqrt ((x / Real.sqrt 2) ^ 2 - 4 * ((z : ℝ) - 1))) / 2) := by
    rw [cavityY_def, ← hsqrt_id]; nth_rw 1 [(mul_div_cancel₀ x hs0).symm]; ring
  have hratio_eq : modMatchingPoly G x / modMatchingPoly (G.induce {w : V | w ≠ v}) x =
      Real.sqrt 2 * (G.matchingPoly.eval (x / Real.sqrt 2) /
        (G.induce {w : V | w ≠ v}).matchingPoly.eval (x / Real.sqrt 2)) := by
    rw [modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly,
      modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly, card_subtype_ne v,
      show Real.sqrt 2 ^ Fintype.card V = Real.sqrt 2 * Real.sqrt 2 ^ (Fintype.card V - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)]]; field_simp [hs0]
  rw [hy_eq, hratio_eq]; exact mul_le_mul_of_nonneg_left hdiv hs_pos.le

end MatchingPositive

/-! ### 4. Spectral and Cavity Witnesses on `K_3` (`Fin 3`) -/

section Witnesses

/-- Witness for the Heilmann–Lieb spectral bound on `K_3`: `√3` is a root of `μ(K_3, X)` and
satisfies `|√3| ≤ 2 * √(Δ(K_3) - 1) = 2`. -/
theorem abs_le_two_sqrt_top_fin_three :
    |(Real.sqrt 3)| ≤ 2 * Real.sqrt (((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) - 1) := by
  refine abs_le_two_sqrt_of_isRoot_matchingPoly (by simp) ?_
  rw [Polynomial.IsRoot.def, matchingPoly_top_fin_three]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  rw [show (Real.sqrt 3) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
  ring

private lemma spectralDomainConst_three_lt_five : spectralDomainConst 3 < 5 := by
  rw [spectralDomainConst_def, show (2 : ℝ) * (((3 : ℕ) : ℝ) - 1) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Positivity witness on `K_3` at `z = 3, x = 5 > 4 = spectralDomainConst 3`. -/
theorem modMatchingPoly_pos_top_fin_three :
    0 < modMatchingPoly (⊤ : SimpleGraph (Fin 3)) 5 :=
  modMatchingPoly_pos_of_maxDegree_le le_rfl spectralDomainConst_three_lt_five (by simp)

/-- Cavity lower bound witness on `K_3` at `z = 3, x = 5, v = 0`:
`4 = cavityY 3 5 ≤ M_{K_3}(5) / M_{K_3 - 0}(5)`. -/
theorem cavityY_le_modMatchingPoly_div_induce_top_fin_three :
    cavityY 3 5 ≤ modMatchingPoly (⊤ : SimpleGraph (Fin 3)) 5 /
      modMatchingPoly ((⊤ : SimpleGraph (Fin 3)).induce {w : Fin 3 | w ≠ 0}) 5 :=
  cavityY_le_modMatchingPoly_div_induce le_rfl spectralDomainConst_three_lt_five (by simp) (by simp)

end Witnesses

end Papers.arxiv_2610_05722
