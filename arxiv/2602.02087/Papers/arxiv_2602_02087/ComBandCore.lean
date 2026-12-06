module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02087.MultiScaleRegret
public import Papers.arxiv_2602_02087.SpectralVariance

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions and Estimator Properties for `Lazy-ComBand` and `Swap-ComBand`

This module formalizes action-space cardinality bounds, the `Lazy-ComBand` interval learner
(`alg:lazy_comband`), the `Swap-ComBand` parameterizations, and the unbiasedness, boundedness,
and second-moment variance properties (`comband: properties`) of Kontogiannis, Pollatos,
Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in Combinatorial Bandits*
(`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.card_le_pow_of_isCombActionSet_nonzero`,
  `Papers.arxiv_2602_02087.card_le_pow_of_isCombActionSet_two_le`,
  `Papers.arxiv_2602_02087.card_le_pow_add_one_of_isCombActionSet`: action-space cardinality
  bounds $|\mathcal{A}| \le d^m$ (for nonzero actions or $m \ge 2, d \ge 2$) and $|\mathcal{A}|
  \le d^m + 1$ in general.
- `Papers.arxiv_2602_02087.lazyComBandGamma`, `Papers.arxiv_2602_02087.lazyComBandEta`,
  `Papers.arxiv_2602_02087.lazyComBandTildePMF`,
  `Papers.arxiv_2602_02087.lazyComBandPolicy`,
  `Papers.arxiv_2602_02087.swapComBandScaleAlg`,
  `Papers.arxiv_2602_02087.swapComBandLearner`: `Lazy-ComBand` exponential-weights policy
  and `Swap-ComBand` multi-scale learner over general combinatorial action sets ($\|M\|_1 \le m$).
- `Papers.arxiv_2602_02087.lazyComBand_aggEstReward_unbiased`,
  `Papers.arxiv_2602_02087.lazyComBand_aggEstReward_abs_le`,
  `Papers.arxiv_2602_02087.lazyComBand_aggEstReward_sq_dotProduct_le`,
  `Papers.arxiv_2602_02087.lazyComBand_aggEstReward_variance_le`: unbiasedness, boundedness,
  and variance bounds for `Lazy-ComBand` (`comband: properties`).

## Source correspondence

- `6-Applications.tex:20–23` & `appendix.tex:727–742`:
  `lazyComBandGamma`, `lazyComBandEta`, `lazyComBandTildePMF`, `lazyComBandPolicy`,
  `swapComBandScaleAlg`, `swapComBandLearner`.
- `appendix.tex:748–867`:
  `lazyComBand_aggEstReward_unbiased`, `lazyComBand_aggEstReward_abs_le`,
  `lazyComBand_aggEstReward_sq_dotProduct_le`, `lazyComBand_aggEstReward_variance_le`.

## Formalization Notes

None in this module (note `appendix.tex:749, 816` vary the scale index range, whereas the
properties hold for all `k : Fin K`, and `appendix.tex:754` vs `818` relates the quadratic-form
variance bound via `dotProduct_sq_le_mul_dotProduct_sq_coords`).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-! ### 1. Combinatorial Action-Space Cardinality Bounds -/

private noncomputable def actionSupport {d : ℕ} (M : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ M i = 1

private theorem mem_actionSupport_iff {d : ℕ} {M : Fin d → ℝ} {i : Fin d} :
    i ∈ actionSupport M ↔ M i = 1 := by
  simp [actionSupport]

private theorem actionSupport_injOn {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) :
    Set.InjOn actionSupport (A : Set (Fin d → ℝ)) := by
  intro M₁ hM₁ M₂ hM₂ heq
  ext i
  have h1 : M₁ i = 1 ↔ M₂ i = 1 := by
    rw [← mem_actionSupport_iff, heq, mem_actionSupport_iff]
  rcases isBinaryVector_iff.mp (hA.isBinary hM₁) i with h₁ | h₁ <;>
    rcases isBinaryVector_iff.mp (hA.isBinary hM₂) i with h₂ | h₂
  · rw [h₁, h₂]
  · exact False.elim (by linarith [h1.mpr h₂])
  · exact False.elim (by linarith [h1.mp h₁])
  · rw [h₁, h₂]

private theorem actionSupport_card_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) :
    (actionSupport M).card ≤ m := by
  have hsum : ((actionSupport M).card : ℝ) = ∑ i : Fin d, M i := by
    calc
      ((actionSupport M).card : ℝ) = ∑ _i ∈ actionSupport M, (1 : ℝ) := by simp
      _ = ∑ i ∈ actionSupport M, M i :=
          Finset.sum_congr rfl fun i hi ↦ (mem_actionSupport_iff.mp hi).symm
      _ = ∑ i : Fin d, M i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
          rcases isBinaryVector_iff.mp (hA.isBinary hM) i with h0 | h1
          · exact h0
          · exact False.elim (hi (mem_actionSupport_iff.mpr h1))
  exact_mod_cast (hsum ▸ hA.sum_le hM)

private theorem actionSupport_nonempty_of_ne_zero {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) (hne : M ≠ 0) :
    (actionSupport M).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hne
  ext i
  rcases isBinaryVector_iff.mp (hA.isBinary hM) i with h0 | h1
  · exact h0
  · have hi : i ∈ actionSupport M := mem_actionSupport_iff.mpr h1
    rw [h] at hi
    exact False.elim (Finset.notMem_empty i hi)

/-- Every combinatorial action set paired with a spanning exploration distribution has size
parameter `1 ≤ m`. -/
theorem IsCombActionSet.one_le_of_spanning {d m : ℕ} {A : Finset (Fin d → ℝ)} {μ : PMF A}
    (hA : IsCombActionSet m A) (hμ : IsSpanningExplorationDist A μ) : 1 ≤ m := by
  obtain ⟨M, hMA, hMne⟩ := (isSpanningExplorationDist_iff.mp hμ).1
  obtain ⟨i, hi⟩ := actionSupport_nonempty_of_ne_zero hA hMA hMne
  have h1 : 1 ≤ (actionSupport M).card := Finset.card_pos.mpr ⟨i, hi⟩
  exact h1.trans (actionSupport_card_le hA hMA)

private noncomputable def padFinTuple {d : ℕ} (m : ℕ) (hd : 1 ≤ d)
    (S : Finset (Fin d)) : Fin m → Fin d :=
  if hS : S.Nonempty then
    let e := S.equivFin.symm
    fun j ↦ if hj : j.1 < S.card then (e ⟨j.1, hj⟩).1 else hS.choose
  else
    fun _ ↦ ⟨0, hd⟩

private theorem image_padFinTuple_eq {d m : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin d)} (hS : S.Nonempty) (hcard : S.card ≤ m) :
    Finset.univ.image (padFinTuple m hd S) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, padFinTuple, hS, ↓reduceDIte]
  constructor
  · rintro ⟨j, rfl⟩
    split_ifs with hj
    · exact (S.equivFin.symm ⟨j.1, hj⟩).2
    · exact hS.choose_spec
  · intro hx
    let k : Fin S.card := S.equivFin ⟨x, hx⟩
    refine ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩, ?_⟩
    simp only [k.2, ↓reduceDIte]
    exact congr_arg Subtype.val (S.equivFin.symm_apply_apply ⟨x, hx⟩)

/-- For nonzero binary actions of size at most `m ≥ 1`, $|\mathcal{A}| \le d^m$. -/
theorem card_le_pow_of_isCombActionSet_nonzero {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hm : 1 ≤ m) (hnonzero : ∀ M ∈ A, M ≠ 0) :
    A.card ≤ d ^ m := by
  have hd : 1 ≤ d := hm.trans hA.le_dim
  have hle : A.card ≤ (Finset.univ : Finset (Fin m → Fin d)).card := by
    refine Finset.card_le_card_of_injOn (fun M ↦ padFinTuple m hd (actionSupport M))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro M₁ hM₁ M₂ hM₂ heq
    dsimp only at heq
    have hS₁ := actionSupport_nonempty_of_ne_zero hA hM₁ (hnonzero M₁ hM₁)
    have hS₂ := actionSupport_nonempty_of_ne_zero hA hM₂ (hnonzero M₂ hM₂)
    have him₁ := image_padFinTuple_eq hd hS₁ (actionSupport_card_le hA hM₁)
    have him₂ := image_padFinTuple_eq hd hS₂ (actionSupport_card_le hA hM₂)
    have hsup : actionSupport M₁ = actionSupport M₂ := by
      rw [← him₁, ← him₂, heq]
    exact actionSupport_injOn hA hM₁ hM₂ hsup
  simpa [Fintype.card_fun] using hle

/-- Whenever `2 ≤ m` and `2 ≤ d`, $|\mathcal{A}| \le d^m$ holds for every combinatorial action
set (including sets containing the zero vector). -/
theorem card_le_pow_of_isCombActionSet_two_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    A.card ≤ d ^ m := by
  classical
  have hd1 : 1 ≤ d := by omega
  let a₀ : Fin d := ⟨0, by omega⟩
  let a₁ : Fin d := ⟨1, by omega⟩
  let f₀ : Fin m → Fin d := fun j ↦ if j.1 = 0 then a₀ else a₁
  let f₁ : Fin m → Fin d := fun j ↦ if j.1 = 0 then a₁ else a₀
  have him_f₀ : Finset.univ.image f₀ = {a₀, a₁} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f₀]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; split_ifs <;> simp,
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨⟨0, by omega⟩, by simp⟩)
        (fun hx ↦ hx ▸ ⟨⟨1, hm⟩, by simp⟩)⟩
  have him_f₁ : Finset.univ.image f₁ = {a₀, a₁} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f₁]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; split_ifs <;> simp,
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨⟨1, hm⟩, by simp⟩)
        (fun hx ↦ hx ▸ ⟨⟨0, by omega⟩, by simp⟩)⟩
  let encS : Finset (Fin d) → (Fin m → Fin d) := fun S ↦
    if S = ∅ then f₀ else if S = {a₀, a₁} then f₁ else padFinTuple m hd1 S
  have him_enc : ∀ S : Finset (Fin d), S ≠ ∅ → S.card ≤ m →
      Finset.univ.image (encS S) = S := by
    intro S hne hcard
    dsimp only [encS]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    split_ifs with hpair
    · rw [him_f₁, hpair]
    · exact image_padFinTuple_eq hd1 (Finset.nonempty_iff_ne_empty.mpr hne) hcard
  have hle : A.card ≤ (Finset.univ : Finset (Fin m → Fin d)).card := by
    refine Finset.card_le_card_of_injOn (fun M ↦ encS (actionSupport M))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro M₁ hM₁ M₂ hM₂ heq
    dsimp only at heq
    have hsup : actionSupport M₁ = actionSupport M₂ := by
      by_cases h1 : actionSupport M₁ = ∅ <;> by_cases h2 : actionSupport M₂ = ∅
      · exact h1.trans h2.symm
      · exfalso
        have him1 : Finset.univ.image (encS (actionSupport M₁)) = {a₀, a₁} := by
          simp [encS, h1, him_f₀]
        have him2 := him_enc (actionSupport M₂) h2 (actionSupport_card_le hA hM₂)
        have hpair : actionSupport M₂ = {a₀, a₁} := by rw [← him2, ← heq, him1]
        have heq' : f₀ = f₁ := by simpa [encS, h1, h2, hpair] using heq
        have hval := congr_fun heq' ⟨0, by omega⟩
        simp [f₀, f₁, a₀, a₁] at hval
      · exfalso
        have him2 : Finset.univ.image (encS (actionSupport M₂)) = {a₀, a₁} := by
          simp [encS, h2, him_f₀]
        have him1 := him_enc (actionSupport M₁) h1 (actionSupport_card_le hA hM₁)
        have hpair : actionSupport M₁ = {a₀, a₁} := by rw [← him1, heq, him2]
        have heq' : f₁ = f₀ := by simpa [encS, h1, h2, hpair] using heq
        have hval := congr_fun heq' ⟨0, by omega⟩
        simp [f₀, f₁, a₀, a₁] at hval
      · have him1 := him_enc (actionSupport M₁) h1 (actionSupport_card_le hA hM₁)
        have him2 := him_enc (actionSupport M₂) h2 (actionSupport_card_le hA hM₂)
        rw [← him1, ← him2, heq]
    exact actionSupport_injOn hA hM₁ hM₂ hsup
  simpa [Fintype.card_fun] using hle

/-- Unconditional action-space cardinality bound $|\mathcal{A}| \le d^m + 1$ for any
combinatorial action set with $m \ge 1$. -/
theorem card_le_pow_add_one_of_isCombActionSet {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hm : 1 ≤ m) :
    A.card ≤ d ^ m + 1 := by
  classical
  let A₀ := A.erase 0
  have hle : A.card ≤ A₀.card + 1 := by
    by_cases h0 : (0 : Fin d → ℝ) ∈ A
    · rw [← Finset.insert_erase h0, Finset.card_insert_of_notMem (Finset.notMem_erase 0 A)]
    · dsimp only [A₀]; rw [Finset.erase_eq_of_notMem h0]; omega
  by_cases hne : A₀.Nonempty
  · have hA₀ : IsCombActionSet m A₀ :=
      isCombActionSet_iff.mpr ⟨hne, hA.le_dim, fun M hM ↦
        ⟨hA.isBinary (Finset.mem_of_mem_erase hM), hA.sum_le (Finset.mem_of_mem_erase hM)⟩⟩
    have hnz : ∀ M ∈ A₀, M ≠ 0 := fun _ hM ↦ (Finset.mem_erase.mp hM).1
    exact hle.trans (Nat.add_le_add_right (card_le_pow_of_isCombActionSet_nonzero hA₀ hm hnz) 1)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : A₀.card = 0 := by simp [hne]
    omega

/-! ### 2. `Lazy-ComBand` Algorithm (`alg:lazy_comband`) and `Swap-ComBand` Parameters -/

/-- Exploration parameter $\gamma = H^{-1/3}$ of `Lazy-ComBand`. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBandGamma (H : ℕ) : ℝ :=
  1 / (H : ℝ) ^ ((1 : ℝ) / 3)

theorem lazyComBandGamma_def (H : ℕ) :
    lazyComBandGamma H = 1 / (H : ℝ) ^ ((1 : ℝ) / 3) := by rfl

/-- `lazyComBandGamma H` is strictly positive for $H \ge 1$. -/
theorem lazyComBandGamma_pos {H : ℕ} (hH : 1 ≤ H) : 0 < lazyComBandGamma H := by
  rw [lazyComBandGamma_def]
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  positivity

/-- `lazyComBandGamma H` is nonnegative for all $H$. -/
theorem lazyComBandGamma_nonneg (H : ℕ) : 0 ≤ lazyComBandGamma H := by
  rw [lazyComBandGamma_def]
  positivity

/-- `lazyComBandGamma H ≤ 1` for $H \ge 1$. -/
theorem lazyComBandGamma_le_one {H : ℕ} (hH : 1 ≤ H) : lazyComBandGamma H ≤ 1 := by
  rw [lazyComBandGamma_def]
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  exact div_le_one_of_le₀ (Real.one_le_rpow hH1 (by norm_num)) (by positivity)

/-- Learning rate $\eta = \lambda_{\min} / (H^{k + 2/3} m)$ of `Lazy-ComBand` at 0-indexed scale
$k$ (representing 1-indexed scale $k + 1$, so $(k + 1) - 1/3 = k + 2/3$). -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBandEta (H k m : ℕ) (lamMin : ℝ) : ℝ :=
  lamMin / ((H : ℝ) ^ k * (H : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ))

theorem lazyComBandEta_def (H k m : ℕ) (lamMin : ℝ) :
    lazyComBandEta H k m lamMin =
      lamMin / ((H : ℝ) ^ k * (H : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ)) := by rfl

/-- Exact match with the paper expression $\lambda_{\min} / (H^{(k+1) - 1/3} m)$ for $H \ge 1$.
-/
theorem lazyComBandEta_eq_paper {H k m : ℕ} (hH : 1 ≤ H) (lamMin : ℝ) :
    lazyComBandEta H k m lamMin =
      lamMin / ((H : ℝ) ^ (((k + 1 : ℕ) : ℝ) - (1 : ℝ) / 3) * (m : ℝ)) := by
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [lazyComBandEta_def, ← Real.rpow_natCast (H : ℝ) k, ← Real.rpow_add hHp]
  congr 3; push_cast; ring

/-- `lazyComBandEta` is strictly positive when $H \ge 1$, $m \ge 1$, and $\lambda_{\min} > 0$. -/
theorem lazyComBandEta_pos {H k m : ℕ} (hH : 1 ≤ H) (hm : 1 ≤ m) {lamMin : ℝ}
    (hlam : 0 < lamMin) : 0 < lazyComBandEta H k m lamMin := by
  rw [lazyComBandEta_def]
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  positivity

/-- Step-size admissibility for Online Mirror Descent: $\eta H^k m / (\gamma \lambda_{\min}) =
\gamma \le 1$. -/
theorem lazyComBandEta_mul_bound_le_one {H k m : ℕ} (hH : 1 ≤ H) (hm : 1 ≤ m) {lamMin : ℝ}
    (hlam : 0 < lamMin) :
    lazyComBandEta H k m lamMin *
        ((H : ℝ) ^ k * (m : ℝ) / (lazyComBandGamma H * lamMin)) ≤ 1 := by
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hH13 : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hHp _
  have hH23 : (0 : ℝ) < (H : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hHp _
  have hHk : (0 : ℝ) < (H : ℝ) ^ k := pow_pos hHp k
  have hpow : (H : ℝ) ^ ((1 : ℝ) / 3) / (H : ℝ) ^ ((2 : ℝ) / 3) = lazyComBandGamma H := by
    rw [lazyComBandGamma_def, eq_div_iff hH13.ne', div_mul_eq_mul_div,
      div_eq_one_iff_eq hH23.ne', ← Real.rpow_add hHp]
    congr 1; norm_num
  calc
    lazyComBandEta H k m lamMin * ((H : ℝ) ^ k * (m : ℝ) / (lazyComBandGamma H * lamMin))
      = (H : ℝ) ^ ((1 : ℝ) / 3) / (H : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [lazyComBandEta_def, lazyComBandGamma_def]
        field_simp [hHp.ne', hmp.ne', hlam.ne', hH13.ne', hH23.ne', hHk.ne']
    _ = lazyComBandGamma H := hpow
    _ ≤ 1 := lazyComBandGamma_le_one hH

private noncomputable def lazyComBandScore {d h : ℕ} {A : Finset (Fin d → ℝ)} (η : ℝ)
    (prev : Fin h → Fin d → ℝ) (M : A) : ℝ :=
  Real.exp (η * ∑ s : Fin h, dotProduct (prev s) M.1)

private noncomputable def lazyComBandWeights {d h : ℕ} {A : Finset (Fin d → ℝ)}
    (η : ℝ) (prev : Fin h → Fin d → ℝ) (M : A) : ℝ :=
  lazyComBandScore η prev M / ∑ M' : A, lazyComBandScore η prev M'

private theorem isProbDist_lazyComBandTilde {d h : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (η : ℝ) (prev : Fin h → Fin d → ℝ) :
    ProbabilityTheory.IsProbDist (lazyComBandWeights (A := A) η prev) := by
  have : Nonempty A := hA.to_subtype
  have hZpos : 0 < ∑ M' : A, lazyComBandScore η prev M' :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun M ↦ div_nonneg (Real.exp_pos _).le hZpos.le, ?_⟩
  simp only [lazyComBandWeights, ← Finset.sum_div]
  exact div_self hZpos.ne'

/-- Exponential-weights distribution $\widetilde{p}_{k,l,h}$ of `Lazy-ComBand` after observing
previous meta-day reward estimates `prev : Fin h → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBandTildePMF {d h : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (η : ℝ) (prev : Fin h → Fin d → ℝ) : PMF A :=
  (isProbDist_lazyComBandTilde hA η prev).toPMF

@[simp]
theorem toReal_lazyComBandTildePMF_apply {d h : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (η : ℝ) (prev : Fin h → Fin d → ℝ) (M : A) :
    (lazyComBandTildePMF hA η prev M).toReal =
      Real.exp (η * ∑ s : Fin h, dotProduct (prev s) M.1) /
        ∑ M' : A, Real.exp (η * ∑ s : Fin h, dotProduct (prev s) M'.1) := by
  rw [lazyComBandTildePMF, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  rfl

/-- At the initial meta-day $h = 0$, `lazyComBandTildePMF` is uniform over $A$. -/
theorem toReal_lazyComBandTildePMF_zero {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (η : ℝ) (prev : Fin 0 → Fin d → ℝ) (M : A) :
    (lazyComBandTildePMF hA η prev M).toReal = (A.card : ℝ)⁻¹ := by
  rw [toReal_lazyComBandTildePMF_apply]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, one_div]

/-- Multiplicative-weights update recurrence of `lazyComBandTildePMF` from meta-day $h$ to
meta-day $h + 1$. -/
theorem toReal_lazyComBandTildePMF_succ {d h : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (η : ℝ) (prev : Fin (h + 1) → Fin d → ℝ) (M : A) :
    (lazyComBandTildePMF hA η prev M).toReal =
      ((lazyComBandTildePMF hA η (Fin.init prev) M).toReal *
          Real.exp (η * dotProduct (prev (Fin.last h)) M.1)) /
        ∑ M' : A,
          (lazyComBandTildePMF hA η (Fin.init prev) M').toReal *
            Real.exp (η * dotProduct (prev (Fin.last h)) M'.1) := by
  have : Nonempty A := hA.to_subtype
  let Z : ℝ := ∑ M' : A, Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M'.1)
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsplit : ∀ M' : A,
      Real.exp (η * ∑ s : Fin (h + 1), dotProduct (prev s) M'.1) =
        Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M'.1) *
          Real.exp (η * dotProduct (prev (Fin.last h)) M'.1) := fun M' ↦ by
    rw [Fin.sum_univ_castSucc, mul_add, Real.exp_add]; rfl
  rw [toReal_lazyComBandTildePMF_apply]
  simp_rw [hsplit, toReal_lazyComBandTildePMF_apply]
  change (Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M.1) *
        Real.exp (η * dotProduct (prev (Fin.last h)) M.1)) / _ =
    ((Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M.1) / Z) *
        Real.exp (η * dotProduct (prev (Fin.last h)) M.1)) /
      ∑ M' : A, ((Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M'.1) / Z) *
        Real.exp (η * dotProduct (prev (Fin.last h)) M'.1))
  have hden :
      ∑ M' : A, ((Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M'.1) / Z) *
          Real.exp (η * dotProduct (prev (Fin.last h)) M'.1)) =
        (∑ M' : A, Real.exp (η * ∑ s : Fin h, dotProduct (Fin.init prev s) M'.1) *
          Real.exp (η * dotProduct (prev (Fin.last h)) M'.1)) / Z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun M' _ ↦ by ring
  rw [div_mul_eq_mul_div, hden, div_div_div_cancel_right₀ hZpos.ne']

/-- `Lazy-ComBand` interval policy (`alg:lazy_comband`): mixes the exponential-weights
distribution `lazyComBandTildePMF` with the exploration distribution $\mu$ using weight $\gamma$.
-/
@[nolint defsWithUnderscore]
noncomputable def lazyComBandPolicy {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) :
    LazyIntervalPolicy A H :=
  fun _ prev ↦ mixPMF hγ0 hγ1 (lazyComBandTildePMF hA η prev) μ

theorem lazyComBandPolicy_def {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) :
    lazyComBandPolicy (H := H) hA μ hγ0 hγ1 η =
      fun _ prev ↦ mixPMF hγ0 hγ1 (lazyComBandTildePMF hA η prev) μ := by rfl

@[simp]
theorem lazyComBandPolicy_apply {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) :
    lazyComBandPolicy hA μ hγ0 hγ1 η h prev =
      mixPMF hγ0 hγ1 (lazyComBandTildePMF hA η prev) μ := by rfl

/-- Every `lazyComBandPolicy` distribution dominates $\gamma \mu$ pointwise. -/
theorem mul_le_toReal_lazyComBandPolicy {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A) :
    γ * (μ M).toReal ≤ (lazyComBandPolicy hA μ hγ0 hγ1 η h prev M).toReal := by
  rw [lazyComBandPolicy_apply]
  exact mul_le_toReal_mixPMF_apply hγ0 hγ1 (lazyComBandTildePMF hA η prev) μ M

/-- Scale-learner family deploying `Lazy-ComBand` at every scale $k$ and restart interval $l$. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBandScaleAlg {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hH : 1 ≤ H) (m : ℕ) (μ : PMF A) (lamMin : ℝ) :
    Fin K → ℕ → LazyIntervalPolicy A H :=
  fun k _ ↦
    lazyComBandPolicy hA μ (lazyComBandGamma_nonneg H) (lazyComBandGamma_le_one hH)
      (lazyComBandEta H k.1 m lamMin)

theorem swapComBandScaleAlg_def {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hH : 1 ≤ H) (m : ℕ) (μ : PMF A) (lamMin : ℝ) :
    swapComBandScaleAlg (K := K) hA hH m μ lamMin =
      fun k _ ↦
        lazyComBandPolicy hA μ (lazyComBandGamma_nonneg H) (lazyComBandGamma_le_one hH)
          (lazyComBandEta H k.1 m lamMin) := by rfl

@[simp]
theorem swapComBandScaleAlg_apply {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hH : 1 ≤ H) (m : ℕ) (μ : PMF A) (lamMin : ℝ)
    (k : Fin K) (l : ℕ) :
    swapComBandScaleAlg (K := K) hA hH m μ lamMin k l =
      lazyComBandPolicy hA μ (lazyComBandGamma_nonneg H) (lazyComBandGamma_le_one hH)
        (lazyComBandEta H k.1 m lamMin) := by rfl

/-- The `Swap-ComBand` bandit learner over horizon $T$. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBandLearner {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H) (m : ℕ) (μ : PMF A) (lamMin : ℝ) :
    BanditLearner A T :=
  multiScaleMasterLearner T K H hK hH (swapComBandScaleAlg hA hH m μ lamMin)

theorem swapComBandLearner_def {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H) (m : ℕ) (μ : PMF A) (lamMin : ℝ) :
    swapComBandLearner (T := T) hA hK hH m μ lamMin =
      multiScaleMasterLearner T K H hK hH (swapComBandScaleAlg hA hH m μ lamMin) := by rfl

/-- Per-interval external-regret factor $g(m, d, \lambda_{\min}) = m d + m^2 \log d /
\lambda_{\min} + 2$ from Theorem G.4 (`thm:comband_no_regret_`). -/
@[nolint defsWithUnderscore]
noncomputable def swapComBand_g (m d : ℕ) (lamMin : ℝ) : ℝ :=
  (m : ℝ) * (d : ℝ) + (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin + 2

theorem swapComBand_g_def (m d : ℕ) (lamMin : ℝ) :
    swapComBand_g m d lamMin =
      (m : ℝ) * (d : ℝ) + (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin + 2 := by rfl

/-- Coarser factor $m^2 d + m^2 \log d / \lambda_{\min} + 2 m$ from Theorem G.5
(`thm: swap_lazy_comband`). -/
@[nolint defsWithUnderscore]
noncomputable def swapComBand_gPaper (m d : ℕ) (lamMin : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * (d : ℝ) + (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin + 2 * (m : ℝ)

theorem swapComBand_gPaper_def (m d : ℕ) (lamMin : ℝ) :
    swapComBand_gPaper m d lamMin =
      (m : ℝ) ^ 2 * (d : ℝ) + (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin + 2 * (m : ℝ) := by rfl

theorem swapComBand_g_le_gPaper {m d : ℕ} (hm : 1 ≤ m) (lamMin : ℝ) :
    swapComBand_g m d lamMin ≤ swapComBand_gPaper m d lamMin := by
  rw [swapComBand_g_def, swapComBand_gPaper_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmd : (m : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ 2 * (d : ℝ) :=
    mul_le_mul_of_nonneg_right hm2 (Nat.cast_nonneg d)
  linarith

theorem four_le_swapComBand_g {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) {lamMin : ℝ}
    (hlam : 0 < lamMin) : 4 ≤ swapComBand_g m d lamMin := by
  rw [swapComBand_g_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hterm : 0 ≤ (m : ℝ) ^ 2 * Real.log (d : ℝ) / lamMin := by positivity
  nlinarith

/-- Meta-day base parameter $H = \max(2, \lfloor \lfloor \log T \rfloor^3 g^3 \rfloor)$ of
`Swap-ComBand`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBandH (T m d : ℕ) (lamMin : ℝ) : ℕ :=
  max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * (swapComBand_g m d lamMin) ^ 3))

theorem swapComBandH_def (T m d : ℕ) (lamMin : ℝ) :
    swapComBandH T m d lamMin =
      max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 *
        (swapComBand_g m d lamMin) ^ 3)) := by rfl

theorem two_le_swapComBandH (T m d : ℕ) (lamMin : ℝ) : 2 ≤ swapComBandH T m d lamMin :=
  le_max_left _ _

theorem one_le_swapComBandH (T m d : ℕ) (lamMin : ℝ) : 1 ≤ swapComBandH T m d lamMin :=
  le_trans (by decide : 1 ≤ 2) (two_le_swapComBandH T m d lamMin)

/-- Number of scales $K = \max(1, \lfloor \log T / \log H \rfloor)$ of `Swap-ComBand`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBandK (T H : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ)))

theorem swapComBandK_def (T H : ℕ) :
    swapComBandK T H = max 1 (Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ))) := by rfl

theorem one_le_swapComBandK (T H : ℕ) : 1 ≤ swapComBandK T H :=
  le_max_left _ _

/-! ### 3. Unbiasedness, Boundedness, and Variance of `Lazy-ComBand` (Lemma G.2) -/

/-- Trajectory evaluation of the exponential-weights distribution $\widetilde{p}_{k,l,h}(\omega)$
under a master scale-learner family `scaleAlg`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleTildePolicy {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (η : ℝ) (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) : PMF A :=
  lazyComBandTildePMF hA η fun h' : Fin h.1 ↦
    aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h'.1 R ω

theorem scaleTildePolicy_def {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (η : ℝ) (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) :
    scaleTildePolicy hA hK hH scaleAlg η R k l h ω =
      lazyComBandTildePMF hA η fun h' : Fin h.1 ↦
        aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h'.1 R ω := by rfl

/-- When interval policy `(k, l)` is `lazyComBandPolicy`, `scaleMetaDayPolicy` mixes
`scaleTildePolicy` with the exploration distribution $\mu$. -/
theorem toReal_scaleMetaDayPolicy_lazyComBand {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ)
    (hspec : scaleAlg k l = lazyComBandPolicy hA μ hγ0 hγ1 η)
    (h : Fin H) (ω : Fin T → A) (M : A) :
    (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal =
      (1 - γ) * (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal +
        γ * (μ M).toReal := by
  rw [scaleMetaDayPolicy_def, hspec, lazyComBandPolicy_apply, toReal_mixPMF_apply,
    scaleTildePolicy_def]

/-- Prefix measurability of `scaleTildePolicy`: at any round $t$ in or after meta-day $(l, h)$ at
scale $k + 1$, $\widetilde{p}_{k,l,h}(\omega)$ depends only on `takePrefix t ω`. -/
theorem scaleTildePolicy_eq_prefix {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    (η : ℝ) (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) {t : Fin T}
    (ht : metaDayStart H (k.1 + 1) l h.1 ≤ t.1) (ω : Fin T → A) :
    scaleTildePolicy hA hK hH scaleAlg η R k l h ω =
      lazyComBandTildePMF hA η
        (prefixPrevEstRewards K H hK hH scaleAlg R (k.1 + 1) l h.1 t (takePrefix t ω)) := by
  rw [scaleTildePolicy_def, aggEstReward_prev_eq_prefixPrevEstRewards K H hK hH scaleAlg R
    (Nat.succ_le_succ (Nat.zero_le k.1)) ht ω]

/-- Prefix-weighted one-step unbiasedness of `multiScaleBroadcastEst` along every action $M \in A$
under $\gamma \mu$-domination. -/
theorem expect_master_prefix_mul_broadcastEst_dotProduct {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (R : Fin T → Fin d → ℝ) (t : Fin T) (f : (Fin t → A) → ℝ)
    {M : Fin d → ℝ} (hM : M ∈ A) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          (f (takePrefix t ω) *
            dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M) =
      ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          (f (takePrefix t ω) * dotProduct (R t) M) := by
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  have h1 := expect_bandit_cond_prefix_mul_step master R t f
    (fun hist M' ↦
      dotProduct (rewardEstimate (banditStepKernel master R t hist) (dotProduct (R t) M'.1) M'.1)
        M)
  have hL : ∀ ω : Fin T → A,
      dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M =
        dotProduct (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
          (dotProduct (R t) (ω t).1) (ω t).1) M := fun _ ↦ by
    rw [multiScaleBroadcastEst_def]
  simp_rw [hL]
  rw [h1]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 2
  exact sum_pmf_dotProduct_rewardEstimate_eq hγ
    (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ (R t) hM

/-- Unbiasedness of `aggEstReward` along any fixed action $M^* \in A$. -/
theorem aggEstReward_unbiased_fixed {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l h : ℕ) {Mstar : Fin d → ℝ} (hM : Mstar ∈ A) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h R ω) Mstar =
      ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h R) Mstar := by
  have hagg : ∀ ω : Fin T → A,
      dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h R ω) Mstar =
        ∑ t ∈ metaDayRounds T H (k.1 + 1) l h,
          dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) Mstar := fun ω ↦ by
    rw [aggEstReward_def, sum_dotProduct]
  simp_rw [hagg, dotProduct_aggTrueReward, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simpa only [one_mul] using
    expect_master_prefix_mul_broadcastEst_dotProduct hK hH hγ hμ hdom R t (fun _ ↦ (1 : ℝ)) hM

/-- Lemma G.2, Part 1 (`comband: properties`): unbiasedness of `aggEstReward` weighted by
$\widetilde{p}_{k,l,h}$. -/
theorem lazyComBand_aggEstReward_unbiased {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    (η : ℝ) (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1 =
      ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 := by
  have hsw_est : ∀ ω : Fin T → A,
      ∑ M : A, (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1 =
        ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1, ∑ M : A,
          (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M.1 := fun ω ↦ by
    simp_rw [aggEstReward_def, sum_dotProduct, Finset.mul_sum]; exact Finset.sum_comm
  have hsw_true : ∀ ω : Fin T → A,
      ∑ M : A, (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
        ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1, ∑ M : A,
          (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct (R t) M.1 := fun ω ↦ by
    simp_rw [dotProduct_aggTrueReward, Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hsw_est, hsw_true, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have ht_start := (mem_metaDayRounds_iff.mp ht).1
  let f : (Fin t → A) → ℝ := fun hist ↦
    (lazyComBandTildePMF hA η
      (prefixPrevEstRewards K H hK hH scaleAlg R (k.1 + 1) l h.1 t hist) M).toReal
  have hf_eq : ∀ ω : Fin T → A,
      (scaleTildePolicy hA hK hH scaleAlg η R k l h ω M).toReal = f (takePrefix t ω) := fun ω ↦ by
    rw [scaleTildePolicy_eq_prefix hA hK hH scaleAlg η R k l h ht_start ω]
  simp_rw [hf_eq]
  exact expect_master_prefix_mul_broadcastEst_dotProduct hK hH hγ hμ hdom R t f M.2

/-- Single-round inner-product bound $| \widetilde{R}_t \cdot M | \le m / (\gamma \lambda_{\min})$
for every $M \in A$. -/
theorem broadcastEst_dotProduct_abs_le {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (ω : Fin T → A) (t : Fin T) {M : Fin d → ℝ} (hM : M ∈ A) :
    |dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M| ≤
      (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  let p := banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t (takePrefix t ω)
  have hlamμ : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hinv_le : (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ ≤
      (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))⁻¹ :=
    inv_anti₀ (mul_pos hγ hlamμ) (mul_minNonzeroEigenvalue_le_of_domination hγ
      (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ)
  have hmul_sqrt : Real.sqrt (dotProduct M M) * Real.sqrt (dotProduct (ω t).1 (ω t).1) ≤
      (m : ℝ) := by
    calc Real.sqrt (dotProduct M M) * Real.sqrt (dotProduct (ω t).1 (ω t).1)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt (hA.dotProduct_self_le hM))
            (Real.sqrt_le_sqrt (hA.dotProduct_self_le (ω t).2))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hmat_le :
      |dotProduct M ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)| ≤
        (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
    calc
      |dotProduct M ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)|
        ≤ (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ *
            (Real.sqrt (dotProduct M M) * Real.sqrt (dotProduct (ω t).1 (ω t).1)) := by
          simpa only [mul_assoc] using
            abs_dotProduct_pseudoInverse_mulVec_le (posSemidef_coOccurrenceMatrix p) (ω t).1 M
      _ ≤ (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))⁻¹ * (m : ℝ) :=
          mul_le_mul hinv_le hmul_sqrt (by positivity) (by positivity)
      _ = (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
          rw [div_eq_mul_inv, mul_comm]
  rw [multiScaleBroadcastEst_def, rewardEstimate_def, smul_dotProduct, smul_eq_mul,
    abs_mul, dotProduct_comm _ M]
  calc
    |dotProduct (R t) (ω t).1| *
        |dotProduct M ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)|
      ≤ 1 * ((m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
        mul_le_mul (hR.abs_le_one t (ω t).2) hmat_le (abs_nonneg _) zero_le_one
    _ = (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := one_mul _

/-- Lemma G.2, Part 2 (`comband: properties`): $|\widetilde{X}_{k,l,h} \cdot M| \le
H^k m / (\gamma \lambda_{\min})$ (at 0-indexed scale $k$, i.e., $H^{(k+1)-1}$). -/
theorem lazyComBand_aggEstReward_abs_le {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (k : Fin K) (l h : ℕ) (ω : Fin T → A) {M : Fin d → ℝ} (hM : M ∈ A) :
    |dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h R ω) M| ≤
      (H : ℝ) ^ k.1 * (m : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  have hlamμ : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hB_nonneg : 0 ≤ (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) :=
    by positivity
  rw [aggEstReward_def, sum_dotProduct]
  calc
    |∑ t ∈ metaDayRounds T H (k.1 + 1) l h,
        dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M|
      ≤ ∑ t ∈ metaDayRounds T H (k.1 + 1) l h,
          |dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) M| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ metaDayRounds T H (k.1 + 1) l h,
          ((m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
        Finset.sum_le_sum fun t _ ↦
          broadcastEst_dotProduct_abs_le hA hK hH hγ hμ hdom hR ω t hM
    _ = ((metaDayRounds T H (k.1 + 1) l h).card : ℝ) *
          ((m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) := by simp
    _ ≤ ((H ^ k.1 : ℕ) : ℝ) *
          ((m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hB_nonneg
        exact_mod_cast (card_metaDayRounds_le T H (k.1 + 1) l h)
    _ = (H : ℝ) ^ k.1 * (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
        push_cast; ring

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

/-- For a binary vector $M \in \{0, 1\}^d$ with $\sum_i M_i \le m$,
$(X \cdot M)^2 \le m (X^2 \cdot M)$. -/
theorem dotProduct_sq_le_mul_dotProduct_sq_coords {d m : ℕ} {M : Fin d → ℝ}
    (hM : IsBinaryVector M) (hsum : ∑ i : Fin d, M i ≤ (m : ℝ)) (X : Fin d → ℝ) :
    (dotProduct X M) ^ 2 ≤ (m : ℝ) * dotProduct (fun i ↦ (X i) ^ 2) M := by
  have h1 : dotProduct X M = ∑ i : Fin d, M i * (M i * X i) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc X i * M i = M i * X i := mul_comm _ _
      _ = M i * M i * X i := by rw [hM.mul_self_apply]
      _ = M i * (M i * X i) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) M (fun i ↦ M i * X i)
  have hleft : ∑ i : Fin d, M i ^ 2 = ∑ i : Fin d, M i :=
    Finset.sum_congr rfl fun i _ ↦ hM.sq_eq_self i
  have hright : ∑ i : Fin d, (M i * X i) ^ 2 = dotProduct (fun i ↦ (X i) ^ 2) M := by
    simp only [dotProduct, mul_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.sq_eq_self i, mul_comm]
  rw [h1]
  calc
    (∑ i : Fin d, M i * (M i * X i)) ^ 2
      ≤ (∑ i : Fin d, M i ^ 2) * ∑ i : Fin d, (M i * X i) ^ 2 := hcs
    _ = (∑ i : Fin d, M i) * dotProduct (fun i ↦ (X i) ^ 2) M := by rw [hleft, hright]
    _ ≤ (m : ℝ) * dotProduct (fun i ↦ (X i) ^ 2) M :=
        mul_le_mul_of_nonneg_right hsum
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hM.nonneg i))

private theorem dotProduct_sq_broadcastEst_le {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (ω : Fin T → A) (t : Fin T) (M : A) :
    dotProduct (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) M.1 ≤
      dotProduct
        ((coOccurrenceMatrix
            (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
              (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
        ((coOccurrenceMatrix
            (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t
              (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1) := by
  let p := banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg) R t (takePrefix t ω)
  let est := (coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1
  calc
    dotProduct (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) M.1
      ≤ dotProduct (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2)
          (fun _ ↦ 1) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hA.isBinary M.2).le_one i)
          (sq_nonneg _)
    _ = ∑ i : Fin d, (dotProduct (R t) (ω t).1 * est i) ^ 2 := by
        simp [dotProduct, multiScaleBroadcastEst_def, rewardEstimate_apply, p, est]
    _ = (dotProduct (R t) (ω t).1) ^ 2 * dotProduct est est := by
        simp_rw [mul_pow, ← Finset.mul_sum, dotProduct, sq]
    _ ≤ 1 * dotProduct est est := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (est i))
        have hr := hR.abs_le_one t (ω t).2
        rw [← sq_abs]
        nlinarith [abs_nonneg (dotProduct (R t) (ω t).1)]
    _ = dotProduct est est := one_mul _

/-- Sharp second-moment bound for the coordinatewise square of `aggEstReward`:
$\mathbb{E}[\sum_{M \in A} \widetilde{p}_{k,l,h}(M) (\widetilde{X}_{k,l,h}^2 \cdot M)] \le
H^{2k} d / (\gamma \lambda_{\min})$. -/
theorem lazyComBand_aggEstReward_sq_dotProduct_le_sharp {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (η : ℝ) (k : Fin K) (l : ℕ) (h : Fin H) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
              M.1 ≤
      (H : ℝ) ^ (2 * k.1) * (d : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  let S := metaDayRounds T H (k.1 + 1) l h.1
  let estVec : (Fin T → A) → Fin T → Fin d → ℝ := fun ω t ↦
    (coOccurrenceMatrix (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
      (ω t).1
  have hS_card : (S.card : ℝ) ≤ (H : ℝ) ^ k.1 := by
    exact_mod_cast card_metaDayRounds_le T H (k.1 + 1) l h.1
  have hround_le : ∀ (ω : Fin T → A) (t : Fin T),
      ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) M.1 ≤
        dotProduct (estVec ω t) (estVec ω t) := fun ω t ↦ by
    calc
      ∑ M : A, _ ≤ ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct (estVec ω t) (estVec ω t) :=
        Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left
          (dotProduct_sq_broadcastEst_le hA hK hH scaleAlg hR ω t M) ENNReal.toReal_nonneg
      _ = dotProduct (estVec ω t) (estVec ω t) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hpt : ∀ ω : Fin T → A,
      ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
          dotProduct
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
            M.1 ≤
        (H : ℝ) ^ k.1 * ∑ t ∈ S, ∑ M : A,
          (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct
              (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2)
              M.1 := by
    intro ω
    have hcoord : ∀ M : A,
        dotProduct
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
            M.1 ≤
          (H : ℝ) ^ k.1 * ∑ t ∈ S,
            dotProduct
              (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2)
              M.1 := by
      intro M
      simp only [dotProduct, aggEstReward_apply]
      have hrew : ∀ i : Fin d,
          ((H : ℝ) ^ k.1 *
              ∑ t ∈ S, (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) *
            M.1 i =
          ∑ t ∈ S, (H : ℝ) ^ k.1 *
            ((multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2 * M.1 i) := fun i ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      calc
        ∑ i : Fin d, (∑ t ∈ S, multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2 * M.1 i
          ≤ ∑ i : Fin d, ((S.card : ℝ) *
              ∑ t ∈ S, (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) * M.1 i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (sq_sum_le_card_mul_sum_sq S _) ((hA.isBinary M.2).nonneg i)
        _ ≤ ∑ i : Fin d, ((H : ℝ) ^ k.1 *
              ∑ t ∈ S, (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) * M.1 i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hS_card (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              ((hA.isBinary M.2).nonneg i)
        _ = (H : ℝ) ^ k.1 * ∑ t ∈ S, ∑ i : Fin d,
              (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2 * M.1 i := by
            simp_rw [hrew]
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
    calc
      ∑ M : A, _ ≤ ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
          ((H : ℝ) ^ k.1 * ∑ t ∈ S,
            dotProduct (fun i ↦ (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) M.1) :=
        Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left (hcoord M) ENNReal.toReal_nonneg
      _ = _ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun M _ ↦ by ring
  have hlamμ : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hswap_sum :
      ∑ ω : Fin T → A,
          (banditTrajectoryPMF master R ω).toReal *
            ((H : ℝ) ^ k.1 * ∑ t ∈ S, dotProduct (estVec ω t) (estVec ω t)) =
        (H : ℝ) ^ k.1 * ∑ t ∈ S, ∑ ω : Fin T → A,
          (banditTrajectoryPMF master R ω).toReal * dotProduct (estVec ω t) (estVec ω t) := by
    have h1 : ∀ ω : Fin T → A,
        (banditTrajectoryPMF master R ω).toReal *
            ((H : ℝ) ^ k.1 * ∑ t ∈ S, dotProduct (estVec ω t) (estVec ω t)) =
          ∑ t ∈ S, (H : ℝ) ^ k.1 *
            ((banditTrajectoryPMF master R ω).toReal * dotProduct (estVec ω t) (estVec ω t)) :=
      fun ω ↦ by rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  calc
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF master R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
              M.1
      ≤ ∑ ω : Fin T → A,
          (banditTrajectoryPMF master R ω).toReal *
            ((H : ℝ) ^ k.1 * ∑ t ∈ S, dotProduct (estVec ω t) (estVec ω t)) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (hpt ω).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hround_le ω t)
          (by positivity))
    _ = (H : ℝ) ^ k.1 * ∑ t ∈ S, ∑ ω : Fin T → A,
          (banditTrajectoryPMF master R ω).toReal * dotProduct (estVec ω t) (estVec ω t) :=
        hswap_sum
    _ ≤ (H : ℝ) ^ k.1 * ∑ _t ∈ S,
          ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
          expect_master_pseudoInverse_sq_le hA.nonempty hK hH hγ hμ hdom R t) (by positivity)
    _ ≤ (H : ℝ) ^ k.1 * ((H : ℝ) ^ k.1 *
          ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hS_card (by positivity)) (by positivity)
    _ = (H : ℝ) ^ (2 * k.1) * (d : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
        rw [two_mul, pow_add]; ring

/-- Lemma G.2, Part 3 (`comband: properties`): paper statement with factor $m^2 d$. -/
theorem lazyComBand_aggEstReward_sq_dotProduct_le {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (η : ℝ) (k : Fin K) (l : ℕ) (h : Fin H) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            dotProduct
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
              M.1 ≤
      (H : ℝ) ^ (2 * k.1) * (m : ℝ) ^ 2 * (d : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA.one_le_of_spanning hμ
  have hlamμ : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  refine (lazyComBand_aggEstReward_sq_dotProduct_le_sharp hA hK hH hγ hμ hdom hR η k l h).trans ?_
  refine div_le_div_of_nonneg_right ?_ (mul_pos hγ hlamμ).le
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  calc
    (H : ℝ) ^ (2 * k.1) * (d : ℝ)
      = (H : ℝ) ^ (2 * k.1) * 1 * (d : ℝ) := by ring
    _ ≤ (H : ℝ) ^ (2 * k.1) * (m : ℝ) ^ 2 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm2 (by positivity)) (Nat.cast_nonneg d)

/-- Variance bound used in the Online Mirror Descent step (`appendix.tex:818, 911`):
$\mathbb{E}[\sum_{M \in A} \widetilde{p}_{k,l,h}(M) (\widetilde{X}_{k,l,h} \cdot M)^2] \le
H^{2k} m d / (\gamma \lambda_{\min})$. -/
theorem lazyComBand_aggEstReward_variance_le {d m T K H : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (η : ℝ) (k : Fin K) (l : ℕ) (h : Fin H) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
          ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
            (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 ≤
      (H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  have hcs :
      ∑ ω : Fin T → A,
          (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
            ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
              (dotProduct (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) M.1) ^ 2 ≤
        (m : ℝ) *
          ∑ ω : Fin T → A,
            (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
              ∑ M : A, (scaleTildePolicy hA.nonempty hK hH scaleAlg η R k l h ω M).toReal *
                dotProduct
                  (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) M.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ ↦ ?_) ENNReal.toReal_nonneg
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (dotProduct_sq_le_mul_dotProduct_sq_coords (hA.isBinary M.2) (hA.sum_le M.2) _)
      ENNReal.toReal_nonneg
  calc
    ∑ ω : Fin T → A, _ ≤ (m : ℝ) * ((H : ℝ) ^ (2 * k.1) * (d : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
      hcs.trans (mul_le_mul_of_nonneg_left
        (lazyComBand_aggEstReward_sq_dotProduct_le_sharp hA hK hH hγ hμ hdom hR η k l h)
        (Nat.cast_nonneg m))
    _ = (H : ℝ) ^ (2 * k.1) * (m : ℝ) * (d : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by ring

end Papers.arxiv_2602_02087
