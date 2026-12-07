module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.DegeneracyRecoloring
public import Papers.arxiv_2610_25391.MarkovComparison
public import Papers.arxiv_2610_25391.SpinPrimitives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Entropic Factorization via Spectral Independence and Marginal Boundedness

Marginal boundedness (`IsMarginallyBounded`), connected conditional supports
(`HasConnectedCondSupports`), single-site marginal conditional factorization, and the
small-dimension log-Sobolev / canonical-path entropic factorization bound
(`lem:marginal-boundedness-to-entropic-factorization`) for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.IsMarginallyBounded`,
  `Papers.arxiv_2610_25391.HasConnectedCondSupports`.
* `Papers.arxiv_2610_25391.pinMass_insert_eq_mul_singleSiteMarginal`,
  `Papers.arxiv_2610_25391.prod_singleSiteMarginal_eq_of_pos`,
  `Papers.arxiv_2610_25391.pow_card_le_of_isMarginallyBounded`.
* `Papers.arxiv_2610_25391.entropic_factorization_of_isMarginallyBounded`.

## Source correspondence

`section/rapid-mixing.tex`, lines 155--189 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### 1. Marginal boundedness, connected conditional supports, and conditional factorization -/

section MarginalAndConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- A distribution `μ` on `V → Fin q` is `b`-marginally bounded if for every feasible pinning
`(Λ, τ)`, every unpinned coordinate `v ∉ Λ`, and every color `c : Fin q`, the conditional
marginal `μ^τ(v ← c)` is either `0` or at least `b`. -/
def IsMarginallyBounded (μ : (V → Fin q) → ℝ) (b : ℝ) : Prop :=
  ∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
    ∀ v : V, v ∉ Λ → ∀ c : Fin q,
      singleSiteMarginal (condSpinDist μ Λ τ) v c = 0 ∨
        b ≤ singleSiteMarginal (condSpinDist μ Λ τ) v c

lemma isMarginallyBounded_def (μ : (V → Fin q) → ℝ) (b : ℝ) :
    IsMarginallyBounded μ b =
      (∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
        ∀ v : V, v ∉ Λ → ∀ c : Fin q,
          singleSiteMarginal (condSpinDist μ Λ τ) v c = 0 ∨
            b ≤ singleSiteMarginal (condSpinDist μ Λ τ) v c) := rfl

lemma IsMarginallyBounded.mono {μ : (V → Fin q) → ℝ} {b b' : ℝ}
    (hbb' : b' ≤ b) (hmb : IsMarginallyBounded μ b) : IsMarginallyBounded μ b' :=
  fun Λ τ hτ v hv c ↦ (hmb Λ τ hτ v hv c).imp_right (hbb'.trans ·)

/-- A distribution `μ` on `V → Fin q` has connected conditional supports if under every feasible
pinning `(Λ, τ)`, any two configurations in `{x | 0 < condSpinDist μ Λ τ x}` are connected by
single-site recoloring steps flipping one unpinned coordinate inside the conditional support. -/
def HasConnectedCondSupports (μ : (V → Fin q) → ℝ) : Prop :=
  ∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
    ∀ x y : V → Fin q, 0 < condSpinDist μ Λ τ x → 0 < condSpinDist μ Λ τ y →
      Relation.ReflTransGen
        (fun a b ↦ 0 < condSpinDist μ Λ τ a ∧ 0 < condSpinDist μ Λ τ b ∧
          RecoloringAdj a b) x y

lemma hasConnectedCondSupports_def (μ : (V → Fin q) → ℝ) :
    HasConnectedCondSupports μ =
      (∀ (Λ : Finset V) (τ : Λ → Fin q), 0 < pinMass μ Λ τ →
        ∀ x y : V → Fin q, 0 < condSpinDist μ Λ τ x → 0 < condSpinDist μ Λ τ y →
          Relation.ReflTransGen
            (fun a b ↦ 0 < condSpinDist μ Λ τ a ∧ 0 < condSpinDist μ Λ τ b ∧
              RecoloringAdj a b) x y) := rfl

private lemma pinMass_empty {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (τ : (∅ : Finset V) → Fin q) : pinMass μ ∅ τ = 1 := by
  rw [pinMass_def, filter_true_of_mem fun _ _ v ↦ False.elim (notMem_empty v.1 v.2)]
  exact hμ.sum_eq_one

private lemma condSpinDist_empty {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (τ : (∅ : Finset V) → Fin q) : condSpinDist μ ∅ τ = μ := by
  ext x; rw [condSpinDist_def, pinMass_empty hμ τ]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun v ↦ False.elim (notMem_empty v.1 v.2)) h, div_one]

private lemma condSpinDist_apply_of (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ∀ v : Λ, x v.1 = τ v) :
    condSpinDist μ Λ τ x = μ x / pinMass μ Λ τ := by
  rw [condSpinDist_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma condSpinDist_apply_of_not (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ¬ ∀ v : Λ, x v.1 = τ v) : condSpinDist μ Λ τ x = 0 := by
  rw [condSpinDist_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma condSpinDist_nonneg {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (Λ : Finset V) (τ : Λ → Fin q) (x : V → Fin q) : 0 ≤ condSpinDist μ Λ τ x := by
  rw [condSpinDist_def]; dsimp only
  split_ifs <;> [exact div_nonneg (hμ x) (pinMass_nonneg hμ Λ τ); exact le_rfl]

private lemma agree_of_condSpinDist_pos {μ : (V → Fin q) → ℝ} {Λ : Finset V} {τ : Λ → Fin q}
    {x : V → Fin q} (hx : 0 < condSpinDist μ Λ τ x) : ∀ w : Λ, x w.1 = τ w :=
  by_contra fun h ↦ by rw [condSpinDist_apply_of_not μ Λ τ h] at hx; exact lt_irrefl 0 hx

lemma IsMarginallyBounded.le_one [Nonempty V] {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) {b : ℝ} (hmb : IsMarginallyBounded μ b) : b ≤ 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let τ₀ : (∅ : Finset V) → Fin q := fun v ↦ False.elim (notMem_empty v.1 v.2)
  have hτ₀ : 0 < pinMass μ ∅ τ₀ := by rw [pinMass_empty hμ τ₀]; exact zero_lt_one
  have hm := isProbDist_singleSiteMarginal hμ v₀
  obtain ⟨c, hc⟩ : ∃ c : Fin q, singleSiteMarginal μ v₀ c ≠ 0 := by
    by_contra h0; push Not at h0
    have hs := hm.sum_eq_one; rw [sum_eq_zero fun c _ ↦ h0 c] at hs; norm_num at hs
  rcases hmb ∅ τ₀ hτ₀ v₀ (notMem_empty v₀) c with h0 | hle
  · rw [condSpinDist_empty hμ] at h0; exact absurd h0 hc
  · rw [condSpinDist_empty hμ] at hle
    exact hle.trans ((single_le_sum (fun d _ ↦ hm.nonneg d) (mem_univ c)).trans_eq hm.sum_eq_one)

lemma recoloringAdj_unpinned_of_condSpinDist_pos {μ : (V → Fin q) → ℝ} {Λ : Finset V}
    {τ : Λ → Fin q} {a b : V → Fin q} (ha : 0 < condSpinDist μ Λ τ a)
    (hb : 0 < condSpinDist μ Λ τ b) (hadj : RecoloringAdj a b) :
    ∃! v : V, v ∉ Λ ∧ a v ≠ b v := by
  obtain ⟨v, hv, huniq⟩ := recoloringAdj_iff_existsUnique.mp hadj
  exact ⟨v, ⟨fun hvΛ ↦ hv ((agree_of_condSpinDist_pos ha ⟨v, hvΛ⟩).trans
    (agree_of_condSpinDist_pos hb ⟨v, hvΛ⟩).symm), hv⟩, fun w hw ↦ huniq w hw.2⟩

private lemma condSpinDist_condSpinDist_eq {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {Λ₁ Λ₂ : Finset V} {τ₁ : Λ₁ → Fin q} {τ₂ : Λ₂ → Fin q}
    (hτ₁ : 0 < pinMass μ Λ₁ τ₁) (hτ₂ : 0 < pinMass (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂) :
    let τ : ↥(Λ₁ ∪ Λ₂) → Fin q := fun v ↦
      if hv : v.1 ∈ Λ₁ then τ₁ ⟨v.1, hv⟩
      else τ₂ ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩
    0 < pinMass μ (Λ₁ ∪ Λ₂) τ ∧
      condSpinDist (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂ = condSpinDist μ (Λ₁ ∪ Λ₂) τ := by
  intro τ
  obtain ⟨x₀, hx₀, hx₀₂⟩ :
      ∃ x : V → Fin q, 0 < condSpinDist μ Λ₁ τ₁ x ∧ ∀ v : Λ₂, x v.1 = τ₂ v := by
    by_contra hno; refine hτ₂.ne' (sum_eq_zero fun x hx ↦ ?_)
    exact le_antisymm (not_lt.mp fun hp ↦ hno ⟨x, hp, (mem_filter.mp hx).2⟩)
      (condSpinDist_nonneg hμ Λ₁ τ₁ x)
  have hagree (v : Λ₁) (hv : v.1 ∈ Λ₂) : τ₁ v = τ₂ ⟨v.1, hv⟩ :=
    (agree_of_condSpinDist_pos hx₀ v).symm.trans (hx₀₂ ⟨v.1, hv⟩)
  have hiff (x : V → Fin q) :
      (∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v) ↔ (∀ v : Λ₁, x v.1 = τ₁ v) ∧ (∀ v : Λ₂, x v.1 = τ₂ v) := by
    refine ⟨fun h ↦ ⟨fun v ↦ by simpa [τ, v.2] using h ⟨v.1, mem_union_left Λ₂ v.2⟩,
      fun v ↦ ?_⟩, fun ⟨h1, h2⟩ v ↦ ?_⟩
    · have h0 := h ⟨v.1, mem_union_right Λ₁ v.2⟩
      by_cases hv : v.1 ∈ Λ₁ <;>
        [simpa [τ, hv, hagree ⟨v.1, hv⟩ v.2] using h0; simpa [τ, hv] using h0]
    · by_cases hv : v.1 ∈ Λ₁ <;> [simpa [τ, hv] using h1 ⟨v.1, hv⟩;
        simpa [τ, hv] using h2 ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩]
  have hval (x : V → Fin q) :
      (if ∀ v : Λ₂, x v.1 = τ₂ v then condSpinDist μ Λ₁ τ₁ x else 0) =
        (if ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v then μ x else 0) / pinMass μ Λ₁ τ₁ := by
    by_cases h1 : ∀ v : Λ₁, x v.1 = τ₁ v <;> by_cases h2 : ∀ v : Λ₂, x v.1 = τ₂ v
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff x).mpr ⟨h1, h2⟩) h),
        condSpinDist_apply_of _ _ _ h1]
    · have hnot : ¬ ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v := fun h ↦ h2 ((hiff x).mp h).2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_div]
    · have hnot : ¬ ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v := fun h ↦ h1 ((hiff x).mp h).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), condSpinDist_apply_of_not _ _ _ h1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_div]
    · have hnot : ¬ ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v := fun h ↦ h1 ((hiff x).mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_div]
  have hmass : pinMass (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂ =
      pinMass μ (Λ₁ ∪ Λ₂) τ / pinMass μ Λ₁ τ₁ := by
    rw [pinMass_def, pinMass_def, sum_filter, sum_filter, sum_div]
    exact sum_congr rfl fun x _ ↦ hval x
  have hpos : 0 < pinMass μ (Λ₁ ∪ Λ₂) τ := by
    have hm := mul_pos hτ₂ hτ₁; rwa [hmass, div_mul_cancel₀ _ hτ₁.ne'] at hm
  refine ⟨hpos, funext fun x ↦ ?_⟩
  by_cases h2 : ∀ v : Λ₂, x v.1 = τ₂ v
  · rw [condSpinDist_apply_of _ _ _ h2]
    have hvalx := hval x
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hvalx
    rw [hvalx, hmass, div_div_div_cancel_right₀ hτ₁.ne']
    by_cases h1 : ∀ v : Λ₁, x v.1 = τ₁ v
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff x).mpr ⟨h1, h2⟩) h),
        condSpinDist_apply_of _ _ _ ((hiff x).mpr ⟨h1, h2⟩)]
    · have hnot : ¬ ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v := fun h ↦ h1 ((hiff x).mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        condSpinDist_apply_of_not _ _ _ hnot, zero_div]
  · have hnot : ¬ ∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v := fun h ↦ h2 ((hiff x).mp h).2
    rw [condSpinDist_apply_of_not _ _ _ h2, condSpinDist_apply_of_not _ _ _ hnot]

/-- Single-site marginal factorization of `pinMass`: inserting `v ∉ Λ` with spin `c` multiplies
`pinMass μ Λ τ` by `singleSiteMarginal (condSpinDist μ Λ τ) v c`. -/
theorem pinMass_insert_eq_mul_singleSiteMarginal {μ : (V → Fin q) → ℝ} {Λ : Finset V}
    {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ) {v : V} (hv : v ∉ Λ) (c : Fin q) :
    let τ' : ↥(insert v Λ) → Fin q := fun w ↦
      if hw : w.1 = v then c else τ ⟨w.1, (mem_insert.mp w.2).resolve_left hw⟩
    pinMass μ (insert v Λ) τ' =
      pinMass μ Λ τ * singleSiteMarginal (condSpinDist μ Λ τ) v c := by
  intro τ'
  have hiff (x : V → Fin q) :
      (∀ w : ↥(insert v Λ), x w.1 = τ' w) ↔ (∀ w : Λ, x w.1 = τ w) ∧ x v = c := by
    refine ⟨fun h ↦ ⟨fun w ↦ by
      have hne : w.1 ≠ v := fun heq ↦ hv (heq ▸ w.2)
      simpa [τ', hne] using h ⟨w.1, mem_insert_of_mem w.2⟩,
      by simpa [τ'] using h ⟨v, mem_insert_self v Λ⟩⟩, fun ⟨hΛ, hxv⟩ w ↦ ?_⟩
    by_cases hw : w.1 = v <;> [simp [τ', hw, hxv];
      simp [τ', hw, hΛ ⟨w.1, (mem_insert.mp w.2).resolve_left hw⟩]]
  rw [pinMass_def, singleSiteMarginal_def, mul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : ∀ w : Λ, x w.1 = τ w <;> by_cases h2 : x v = c
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff x).mpr ⟨h1, h2⟩) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      condSpinDist_apply_of μ Λ τ h1, mul_div_cancel₀ _ hτ.ne']
  · have hnot : ¬ ∀ w : ↥(insert v Λ), x w.1 = τ' w := fun h ↦ h2 ((hiff x).mp h).2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  · have hnot : ¬ ∀ w : ↥(insert v Λ), x w.1 = τ' w := fun h ↦ h1 ((hiff x).mp h).1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      condSpinDist_apply_of_not μ Λ τ h1, mul_zero]
  · have hnot : ¬ ∀ w : ↥(insert v Λ), x w.1 = τ' w := fun h ↦ h2 ((hiff x).mp h).2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

private lemma pinMass_univ {μ : (V → Fin q) → ℝ} (x : V → Fin q) :
    pinMass μ univ (fun v ↦ x v.1) = μ x := by
  rw [pinMass_def, sum_eq_single x]
  · intro y hy hne; exact absurd (funext fun v ↦ (mem_filter.mp hy).2 ⟨v, mem_univ v⟩) hne
  · intro h; exact False.elim (h (mem_filter.mpr ⟨mem_univ x, fun _ ↦ rfl⟩))

/-- Single-site marginal conditional factorization of `μ x` along any vertex enumeration
`e : Fin k ≃ V` when `0 < μ x`. -/
theorem prod_singleSiteMarginal_eq_of_pos {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (e : Fin (Fintype.card V) ≃ V) {x : V → Fin q} (hx : 0 < μ x) :
    μ x = ∏ i : Fin (Fintype.card V),
      singleSiteMarginal (condSpinDist μ (univ.image (fun j : {j // j < i} ↦ e j.1))
        (fun w ↦ x w.1)) (e i) (x (e i)) := by
  let pset (m : ℕ) : Finset V := (univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < m)).image e
  have hprefix (i : Fin (Fintype.card V)) :
      univ.image (fun j : {j // j < i} ↦ e j.1) = pset i.1 := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_filter, pset, Subtype.exists]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h⟩⟩
  have hstep (m : ℕ) (hm : m < Fintype.card V) :
      pinMass μ (pset (m + 1)) (fun w ↦ x w.1) = pinMass μ (pset m) (fun w ↦ x w.1) *
        singleSiteMarginal (condSpinDist μ (pset m) (fun w ↦ x w.1))
          (e ⟨m, hm⟩) (x (e ⟨m, hm⟩)) := by
    have hins : insert (e ⟨m, hm⟩) (pset m) = pset (m + 1) := by
      rw [← image_insert]; refine congrArg (Finset.image e) ?_; ext j
      simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; omega
    have hv : e ⟨m, hm⟩ ∉ pset m := by
      intro h; obtain ⟨j, hj, he⟩ := mem_image.mp h
      simp only [mem_filter, mem_univ, true_and] at hj
      have hjm : j.1 = m := congrArg Fin.val (e.injective he)
      omega
    have hfac := pinMass_insert_eq_mul_singleSiteMarginal
      (pinMass_pos_of_pos hμ.nonneg (Λ := pset m) hx) hv (x (e ⟨m, hm⟩))
    dsimp only at hfac
    have hcongr : pinMass μ (insert (e ⟨m, hm⟩) (pset m)) (fun w ↦
        if hw : w.1 = e ⟨m, hm⟩ then x (e ⟨m, hm⟩) else x w.1) =
        pinMass μ (pset (m + 1)) (fun w ↦ x w.1) := by
      rw [pinMass_def, pinMass_def]; refine sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp only [mem_filter, mem_univ, true_and]; refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
      · have hw : w.1 ∈ insert (e ⟨m, hm⟩) (pset m) := hins.symm ▸ w.2
        have h0 := h ⟨w.1, hw⟩; by_cases he : w.1 = e ⟨m, hm⟩ <;> simpa [he] using h0
      · have hw : w.1 ∈ pset (m + 1) := hins ▸ w.2
        have h0 := h ⟨w.1, hw⟩; by_cases he : w.1 = e ⟨m, hm⟩ <;> simpa [he] using h0
    rwa [hcongr] at hfac
  have hprod (m : ℕ) (hm : m ≤ Fintype.card V) :
      pinMass μ (pset m) (fun w ↦ x w.1) =
        ∏ i ∈ univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < m),
          singleSiteMarginal (condSpinDist μ (pset i.1) (fun w ↦ x w.1)) (e i) (x (e i)) := by
    induction m with
    | zero =>
      have hp0 : pset 0 = ∅ := by simp [pset]
      have hf0 : univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < 0) = ∅ := by ext j; simp
      rw [hp0, hf0, prod_empty, pinMass_empty hμ]
    | succ m ih =>
      have hlt : m < Fintype.card V := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hf : univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < m + 1) =
          insert ⟨m, hlt⟩ (univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < m)) := by
        ext j; simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]; omega
      rw [hstep m hlt, ih (Nat.le_of_lt hlt), hf, prod_insert (by simp), mul_comm]
  have hfull := hprod (Fintype.card V) le_rfl
  have hfu : univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < Fintype.card V) = univ :=
    filter_true_of_mem fun j _ ↦ j.isLt
  have hpu : pset (Fintype.card V) = univ := by
    ext v; simp only [pset, hfu, mem_image, mem_univ, true_and, iff_true]
    exact ⟨e.symm v, e.apply_symm_apply v⟩
  rw [hpu, pinMass_univ, hfu] at hfull
  exact hfull.trans (prod_congr rfl fun i _ ↦ by rw [hprefix i])

/-- Under `IsMarginallyBounded μ b` (`0 ≤ b`), every positive-mass configuration satisfies
`b ^ Fintype.card V ≤ μ x`. -/
theorem pow_card_le_of_isMarginallyBounded {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {b : ℝ}
    (hb : 0 ≤ b) (hmb : IsMarginallyBounded μ b) {x : V → Fin q} (hx : 0 < μ x) :
    b ^ Fintype.card V ≤ μ x := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hfac := prod_singleSiteMarginal_eq_of_pos hμ e hx
  have hterm (i : Fin (Fintype.card V)) :
      b ≤ singleSiteMarginal (condSpinDist μ (univ.image (fun j : {j // j < i} ↦ e j.1))
        (fun w ↦ x w.1)) (e i) (x (e i)) := by
    have hτ := pinMass_pos_of_pos hμ.nonneg
      (Λ := univ.image (fun j : {j // j < i} ↦ e j.1)) hx
    have hv : e i ∉ univ.image (fun j : {j // j < i} ↦ e j.1) := by
      intro h; obtain ⟨j, _, hj⟩ := mem_image.mp h; exact absurd (e.injective hj) (ne_of_lt j.2)
    have hne : singleSiteMarginal (condSpinDist μ (univ.image (fun j : {j // j < i} ↦ e j.1))
        (fun w ↦ x w.1)) (e i) (x (e i)) ≠ 0 := fun h0 ↦ by
      rw [prod_eq_zero (mem_univ i) h0] at hfac; linarith
    exact (hmb _ _ hτ (e i) hv (x (e i))).resolve_left hne
  have hpow : b ^ Fintype.card V = ∏ _ : Fin (Fintype.card V), b := by simp
  rw [hfac, hpow]; exact prod_le_prod₀ (fun _ _ ↦ hb) fun i _ ↦ hterm i

lemma isMarginallyBounded_condSpinDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {b : ℝ}
    (hmb : IsMarginallyBounded μ b) {Λ₀ : Finset V} {τ₀ : Λ₀ → Fin q}
    (hτ₀ : 0 < pinMass μ Λ₀ τ₀) : IsMarginallyBounded (condSpinDist μ Λ₀ τ₀) b := by
  intro Λ τ hτ v hv c
  obtain ⟨hpos, heq⟩ := condSpinDist_condSpinDist_eq hμ.nonneg hτ₀ hτ
  rw [heq]
  by_cases hv₀ : v ∈ Λ₀
  · have hν := isProbDist_condSpinDist hμ hpos
    have hsupp (y : V → Fin q) (hy : 0 < condSpinDist μ (Λ₀ ∪ Λ)
        (fun w ↦ if hw : w.1 ∈ Λ₀ then τ₀ ⟨w.1, hw⟩
          else τ ⟨w.1, (mem_union.mp w.2).resolve_left hw⟩) y) : y v = τ₀ ⟨v, hv₀⟩ := by
      have ha := agree_of_condSpinDist_pos hy ⟨v, mem_union_left Λ hv₀⟩
      simpa [hv₀] using ha
    by_cases hc : c = τ₀ ⟨v, hv₀⟩
    · right; have : Nonempty V := ⟨v⟩; refine (hmb.le_one hμ).trans_eq ?_
      rw [singleSiteMarginal_def, sum_filter, ← hν.sum_eq_one]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y v = c
      · simp [hy]
      · simp [hy, le_antisymm (not_lt.mp fun hp ↦ hy ((hsupp y hp).trans hc.symm)) (hν.nonneg y)]
    · left; rw [singleSiteMarginal_def]
      exact sum_eq_zero fun y hy ↦ le_antisymm
        (not_lt.mp fun hp ↦ hc ((mem_filter.mp hy).2.symm.trans (hsupp y hp))) (hν.nonneg y)
  · exact hmb (Λ₀ ∪ Λ) _ hpos v (by simp [hv₀, hv]) c

lemma hasConnectedCondSupports_condSpinDist {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hconn : HasConnectedCondSupports μ) {Λ₀ : Finset V} {τ₀ : Λ₀ → Fin q}
    (hτ₀ : 0 < pinMass μ Λ₀ τ₀) : HasConnectedCondSupports (condSpinDist μ Λ₀ τ₀) := by
  intro Λ τ hτ x y hx hy
  obtain ⟨hpos, heq⟩ := condSpinDist_condSpinDist_eq hμ hτ₀ hτ; rw [heq] at hx hy ⊢
  exact hconn (Λ₀ ∪ Λ) _ hpos x y hx hy

end MarginalAndConnectivity

section WalkSqSum

private noncomputable def walkSqSum {W : Type*} {q : ℕ} {Ω : Finset (W → Fin q)}
    (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) : ∀ {a b : ↥Ω}, H.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ w' => (g a.1 - g c.1) ^ 2 + walkSqSum H g w'

private lemma walkSqSum_nonneg {W : Type*} {q : ℕ} {Ω : Finset (W → Fin q)}
    (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), 0 ≤ walkSqSum H g w
  | _, _, .nil => le_rfl
  | _, _, .cons _ w' => add_nonneg (sq_nonneg _) (walkSqSum_nonneg H g w')

private lemma sq_sub_le_length_mul_walkSqSum {W : Type*} {q : ℕ}
    {Ω : Finset (W → Fin q)} (H : SimpleGraph ↥Ω) (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), (g a.1 - g b.1) ^ 2 ≤ (w.length : ℝ) * walkSqSum H g w
  | a, _, .nil => by simp [walkSqSum]
  | a, b, .cons (v := c) _ w' => by
    have ih := sq_sub_le_length_mul_walkSqSum H g w'
    have hnn := walkSqSum_nonneg H g w'
    have hlen : ((SimpleGraph.Walk.cons ‹_› w').length : ℝ) = (w'.length : ℝ) + 1 := by simp
    rw [hlen, walkSqSum]; set A := g a.1 - g c.1; set B := g c.1 - g b.1
    rw [show g a.1 - g b.1 = A + B by ring]
    rcases eq_or_lt_of_le (Nat.cast_nonneg w'.length : (0 : ℝ) ≤ w'.length) with hL0 | hL_pos
    · rw [← hL0, zero_mul] at ih
      have hB0 : B = 0 := sq_eq_zero_iff.mp (le_antisymm ih (sq_nonneg B))
      rw [← hL0, zero_add, one_mul, hB0, add_zero]; exact le_add_of_nonneg_right hnn
    · have hrhs : 0 ≤ (w'.length : ℝ) * (((w'.length : ℝ) + 1) * (A ^ 2 + walkSqSum H g w') -
          (A + B) ^ 2) := by
        rw [show (w'.length : ℝ) * (((w'.length : ℝ) + 1) * (A ^ 2 + walkSqSum H g w') -
            (A + B) ^ 2) = ((w'.length : ℝ) * A - B) ^ 2 +
            ((w'.length : ℝ) + 1) * ((w'.length : ℝ) * walkSqSum H g w' - B ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      linarith [nonneg_of_mul_nonneg_right hrhs hL_pos]

private lemma walkSqSum_le_sum_adj {W : Type*} [Fintype W] {q : ℕ}
    {Ω : Finset (W → Fin q)} (H : SimpleGraph ↥Ω) [DecidableRel H.Adj] (g : (W → Fin q) → ℝ) :
    ∀ {a b : ↥Ω} (w : H.Walk a b), w.support.Nodup →
      walkSqSum H g w ≤ ∑ u ∈ w.support.toFinset,
        ∑ v : ↥Ω, if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0
  | _, _, .nil, _ => by
    rw [walkSqSum]
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  | a, _, .cons (v := c) h w', hnd => by
    obtain ⟨ha_not, hw'_nd⟩ := List.nodup_cons.mp hnd
    have ih := walkSqSum_le_sum_adj H g w' hw'_nd
    rw [walkSqSum, show (SimpleGraph.Walk.cons h w').support = a :: w'.support from rfl,
      List.toFinset_cons, sum_insert (fun ha ↦ ha_not (List.mem_toFinset.mp ha))]
    have hstep :
        (g a.1 - g c.1) ^ 2 ≤ ∑ v : ↥Ω, if H.Adj a v then (g a.1 - g v.1) ^ 2 else 0 := by
      simpa [h] using single_le_sum (s := univ)
        (f := fun v : ↥Ω ↦ if H.Adj a v then (g a.1 - g v.1) ^ 2 else 0)
        (fun v _ ↦ by split_ifs <;> positivity) (mem_univ c)
    exact add_le_add hstep ih

end WalkSqSum

/-! ### 2. Small-dimension log-Sobolev and canonical-path entropic factorization -/

section SmallDimEntropicFactorization

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private lemma lsi_pointwise_bound {M : ℝ} (hM : 1 < M) {t : ℝ} (ht0 : 0 ≤ t)
    (htM : t ^ 2 ≤ M) :
    t ^ 2 * Real.log (t ^ 2) - t ^ 2 + 1 ≤ (2 + Real.log M) * (t - 1) ^ 2 := by
  have hlogM : 0 < Real.log M := Real.log_pos hM
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp; linarith
  · let c : ℝ := 2 + Real.log M
    let φ : ℝ → ℝ := fun u ↦ c * (u - 1) ^ 2 - (2 * u ^ 2 * Real.log u - u ^ 2 + 1)
    let φ' : ℝ → ℝ := fun u ↦ 2 * c * (u - 1) - 4 * u * Real.log u
    have hφ_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt φ (φ' u) u := by
      have h1 : HasDerivAt (fun s ↦ c * (s - 1) ^ 2) (2 * c * (u - 1)) u := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id' u).sub_const 1).pow 2).const_mul c
      have h2 : HasDerivAt (fun s ↦ 2 * s ^ 2 * Real.log s) (4 * u * Real.log u + 2 * u) u := by
        have hp : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * u) u := by
          simpa [show (2 : ℝ) * (2 * u) = 4 * u by ring] using (hasDerivAt_pow 2 u).const_mul 2
        convert hp.mul (Real.hasDerivAt_log hu.ne') using 1; field_simp [hu.ne']
      convert h1.sub ((h2.sub (hasDerivAt_pow 2 u)).add_const 1) using 1; ring
    have hφ'_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt φ' (2 * Real.log M - 4 * Real.log u) u := by
      have h1 : HasDerivAt (fun s ↦ 2 * c * (s - 1)) (2 * c) u := by
        simpa using ((hasDerivAt_id' u).sub_const 1).const_mul (2 * c)
      have h2 : HasDerivAt (fun s ↦ 4 * s * Real.log s) (4 * Real.log u + 4) u := by
        have hp : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 u := by
          simpa using (hasDerivAt_id' u).const_mul 4
        convert hp.mul (Real.hasDerivAt_log hu.ne') using 1; field_simp [hu.ne']
      convert h1.sub h2 using 1; ring
    have h1M : 1 < √M := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hφ'_mono : MonotoneOn φ' (Set.Ioc 0 (√M)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioc 0 (√M))
        (fun u hu ↦ (hφ'_deriv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hφ'_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hu' := interior_subset hu; rw [(hφ'_deriv u hu'.1).deriv]
          have hlog_u : 2 * Real.log u ≤ Real.log M := by
            rw [show (2 : ℝ) * Real.log u = ((2 : ℕ) : ℝ) * Real.log u by norm_num,
              ← Real.log_pow (x := u) 2]
            exact Real.log_le_log (pow_pos hu'.1 2) ((sq_le_sq.mpr (by
              rw [abs_of_pos hu'.1, abs_of_pos (lt_trans zero_lt_one h1M)]; exact hu'.2)).trans_eq
              (Real.sq_sqrt (by positivity)))
          linarith
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hφ'1 : φ' 1 = 0 := by simp [φ']
    have hφ_nonneg : 0 ≤ φ t := by
      rcases le_total t 1 with ht1 | ht1
      · have hanti : AntitoneOn φ (Set.Ioc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun u hu ↦ (hφ_deriv u hu.1).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hφ_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hu' := interior_subset hu; rw [(hφ_deriv u hu'.1).deriv, ← hφ'1]
              exact hφ'_mono ⟨hu'.1, hu'.2.trans h1M.le⟩ ⟨zero_lt_one, h1M.le⟩ hu'.2
        exact hφ1 ▸ hanti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
      · have hmono : MonotoneOn φ (Set.Icc 1 (√M)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 1 (√M))
            (fun u hu ↦
              (hφ_deriv u (lt_of_lt_of_le zero_lt_one hu.1)).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hφ_deriv u (lt_of_lt_of_le zero_lt_one
              (interior_subset hu).1)).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hu' := interior_subset hu
              rw [(hφ_deriv u (lt_of_lt_of_le zero_lt_one hu'.1)).deriv, ← hφ'1]
              exact hφ'_mono ⟨zero_lt_one, h1M.le⟩
                ⟨lt_of_lt_of_le zero_lt_one hu'.1, hu'.2⟩ hu'.1
        exact hφ1 ▸ hmono ⟨le_rfl, h1M.le⟩ ⟨ht1, Real.le_sqrt_of_sq_le htM⟩ ht1
    dsimp only [φ, c] at hφ_nonneg
    rw [Real.log_pow (x := t) 2, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    linarith

private lemma spinEnt_le_log_mul_spinVar {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {M : ℝ}
    (hM : 1 < M) (hmin : ∀ x, 0 < μ x → 1 / M ≤ μ x) {f : (V → Fin q) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    spinEnt μ f ≤ 2 * (2 + Real.log M) * spinVar μ (fun x ↦ √(f x)) := by
  set E := spinExpect μ f
  have hE_nn : 0 ≤ E := spinExpect_nonneg hμ.nonneg hf
  have hc_pos : 0 < 2 + Real.log M := by linarith [Real.log_pos hM]
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · have hz : ∀ x, μ x * f x = 0 := fun x ↦
      (sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hμ.nonneg y) (hf y)).mp
        hE0.symm x (mem_univ x)
    have h0 : spinEnt μ f = 0 := by
      rw [spinEnt_def]; change _ - E * Real.log E = 0; rw [← hE0, zero_mul, sub_zero]
      exact sum_eq_zero fun x _ ↦ by rw [← mul_assoc, hz x, zero_mul]
    rw [h0]; exact mul_nonneg (by positivity) (spinVar_nonneg hμ _)
  · let t : (V → Fin q) → ℝ := fun x ↦ √(f x / E)
    have ht_sq (x : V → Fin q) : t x ^ 2 = f x / E := Real.sq_sqrt (div_nonneg (hf x) hE_pos.le)
    have hsum : ∑ x, μ x * ((f x / E) * Real.log (f x / E) - f x / E + 1) ≤
        (2 + Real.log M) * ∑ x, μ x * (t x - 1) ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun x _ ↦ ?_
      rcases eq_or_lt_of_le (hμ.nonneg x) with hx0 | hx_pos
      · simp [hx0.symm]
      · have hfxE : f x / E ≤ M := by
          have hle : μ x * f x ≤ E :=
            single_le_sum (fun y _ ↦ mul_nonneg (hμ.nonneg y) (hf y)) (mem_univ x)
          have h1 : f x / E ≤ 1 / μ x := by
            rw [div_le_div_iff₀ hE_pos hx_pos, one_mul, mul_comm]; exact hle
          exact h1.trans ((one_div_le_one_div_of_le (div_pos one_pos (lt_trans zero_lt_one hM))
            (hmin x hx_pos)).trans_eq (one_div_one_div M))
        have hlsi := lsi_pointwise_bound hM (Real.sqrt_nonneg (f x / E))
          (by rw [← ht_sq x] at hfxE; exact hfxE)
        have hmul := mul_le_mul_of_nonneg_left hlsi hx_pos.le
        rw [ht_sq x] at hmul; linarith
    have hL : ∑ x, μ x * ((f x / E) * Real.log (f x / E) - f x / E + 1) = spinEnt μ f / E := by
      have hterm (x : V → Fin q) : μ x * ((f x / E) * Real.log (f x / E) - f x / E + 1) =
          (μ x * (f x * Real.log (f x)) - (μ x * f x) * Real.log E) / E - μ x * f x / E + μ x := by
        rcases eq_or_lt_of_le (hf x) with hx0 | hx_pos
        · simp [hx0.symm]
        · rw [Real.log_div hx_pos.ne' hE_pos.ne']; ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib]
      rw [← sum_div, ← sum_div, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, spinEnt_def]
      change spinEnt μ f / E - E / E + 1 = spinEnt μ f / E
      rw [div_self hE_pos.ne', sub_add_cancel]
    have hEt2 : spinExpect μ (fun x ↦ t x ^ 2) = 1 := by
      simp_rw [spinExpect_def, ht_sq, mul_div_assoc', ← sum_div]; exact div_self hE_pos.ne'
    have hu_nn : 0 ≤ spinExpect μ t := spinExpect_nonneg hμ.nonneg fun _ ↦ Real.sqrt_nonneg _
    have hu_le : spinExpect μ t ≤ 1 := by
      have hv := spinVar_nonneg hμ t; rw [spinVar_def, hEt2] at hv; nlinarith
    have hR : ∑ x, μ x * (t x - 1) ^ 2 ≤ 2 * spinVar μ t := by
      have hexp : ∑ x, μ x * (t x - 1) ^ 2 = 2 * (1 - spinExpect μ t) := by
        simp_rw [show ∀ x, μ x * (t x - 1) ^ 2 = μ x * t x ^ 2 - 2 * (μ x * t x) + μ x from
          fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ.sum_eq_one,
          ← spinExpect_def, hEt2]; ring
      rw [hexp, spinVar_def, hEt2]; nlinarith
    have hvar_scale : spinVar μ t = spinVar μ (fun x ↦ √(f x)) / E := by
      have ht_eq (x : V → Fin q) : t x = √(f x) / √E := Real.sqrt_div (hf x) E
      simp_rw [spinVar_def, spinExpect_def, ht_eq, div_pow, Real.sq_sqrt hE_pos.le,
        mul_div_assoc', ← sum_div]
      rw [div_pow, Real.sq_sqrt hE_pos.le]; ring
    have hcomb : spinEnt μ f / E ≤ 2 * (2 + Real.log M) * (spinVar μ (fun x ↦ √(f x)) / E) := by
      rw [← hL, ← hvar_scale]
      exact hsum.trans ((mul_le_mul_of_nonneg_left hR hc_pos.le).trans_eq (by ring))
    have hfin := mul_le_mul_of_nonneg_right hcomb hE_pos.le
    rwa [div_mul_cancel₀ _ hE_pos.ne', mul_assoc, div_mul_cancel₀ _ hE_pos.ne'] at hfin

private lemma singleSiteMarginal_compl_singleton {μ : (V → Fin q) → ℝ} (v₀ : V)
    (τ : ({v₀}ᶜ : Finset V) → Fin q) {y : V → Fin q}
    (hy : ∀ w : ({v₀}ᶜ : Finset V), y w.1 = τ w) :
    singleSiteMarginal (condSpinDist μ {v₀}ᶜ τ) v₀ (y v₀) = condSpinDist μ {v₀}ᶜ τ y := by
  rw [singleSiteMarginal_def, sum_eq_single y]
  · intro z hz hne; refine condSpinDist_apply_of_not μ _ τ fun hzτ ↦ hne (funext fun w ↦ ?_)
    by_cases hw : w = v₀
    · rw [hw, (mem_filter.mp hz).2]
    · exact (hzτ ⟨w, mem_compl.mpr (notMem_singleton.mpr hw)⟩).trans
        (hy ⟨w, mem_compl.mpr (notMem_singleton.mpr hw)⟩).symm
  · intro h; exact False.elim (h (mem_filter.mpr ⟨mem_univ _, rfl⟩))

private lemma spinVar_le_of_isMarginallyBounded_of_hasConnected {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) {b : ℝ} (hb : 0 < b) (hmb : IsMarginallyBounded μ b)
    (hconn : HasConnectedCondSupports μ) (g : (V → Fin q) → ℝ) :
    spinVar μ g ≤ b ^ (-(2 * (Fintype.card V : ℤ) + 1)) * ∑ v : V, condSpinVar μ {v} g := by
  classical
  let k : ℕ := Fintype.card V
  let Ω : Finset (V → Fin q) := univ.filter (fun x : V → Fin q ↦ 0 < μ x)
  have hΩ_card : (Ω.card : ℝ) ≤ b ^ (-(k : ℤ)) := by
    have hs : (Ω.card : ℝ) * b ^ k ≤ ∑ x ∈ Ω, μ x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx ↦
        pow_card_le_of_isMarginallyBounded hμ hb.le hmb (mem_filter.mp hx).2
    have hle1 : (Ω.card : ℝ) * b ^ k ≤ 1 :=
      hs.trans ((sum_le_univ_sum_of_nonneg hμ.nonneg).trans_eq hμ.sum_eq_one)
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact (le_div_iff₀ (pow_pos hb k)).mpr hle1
  let H : SimpleGraph ↥Ω :=
    { Adj := fun a b ↦ RecoloringAdj a.1 b.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ let ⟨_, hv, _⟩ := recoloringAdj_iff_existsUnique.mp h; hv rfl⟩ }
  have hreach_aux {x' y' : V → Fin q}
      (hrt : Relation.ReflTransGen (fun a b ↦ 0 < μ a ∧ 0 < μ b ∧ RecoloringAdj a b) x' y')
      (hx' : x' ∈ Ω) (hy' : y' ∈ Ω) : H.Reachable ⟨x', hx'⟩ ⟨y', hy'⟩ := by
    revert hy'; induction hrt with
    | refl => exact fun hy' ↦ SimpleGraph.Reachable.refl _
    | @tail c d _ hcd ih =>
      intro hy'
      have hc : c ∈ Ω := mem_filter.mpr ⟨mem_univ c, hcd.1⟩
      exact (ih hc).trans (SimpleGraph.Adj.reachable (show H.Adj ⟨c, hc⟩ ⟨d, hy'⟩ from hcd.2.2))
  have hpath (x y : ↥Ω) : ∃ p : H.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ b ^ (-(k : ℤ)) := by
    let τ₀ : (∅ : Finset V) → Fin q := fun v ↦ False.elim (notMem_empty v.1 v.2)
    have hτ₀ : 0 < pinMass μ ∅ τ₀ := by rw [pinMass_empty hμ τ₀]; exact zero_lt_one
    have hrt := hconn ∅ τ₀ hτ₀ x.1 y.1
      (by rw [condSpinDist_empty hμ]; exact (mem_filter.mp x.2).2)
      (by rw [condSpinDist_empty hμ]; exact (mem_filter.mp y.2).2)
    rw [condSpinDist_empty hμ] at hrt
    obtain ⟨w⟩ := hreach_aux hrt x.2 y.2
    refine ⟨w.bypass, w.bypass_isPath, ?_⟩
    have hlen : w.bypass.length + 1 ≤ Ω.card := by
      rw [← SimpleGraph.Walk.length_support]
      exact w.bypass_isPath.support_nodup.length_le_card.trans_eq (Fintype.card_coe Ω)
    exact (Nat.cast_le.mpr (by omega : w.bypass.length ≤ Ω.card)).trans hΩ_card
  choose p hp_path hp_len using hpath
  let E_dir : ℝ := ∑ x : V → Fin q, ∑ y : V → Fin q,
    if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y then (g x - g y) ^ 2 else 0
  have hvar_le : spinVar μ g ≤ (1 / 2 : ℝ) * b ^ (-(k : ℤ)) * E_dir := by
    rw [spinVar_eq_half_double_sum hμ]
    have hterm_le (x y : V → Fin q) :
        μ x * μ y * (g x - g y) ^ 2 ≤ μ x * μ y * (b ^ (-(k : ℤ)) * E_dir) := by
      rcases eq_or_lt_of_le (hμ.nonneg x) with hx0 | hx_pos
      · simp [hx0.symm]
      · rcases eq_or_lt_of_le (hμ.nonneg y) with hy0 | hy_pos
        · simp [hy0.symm]
        · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hx_pos.le hy_pos.le)
          let x' : ↥Ω := ⟨x, mem_filter.mpr ⟨mem_univ x, hx_pos⟩⟩
          let y' : ↥Ω := ⟨y, mem_filter.mpr ⟨mem_univ y, hy_pos⟩⟩
          have hsub_dir : ∑ u : ↥Ω, ∑ v : ↥Ω,
              (if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0) ≤ E_dir := by
            have h1 (u : ↥Ω) : (∑ v : ↥Ω, if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0) ≤
                ∑ z : V → Fin q, if 0 < μ u.1 ∧ 0 < μ z ∧ RecoloringAdj u.1 z then
                  (g u.1 - g z) ^ 2 else 0 := by
              calc ∑ v : ↥Ω, (if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0)
                  = ∑ v : ↥Ω, (if 0 < μ u.1 ∧ 0 < μ v.1 ∧ RecoloringAdj u.1 v.1 then
                      (g u.1 - g v.1) ^ 2 else 0) :=
                    sum_congr rfl fun v _ ↦ by
                      simp [H, (mem_filter.mp u.2).2, (mem_filter.mp v.2).2]
                _ = ∑ z ∈ Ω, (if 0 < μ u.1 ∧ 0 < μ z ∧ RecoloringAdj u.1 z then
                      (g u.1 - g z) ^ 2 else 0) :=
                    sum_coe_sort Ω (fun z ↦ if 0 < μ u.1 ∧ 0 < μ z ∧ RecoloringAdj u.1 z then
                      (g u.1 - g z) ^ 2 else 0)
                _ ≤ ∑ z : V → Fin q, (if 0 < μ u.1 ∧ 0 < μ z ∧ RecoloringAdj u.1 z then
                      (g u.1 - g z) ^ 2 else 0) :=
                    sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
            calc ∑ u : ↥Ω, ∑ v : ↥Ω, (if H.Adj u v then (g u.1 - g v.1) ^ 2 else 0)
                ≤ ∑ u : ↥Ω, ∑ z : V → Fin q, (if 0 < μ u.1 ∧ 0 < μ z ∧ RecoloringAdj u.1 z then
                    (g u.1 - g z) ^ 2 else 0) := sum_le_sum fun u _ ↦ h1 u
              _ = ∑ x ∈ Ω, ∑ z : V → Fin q, (if 0 < μ x ∧ 0 < μ z ∧ RecoloringAdj x z then
                    (g x - g z) ^ 2 else 0) :=
                  sum_coe_sort Ω (fun x ↦ ∑ z : V → Fin q,
                    if 0 < μ x ∧ 0 < μ z ∧ RecoloringAdj x z then (g x - g z) ^ 2 else 0)
              _ ≤ E_dir := sum_le_univ_sum_of_nonneg fun _ ↦
                    sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          have h3 : walkSqSum H g (p x' y') ≤ E_dir :=
            ((walkSqSum_le_sum_adj H g (p x' y') (hp_path x' y').support_nodup).trans
              (sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ by
                split_ifs <;> positivity)).trans hsub_dir
          exact (sq_sub_le_length_mul_walkSqSum H g (p x' y')).trans
            (mul_le_mul (hp_len x' y') h3 (walkSqSum_nonneg H g (p x' y')) (by positivity))
    have hsum_μ : ∑ x : V → Fin q, ∑ y : V → Fin q, μ x * μ y = 1 := by
      simp_rw [← mul_sum, hμ.sum_eq_one, mul_one, hμ.sum_eq_one]
    calc (1 / 2 : ℝ) * ∑ x, ∑ y, μ x * μ y * (g x - g y) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, μ x * μ y * (b ^ (-(k : ℤ)) * E_dir) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hterm_le _ _)
            (by norm_num)
      _ = (1 / 2 : ℝ) * b ^ (-(k : ℤ)) * E_dir := by
          simp_rw [← sum_mul, hsum_μ, one_mul]; ring
  have hEdir_le : b ^ (k + 1) * E_dir ≤ 2 * ∑ v₀ : V, condSpinVar μ {v₀} g := by
    have hsplit_E : E_dir = ∑ v₀ : V, ∑ x : V → Fin q, ∑ y : V → Fin q,
        if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then (g x - g y) ^ 2 else 0 := by
      calc E_dir = ∑ x : V → Fin q, ∑ y : V → Fin q, ∑ v₀ : V,
            if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then (g x - g y) ^ 2 else 0 := by
            refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
            by_cases h : 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y
            · obtain ⟨v₀, hv₀, huniq⟩ := recoloringAdj_iff_existsUnique.mp h.2.2
              rw [sum_eq_single v₀ (fun w _ hne ↦ ite_eq_right_iff.mpr fun hw ↦
                absurd (huniq w hw.2.2.2) hne) (fun hmem ↦ absurd (mem_univ v₀) hmem),
                ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h.1, h.2.1, h.2.2, hv₀⟩ hn)]
            · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h]
              exact (sum_eq_zero fun v₀ _ ↦ ite_eq_right_iff.mpr fun hw ↦
                absurd ⟨hw.1, hw.2.1, hw.2.2.1⟩ h).symm
        _ = ∑ x : V → Fin q, ∑ v₀ : V, ∑ y : V → Fin q,
              if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then
                (g x - g y) ^ 2 else 0 := sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ v₀ : V, ∑ x : V → Fin q, ∑ y : V → Fin q,
              if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then
                (g x - g y) ^ 2 else 0 := sum_comm
    have hsite (v₀ : V) : b ^ (k + 1) * ∑ x : V → Fin q, ∑ y : V → Fin q,
        (if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then (g x - g y) ^ 2 else 0) ≤
        2 * condSpinVar μ {v₀} g := by
      let term (x y : V → Fin q) : ℝ :=
        if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀ then
          b ^ (k + 1) * (g x - g y) ^ 2 else 0
      rw [mul_sum]; simp_rw [mul_sum]
      rw [show (∑ x, ∑ y, b ^ (k + 1) * if 0 < μ x ∧ 0 < μ y ∧ RecoloringAdj x y ∧ x v₀ ≠ y v₀
          then (g x - g y) ^ 2 else 0) = ∑ x, ∑ y, term x y from
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp [term]; split_ifs <;> ring]
      rw [← sum_fiberwise_pin (fun x ↦ ∑ y, term x y) {v₀}ᶜ, condSpinVar_def, mul_sum]
      refine sum_le_sum fun τ _ ↦ ?_
      have hfilt : ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ w : ({v₀}ᶜ : Finset V), x w.1 = τ w),
          ∑ y, term x y =
          ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ w : ({v₀}ᶜ : Finset V), x w.1 = τ w),
            ∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ w : ({v₀}ᶜ : Finset V), y w.1 = τ w),
              term x y := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [← sum_filter_add_sum_filter_not univ
          (fun y : V → Fin q ↦ ∀ w : ({v₀}ᶜ : Finset V), y w.1 = τ w) (term x)]
        refine add_eq_left.mpr (sum_eq_zero fun y hy ↦ ?_)
        dsimp [term]; split_ifs with h
        · exfalso; refine (mem_filter.mp hy).2 fun w ↦ ?_
          obtain ⟨z, _, huniq⟩ := recoloringAdj_iff_existsUnique.mp h.2.2.1
          have hne : w.1 ≠ v₀ := notMem_singleton.mp (mem_compl.mp w.2)
          have hxyw : x w.1 = y w.1 := by_contra fun hneq ↦
            hne ((huniq w.1 hneq).trans (huniq v₀ h.2.2.2).symm)
          exact hxyw.symm.trans ((mem_filter.mp hx).2 w)
        · rfl
      rw [hfilt]
      by_cases hτ : pinMass μ {v₀}ᶜ τ = 0
      · simp only [marginalSpinDist_def, hτ, zero_mul, mul_zero]
        exact (sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (h.1.ne' (eq_zero_of_pinMass_eq_zero hμ.nonneg hτ
            (mem_filter.mp hx).2))).le
      · have hτ_pos : 0 < pinMass μ {v₀}ᶜ τ :=
          lt_of_le_of_ne (pinMass_nonneg hμ.nonneg _ _) (Ne.symm hτ)
        have hν := isProbDist_condSpinDist hμ hτ_pos
        rw [marginalSpinDist_def, spinVar_eq_half_double_sum hν]
        have hhalf : 2 * (pinMass μ {v₀}ᶜ τ * ((1 / 2 : ℝ) * ∑ x, ∑ y,
            condSpinDist μ {v₀}ᶜ τ x * condSpinDist μ {v₀}ᶜ τ y * (g x - g y) ^ 2)) =
            ∑ x, ∑ y, pinMass μ {v₀}ᶜ τ * condSpinDist μ {v₀}ᶜ τ x *
              condSpinDist μ {v₀}ᶜ τ y * (g x - g y) ^ 2 := by
          rw [show 2 * (pinMass μ {v₀}ᶜ τ * ((1 / 2 : ℝ) * ∑ x, ∑ y,
              condSpinDist μ {v₀}ᶜ τ x * condSpinDist μ {v₀}ᶜ τ y * (g x - g y) ^ 2)) =
              pinMass μ {v₀}ᶜ τ * ∑ x, ∑ y,
              condSpinDist μ {v₀}ᶜ τ x * condSpinDist μ {v₀}ᶜ τ y * (g x - g y) ^ 2 by ring,
            mul_sum]
          exact sum_congr rfl fun _ _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hhalf]
        have hfxy_nn (x y : V → Fin q) : 0 ≤ pinMass μ {v₀}ᶜ τ * condSpinDist μ {v₀}ᶜ τ x *
            condSpinDist μ {v₀}ᶜ τ y * (g x - g y) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hτ_pos.le (condSpinDist_nonneg hμ.nonneg _ _ _))
            (condSpinDist_nonneg hμ.nonneg _ _ _)) (sq_nonneg _)
        refine (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ ?_).trans
          ((sum_le_sum fun x _ ↦ sum_le_univ_sum_of_nonneg fun y ↦ hfxy_nn x y).trans
            (sum_le_univ_sum_of_nonneg fun x ↦ sum_nonneg fun y _ ↦ hfxy_nn x y))
        dsimp [term]; split_ifs with h
        · have hxτ := (mem_filter.mp hx).2; have hyτ := (mem_filter.mp hy).2
          have hbu : b ^ k ≤ μ x := pow_card_le_of_isMarginallyBounded hμ hb.le hmb h.1
          have hm_pos : 0 < singleSiteMarginal (condSpinDist μ {v₀}ᶜ τ) v₀ (y v₀) := by
            rw [singleSiteMarginal_compl_singleton v₀ τ hyτ,
              condSpinDist_apply_of μ {v₀}ᶜ τ hyτ]; exact div_pos h.2.1 hτ_pos
          have hmv : b ≤ condSpinDist μ {v₀}ᶜ τ y := by
            rw [← singleSiteMarginal_compl_singleton v₀ τ hyτ]
            exact (hmb {v₀}ᶜ τ hτ_pos v₀ (by simp) (y v₀)).resolve_left hm_pos.ne'
          have hw_ge : b ^ (k + 1) ≤ pinMass μ {v₀}ᶜ τ * condSpinDist μ {v₀}ᶜ τ x *
              condSpinDist μ {v₀}ᶜ τ y := by
            rw [condSpinDist_apply_of μ {v₀}ᶜ τ hxτ, mul_div_cancel₀ _ hτ_pos.ne', pow_succ]
            exact mul_le_mul hbu hmv hb.le h.1.le
          exact mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
        · exact hfxy_nn x y
    rw [hsplit_E, mul_sum]
    exact (sum_le_sum fun v₀ _ ↦ hsite v₀).trans_eq (mul_sum _ _ _).symm
  have hEdir_le' : E_dir ≤ 2 * b ^ (-(k + 1 : ℤ)) * ∑ v₀ : V, condSpinVar μ {v₀} g := by
    have hdiv : E_dir ≤ (2 * ∑ v₀ : V, condSpinVar μ {v₀} g) / b ^ (k + 1) :=
      (le_div_iff₀ (pow_pos hb (k + 1))).mpr (by linarith [hEdir_le])
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]; push_cast; ring
  calc spinVar μ g ≤ (1 / 2 : ℝ) * b ^ (-(k : ℤ)) * E_dir := hvar_le
    _ ≤ (1 / 2 : ℝ) * b ^ (-(k : ℤ)) * (2 * b ^ (-(k + 1 : ℤ)) * ∑ v₀ : V, condSpinVar μ {v₀} g) :=
        mul_le_mul_of_nonneg_left hEdir_le' (by positivity)
    _ = b ^ (-(2 * (k : ℤ) + 1)) * ∑ v₀ : V, condSpinVar μ {v₀} g := by
        rw [show (-(2 * (k : ℤ) + 1) : ℤ) = -(k : ℤ) + -(k + 1 : ℤ) by ring, zpow_add₀ hb.ne']; ring

private lemma condSpinVar_sqrt_le_condSpinEnt {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (S : Finset V) {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    condSpinVar μ S (fun x ↦ √(f x)) ≤ condSpinEnt μ S f := by
  refine sum_le_sum fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · simp [marginalSpinDist_def, h0]
  · exact mul_le_mul_of_nonneg_left (spinVar_sqrt_le_spinEnt
      (isProbDist_condSpinDist hμ (lt_of_le_of_ne (pinMass_nonneg hμ.nonneg _ _) (Ne.symm h0))) hf)
      (pinMass_nonneg hμ.nonneg _ _)

private lemma condSpinEnt_univ_singleton {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (hcard : Fintype.card V = 1) (v₀ : V) (f : (V → Fin q) → ℝ) :
    condSpinEnt μ {v₀} f = spinEnt μ f := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have absurd_compl (w : ↥({v₀}ᶜ : Finset V)) : False :=
    (notMem_singleton.mp (mem_compl.mp w.2)) (Subsingleton.elim w.1 v₀)
  let τ₀ : (({v₀} : Finset V)ᶜ : Finset V) → Fin q :=
    fun w ↦ False.elim (absurd_compl w)
  rw [condSpinEnt_def, sum_eq_single τ₀ (fun τ _ hne ↦ by
    exfalso; apply hne; ext w; exact False.elim (absurd_compl w))
    (fun h ↦ absurd (mem_univ τ₀) h), marginalSpinDist_def]
  have hmass : pinMass μ {v₀}ᶜ τ₀ = 1 := by
    rw [pinMass_def, filter_true_of_mem fun x _ w ↦ False.elim (absurd_compl w)]
    exact hμ.sum_eq_one
  have hcond : condSpinDist μ {v₀}ᶜ τ₀ = μ := by
    ext x; rw [condSpinDist_def, hmass]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun w ↦ False.elim (absurd_compl w)) h, div_one]
  rw [hmass, one_mul, hcond]

/-- **Lemma (`lem:marginal-boundedness-to-entropic-factorization`, `[CLV26, Lemma 4.2]`)**:
on `k = Fintype.card V ≥ 1` coordinates, connected conditional supports and `b`-marginal
boundedness (`0 < b ≤ 1/2`) yield single-site entropic factorization with factor
`4 * b^(-(3k+1))`. -/
theorem entropic_factorization_of_isMarginallyBounded {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (hk : 1 ≤ Fintype.card V) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hmb : IsMarginallyBounded μ b) (hconn : HasConnectedCondSupports μ)
    {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    spinEnt μ f ≤ 4 * b ^ (-(3 * (Fintype.card V : ℤ) + 1)) * ∑ v : V, condSpinEnt μ {v} f := by
  let k := Fintype.card V
  have hbi : 2 ≤ b⁻¹ := by rw [le_inv_comm₀ (by positivity) hb0]; linarith
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hsum : ∑ v : V, condSpinEnt μ {v} f = spinEnt μ f := by
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [sum_eq_single v₀ (fun v _ hne ↦ absurd (Subsingleton.elim v v₀) hne)
        (fun h ↦ absurd (mem_univ v₀) h)]
      exact condSpinEnt_univ_singleton hμ hk1.symm v₀ f
    have h4 : 1 ≤ 4 * b ^ (-(3 * (Fintype.card V : ℤ) + 1)) := by
      rw [← hk1, show (-(3 * ((1 : ℕ) : ℤ) + 1) : ℤ) = -(4 : ℕ) by norm_num, zpow_neg,
        zpow_natCast, ← inv_pow]
      have : (2 : ℝ) ^ 4 ≤ (b⁻¹) ^ 4 := pow_le_pow_left₀ (by norm_num) hbi 4
      nlinarith
    rw [hsum]; exact le_mul_of_one_le_left (spinEnt_nonneg hμ hf) h4
  · have hM_gt : 1 < b ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      have h2k : (2 : ℝ) ^ k ≤ (b⁻¹) ^ k := pow_le_pow_left₀ (by norm_num) hbi k
      have hpow : (2 : ℝ) < 2 ^ k := by
        have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
        exact_mod_cast (by omega : 2 < 2 ^ k)
      linarith
    have hlsi := spinEnt_le_log_mul_spinVar hμ (M := b ^ (-(k : ℤ))) hM_gt (fun x hx ↦ by
      rw [one_div, zpow_neg, inv_inv, zpow_natCast]
      exact pow_card_le_of_isMarginallyBounded hμ hb0.le hmb hx) hf
    have hpoin :=
      spinVar_le_of_isMarginallyBounded_of_hasConnected hμ hb0 hmb hconn (fun x ↦ √(f x))
    have hvar_ent : ∑ v : V, condSpinVar μ {v} (fun x ↦ √(f x)) ≤ ∑ v : V, condSpinEnt μ {v} f :=
      sum_le_sum fun v _ ↦ condSpinVar_sqrt_le_condSpinEnt hμ {v} hf
    have hconst : 2 * (2 + Real.log (b ^ (-(k : ℤ)))) * b ^ (-(2 * (k : ℤ) + 1)) ≤
        4 * b ^ (-(3 * (k : ℤ) + 1)) := by
      have hlog : Real.log (b ^ (-(k : ℤ))) = (k : ℝ) * Real.log (b⁻¹) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, Real.log_pow]
      have hbern : 1 + (k : ℝ) * (b⁻¹ - 1) ≤ (b⁻¹) ^ k :=
        (one_add_mul_le_pow (a := b⁻¹ - 1) (by linarith) k).trans_eq (by rw [add_sub_cancel])
      have hlog_le : Real.log (b⁻¹) ≤ b⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hb0)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2k : 2 + (k : ℝ) * Real.log (b⁻¹) ≤ 2 * (b⁻¹) ^ k := by
        change 2 + (Fintype.card V : ℝ) * Real.log (b⁻¹) ≤ 2 * (b⁻¹) ^ (Fintype.card V)
        have hbern' : 1 + (Fintype.card V : ℝ) * (b⁻¹ - 1) ≤ (b⁻¹) ^ (Fintype.card V) := hbern
        have hk0' : (0 : ℝ) ≤ (Fintype.card V : ℝ) := hk0
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hk0',
          mul_nonneg hk0' (by linarith : 0 ≤ b⁻¹ - 1)]
      have h2k' : 2 * (2 + (k : ℝ) * Real.log (b⁻¹)) ≤ 4 * (b⁻¹) ^ k := by linarith
      rw [hlog]
      refine (mul_le_mul_of_nonneg_right h2k' (zpow_nonneg hb0.le _)).trans_eq ?_
      rw [inv_pow, ← zpow_natCast, ← zpow_neg,
        show (-(3 * (k : ℤ) + 1) : ℤ) = -(k : ℤ) + -(2 * (k : ℤ) + 1) by ring,
        zpow_add₀ hb0.ne']; ring
    have hlog_nn : 0 ≤ 2 + Real.log (b ^ (-(k : ℤ))) := by linarith [Real.log_pos hM_gt]
    calc spinEnt μ f ≤ 2 * (2 + Real.log (b ^ (-(k : ℤ)))) * spinVar μ (fun x ↦ √(f x)) := hlsi
      _ ≤ 2 * (2 + Real.log (b ^ (-(k : ℤ)))) *
          (b ^ (-(2 * (k : ℤ) + 1)) * ∑ v : V, condSpinVar μ {v} (fun x ↦ √(f x))) :=
          mul_le_mul_of_nonneg_left hpoin (by positivity)
      _ ≤ 2 * (2 + Real.log (b ^ (-(k : ℤ)))) *
          (b ^ (-(2 * (k : ℤ) + 1)) * ∑ v : V, condSpinEnt μ {v} f) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_ent (zpow_nonneg hb0.le _))
            (by positivity)
      _ = (2 * (2 + Real.log (b ^ (-(k : ℤ)))) * b ^ (-(2 * (k : ℤ) + 1))) *
          ∑ v : V, condSpinEnt μ {v} f := by ring
      _ ≤ 4 * b ^ (-(3 * (k : ℤ) + 1)) * ∑ v : V, condSpinEnt μ {v} f :=
          mul_le_mul_of_nonneg_right hconst (sum_nonneg fun v _ ↦ condSpinEnt_nonneg hμ {v} hf)

end SmallDimEntropicFactorization

end Papers.arxiv_2610_25391
