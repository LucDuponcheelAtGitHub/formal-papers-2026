module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.DeepLinkExpansion
public import Papers.arxiv_2610_09506.EntropyMixing
public import Papers.arxiv_2610_09506.RandomTranspositionsL2

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Unrestricted Pairing Resampling Kernels and $\ell^2$ Mixing Bounds

This module develops the unrestricted and $\alpha$-lazy two-pair resampling Markov kernels
$\mathbf{K}$ and $\mathbf{K}_\alpha$ on all stub pairings $\mathcal{P}$, their intertwining with
the lazy random transposition walk $\widetilde{\mathbf{K}}$ on $\mathrm{Equiv.Perm}(S)$, and the
continuous-time and discrete-time $\ell^2$ mixing bounds from `v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.pushforwardProb`,
  `Papers.arxiv_2610_09506.relEntropy_pushforward_le`,
  `Papers.arxiv_2610_09506.relEntropy_pow_antitone`.
- `Papers.arxiv_2610_09506.pairingResampleKernel`,
  `Papers.arxiv_2610_09506.lazyPairingResampleKernel`,
  `Papers.arxiv_2610_09506.lazyPairingResampleKernel_props`.
- `Papers.arxiv_2610_09506.sum_lazyPermKernel_fiber`,
  `Papers.arxiv_2610_09506.pairingResampleKernel_heat_l2_le_one`,
  `Papers.arxiv_2610_09506.lazyPairingResampleKernel_pow_l2_le_one`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - `\label{eq:pairing-projection}` and the continuous-to-discrete $\ell^2$ reduction inside
    `\label{prop:two-edge-entropy-bound}` and `\label{cor:classical-switch-mixing}`:
    `pairingResampleKernel`, `lazyPairingResampleKernel`, `sum_lazyPermKernel_fiber`,
    `pairingResampleKernel_heat_l2_le_one`, `lazyPairingResampleKernel_pow_l2_le_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Generic Relative-Entropy Monotonicity Helpers -/

section EntropyHelpers

/-- Pushforward of a probability vector $\mu : A \to \mathbb{R}$ along $g : A \to B$. -/
def pushforwardProb {A B : Type*} [Fintype A] [DecidableEq B] (g : A → B) (μ : A → ℝ) (b : B) :
    ℝ :=
  ∑ a ∈ univ.filter (fun a ↦ g a = b), μ a

lemma pushforwardProb_apply {A B : Type*} [Fintype A] [DecidableEq B]
    (g : A → B) (μ : A → ℝ) (b : B) :
    pushforwardProb g μ b = ∑ a ∈ univ.filter (fun a ↦ g a = b), μ a := by
  unfold pushforwardProb; rfl

lemma isProbDist_pushforwardProb {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) {μ : A → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (pushforwardProb g μ) := by
  refine ⟨fun b ↦ sum_nonneg fun a _ ↦ hμ.nonneg a, ?_⟩
  unfold pushforwardProb
  rw [sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _), hμ.sum_eq_one]

/-- Data-processing / log-sum contraction of `relEntropy` under pushforward along $g : A \to B$. -/
theorem relEntropy_pushforward_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) {μ ν : A → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hac : ∀ a : A, 0 < μ a → 0 < ν a) :
    relEntropy (pushforwardProb g μ) (pushforwardProb g ν) ≤ relEntropy μ ν := by
  classical
  have hpush_μ := isProbDist_pushforwardProb g hμ
  have hac_push : ∀ b : B, 0 < pushforwardProb g μ b → 0 < pushforwardProb g ν b := by
    intro b hb
    unfold pushforwardProb at hb ⊢
    obtain ⟨a, ha_mem, ha_pos⟩ : ∃ a ∈ univ.filter (fun a ↦ g a = b), 0 < μ a := by
      by_contra hall
      push Not at hall
      linarith [sum_nonpos hall]
    exact sum_pos' (fun x _ ↦ hν.nonneg x) ⟨a, ha_mem, hac a ha_pos⟩
  rw [relEntropy_of_ac hac_push, relEntropy_of_ac hac]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb_le : ∀ b : B,
      pushforwardProb g μ b * Real.log (pushforwardProb g μ b / pushforwardProb g ν b) ≤
        ∑ a ∈ univ.filter (fun a ↦ g a = b ∧ 0 < μ a), μ a * Real.log (μ a / ν a) := by
    intro b
    by_cases hb0 : 0 < pushforwardProb g μ b
    · let Tb := univ.filter (fun a : A ↦ g a = b ∧ 0 < μ a)
      have hμ_eq : pushforwardProb g μ b = ∑ a ∈ Tb, μ a := by
        unfold pushforwardProb
        symm
        refine sum_subset (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩)
          fun a ha hnot ↦ ?_
        have hgb : g a = b := (mem_filter.mp ha).2
        have hle : μ a ≤ 0 := not_lt.mp fun hgt ↦
          hnot (mem_filter.mpr ⟨mem_univ _, ⟨hgb, hgt⟩⟩)
        exact le_antisymm hle (hμ.nonneg a)
      have hA_pos : 0 < ∑ a ∈ Tb, μ a := hμ_eq ▸ hb0
      have hTb_ne : Tb.Nonempty := nonempty_of_ne_empty fun he ↦ by simp [he] at hA_pos
      have hb_pos : ∀ a ∈ Tb, 0 < ν a := fun a ha ↦ hac a (mem_filter.mp ha).2.2
      have hν_ge : ∑ a ∈ Tb, ν a ≤ pushforwardProb g ν b := by
        unfold pushforwardProb
        exact sum_le_sum_of_subset_of_nonneg
          (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩)
          fun a _ _ ↦ hν.nonneg a
      have hmono :
          (∑ a ∈ Tb, μ a) * Real.log ((∑ a ∈ Tb, μ a) / pushforwardProb g ν b) ≤
            (∑ a ∈ Tb, μ a) * Real.log ((∑ a ∈ Tb, μ a) / ∑ a ∈ Tb, ν a) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hA_pos (hac_push b hb0))
            (div_le_div_of_nonneg_left hA_pos.le (sum_pos hb_pos hTb_ne) hν_ge))
          hA_pos.le
      rw [hμ_eq]
      exact hmono.trans
        (finset_log_sum_inequality Tb (fun a ha ↦ (mem_filter.mp ha).2.2) hb_pos)
    · have hb_eq0 : pushforwardProb g μ b = 0 :=
        le_antisymm (not_lt.mp hb0) (hpush_μ.nonneg b)
      have hemp : univ.filter (fun a : A ↦ g a = b ∧ 0 < μ a) = ∅ := by
        ext a; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨hg, hpos⟩
        have hle : μ a ≤ pushforwardProb g μ b := by
          unfold pushforwardProb
          exact single_le_sum (fun x _ ↦ hμ.nonneg x) (mem_filter.mpr ⟨mem_univ _, hg⟩)
        linarith
      rw [hb_eq0, hemp]; simp
  refine (sum_le_sum fun b _ ↦ hb_le b).trans_eq ?_
  have hpart :
      (∑ b : B, ∑ a ∈ univ.filter (fun a : A ↦ g a = b ∧ 0 < μ a),
        μ a * Real.log (μ a / ν a)) =
      ∑ a ∈ univ.filter (fun a : A ↦ 0 < μ a), μ a * Real.log (μ a / ν a) := by
    rw [← sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun b _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext a; simp [and_comm]
  rw [hpart]
  refine sum_subset (subset_univ _) fun a _ hnot ↦ ?_
  have h0 : μ a = 0 := le_antisymm
    (not_lt.mp fun hgt ↦ hnot (mem_filter.mpr ⟨mem_univ _, hgt⟩)) (hμ.nonneg a)
  simp [h0]

/-- Monotonicity $D(P^{s+1}(x, \cdot) \,\Vert\, \pi) \le D(P^s(x, \cdot) \,\Vert\, \pi)$ for any
stochastic matrix $P$ with stationary distribution $\pi$. -/
theorem relEntropy_pow_antitone {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} {π : Y → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (x : Y) :
    Antitone (fun s : ℕ ↦ relEntropy ((P ^ s) x) π) := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  have hrow_s : IsProbDist ((P ^ s) x) := ⟨(hP.pow s).nonneg x, (hP.pow s).row_sum x⟩
  have hrow_succ : (P ^ (s + 1)) x = ((P ^ s) x) ᵥ* P := by
    ext y; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hπ_push : π ᵥ* P = π := hstat
  have hcr := entropy_chain_rule hP hP hrow_s hπ
  rw [← hrow_succ, hπ_push] at hcr
  have hself : ∀ z : Y, relEntropy (P z) (P z) = 0 := fun z ↦
    (relEntropy_eq_zero_iff ⟨hP.nonneg z, hP.row_sum z⟩ ⟨hP.nonneg z, hP.row_sum z⟩).mpr rfl
  simpa [hself] using hcr

end EntropyHelpers

/-! ### 2. Unrestricted and Lazy Two-Pair Resampling Kernels $\mathbf{K}$ and $\mathbf{K}_\alpha$ -/

/-- Unrestricted two-pair resampling kernel $\mathbf{K}$ on `Pairing S` ($|S| = 2m, m \ge 2$):
from $X \in \mathcal{P}$, uniformly choose an $(m - 2)$-subset $U \subseteq X.\mathrm{pairs}$ and
resample the remaining two pairs uniformly among the $3$ completions containing $U$. -/
noncomputable def pairingResampleKernel (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (Pairing S) (Pairing S) ℝ :=
  let m := Fintype.card S / 2
  Matrix.of fun X Y ↦
    (1 / (3 * (Nat.choose m 2 : ℝ))) *
      ∑ U ∈ powersetCard (m - 2) X.pairs, if U ⊆ Y.pairs then 1 else 0

/-- $\alpha$-lazy two-pair resampling kernel $\mathbf{K}_\alpha = (1 - \alpha)\mathbf{I} +
\alpha \mathbf{K}$. -/
noncomputable def lazyPairingResampleKernel (S : Type*) [Fintype S] [DecidableEq S] (α : ℝ) :
    Matrix (Pairing S) (Pairing S) ℝ :=
  (1 - α) • (1 : Matrix (Pairing S) (Pairing S) ℝ) + α • pairingResampleKernel S

section PairingResampleKernel
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma pairingResampleKernel_apply (X Y : Pairing S) :
    pairingResampleKernel S X Y =
      (1 / (3 * (Nat.choose (Fintype.card S / 2) 2 : ℝ))) *
        ∑ U ∈ powersetCard (Fintype.card S / 2 - 2) X.pairs,
          if U ⊆ Y.pairs then 1 else 0 := by
  unfold pairingResampleKernel; rfl

lemma lazyPairingResampleKernel_apply (α : ℝ) (X Y : Pairing S) :
    lazyPairingResampleKernel S α X Y =
      (1 - α) * (if X = Y then 1 else 0) + α * pairingResampleKernel S X Y := by
  unfold lazyPairingResampleKernel
  simp [Matrix.one_apply]

lemma lazyPairingResampleKernel_one :
    lazyPairingResampleKernel S 1 = pairingResampleKernel S := by
  unfold lazyPairingResampleKernel; simp

/-- Every pairing $X$ on $|S| = 2m$ elements has `X.pairs.card = m`. -/
lemma card_pairs_eq {m : ℕ} (hS : Fintype.card S = 2 * m) (X : Pairing S) :
    X.pairs.card = m := by
  have h := X.two_mul_card_pairs
  omega

/-- Symmetric common-subset expansion of `pairingResampleKernel`:
$\mathbf{K}(X, Y) = \frac{1}{3\binom{m}{2}} \sum_{|U| = m - 2} \mathbf{1}_{U \subseteq X}
\mathbf{1}_{U \subseteq Y}$. -/
theorem pairingResampleKernel_eq_common_subsets {m : ℕ} (hS : Fintype.card S = 2 * m)
    (X Y : Pairing S) :
    pairingResampleKernel S X Y =
      (1 / (3 * (Nat.choose m 2 : ℝ))) *
        ∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
          if U ⊆ X.pairs ∧ U ⊆ Y.pairs then 1 else 0 := by
  rw [pairingResampleKernel_apply, show Fintype.card S / 2 = m by omega]
  congr 1
  have hsub : powersetCard (m - 2) X.pairs ⊆ powersetCard (m - 2) (univ : Finset (Sym2 S)) :=
    powersetCard_mono (subset_univ _)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun U hU ↦ ?_
    have hUX := (mem_powersetCard.mp hU).1
    simp [hUX]
  · intro U hU hnot
    have hnotX : ¬ U ⊆ X.pairs := fun hx ↦
      hnot (mem_powersetCard.mpr ⟨hx, (mem_powersetCard.mp hU).2⟩)
    simp [hnotX]

theorem pairingResampleKernel_symm {m : ℕ} (hS : Fintype.card S = 2 * m)
    (X Y : Pairing S) :
    pairingResampleKernel S X Y = pairingResampleKernel S Y X := by
  rw [pairingResampleKernel_eq_common_subsets hS, pairingResampleKernel_eq_common_subsets hS]
  congr 1
  exact sum_congr rfl fun U _ ↦ by
    by_cases h1 : U ⊆ X.pairs <;> by_cases h2 : U ⊆ Y.pairs <;> simp [h1, h2]

theorem isHermitian_pairingResampleKernel {m : ℕ} (hS : Fintype.card S = 2 * m) :
    (pairingResampleKernel S).IsHermitian := by
  ext X Y
  exact pairingResampleKernel_symm hS Y X

private lemma superset_three_completions {X : Pairing S} {p₁ q₁ p₂ q₂ : S}
    (hp₁ : X.partner p₁ = q₁) (hp₂ : X.partner p₂ = q₂)
    (hγ_ne : s(p₁, q₁) ≠ s(p₂, q₂))
    {U : Finset (Sym2 S)} (hUX : U ⊆ X.pairs)
    (hU_eq : U = X.pairs \ {s(p₁, q₁), s(p₂, q₂)}) :
    univ.filter (fun Y : Pairing S ↦ U ⊆ Y.pairs) =
      {X, X.transpose q₁ p₂, X.transpose q₁ q₂} := by
  have hq₁ : X.partner q₁ = p₁ := by rw [← hp₁, X.partner_partner]
  have hq₂ : X.partner q₂ = p₂ := by rw [← hp₂, X.partner_partner]
  have hp₁q₁ : p₁ ≠ q₁ := fun h ↦ X.loopless p₁ (hp₁.trans h.symm)
  have hp₁p₂ : p₁ ≠ p₂ := fun h ↦ by subst h; exact hγ_ne (by rw [← hp₁, ← hp₂])
  have hp₁q₂ : p₁ ≠ q₂ := fun h ↦ by subst h; exact hγ_ne (by rw [← hp₁, hq₂, Sym2.eq_swap])
  have hq₁p₂ : q₁ ≠ p₂ := fun h ↦ by subst h; exact hγ_ne (by rw [← hp₂, hq₁, Sym2.eq_swap])
  have hq₁q₂ : q₁ ≠ q₂ := fun h ↦
    hp₁p₂ (X.partner_bijective.injective (hp₁.trans (h.trans hp₂.symm)))
  have hnot1 : s(q₁, p₂) ∉ X.pairs := by rw [X.mem_pairs_iff, hq₁]; exact hp₁p₂
  have hnot2 : s(q₁, q₂) ∉ X.pairs := by rw [X.mem_pairs_iff, hq₁]; exact hp₁q₂
  obtain ⟨_, _, hpairs1⟩ := X.transpose_pairs_of_notMem hq₁p₂ hnot1
  obtain ⟨_, _, hpairs2⟩ := X.transpose_pairs_of_notMem hq₁q₂ hnot2
  rw [hq₁, hp₂, Sym2.eq_swap (a := q₁) (b := p₁)] at hpairs1
  rw [hq₁, hq₂, Sym2.eq_swap (a := q₁) (b := p₁), Sym2.eq_swap (a := q₂) (b := p₂)] at hpairs2
  ext Y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun hUY ↦ ?_, fun hY ↦ ?_⟩
  · have hagree : ∀ s : S, s ∉ ({p₁, q₁, p₂, q₂} : Finset S) → Y.partner s = X.partner s := by
      intro s hs
      have hsX : s(s, X.partner s) ∈ X.pairs := (X.mem_pairs_iff s _).mpr rfl
      have hs_not2 : s(s, X.partner s) ∉ ({s(p₁, q₁), s(p₂, q₂)} : Finset (Sym2 S)) := by
        simp only [mem_insert, mem_singleton, not_or] at hs ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hs
        refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
        · rcases Sym2.eq_iff.mp hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
        · rcases Sym2.eq_iff.mp hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      exact (Y.mem_pairs_iff s _).mp (hUY (hU_eq ▸ mem_sdiff.mpr ⟨hsX, hs_not2⟩))
    have hp₁_in : Y.partner p₁ ∈ ({q₁, p₂, q₂} : Finset S) := by
      by_contra hnot3
      have hnot4 : Y.partner p₁ ∉ ({p₁, q₁, p₂, q₂} : Finset S) := by
        simp only [mem_insert, mem_singleton, not_or] at hnot3 ⊢
        exact ⟨Y.loopless p₁, hnot3.1, hnot3.2.1, hnot3.2.2⟩
      have hback := hagree (Y.partner p₁) hnot4
      rw [Y.partner_partner] at hback
      have h := congrArg X.partner hback
      rw [hp₁, X.partner_partner] at h
      rw [← h] at hnot3
      exact hnot3 (by simp)
    rcases mem_insert.mp hp₁_in with hYp₁ | hp₁_23
    · left
      have hYq₁ : Y.partner q₁ = p₁ := by rw [← hYp₁, Y.partner_partner]
      have hYp₂ : Y.partner p₂ = q₂ := by
        by_contra hne_q₂
        have hnot4 : Y.partner p₂ ∉ ({p₁, q₁, p₂, q₂} : Finset S) := by
          simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h ↦ hq₁p₂ (Y.partner_bijective.injective (h.trans hYq₁.symm)).symm,
            fun h ↦ hp₁p₂ (Y.partner_bijective.injective (hYp₁.trans h.symm)),
            Y.loopless p₂, hne_q₂⟩
        have hback := hagree (Y.partner p₂) hnot4
        rw [Y.partner_partner] at hback
        have h := congrArg X.partner hback
        rw [hp₂, X.partner_partner] at h
        exact hne_q₂ h.symm
      have hYq₂ : Y.partner q₂ = p₂ := by rw [← hYp₂, Y.partner_partner]
      ext s
      by_cases hs : s ∈ ({p₁, q₁, p₂, q₂} : Finset S)
      · simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp [hYp₁, hYq₁, hYp₂, hYq₂, hp₁, hq₁, hp₂, hq₂]
      · exact hagree s hs
    · rcases mem_insert.mp hp₁_23 with hYp₁ | hYp₁_s
      · right; left
        have hYp₂ : Y.partner p₂ = p₁ := by rw [← hYp₁, Y.partner_partner]
        have hYq₁ : Y.partner q₁ = q₂ := by
          by_contra hne_q₂
          have hnot4 : Y.partner q₁ ∉ ({p₁, q₁, p₂, q₂} : Finset S) := by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h ↦ hq₁p₂ (Y.partner_bijective.injective (h.trans hYp₂.symm)),
              Y.loopless q₁,
              fun h ↦ hp₁q₁.symm (Y.partner_bijective.injective (h.trans hYp₁.symm)),
              hne_q₂⟩
          have hback := hagree (Y.partner q₁) hnot4
          rw [Y.partner_partner] at hback
          have h := congrArg X.partner hback
          rw [hq₁, X.partner_partner] at h
          rw [← h] at hnot4
          exact hnot4 (by simp)
        have hYq₂ : Y.partner q₂ = q₁ := by rw [← hYq₁, Y.partner_partner]
        obtain ⟨h1a, h1b, h1c, h1d, h1o⟩ := X.transpose_partner_of_notMem hnot1
        rw [hp₂] at h1a h1d h1o
        rw [hq₁] at h1b h1c h1o
        ext s
        by_cases hs : s ∈ ({p₁, q₁, p₂, q₂} : Finset S)
        · simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · exact hYp₁.trans h1c.symm
          · exact hYq₁.trans h1a.symm
          · exact hYp₂.trans h1b.symm
          · exact hYq₂.trans h1d.symm
        · simp only [mem_insert, mem_singleton, not_or] at hs
          exact (hagree s (by simp [hs])).trans (h1o s hs.2.1 hs.2.2.1 hs.1 hs.2.2.2).symm
      · right; right
        have hYp₁' : Y.partner p₁ = q₂ := mem_singleton.mp hYp₁_s
        have hYq₂ : Y.partner q₂ = p₁ := by rw [← hYp₁', Y.partner_partner]
        have hYq₁ : Y.partner q₁ = p₂ := by
          by_contra hne_p₂
          have hnot4 : Y.partner q₁ ∉ ({p₁, q₁, p₂, q₂} : Finset S) := by
            simp only [mem_insert, mem_singleton, not_or]
            refine ⟨fun h ↦ hq₁q₂ (Y.partner_bijective.injective (h.trans hYq₂.symm)),
              Y.loopless q₁, hne_p₂,
              fun h ↦ hp₁q₁.symm (Y.partner_bijective.injective (h.trans hYp₁'.symm))⟩
          have hback := hagree (Y.partner q₁) hnot4
          rw [Y.partner_partner] at hback
          have h := congrArg X.partner hback
          rw [hq₁, X.partner_partner] at h
          rw [← h] at hnot4
          exact hnot4 (by simp)
        have hYp₂ : Y.partner p₂ = q₁ := by rw [← hYq₁, Y.partner_partner]
        obtain ⟨h2a, h2b, h2c, h2d, h2o⟩ := X.transpose_partner_of_notMem hnot2
        rw [hq₂] at h2a h2d h2o
        rw [hq₁] at h2b h2c h2o
        ext s
        by_cases hs : s ∈ ({p₁, q₁, p₂, q₂} : Finset S)
        · simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · exact hYp₁'.trans h2c.symm
          · exact hYq₁.trans h2a.symm
          · exact hYp₂.trans h2d.symm
          · exact hYq₂.trans h2b.symm
        · simp only [mem_insert, mem_singleton, not_or] at hs
          exact (hagree s (by simp [hs])).trans (h2o s hs.2.1 hs.2.2.2 hs.1 hs.2.2.1).symm
  · rcases hY with rfl | rfl | rfl
    · exact hUX
    · rw [hpairs1, hU_eq]; exact subset_union_left
    · rw [hpairs2, hU_eq]; exact subset_union_left

/-- Exact count of the $3$ completions of an $(m - 2)$-subset $U \subseteq X.\mathrm{pairs}$
when $|S| = 2m$ ($m \ge 2$). -/
theorem card_pairings_superset_eq_three {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    (X : Pairing S) {U : Finset (Sym2 S)} (hU : U ∈ powersetCard (m - 2) X.pairs) :
    (univ.filter (fun Y : Pairing S ↦ U ⊆ Y.pairs)).card = 3 := by
  obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
  have hXcard := card_pairs_eq hS X
  have hWcard : (X.pairs \ U).card = 2 := by
    rw [card_sdiff_of_subset hUX, hXcard, hUcard]; omega
  obtain ⟨γ₁, γ₂, hγ_ne, hW_eq⟩ := card_eq_two.mp hWcard
  have hγ₁_X : γ₁ ∈ X.pairs := (mem_sdiff.mp (hW_eq ▸ mem_insert_self γ₁ {γ₂})).1
  have hγ₂_X : γ₂ ∈ X.pairs :=
    (mem_sdiff.mp (hW_eq ▸ mem_insert_of_mem (mem_singleton_self γ₂))).1
  induction γ₁ using Sym2.ind with
  | _ p₁ q₁ =>
    induction γ₂ using Sym2.ind with
    | _ p₂ q₂ =>
      have hp₁ : X.partner p₁ = q₁ := (X.mem_pairs_iff p₁ q₁).mp hγ₁_X
      have hp₂ : X.partner p₂ = q₂ := (X.mem_pairs_iff p₂ q₂).mp hγ₂_X
      have hp₁q₁ : p₁ ≠ q₁ := fun h ↦ X.loopless p₁ (hp₁.trans h.symm)
      have hp₂q₂ : p₂ ≠ q₂ := fun h ↦ X.loopless p₂ (hp₂.trans h.symm)
      have hp₁p₂ : p₁ ≠ p₂ := fun h ↦ by subst h; exact hγ_ne (by rw [← hp₁, ← hp₂])
      have hp₁q₂ : p₁ ≠ q₂ := fun h ↦ by
        subst h; exact hγ_ne (by rw [← hp₁, ← hp₂, X.partner_partner, Sym2.eq_swap])
      have hq₁p₂ : q₁ ≠ p₂ := fun h ↦ by
        subst h; exact hγ_ne (by rw [← hp₂, ← hp₁, X.partner_partner, Sym2.eq_swap])
      have hq₁q₂ : q₁ ≠ q₂ := fun h ↦
        hp₁p₂ (X.partner_bijective.injective (hp₁.trans (h.trans hp₂.symm)))
      have hU_eq_sdiff : U = X.pairs \ {s(p₁, q₁), s(p₂, q₂)} := by
        ext α; refine ⟨fun hα ↦ mem_sdiff.mpr ⟨hUX hα, ?_⟩, fun hα ↦ ?_⟩
        · rw [← hW_eq]; exact fun hm ↦ (mem_sdiff.mp hm).2 hα
        · by_contra hnotU
          have hmW : α ∈ X.pairs \ U := mem_sdiff.mpr ⟨(mem_sdiff.mp hα).1, hnotU⟩
          exact (mem_sdiff.mp hα).2 (hW_eq ▸ hmW)
      rw [superset_three_completions hp₁ hp₂ hγ_ne hUX hU_eq_sdiff]
      have hne01 : X ≠ X.transpose q₁ p₂ := fun h ↦ by
        have hp := congrArg (fun Z : Pairing S ↦ Z.partner p₁) h
        rw [hp₁, Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hp₁q₁ hp₁p₂,
          hp₁, Equiv.swap_apply_left] at hp
        exact hq₁p₂ hp
      have hne02 : X ≠ X.transpose q₁ q₂ := fun h ↦ by
        have hp := congrArg (fun Z : Pairing S ↦ Z.partner p₁) h
        rw [hp₁, Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hp₁q₁ hp₁q₂,
          hp₁, Equiv.swap_apply_left] at hp
        exact hq₁q₂ hp
      have hne12 : X.transpose q₁ p₂ ≠ X.transpose q₁ q₂ := fun h ↦ by
        have hp := congrArg (fun Z : Pairing S ↦ Z.partner p₁) h
        rw [Pairing.transpose_partner, Equiv.swap_apply_of_ne_of_ne hp₁q₁ hp₁p₂, hp₁,
          Equiv.swap_apply_left, Pairing.transpose_partner,
          Equiv.swap_apply_of_ne_of_ne hp₁q₁ hp₁q₂, hp₁, Equiv.swap_apply_left] at hp
        exact hp₂q₂ hp
      rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]

private lemma adj_of_ne_of_common_subset {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    {X Y : Pairing S} (hXY : X ≠ Y)
    {U : Finset (Sym2 S)} (hU : U ∈ powersetCard (m - 2) X.pairs) (hUY : U ⊆ Y.pairs) :
    X.Adj Y := by
  obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
  have hXcard := card_pairs_eq hS X
  have hWcard : (X.pairs \ U).card = 2 := by
    rw [card_sdiff_of_subset hUX, hXcard, hUcard]; omega
  have hex : ∃ s : S, Y.partner s ≠ X.partner s := by
    by_contra hall
    push Not at hall
    exact hXY (Pairing.ext (funext fun s ↦ (hall s).symm))
  obtain ⟨p₁, hp₁_ne⟩ := hex
  set q₁ := X.partner p₁
  set r₁ := Y.partner p₁
  have hp₁_notU : s(p₁, q₁) ∉ U := fun hmU ↦
    hp₁_ne ((Y.mem_pairs_iff p₁ q₁).mp (hUY hmU))
  have hr₁_not_U : s(r₁, X.partner r₁) ∉ U := fun hmU ↦ by
    have hYr := (Y.mem_pairs_iff r₁ (X.partner r₁)).mp (hUY hmU)
    have hp₁_eq : X.partner r₁ = p₁ := hYr.symm.trans (Y.partner_partner p₁)
    have hrq : r₁ = q₁ := by dsimp [q₁]; rw [← hp₁_eq, X.partner_partner]
    exact hp₁_ne hrq
  have hqr_ne : q₁ ≠ r₁ := hp₁_ne.symm
  have hnot_qr : s(q₁, r₁) ∉ X.pairs := by
    rw [X.mem_pairs_iff, X.partner_partner]; exact (Y.loopless p₁).symm
  obtain ⟨ht1, ht2, ht3, ht4, hto⟩ := X.transpose_partner_of_notMem hnot_qr
  rw [X.partner_partner] at ht2 ht3 hto
  rw [Pairing.adj_iff_exists_sym2]
  refine ⟨hXY, s(q₁, r₁), Sym2.mk_isDiag_iff.not.mpr hqr_ne, ?_⟩
  rw [Pairing.transposeSym2_mk]
  set p₂ := X.partner r₁
  have hW_two : X.pairs \ U = {s(p₁, q₁), s(r₁, p₂)} := by
    have hsub2 : ({s(p₁, q₁), s(r₁, p₂)} : Finset (Sym2 S)) ⊆ X.pairs \ U := by
      intro α hα
      rcases mem_insert.mp hα with rfl | h2
      · exact mem_sdiff.mpr ⟨(X.mem_pairs_iff p₁ q₁).mpr rfl, hp₁_notU⟩
      · rw [mem_singleton.mp h2]
        exact mem_sdiff.mpr ⟨(X.mem_pairs_iff r₁ p₂).mpr rfl, hr₁_not_U⟩
    have hne2 : s(p₁, q₁) ≠ s(r₁, p₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (Y.loopless p₁) h1.symm
      · exact hqr_ne h2
    exact (eq_of_subset_of_card_le hsub2 (by rw [hWcard, card_pair hne2])).symm
  have hY_q₁ : Y.partner q₁ = p₂ := by
    by_contra hne_p₂
    have hs_U : s(Y.partner q₁, X.partner (Y.partner q₁)) ∈ U := by
      by_contra hnotU'
      have hmW : s(Y.partner q₁, X.partner (Y.partner q₁)) ∈ X.pairs \ U :=
        mem_sdiff.mpr ⟨(X.mem_pairs_iff _ _).mpr rfl, hnotU'⟩
      rw [hW_two] at hmW
      rcases mem_insert.mp hmW with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨hy, _⟩ | ⟨hy, _⟩
        · exact hqr_ne (by rw [← Y.partner_partner q₁, hy])
        · exact Y.loopless q₁ hy
      · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨hy, _⟩ | ⟨hy, _⟩
        · exact X.loopless p₁ (Y.partner_bijective.injective hy)
        · exact hne_p₂ hy
    have hY_self := (Y.mem_pairs_iff _ _).mp (hUY hs_U)
    rw [Y.partner_partner] at hY_self
    have hpY : p₁ = Y.partner q₁ := by
      have h := congrArg X.partner hY_self
      dsimp [q₁] at h
      rwa [X.partner_partner, X.partner_partner] at h
    have hrq : r₁ = q₁ := by
      have h := congrArg Y.partner hpY
      rwa [Y.partner_partner] at h
    exact hp₁_ne hrq
  have hY_p₂ : Y.partner p₂ = q₁ := by rw [← hY_q₁, Y.partner_partner]
  ext s
  by_cases hs4 : s ∈ ({q₁, r₁, p₁, p₂} : Finset S)
  · simp only [mem_insert, mem_singleton] at hs4
    rcases hs4 with rfl | rfl | rfl | rfl
    · exact ht1.trans hY_q₁.symm
    · exact ht2.trans (Y.partner_partner p₁).symm
    · exact ht3
    · exact ht4.trans hY_p₂.symm
  · simp only [mem_insert, mem_singleton, not_or] at hs4
    have hsU : s(s, X.partner s) ∈ U := by
      by_contra hnotU'
      have hmW : s(s, X.partner s) ∈ X.pairs \ U :=
        mem_sdiff.mpr ⟨(X.mem_pairs_iff _ _).mpr rfl, hnotU'⟩
      rw [hW_two] at hmW
      rcases mem_insert.mp hmW with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
      · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    exact (hto s hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2).trans
      ((Y.mem_pairs_iff s _).mp (hUY hsU)).symm

/-- Explicit matrix entries of `pairingResampleKernel S` for $|S| = 2m, m \ge 2$:
$\mathbf{K}(X, X) = 1/3$, $\mathbf{K}(X, Y) = 1 / (3\binom{m}{2})$ when `X.Adj Y`, and $0$
otherwise. -/
theorem pairingResampleKernel_eq_cases {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    (X Y : Pairing S) :
    pairingResampleKernel S X Y =
      if X = Y then 1 / 3
      else if X.Adj Y then 1 / (3 * (Nat.choose m 2 : ℝ))
      else 0 := by
  have hch_pos : (0 : ℝ) < Nat.choose m 2 := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hXcard := card_pairs_eq hS X
  rw [pairingResampleKernel_apply, show Fintype.card S / 2 = m by omega]
  by_cases hXY : X = Y
  · subst hXY
    simp only [↓reduceIte]
    have hall : ∀ U ∈ powersetCard (m - 2) X.pairs, (if U ⊆ X.pairs then (1 : ℝ) else 0) = 1 :=
      fun U hU ↦ ite_eq_left (mem_powersetCard.mp hU).1
    rw [sum_congr rfl hall, sum_const, card_powersetCard, hXcard, nsmul_eq_mul, mul_one,
      Nat.choose_symm hm]
    field_simp [hch_pos.ne']
  · simp only [hXY, ↓reduceIte]
    by_cases hadj : X.Adj Y
    · simp only [hadj, ↓reduceIte]
      obtain ⟨_, α, hnd, rfl⟩ := (Pairing.adj_iff_exists_sym2 X Y).mp hadj
      induction α using Sym2.ind with
      | _ v u =>
        rw [Pairing.transposeSym2_mk] at hXY ⊢
        have hvu_ne : v ≠ u := Sym2.mk_isDiag_iff.not.mp hnd
        have hnot : s(v, u) ∉ X.pairs := fun hm_in ↦ hXY (X.transpose_eq_self_of_mem hm_in).symm
        obtain ⟨_, hrem, hpairs_tr⟩ := X.transpose_pairs_of_notMem hvu_ne hnot
        let U₀ := X.pairs \ {s(v, X.partner v), s(u, X.partner u)}
        have hne_rem : s(v, X.partner v) ≠ s(u, X.partner u) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact hvu_ne rfl
          · exact hnot ((X.mem_pairs_iff v u).mpr h2)
        have hsub_rem : ({s(v, X.partner v), s(u, X.partner u)} : Finset (Sym2 S)) ⊆ X.pairs := by
          intro α hα
          rcases mem_insert.mp hα with rfl | h2
          · exact (X.mem_pairs_iff v _).mpr rfl
          · rw [mem_singleton.mp h2]; exact (X.mem_pairs_iff u _).mpr rfl
        have hU₀_mem : U₀ ∈ powersetCard (m - 2) X.pairs := by
          refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
          rw [card_sdiff_of_subset hsub_rem, hXcard, card_pair hne_rem]
        rw [sum_eq_single U₀]
        · have hU₀_sub : U₀ ⊆ (X.transpose v u).pairs := hpairs_tr ▸ subset_union_left
          rw [ite_eq_left hU₀_sub, mul_one]
        · intro U hU hneU
          have hnot_sub : ¬ U ⊆ (X.transpose v u).pairs := by
            intro hsub_tr
            obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
            have hsub_U₀ : U ⊆ U₀ := subset_sdiff.mpr ⟨hUX, disjoint_left.mpr fun α hαU hαrem ↦ by
              have hin_diff : α ∈ X.pairs \ (X.transpose v u).pairs := hrem ▸ hαrem
              exact (mem_sdiff.mp hin_diff).2 (hsub_tr hαU)⟩
            have hU₀_card : U₀.card = m - 2 := (mem_powersetCard.mp hU₀_mem).2
            exact hneU (eq_of_subset_of_card_le hsub_U₀ (by omega))
          rw [ite_eq_right hnot_sub]
        · intro habs; exact absurd hU₀_mem habs
    · simp only [hadj, ↓reduceIte]
      have h0 : ∑ U ∈ powersetCard (m - 2) X.pairs,
          (if U ⊆ Y.pairs then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun U hU ↦
          ite_eq_right (fun hUY ↦ hadj (adj_of_ne_of_common_subset hm hS hXY hU hUY))
      rw [h0, mul_zero]

/-- Stochasticity of `pairingResampleKernel S` when $|S| = 2m, m \ge 2$. -/
theorem isStochasticMatrix_pairingResampleKernel {m : ℕ} (hm : 2 ≤ m)
    (hS : Fintype.card S = 2 * m) :
    IsStochasticMatrix (pairingResampleKernel S) := by
  have hch_pos : (0 : ℝ) < Nat.choose m 2 := Nat.cast_pos.mpr (Nat.choose_pos hm)
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · rw [pairingResampleKernel_apply]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · simp only [pairingResampleKernel_apply, show Fintype.card S / 2 = m by omega, ← mul_sum]
    rw [sum_comm]
    have h3 : ∀ U ∈ powersetCard (m - 2) X.pairs,
        (∑ Y : Pairing S, if U ⊆ Y.pairs then (1 : ℝ) else 0) = 3 := fun U hU ↦ by
      rw [← sum_filter, sum_const, card_pairings_superset_eq_three hm hS X hU]; norm_num
    rw [sum_congr rfl h3, sum_const, card_powersetCard, card_pairs_eq hS X,
      Nat.choose_symm hm, nsmul_eq_mul]
    field_simp [hch_pos.ne']

/-- Reversibility of `pairingResampleKernel S` with respect to `Pairing.uniformProb S`. -/
theorem isReversibleMeasure_pairingResampleKernel {m : ℕ} (hS : Fintype.card S = 2 * m) :
    IsReversibleMeasure (pairingResampleKernel S) (Pairing.uniformProb S) := by
  intro X Y
  rw [Pairing.uniformProb_apply, Pairing.uniformProb_apply, pairingResampleKernel_symm hS X Y]

/-- Positive semidefiniteness of `pairingResampleKernel S`. -/
theorem isPSDMarkov_pairingResampleKernel {m : ℕ} (hS : Fintype.card S = 2 * m) :
    IsPSDMarkov (Pairing.uniformProb S) (pairingResampleKernel S) := by
  rw [isPSDMarkov_iff]
  intro f
  rw [l2Inner_def]
  set c : ℝ := (1 / (Fintype.card (Pairing S) : ℝ)) * (1 / (3 * (Nat.choose m 2 : ℝ)))
  have hc_nn : 0 ≤ c := by positivity
  have hexp :
      (∑ X : Pairing S, Pairing.uniformProb S X * (f X * (pairingResampleKernel S *ᵥ f) X)) =
        c * ∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
          (∑ X : Pairing S, if U ⊆ X.pairs then f X else 0) ^ 2 := by
    calc (∑ X : Pairing S, Pairing.uniformProb S X * (f X * (pairingResampleKernel S *ᵥ f) X))
        = ∑ X : Pairing S, ∑ Y : Pairing S,
            ∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
              if U ⊆ X.pairs ∧ U ⊆ Y.pairs then c * (f X * f Y) else 0 := by
          refine sum_congr rfl fun X _ ↦ ?_
          rw [Pairing.uniformProb_apply]
          change (1 / (Fintype.card (Pairing S) : ℝ)) *
            (f X * ∑ Y : Pairing S, pairingResampleKernel S X Y * f Y) = _
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun Y _ ↦ ?_
          rw [pairingResampleKernel_eq_common_subsets hS X Y]
          dsimp [c]
          have hpull :
              (1 / (Fintype.card (Pairing S) : ℝ)) *
                (f X * ((1 / (3 * (Nat.choose m 2 : ℝ))) *
                  (∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
                    if U ⊆ X.pairs ∧ U ⊆ Y.pairs then 1 else 0) * f Y)) =
              ((1 / (Fintype.card (Pairing S) : ℝ)) * (1 / (3 * (Nat.choose m 2 : ℝ))) *
                (f X * f Y)) *
                ∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
                  if U ⊆ X.pairs ∧ U ⊆ Y.pairs then 1 else 0 := by ring
          rw [hpull, mul_sum]
          exact sum_congr rfl fun U _ ↦ by split_ifs <;> ring
      _ = c * ∑ U ∈ powersetCard (m - 2) (univ : Finset (Sym2 S)),
            (∑ X : Pairing S, if U ⊆ X.pairs then f X else 0) ^ 2 := by
          rw [sum_comm]
          conv_lhs => arg 2; ext Y; rw [sum_comm]
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun U _ ↦ ?_
          rw [sq, sum_mul, mul_sum]
          refine sum_congr rfl fun X _ ↦ ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun Y _ ↦ by
            by_cases h1 : U ⊆ X.pairs <;> by_cases h2 : U ⊆ Y.pairs <;>
              simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> ring
  rw [hexp]
  exact mul_nonneg hc_nn (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Stochasticity, symmetry, reversibility, and positive semidefiniteness of
`lazyPairingResampleKernel S α` for $\alpha \in [0, 1]$. -/
theorem lazyPairingResampleKernel_props {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsStochasticMatrix (lazyPairingResampleKernel S α) ∧
    (lazyPairingResampleKernel S α).IsHermitian ∧
    IsReversibleMeasure (lazyPairingResampleKernel S α) (Pairing.uniformProb S) ∧
    IsPSDMarkov (Pairing.uniformProb S) (lazyPairingResampleKernel S α) := by
  have hK_stoch := isStochasticMatrix_pairingResampleKernel hm hS
  have hK_psd := isPSDMarkov_pairingResampleKernel hS
  have h1_nn : 0 ≤ 1 - α := by linarith
  refine ⟨⟨fun X Y ↦ ?_, fun X ↦ ?_⟩, ?_, ?_, ?_⟩
  · unfold lazyPairingResampleKernel
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : 0 ≤ (1 : Matrix (Pairing S) (Pairing S) ℝ) X Y := by
      by_cases h : X = Y <;> [subst h; skip] <;> simp [*]
    exact add_nonneg (mul_nonneg h1_nn hI) (mul_nonneg hα0 (hK_stoch.nonneg X Y))
  · unfold lazyPairingResampleKernel
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hK_stoch.row_sum X]
    have hI_sum : ∑ Y : Pairing S, (1 : Matrix (Pairing S) (Pairing S) ℝ) X Y = 1 := by
      simp [Matrix.one_apply]
    rw [hI_sum]; ring
  · ext X Y
    unfold lazyPairingResampleKernel
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, eq_comm, pairingResampleKernel_symm hS Y X]
  · intro X Y
    unfold lazyPairingResampleKernel
    simp only [Pairing.uniformProb_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm, pairingResampleKernel_symm hS X Y]
  · rw [isPSDMarkov_iff]
    intro f
    have hlin : (lazyPairingResampleKernel S α *ᵥ f) =
        (1 - α) • f + α • (pairingResampleKernel S *ᵥ f) := by
      unfold lazyPairingResampleKernel
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hsplit : l2Inner (Pairing.uniformProb S) f (lazyPairingResampleKernel S α *ᵥ f) =
        (1 - α) * weightedNormSq (Pairing.uniformProb S) f +
          α * l2Inner (Pairing.uniformProb S) f (pairingResampleKernel S *ᵥ f) := by
      rw [hlin, l2Inner_def, l2Inner_def, weightedNormSq_def, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun X _ ↦ by simp [Pi.add_apply, Pi.smul_apply, sq]; ring
    rw [hsplit]
    have hπ_nn : ∀ X : Pairing S, 0 ≤ Pairing.uniformProb S X := fun X ↦ by
      rw [Pairing.uniformProb_apply]; positivity
    exact add_nonneg (mul_nonneg h1_nn (weightedNormSq_nonneg hπ_nn f))
      (mul_nonneg hα0 ((isPSDMarkov_iff _ _).mp hK_psd f))

end PairingResampleKernel

/-! ### 3. Intertwining with Random Transpositions and Heat/Discrete $\ell^2$ Bounds -/

section PairingHeatAndDiscreteL2
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private lemma permAct_swap_eq_transpose (u v : S) (Z : Pairing S) :
    Pairing.permAct (Equiv.swap u v) Z = Z.transpose u v := by
  ext s; simp

omit [Fintype S] in
private lemma permAct_mul_swap (σ : Equiv.Perm S) (a b : S) (X : Pairing S) :
    Pairing.permAct (σ * Equiv.swap a b) X = (Pairing.permAct σ X).transpose (σ a) (σ b) := by
  have hmul : σ * Equiv.swap a b = Equiv.swap (σ a) (σ b) * σ := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    by_cases hxb : x = b
    · subst hxb; simp
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
      Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hxa) (σ.injective.ne hxb)]
  rw [hmul, Pairing.permAct_mul, permAct_swap_eq_transpose]

private lemma fiber_sq_algebra {NP L S1 S2 : ℝ} (hL : L ≠ 0) (hP : NP ≠ 0) (hL_nn : 0 ≤ L)
    (hP_nn : 0 ≤ NP) (hcs : S1 ^ 2 ≤ L * S2) :
    (1 / NP) * ((1 / L) * S1) ^ 2 ≤ (1 / (L * NP)) * S2 := by
  calc (1 / NP) * ((1 / L) * S1) ^ 2
      = (1 / (NP * L ^ 2)) * S1 ^ 2 := by field_simp [hL, hP]
    _ ≤ (1 / (NP * L ^ 2)) * (L * S2) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (L * NP)) * S2 := by field_simp [hL, hP]

omit [Fintype S] [DecidableEq S] in
/-- Transitivity of `Pairing.permAct` on `Pairing S`: for any $X, Y \in \mathcal{P}$, there
exists $\sigma \in \mathrm{Equiv.Perm}(S)$ with `permAct σ X = Y`. -/
theorem exists_permAct_eq [Finite S] (X Y : Pairing S) :
    ∃ σ : Equiv.Perm S, Pairing.permAct σ X = Y := by
  cases nonempty_fintype S
  classical
  suffices ∀ (n : ℕ) (A : Pairing S), (A.pairs \ Y.pairs).card ≤ n →
      ∃ σ : Equiv.Perm S, Pairing.permAct σ A = Y from
    this (A := X) (X.pairs \ Y.pairs).card le_rfl
  intro n
  induction n with
  | zero =>
    intro A h0
    have hemp : A.pairs \ Y.pairs = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have hsub : A.pairs ⊆ Y.pairs := sdiff_eq_empty_iff_subset.mp hemp
    have heq_card : A.pairs.card = Y.pairs.card := by
      have h1 := A.two_mul_card_pairs; have h2 := Y.two_mul_card_pairs; omega
    refine ⟨1, ?_⟩
    rw [Pairing.permAct_one]
    exact Pairing.pairs_injective (eq_of_subset_of_card_le hsub (by omega))
  | succ n ih =>
    intro A hle
    by_cases hAY : A = Y
    · exact ⟨1, by rw [Pairing.permAct_one, hAY]⟩
    · have hne_diff : (A.pairs \ Y.pairs).Nonempty := by
        by_contra hemp
        have hsub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp)
        have h1 := A.two_mul_card_pairs; have h2 := Y.two_mul_card_pairs
        exact hAY (Pairing.pairs_injective (eq_of_subset_of_card_le hsub (by omega)))
      obtain ⟨γ, hγ⟩ := hne_diff
      induction γ using Sym2.ind with
      | _ v z =>
        have hvz_A : A.partner v = z := (A.mem_pairs_iff v z).mp (mem_sdiff.mp hγ).1
        have hvz_notY : s(v, z) ∉ Y.pairs := (mem_sdiff.mp hγ).2
        set w := Y.partner v
        have hzw : z ≠ w := fun h ↦ hvz_notY ((Y.mem_pairs_iff v z).mpr (h ▸ rfl))
        have hnot_zw_A : s(z, w) ∉ A.pairs := by
          rw [A.mem_pairs_iff, ← hvz_A, A.partner_partner]
          exact (Y.loopless v).symm
        obtain ⟨_, _, hpairs_tr⟩ := A.transpose_pairs_of_notMem hzw hnot_zw_A
        have hAz : A.partner z = v := by rw [← hvz_A, A.partner_partner]
        rw [hAz] at hpairs_tr
        let A' := A.transpose z w
        have hw_notY : s(w, A.partner w) ∉ Y.pairs := by
          rw [Y.mem_pairs_iff, show Y.partner w = v from Y.partner_partner v]
          intro hAw
          have h := congrArg A.partner hAw
          rw [hvz_A, A.partner_partner] at h
          exact hzw h
        have hne_rem : s(z, v) ≠ s(w, A.partner w) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, h2⟩
          · exact hzw rfl
          · exact Y.loopless v h2.symm
        have hrem_sub_diff :
            ({s(z, v), s(w, A.partner w)} : Finset (Sym2 S)) ⊆ A.pairs \ Y.pairs := by
          intro α hα
          rcases mem_insert.mp hα with rfl | h2
          · rw [Sym2.eq_swap]; exact hγ
          · rw [mem_singleton.mp h2]
            exact mem_sdiff.mpr ⟨(A.mem_pairs_iff w _).mpr rfl, hw_notY⟩
        have hsub2 :
            A'.pairs \ Y.pairs ⊆
              ((A.pairs \ Y.pairs) \ {s(z, v), s(w, A.partner w)}) ∪ {s(z, A.partner w)} := by
          intro α hα
          obtain ⟨hαA', hαY⟩ := mem_sdiff.mp hα
          dsimp [A'] at hαA'
          rw [hpairs_tr] at hαA'
          rcases mem_union.mp hαA' with hold | hnew
          · exact mem_union_left _
              (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hold).1, hαY⟩, (mem_sdiff.mp hold).2⟩)
          · rcases mem_insert.mp hnew with rfl | h2
            · exact mem_union_right _ (mem_singleton_self _)
            · rw [mem_singleton.mp h2, Sym2.eq_swap] at hαY
              exact absurd ((Y.mem_pairs_iff v w).mpr rfl) hαY
        have hc_le := (card_le_card hsub2).trans (card_union_le _ _)
        rw [card_sdiff_of_subset hrem_sub_diff, card_pair hne_rem, card_singleton] at hc_le
        have h2_le : 2 ≤ (A.pairs \ Y.pairs).card :=
          card_pair hne_rem ▸ card_le_card hrem_sub_diff
        obtain ⟨σ₀, hσ₀⟩ := ih A' (by omega)
        refine ⟨σ₀ * Equiv.swap z w, ?_⟩
        rw [Pairing.permAct_mul, permAct_swap_eq_transpose]
        exact hσ₀

/-- Every fiber $\{\sigma \in \mathrm{Equiv.Perm}(S) : \mathrm{permAct}\ \sigma\ X = Y\}$ has
cardinality $|\mathrm{Equiv.Perm}(S)| / |\mathrm{Pairing}(S)|$. -/
theorem card_permAct_fiber_mul (X Y : Pairing S) :
    (univ.filter (fun σ : Equiv.Perm S ↦ Pairing.permAct σ X = Y)).card *
      Fintype.card (Pairing S) = Fintype.card (Equiv.Perm S) := by
  have hf_eq : ∀ Z : Pairing S,
      (univ.filter (fun σ : Equiv.Perm S ↦ Pairing.permAct σ X = Z)).card =
        (univ.filter (fun σ : Equiv.Perm S ↦ Pairing.permAct σ X = Y)).card := by
    intro Z
    obtain ⟨πY, hπY⟩ := exists_permAct_eq X Y
    obtain ⟨πZ, hπZ⟩ := exists_permAct_eq X Z
    refine card_bij (fun σ _ ↦ πY * (πZ⁻¹ * σ)) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      have h1 : Pairing.permAct (πZ⁻¹ * σ) X = X := by
        rw [Pairing.permAct_mul, hσ.2, ← hπZ, ← Pairing.permAct_mul, inv_mul_cancel,
          Pairing.permAct_one]
      rw [Pairing.permAct_mul, h1, hπY]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel (mul_left_cancel h)
    · intro τ hτ
      refine ⟨πZ * (πY⁻¹ * τ), ?_, by group⟩
      rw [mem_filter] at hτ ⊢
      refine ⟨mem_univ _, ?_⟩
      have h1 : Pairing.permAct (πY⁻¹ * τ) X = X := by
        rw [Pairing.permAct_mul, hτ.2, ← hπY, ← Pairing.permAct_mul, inv_mul_cancel,
          Pairing.permAct_one]
      rw [Pairing.permAct_mul, h1, hπZ]
  have hpart : Fintype.card (Equiv.Perm S) =
      ∑ Z : Pairing S, (univ.filter (fun σ : Equiv.Perm S ↦ Pairing.permAct σ X = Z)).card := by
    rw [← card_univ, card_eq_sum_card_image (fun σ : Equiv.Perm S ↦ Pairing.permAct σ X) univ]
    refine sum_subset (subset_univ _) fun Z _ hnot ↦ ?_
    obtain ⟨σ, hσ⟩ := exists_permAct_eq X Z
    exact absurd (mem_image.mpr ⟨σ, mem_univ σ, hσ⟩) hnot
  rw [hpart, sum_congr rfl fun Z _ ↦ hf_eq Z, sum_const, card_univ, smul_eq_mul, mul_comm]

end PairingHeatAndDiscreteL2

/-- Lazy transposition kernel $\widetilde{\mathbf{K}} = (1 - p)\mathbf{I} + p\mathbf{Q}$ on
`Equiv.Perm S` with $p = \frac{2m - 1}{3(m - 1)}$. -/
noncomputable def lazyPermKernel (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (Equiv.Perm S) (Equiv.Perm S) ℝ :=
  let m : ℝ := (Fintype.card S / 2 : ℕ)
  let p : ℝ := (2 * m - 1) / (3 * (m - 1))
  (1 - p) • (1 : Matrix (Equiv.Perm S) (Equiv.Perm S) ℝ) + p • pureTranspositionKernel S

section LazyPermKernelProps
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Exact count of non-diagonal transpositions fixing a pairing $Z$ on $|S| = 2m$:
$|\{\alpha \in \binom{S}{2} : \theta_\alpha Z = Z\}| = m$. -/
private lemma card_transpositions_self {m : ℕ} (hS : Fintype.card S = 2 * m) (Z : Pairing S) :
    (univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ Z.transposeSym2 α = Z)).card = m := by
  have heq : univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ Z.transposeSym2 α = Z) = Z.pairs := by
    ext α
    simp only [mem_filter, mem_univ, true_and]
    induction α using Sym2.ind with
    | _ u v =>
      rw [Pairing.transposeSym2_mk]
      refine ⟨fun ⟨hnd, htr⟩ ↦ ?_, fun hm ↦ ?_⟩
      · have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        by_contra hnot
        obtain ⟨_, hrem, _⟩ := Z.transpose_pairs_of_notMem huv hnot
        rw [htr, sdiff_self] at hrem
        exact notMem_empty _ (hrem ▸ mem_insert_self _ _)
      · have hpart := (Z.mem_pairs_iff u v).mp hm
        exact ⟨Sym2.mk_isDiag_iff.not.mpr fun h ↦ Z.loopless u (hpart.trans h.symm),
          Z.transpose_eq_self_of_mem hm⟩
  rw [heq, card_pairs_eq hS Z]

/-- Intertwining identity projecting `lazyPermKernel S` along `Pairing.permAct`:
for $|S| = 2m$ ($m \ge 2$), $\sigma \in \mathrm{Equiv.Perm}(S)$, and $X, Y \in \mathcal{P}$,
$$\sum_{\psi : \mathrm{permAct}\ \psi\ X = Y} \widetilde{\mathbf{K}}(\sigma, \psi) =
\mathbf{K}(\mathrm{permAct}\ \sigma\ X, Y).$$ -/
theorem sum_lazyPermKernel_fiber {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    (X Y : Pairing S) (σ : Equiv.Perm S) :
    (∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
      lazyPermKernel S σ ψ) =
      pairingResampleKernel S (Pairing.permAct σ X) Y := by
  set Z := Pairing.permAct σ X
  have hm_div : Fintype.card S / 2 = m := by omega
  set p : ℝ := (2 * (m : ℝ) - 1) / (3 * ((m : ℝ) - 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hN_cast : (Fintype.card S : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hS
  have hsum_univ :
      (∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
        lazyPermKernel S σ ψ) =
      ∑ ψ : Equiv.Perm S,
        lazyPermKernel S σ ψ * (if Pairing.permAct ψ X = Y then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
  have hmul_left :
      (∑ ψ : Equiv.Perm S,
        lazyPermKernel S σ ψ * (if Pairing.permAct ψ X = Y then 1 else 0)) =
      ∑ θ : Equiv.Perm S,
        lazyPermKernel S σ (σ * θ) * (if Pairing.permAct (σ * θ) X = Y then 1 else 0) :=
    (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl).symm
  have hentry : ∀ θ : Equiv.Perm S,
      lazyPermKernel S σ (σ * θ) * (if Pairing.permAct (σ * θ) X = Y then 1 else 0) =
        (1 - p) * (if θ = 1 then (if Z = Y then 1 else 0) else 0) +
          p * (pureTranspositionDist S θ * (if Pairing.permAct (σ * θ) X = Y then 1 else 0)) := by
    intro θ
    unfold lazyPermKernel
    simp only [hm_div, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      pureTranspositionKernel_apply, inv_mul_cancel_left]
    have heq1 : (σ = σ * θ) ↔ θ = 1 := by simp
    by_cases hθ1 : θ = 1
    · subst hθ1
      simp only [mul_one, ↓reduceIte]
      rw [show Pairing.permAct σ X = Z from rfl]
      dsimp [p]
      ring
    · simp only [heq1, hθ1, ↓reduceIte, mul_zero, zero_add]
      ring
  rw [hsum_univ, hmul_left, sum_congr rfl fun θ _ ↦ hentry θ, sum_add_distrib, ← mul_sum,
    ← mul_sum]
  have h1_sum :
      (∑ θ : Equiv.Perm S, if θ = 1 then (if Z = Y then (1 : ℝ) else 0) else 0) =
        if Z = Y then 1 else 0 := by
    rw [sum_eq_single 1 (fun _ _ h ↦ ite_eq_right h) (by simp), ite_eq_left rfl]
  set C_tr := (univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ Z.transposeSym2 α = Y)).card
  have hQ_sum :
      (∑ θ : Equiv.Perm S,
        pureTranspositionDist S θ * (if Pairing.permAct (σ * θ) X = Y then (1 : ℝ) else 0)) =
      (1 / ((m : ℝ) * (2 * (m : ℝ) - 1))) * (C_tr : ℝ) := by
    simp only [pureTranspositionDist_def]
    rw [sum_pureTranspositionDist_mul]
    have hconj_sum :
        (∑ a : S, ∑ b ∈ univ.erase a,
          if Pairing.permAct (σ * Equiv.swap a b) X = Y then (1 : ℝ) else 0) =
        ∑ u : S, ∑ v ∈ univ.erase u,
          if Z.transpose u v = Y then (1 : ℝ) else 0 := by
      simp_rw [permAct_mul_swap]
      refine Fintype.sum_equiv σ _ _ fun a ↦ ?_
      refine sum_bij (fun b _ ↦ σ b)
        (fun b hb ↦ mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hb).1, mem_univ _⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun v hv ↦ ⟨σ.symm v, mem_erase.mpr
          ⟨fun h ↦ (mem_erase.mp hv).1 (by rw [← h, σ.apply_symm_apply]), mem_univ _⟩,
          σ.apply_symm_apply v⟩)
        (fun _ _ ↦ rfl)
    have hsym2 := sum_sym2_not_isDiag_eq_half_sum_ordered
      (fun α : Sym2 S ↦ if Z.transposeSym2 α = Y then (1 : ℝ) else 0)
    have hord_eq :
        (∑ u : S, ∑ v ∈ univ.erase u, if Z.transpose u v = Y then (1 : ℝ) else 0) =
        2 * (C_tr : ℝ) := by
      have hcard_f :
          ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
            (if Z.transposeSym2 α = Y then (1 : ℝ) else 0) = (C_tr : ℝ) := by
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_f] at hsym2
      simp only [Pairing.transposeSym2_mk] at hsym2
      linarith
    rw [hconj_sum, hord_eq, hN_cast]
    set cR : ℝ := (C_tr : ℝ)
    field_simp [hm_pos.ne', h2m1_pos.ne']
  rw [h1_sum, hQ_sum, pairingResampleKernel_eq_cases hm hS Z Y]
  have hch_m2 : (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have h2 : 2 * Nat.choose m 2 = m * (m - 1) := by
      have hd2 := Nat.descFactorial_eq_factorial_mul_choose m 2
      simp [Nat.descFactorial_succ] at hd2; linarith
    have h2r : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [← hc1]; exact_mod_cast h2
    linarith
  by_cases hZY : Z = Y
  · subst hZY
    simp only [↓reduceIte, mul_one]
    have hc_self : C_tr = m := card_transpositions_self hS Z
    rw [hc_self]
    dsimp [p]
    field_simp [hm_pos.ne', hm1_pos.ne', h2m1_pos.ne']; ring
  · simp only [hZY, ↓reduceIte, mul_zero, zero_add]
    by_cases hadj : Z.Adj Y
    · simp only [hadj, ↓reduceIte]
      obtain ⟨_, α, hnd, htr⟩ := (Pairing.adj_iff_exists_sym2 Z Y).mp hadj
      have hc_two : C_tr = 2 := by
        induction α using Sym2.ind with
        | _ v u =>
          rw [Pairing.transposeSym2_mk] at htr
          exact Pairing.card_transpositions_eq_two_of_ne hZY htr
      rw [hc_two, hch_m2]
      push_cast; dsimp [p]
      field_simp [hm_pos.ne', hm1_pos.ne', h2m1_pos.ne']
    · simp only [hadj, ↓reduceIte]
      have hc_zero : C_tr = 0 := by
        dsimp [C_tr]
        rw [card_eq_zero, filter_eq_empty_iff]
        intro α _ ⟨hnd, htr⟩
        exact hadj ((Pairing.adj_iff_exists_sym2 Z Y).mpr ⟨hZY, α, hnd, htr⟩)
      rw [hc_zero]; simp

/-- Iterated fiber projection identity for all powers $s \ge 0$:
$$\sum_{\psi : \mathrm{permAct}\ \psi\ X = Y} \widetilde{\mathbf{K}}^s(\sigma, \psi) =
\mathbf{K}^s(\mathrm{permAct}\ \sigma\ X, Y).$$ -/
theorem pow_lazyPermKernel_fiber {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    (X Y : Pairing S) (σ : Equiv.Perm S) (s : ℕ) :
    (∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
      (lazyPermKernel S ^ s) σ ψ) =
      (pairingResampleKernel S ^ s) (Pairing.permAct σ X) Y := by
  induction s generalizing Y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hσ : Pairing.permAct σ X = Y
    · rw [ite_eq_left hσ, sum_eq_single σ]
      · simp
      · intro ψ _ hne; exact ite_eq_right (Ne.symm hne)
      · intro habs; exact absurd (mem_filter.mpr ⟨mem_univ σ, hσ⟩) habs
    · rw [ite_eq_right hσ]
      refine sum_eq_zero fun ψ hψ ↦ ?_
      by_cases h : σ = ψ
      · subst h; exact absurd (mem_filter.mp hψ).2 hσ
      · exact ite_eq_right h
  | succ s ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    have hstep1 :
        (∑ τ : Equiv.Perm S,
          ∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
            (lazyPermKernel S ^ s) σ τ * lazyPermKernel S τ ψ) =
        ∑ τ : Equiv.Perm S,
          (lazyPermKernel S ^ s) σ τ * pairingResampleKernel S (Pairing.permAct τ X) Y :=
      sum_congr rfl fun τ _ ↦ by
        rw [← mul_sum, sum_lazyPermKernel_fiber hm hS X Y τ]
    rw [hstep1, ← sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm S ↦ Pairing.permAct τ X)
      (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun W _ ↦ ?_
    have hW :
        (∑ τ ∈ univ.filter (fun τ : Equiv.Perm S ↦ Pairing.permAct τ X = W),
          (lazyPermKernel S ^ s) σ τ * pairingResampleKernel S (Pairing.permAct τ X) Y) =
        (∑ τ ∈ univ.filter (fun τ : Equiv.Perm S ↦ Pairing.permAct τ X = W),
          (lazyPermKernel S ^ s) σ τ) * pairingResampleKernel S W Y := by
      rw [sum_mul]
      exact sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]
    rw [hW, ih W]

/-- Continuous-time $\ell^2$ mixing bound for the unrestricted pairing resampling walk $\mathbf{K}$:
for $|S| = 2m$ ($m \ge 2$), $X \in \mathcal{P}$, and $t \ge 3 m \log(2m)$,
$$\Bigl\| \frac{e^{t(\mathbf{K} - \mathbf{I})}(X, \cdot)}{\pi_{\mathcal{P}}} - \mathbf{1}
\Bigr\|_{\pi_{\mathcal{P}}}^2 \le 1.$$ -/
theorem pairingResampleKernel_heat_l2_le_one {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m)
    (X : Pairing S) {t : ℝ} (ht : 3 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ t) :
    weightedNormSq (Pairing.uniformProb S)
      (fun Y ↦
        NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y /
          Pairing.uniformProb S Y - 1) ≤ 1 := by
  have hne_P : Nonempty (Pairing S) := ⟨X⟩
  have hm_div : Fintype.card S / 2 = m := by omega
  set p : ℝ := (2 * (m : ℝ) - 1) / (3 * ((m : ℝ) - 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hp_ge : (2 / 3 : ℝ) ≤ p := by
    dsimp [p]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpt_ge : (Fintype.card S : ℝ) * Real.log (Fintype.card S : ℝ) ≤ p * t := by
    have hN_cast : (Fintype.card S : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hS
    rw [hN_cast]
    calc 2 * (m : ℝ) * Real.log (2 * (m : ℝ))
        = (2 / 3 : ℝ) * (3 * (m : ℝ) * Real.log (2 * (m : ℝ))) := by ring
      _ ≤ p * t := mul_le_mul hp_ge ht (by positivity) (by linarith)
  have hS_ge2 : 2 ≤ Fintype.card S := by omega
  have hgen_perm : t • (lazyPermKernel S - 1) = (p * t) • (pureTranspositionKernel S - 1) := by
    ext a b
    unfold lazyPermKernel
    simp only [hm_div, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> ring
  have hheat_fiber : ∀ Y : Pairing S,
      (∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
        pureTranspositionHeatLaw S (p * t) ψ) =
        NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y := fun Y ↦ by
    have hunif_perm : Matrix.uniformizedChain (lazyPermKernel S - 1) 1 = lazyPermKernel S := by
      rw [Matrix.uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
    have hunif_pair : Matrix.uniformizedChain (pairingResampleKernel S - 1) 1 =
        pairingResampleKernel S := by
      rw [Matrix.uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
    let FY := univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y)
    have hsum1 : HasSum
        (fun s : ℕ ↦ ∑ ψ ∈ FY,
          Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) * (lazyPermKernel S ^ s) 1 ψ)
        (∑ ψ ∈ FY, NormedSpace.exp (t • (lazyPermKernel S - 1)) 1 ψ) :=
      hasSum_sum fun ψ _ ↦ by
        have h := Matrix.hasSum_exp_smul_uniformizedChain_apply
          (lazyPermKernel S - 1) one_ne_zero t 1 ψ
        rwa [one_mul, hunif_perm] at h
    have hsum2 : HasSum
        (fun s : ℕ ↦
          Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) * (pairingResampleKernel S ^ s) X Y)
        (NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y) := by
      have h := Matrix.hasSum_exp_smul_uniformizedChain_apply
        (pairingResampleKernel S - 1) one_ne_zero t X Y
      rwa [one_mul, hunif_pair] at h
    have hcongr : ∀ s : ℕ,
        (∑ ψ ∈ FY, Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) * (lazyPermKernel S ^ s) 1 ψ) =
          Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) * (pairingResampleKernel S ^ s) X Y :=
      fun s ↦ by
        rw [← mul_sum, pow_lazyPermKernel_fiber hm hS X Y 1 s, Pairing.permAct_one]
    have heq := (hsum1.congr_fun fun s ↦ (hcongr s).symm).unique hsum2
    rw [← heq]
    exact sum_congr rfl fun ψ _ ↦ by rw [pureTranspositionHeatLaw_def, hgen_perm]
  have hY_term : ∀ Y : Pairing S,
      Pairing.uniformProb S Y *
        (NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y /
          Pairing.uniformProb S Y - 1) ^ 2 ≤
      ∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
        permUniformProb S ψ *
          (pureTranspositionHeatLaw S (p * t) ψ / permUniformProb S ψ - 1) ^ 2 := fun Y ↦ by
    let FY := univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y)
    obtain ⟨σY, hσY⟩ := exists_permAct_eq X Y
    have hL_pos_nat : 0 < FY.card := card_pos.mpr ⟨σY, mem_filter.mpr ⟨mem_univ _, hσY⟩⟩
    set L : ℝ := (FY.card : ℝ)
    set NP : ℝ := (Fintype.card (Pairing S) : ℝ)
    set NS : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
    have hL_pos : 0 < L := Nat.cast_pos.mpr hL_pos_nat
    have hP_pos : 0 < NP := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_card : L * NP = NS := by
      dsimp [L, NP, NS]
      exact_mod_cast card_permAct_fiber_mul X Y
    let gS : Equiv.Perm S → ℝ :=
      fun ψ ↦ pureTranspositionHeatLaw S (p * t) ψ / permUniformProb S ψ - 1
    set S1 : ℝ := ∑ ψ ∈ FY, gS ψ
    set S2 : ℝ := ∑ ψ ∈ FY, (gS ψ) ^ 2
    have hS1_eq : S1 = NS * (∑ ψ ∈ FY, pureTranspositionHeatLaw S (p * t) ψ) - L := by
      dsimp [S1, gS]
      have hterm : ∀ ψ ∈ FY,
          pureTranspositionHeatLaw S (p * t) ψ / permUniformProb S ψ - 1 =
            NS * pureTranspositionHeatLaw S (p * t) ψ - 1 := fun ψ _ ↦ by
        rw [permUniformProb_def]
        change pureTranspositionHeatLaw S (p * t) ψ / (1 / NS) - 1 = _
        rw [one_div, div_inv_eq_mul, mul_comm]
      rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have havg :
        NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y / Pairing.uniformProb S Y - 1 =
        (1 / L) * S1 := by
      rw [← hheat_fiber Y, Pairing.uniformProb_apply, hS1_eq, ← hmul_card]
      set Hsum : ℝ := ∑ ψ ∈ FY, pureTranspositionHeatLaw S (p * t) ψ
      change Hsum / (1 / NP) - 1 = (1 / L) * (L * NP * Hsum - L)
      rw [one_div, div_inv_eq_mul, one_div, mul_sub, inv_mul_cancel₀ hL_pos.ne',
        ← mul_assoc L⁻¹, ← mul_assoc L⁻¹, inv_mul_cancel₀ hL_pos.ne']
      ring
    have hcs : S1 ^ 2 ≤ L * S2 := sq_sum_le_card_mul_sum_sq FY gS
    have hS2_mul :
        (1 / NS) * S2 =
          ∑ ψ ∈ FY, permUniformProb S ψ * (gS ψ) ^ 2 := by
      dsimp [S2]
      rw [mul_sum]
      exact sum_congr rfl fun ψ _ ↦ by rw [permUniformProb_def]
    rw [havg, Pairing.uniformProb_apply, ← hS2_mul]
    change (1 / NP) * ((1 / L) * S1) ^ 2 ≤ (1 / NS) * S2
    rw [← hmul_card]
    exact fiber_sq_algebra hL_pos.ne' hP_pos.ne' hL_pos.le hP_pos.le hcs
  calc weightedNormSq (Pairing.uniformProb S)
        (fun Y ↦
          NormedSpace.exp (t • (pairingResampleKernel S - 1)) X Y /
            Pairing.uniformProb S Y - 1)
      ≤ ∑ Y : Pairing S,
          ∑ ψ ∈ univ.filter (fun ψ : Equiv.Perm S ↦ Pairing.permAct ψ X = Y),
            permUniformProb S ψ *
              (pureTranspositionHeatLaw S (p * t) ψ / permUniformProb S ψ - 1) ^ 2 := by
        rw [weightedNormSq_def]
        exact sum_le_sum fun Y _ ↦ hY_term Y
    _ = weightedNormSq (permUniformProb S)
          (fun ψ ↦ pureTranspositionHeatLaw S (p * t) ψ / permUniformProb S ψ - 1) := by
        rw [sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _), weightedNormSq_def]
    _ ≤ 1 := random_transposition_l2 hS_ge2 hpt_ge

/-- Spectral comparison `(M ^ (2 * r)) X X ≤ exp((2 * r) • (M - 1)) X X` for any real Hermitian
positive-semidefinite Markov matrix $M$ on `Pairing S`. -/
private theorem hermitian_psd_pow_diag_le_exp {M : Matrix (Pairing S) (Pairing S) ℝ}
    (hM_herm : M.IsHermitian) (hM_psd : IsPSDMarkov (Pairing.uniformProb S) M)
    (X : Pairing S) (r : ℕ) :
    (M ^ (2 * r)) X X ≤ NormedSpace.exp (((2 * r : ℕ) : ℝ) • (M - 1)) X X := by
  have hne_P : Nonempty (Pairing S) := ⟨X⟩
  let u := hM_herm.eigenvectorUnitary
  let U : Matrix (Pairing S) (Pairing S) ℝ := u
  let ev : Pairing S → ℝ := hM_herm.eigenvalues
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Pairing S) (Pairing S) ℝ) u
  have hspec : M = Φ (Matrix.diagonal ev) := by
    have hs := hM_herm.spectral_theorem
    have hdiag_eq : (RCLike.ofReal ∘ hM_herm.eigenvalues : Pairing S → ℝ) = ev := by
      ext j; simp [ev]
    rwa [hdiag_eq] at hs
  have hstar_U : ∀ j Y : Pairing S, (star U) j Y = U Y j := fun j Y ↦ by simp
  have hpow_diag : ∀ n : ℕ, (M ^ n) X X = ∑ j : Pairing S, (U X j) ^ 2 * (ev j) ^ n := fun n ↦ by
    have hpow : M ^ n = Φ (Matrix.diagonal (fun j ↦ (ev j) ^ n)) := by
      conv_lhs => rw [hspec]
      rw [← map_pow, Matrix.diagonal_pow]; rfl
    rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal]
    change (U X j * (ev j) ^ n) * (star U) j X = (U X j) ^ 2 * (ev j) ^ n
    rw [hstar_U j X]; ring
  set s : ℝ := ((2 * r : ℕ) : ℝ)
  have hexp_diag :
      NormedSpace.exp (s • (M - 1)) X X =
        ∑ j : Pairing S, (U X j) ^ 2 * Real.exp (s * (ev j - 1)) := by
    have hunif : Matrix.uniformizedChain (M - 1) 1 = M := by
      rw [Matrix.uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
    have h1 := Matrix.hasSum_exp_smul_uniformizedChain_apply (M - 1) one_ne_zero s X X
    rw [one_mul, hunif] at h1
    have h1' : HasSum
        (fun n : ℕ ↦ ∑ j : Pairing S,
          ((U X j) ^ 2 * Real.exp (-s)) * ((s * ev j) ^ n / (n.factorial : ℝ)))
        (NormedSpace.exp (s • (M - 1)) X X) :=
      h1.congr_fun fun n ↦ by
        rw [hpow_diag n, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow]; ring
    have h2 : HasSum
        (fun n : ℕ ↦ ∑ j : Pairing S,
          ((U X j) ^ 2 * Real.exp (-s)) * ((s * ev j) ^ n / (n.factorial : ℝ)))
        (∑ j : Pairing S, (U X j) ^ 2 * Real.exp (s * (ev j - 1))) :=
      hasSum_sum fun j _ ↦ by
        have hj := (NormedSpace.expSeries_div_hasSum_exp (s * ev j)).mul_left
          ((U X j) ^ 2 * Real.exp (-s))
        rw [← Real.exp_eq_exp_ℝ] at hj
        have hprod : ((U X j) ^ 2 * Real.exp (-s)) * Real.exp (s * ev j) =
            (U X j) ^ 2 * Real.exp (s * (ev j - 1)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rwa [hprod] at hj
    exact h1'.unique h2
  have hev_nn : ∀ j : Pairing S, 0 ≤ ev j := fun j ↦ by
    have hMU : M * U = U * Matrix.diagonal ev := by
      rw [hspec, Unitary.conjStarAlgAut_apply, mul_assoc]
      have hunit : (star U) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2
      rw [hunit, mul_one]
    let colj : Pairing S → ℝ := fun Y ↦ U Y j
    have hM_col : ∀ Y : Pairing S, (M *ᵥ colj) Y = ev j * colj Y := fun Y ↦ by
      have hent := congrFun (congrFun hMU Y) j
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hent
      change (M *ᵥ colj) Y = colj Y * ev j at hent
      linarith
    have hnorm1 : ∑ Y : Pairing S, (colj Y) ^ 2 = 1 := by
      have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp u.2) j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hunit
      rw [← hunit]
      exact sum_congr rfl fun Y _ ↦ by simp [colj, U, sq]
    have hpsd_j := (isPSDMarkov_iff _ _).mp hM_psd colj
    rw [l2Inner_def] at hpsd_j
    have hval :
        (∑ Y : Pairing S, Pairing.uniformProb S Y * (colj Y * (M *ᵥ colj) Y)) =
          ev j / (Fintype.card (Pairing S) : ℝ) := by
      have hstep :
          (∑ Y : Pairing S, Pairing.uniformProb S Y * (colj Y * (M *ᵥ colj) Y)) =
            (ev j / (Fintype.card (Pairing S) : ℝ)) * ∑ Y : Pairing S, (colj Y) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun Y _ ↦ by
          rw [Pairing.uniformProb_apply, hM_col Y]; ring
      rw [hstep, hnorm1, mul_one]
    rw [hval] at hpsd_j
    have hP_pos : 0 < (Fintype.card (Pairing S) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_nn := mul_nonneg hpsd_j hP_pos.le
    rwa [div_mul_cancel₀ _ hP_pos.ne'] at hmul_nn
  rw [hpow_diag (2 * r), hexp_diag]
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : ev j ≤ Real.exp (ev j - 1) := by linarith [Real.add_one_le_exp (ev j - 1)]
  calc (ev j) ^ (2 * r)
      ≤ (Real.exp (ev j - 1)) ^ (2 * r) := pow_le_pow_left₀ (hev_nn j) h1 (2 * r)
    _ = Real.exp (s * (ev j - 1)) := by rw [← Real.exp_nat_mul]

/-- Discrete-time $\ell^2$ mixing bound for $\mathbf{K}_\alpha = (1 - \alpha)\mathbf{I} +
\alpha \mathbf{K}$: for $|S| = 2m$ ($m \ge 2$), $0 < \alpha \le 1$, $X \in \mathcal{P}$, and any
integer $r$ with $\alpha r \ge 3 m \log(2m)$,
$$\Bigl\| \frac{\mathbf{K}_\alpha^r(X, \cdot)}{\pi_{\mathcal{P}}} - \mathbf{1}
\Bigr\|_{\pi_{\mathcal{P}}}^2 \le 1.$$ -/
theorem lazyPairingResampleKernel_pow_l2_le_one {m : ℕ} (hm : 2 ≤ m)
    (hS : Fintype.card S = 2 * m) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (X : Pairing S) {r : ℕ} (hr : 3 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ α * (r : ℝ)) :
    weightedNormSq (Pairing.uniformProb S)
      (fun Y ↦
        (lazyPairingResampleKernel S α ^ r) X Y / Pairing.uniformProb S Y - 1) ≤ 1 := by
  have hne_P : Nonempty (Pairing S) := ⟨X⟩
  have hP_pos : 0 < (Fintype.card (Pairing S) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set M := lazyPairingResampleKernel S α
  have hprops := lazyPairingResampleKernel_props hm hS hα0.le hα1
  rw [show lazyPairingResampleKernel S α = M from rfl] at hprops
  obtain ⟨hM_stoch, hM_herm, _, hM_psd⟩ := hprops
  have hnorm_diag : ∀ A : Matrix (Pairing S) (Pairing S) ℝ,
      (∀ Y : Pairing S, A X Y = A Y X) →
      (∑ Y : Pairing S, A X Y) = 1 →
      weightedNormSq (Pairing.uniformProb S) (fun Y ↦ A X Y / Pairing.uniformProb S Y - 1) =
        (Fintype.card (Pairing S) : ℝ) * (A * A) X X - 1 := by
    intro A hsymm hrow
    rw [weightedNormSq_def, Matrix.mul_apply]
    have hterm : ∀ Y : Pairing S,
        Pairing.uniformProb S Y * (A X Y / Pairing.uniformProb S Y - 1) ^ 2 =
          (Fintype.card (Pairing S) : ℝ) * (A X Y * A Y X) - 2 * A X Y +
            1 / (Fintype.card (Pairing S) : ℝ) := fun Y ↦ by
      rw [Pairing.uniformProb_apply, ← hsymm Y]
      field_simp [hP_pos.ne']
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hrow, sum_const, card_univ,
      nsmul_eq_mul, mul_one_div_cancel hP_pos.ne']
    ring
  have hMr_symm : ∀ Y : Pairing S, (M ^ r) X Y = (M ^ r) Y X := fun Y ↦ by
    have hp := congrFun (congrFun (hM_herm.pow r) Y) X
    change (M ^ r) X Y = (M ^ r) Y X at hp
    exact hp
  have hMr_norm := hnorm_diag (M ^ r) hMr_symm ((hM_stoch.pow r).row_sum X)
  have hMr_sq : (M ^ r * M ^ r) X X = (M ^ (2 * r)) X X := by rw [← pow_add, two_mul]
  set H := NormedSpace.exp ((r : ℝ) • (M - 1))
  have hgen_eq : (r : ℝ) • (M - 1) = (α * (r : ℝ)) • (pairingResampleKernel S - 1) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, M, lazyPairingResampleKernel]
    split_ifs <;> ring
  have hgen_M : (M - 1).IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff]
    refine ⟨Matrix.isMetzler_iff.mpr fun a b hne ↦ ?_, fun a ↦ ?_⟩
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
      exact hM_stoch.nonneg a b
    · simp only [Matrix.sub_apply, sum_sub_distrib]
      rw [hM_stoch.row_sum a, sum_eq_single a (fun b _ h ↦ Matrix.one_apply_ne h.symm) (by simp),
        Matrix.one_apply_eq, sub_self]
  have hH_stoch := Matrix.isStochasticMatrix_exp_smul hgen_M (Nat.cast_nonneg r)
  have hH_symm : ∀ Y : Pairing S, H X Y = H Y X := fun Y ↦ by
    have hunif : Matrix.uniformizedChain (M - 1) 1 = M := by
      rw [Matrix.uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
    have h1 := Matrix.hasSum_exp_smul_uniformizedChain_apply (M - 1) one_ne_zero (r : ℝ) X Y
    have h2 := Matrix.hasSum_exp_smul_uniformizedChain_apply (M - 1) one_ne_zero (r : ℝ) Y X
    rw [one_mul, hunif] at h1 h2
    refine (h1.congr_fun fun n ↦ ?_).unique h2
    have hp := congrFun (congrFun (hM_herm.pow n) Y) X
    change (M ^ n) X Y = (M ^ n) Y X at hp
    rw [hp]
  have hH_norm := hnorm_diag H hH_symm (hH_stoch.row_sum X)
  have hH_sq : (H * H) X X = NormedSpace.exp (((2 * r : ℕ) : ℝ) • (M - 1)) X X := by
    dsimp [H]
    rw [← Matrix.exp_add_smul, show (r : ℝ) + (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring]
  have hle_diag := hermitian_psd_pow_diag_le_exp hM_herm hM_psd X r
  have hH_heat :
      weightedNormSq (Pairing.uniformProb S) (fun Y ↦ H X Y / Pairing.uniformProb S Y - 1) ≤ 1 := by
    dsimp [H]
    rw [hgen_eq]
    exact pairingResampleKernel_heat_l2_le_one hm hS X hr
  rw [hMr_norm, hMr_sq]
  rw [hH_norm, hH_sq] at hH_heat
  linarith [mul_le_mul_of_nonneg_left hle_diag hP_pos.le]

end LazyPermKernelProps

end Papers.arxiv_2610_09506
