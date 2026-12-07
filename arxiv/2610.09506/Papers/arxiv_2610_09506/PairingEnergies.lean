module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.ValidMarginals

/-!
# Pairing Transposition Laplacian, Lifted Eigenfunction Identity, and Energy Estimate

This module formalizes the combinatorial Laplacian $\mathbf{L}$ on the transposition graph
$\mathcal{G}$ of stub pairings $\mathcal{P}$, its action on lifted link functions $\mathbf{T} f$,
the increment identity for $\mathbf{T} f$, the all-pairings and valid-pairings energies
$\mathcal{E}_{\mathrm{all}}$ and $\mathcal{E}_{\mathrm{good}}$, and the main valid-pairings energy
bound from `v4.tex` (`arXiv:2610.09506`):

1. **Transposition graph $\mathcal{G}$ and combinatorial Laplacian $\mathbf{L}$**:
   `Pairing.Adj`, `pairingLap`, `pairingLap_eq_half_sum_sym2`, `gen_lift`, and `increment_lift_f`.
2. **All-pairings energy $\mathcal{E}_{\mathrm{all}}$, valid-pairings energy
   $\mathcal{E}_{\mathrm{good}}$, and the valid-pairings energy bound**:
   `allPairingsEnergy`, `validPairingsEnergy`, `unrestricted_pair_sum_var_le`, and
   `energy_estimate`.

## Main declarations

- `Papers.arxiv_2610_09506.Pairing.Adj`, `Papers.arxiv_2610_09506.pairingLap`.
- `Papers.arxiv_2610_09506.gen_lift`, `Papers.arxiv_2610_09506.increment_lift_f`.
- `Papers.arxiv_2610_09506.allPairingsEnergy`, `Papers.arxiv_2610_09506.validPairingsEnergy`,
  `Papers.arxiv_2610_09506.energy_estimate`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{eq:gen-definition}`, `\label{lem:increment-lift-f}`:
    `pairingLap`, `pairingLap_eq_half_sum_sym2`, `gen_lift`, `increment_lift_f`.
  - `\label{lem:energy-estimate}`,
    `\label{eq:hat-f-norm-bound}`:
    `allPairingsEnergy`, `validPairingsEnergy`, `unrestricted_pair_sum_var_le`, `energy_estimate`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Transposition Graph $\mathcal{G}$ and Combinatorial Laplacian $\mathbf{L}$ -/

section OrderedSym2Sum
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Conversion between summing over non-diagonal unordered pairs $\alpha \in \binom{S}{2}$ and
summing over ordered distinct pairs $(a, b) \in S \times S$ ($a \ne b$). -/
theorem sum_sym2_not_isDiag_eq_half_sum_ordered (φ : Sym2 S → ℝ) :
    ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag), φ α =
      (1 / 2 : ℝ) * ∑ a : S, ∑ b ∈ univ.erase a, φ s(a, b) := by
  let Ord := (univ ×ˢ univ : Finset (S × S)).filter (fun ab ↦ ab.1 ≠ ab.2)
  have hOrd : (∑ a : S, ∑ b ∈ univ.erase a, φ s(a, b)) = ∑ ab ∈ Ord, φ s(ab.1, ab.2) := by
    dsimp only [Ord]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext b; simp [ne_comm]
  rw [hOrd]
  have hgroup :
      ∑ ab ∈ Ord, φ s(ab.1, ab.2) =
        ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
          ∑ ab ∈ Ord.filter (fun ab ↦ s(ab.1, ab.2) = α), φ α := by
    rw [← sum_fiberwise_of_maps_to (g := fun ab : S × S ↦ s(ab.1, ab.2))]
    · refine sum_congr rfl fun α _ ↦ sum_congr rfl fun ab hab ↦ ?_
      rw [(mem_filter.mp hab).2]
    · intro ab hab
      exact mem_filter.mpr ⟨mem_univ _, Sym2.mk_isDiag_iff.not.mpr (mem_filter.mp hab).2⟩
  have htwo : ∀ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
      (Ord.filter (fun ab ↦ s(ab.1, ab.2) = α)).card = 2 := by
    intro α hα
    have hnd := (mem_filter.mp hα).2
    induction α using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      have hset : Ord.filter (fun ab ↦ s(ab.1, ab.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Ord, mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff,
          mem_insert, mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
  rw [hgroup]
  have h2 : ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
      ∑ _ab ∈ Ord.filter (fun ab ↦ s(ab.1, ab.2) = α), φ α =
      ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag), 2 * φ α :=
    sum_congr rfl fun α hα ↦ by rw [sum_const, htwo α hα, nsmul_eq_mul]; ring
  rw [h2, ← mul_sum]; ring

end OrderedSym2Sum

namespace Pairing

/-- Adjacency $X \sim Y$ in the transposition graph $\mathcal{G}$ on `Pairing S`: $X \ne Y$ and
$Y = \theta_{v, u} X$ for some stub transposition. -/
def Adj {S : Type*} [DecidableEq S] (X Y : Pairing S) : Prop :=
  X ≠ Y ∧ ∃ v u : S, transpose v u X = Y

theorem adj_iff_exists_sym2 {S : Type*} [DecidableEq S] (X Y : Pairing S) :
    Adj X Y ↔ X ≠ Y ∧ ∃ α : Sym2 S, ¬ α.IsDiag ∧ transposeSym2 α X = Y := by
  refine ⟨fun ⟨hne, v, u, htr⟩ ↦ ⟨hne, s(v, u), ?_, by rwa [transposeSym2_mk]⟩,
    fun ⟨hne, α, _, htr⟩ ↦ ⟨hne, ?_⟩⟩
  · rw [Sym2.mk_isDiag_iff]; intro hv; rw [hv, transpose_self] at htr; exact hne htr
  · induction α using Sym2.ind with | _ v u => exact ⟨v, u, by rwa [transposeSym2_mk] at htr⟩

instance instDecidableRelAdj {S : Type*} [Fintype S] [DecidableEq S] :
    DecidableRel (Adj (S := S)) :=
  fun X Y ↦ decidable_of_iff _ (adj_iff_exists_sym2 X Y).symm

theorem adj_symm {S : Type*} [DecidableEq S] {X Y : Pairing S} (h : Adj X Y) : Adj Y X := by
  obtain ⟨hne, v, u, rfl⟩ := h
  exact ⟨hne.symm, v, u, transpose_transpose v u X⟩

end Pairing

section PairingLaplacian
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Combinatorial Laplacian $\mathbf{L}$ of the transposition graph $\mathcal{G}$ on `Pairing
S`: $(\mathbf{L} g)(X) = \sum_{Y \sim X} (g(X) - g(Y))$. -/
noncomputable def pairingLap (g : Pairing S → ℝ) (X : Pairing S) : ℝ :=
  ∑ Y ∈ univ.filter (Pairing.Adj X), (g X - g Y)

lemma pairingLap_apply (g : Pairing S → ℝ) (X : Pairing S) :
    pairingLap g X = ∑ Y ∈ univ.filter (Pairing.Adj X), (g X - g Y) := by
  unfold pairingLap; rfl

/-- Unordered-pair expansion of $\mathbf{L}$:
$$(\mathbf{L} g)(X) = \frac{1}{2} \sum_{\alpha \in \binom{S}{2}} (g(X) - g(\theta_\alpha X)).$$ -/
theorem pairingLap_eq_half_sum_sym2 (g : Pairing S → ℝ) (X : Pairing S) :
    pairingLap g X =
      (1 / 2 : ℝ) * ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
        (g X - g (X.transposeSym2 α)) := by
  rw [pairingLap_apply]
  let M := univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ X.transposeSym2 α ≠ X)
  have htrim :
      ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag), (g X - g (X.transposeSym2 α)) =
        ∑ α ∈ M, (g X - g (X.transposeSym2 α)) := by
    refine (sum_subset (fun α hα ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2.1⟩)
      fun α hα hnot ↦ ?_).symm
    have heq : X.transposeSym2 α = X := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2, hne⟩)
    rw [heq, sub_self]
  rw [htrim]
  have hgroup :
      ∑ α ∈ M, (g X - g (X.transposeSym2 α)) =
        ∑ Y ∈ univ.filter (Pairing.Adj X),
          ∑ _α ∈ M.filter (fun α ↦ X.transposeSym2 α = Y), (g X - g Y) := by
    rw [← sum_fiberwise_of_maps_to (g := fun α : Sym2 S ↦ X.transposeSym2 α)]
    · refine sum_congr rfl fun Y _ ↦ sum_congr rfl fun α hα ↦ ?_
      rw [(mem_filter.mp hα).2]
    · intro α hα
      obtain ⟨_, hnd, hne⟩ := mem_filter.mp hα
      exact mem_filter.mpr ⟨mem_univ _,
        (Pairing.adj_iff_exists_sym2 X _).mpr ⟨hne.symm, α, hnd, rfl⟩⟩
  have htwo : ∀ Y ∈ univ.filter (Pairing.Adj X),
      (M.filter (fun α ↦ X.transposeSym2 α = Y)).card = 2 := by
    intro Y hY
    obtain ⟨hne, v, u, htr⟩ := (mem_filter.mp hY).2
    have heq_f : M.filter (fun α ↦ X.transposeSym2 α = Y) =
        univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag ∧ X.transposeSym2 α = Y) := by
      ext α; simp only [M, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨⟨hnd, _⟩, he⟩ ↦ ⟨hnd, he⟩, fun ⟨hnd, he⟩ ↦ ⟨⟨hnd, he ▸ hne.symm⟩, he⟩⟩
    rw [heq_f]
    exact Pairing.card_transpositions_eq_two_of_ne hne htr
  rw [hgroup]
  have h2 : ∑ Y ∈ univ.filter (Pairing.Adj X),
      ∑ _α ∈ M.filter (fun α ↦ X.transposeSym2 α = Y), (g X - g Y) =
      ∑ Y ∈ univ.filter (Pairing.Adj X), 2 * (g X - g Y) :=
    sum_congr rfl fun Y hY ↦ by rw [sum_const, htwo Y hY, nsmul_eq_mul]; ring
  rw [h2, ← mul_sum]; ring

theorem pairingLap_eq_quarter_sum_ordered (g : Pairing S → ℝ) (X : Pairing S) :
    pairingLap g X =
      (1 / 4 : ℝ) * ∑ a : S, ∑ b ∈ univ.erase a, (g X - g (X.transpose a b)) := by
  rw [pairingLap_eq_half_sum_sym2,
    sum_sym2_not_isDiag_eq_half_sum_ordered (fun α ↦ g X - g (X.transposeSym2 α)), ← mul_assoc]
  norm_num

/-- Action of $\mathbf{L}$ on a single-pair indicator $\mathbf{1}_\alpha$:
$(\mathbf{L} \mathbf{1}_\alpha)(X) = (2k - 1) \mathbf{1}_\alpha(X) - 1$ for $|S| = 2k$ ($k \ge 1$)
and $\alpha = \{v, u\}$ ($v \ne u$). -/
theorem pairingLap_pairIndicator {k : ℕ} (hk : 1 ≤ k) (hS : Fintype.card S = 2 * k)
    {v u : S} (hvu : v ≠ u) (X : Pairing S) :
    pairingLap (fun Y : Pairing S ↦ if s(v, u) ∈ Y.pairs then (1 : ℝ) else 0) X =
      (2 * (k : ℝ) - 1) * (if s(v, u) ∈ X.pairs then 1 else 0) - 1 := by
  rw [pairingLap_eq_quarter_sum_ordered]
  let Ord := (univ ×ˢ univ : Finset (S × S)).filter (fun ab ↦ ab.1 ≠ ab.2)
  have hOrd : (∑ a : S, ∑ b ∈ univ.erase a,
      ((if s(v, u) ∈ X.pairs then (1 : ℝ) else 0) -
       (if s(v, u) ∈ (X.transpose a b).pairs then (1 : ℝ) else 0))) =
      ∑ ab ∈ Ord,
        ((if s(v, u) ∈ X.pairs then (1 : ℝ) else 0) -
         (if s(v, u) ∈ (X.transpose ab.1 ab.2).pairs then (1 : ℝ) else 0)) := by
    dsimp only [Ord]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext b; simp [ne_comm]
  rw [hOrd]
  by_cases hm : s(v, u) ∈ X.pairs
  · -- Case s(v, u) ∈ X.pairs: exactly 4*(2k - 2) ordered pairs remove s(v, u)
    have hpvu : X.partner v = u := (X.mem_pairs_iff v u).mp hm
    have hpuv : X.partner u = v := by rw [← hpvu, X.partner_partner]
    simp only [hm, ↓reduceIte, mul_one]
    let Rem := (({v, u} : Finset S) ×ˢ (univ \ {v, u})) ∪
      ((univ \ {v, u}) ×ˢ ({v, u} : Finset S))
    have hRem_card : Rem.card = 4 * (2 * k - 2) := by
      have hdisj : Disjoint (({v, u} : Finset S) ×ˢ (univ \ {v, u}))
          ((univ \ {v, u}) ×ˢ ({v, u} : Finset S)) :=
        disjoint_left.mpr fun ab h1 h2 ↦
          (mem_sdiff.mp (mem_product.mp h2).1).2 (mem_product.mp h1).1
      have hc2 : ({v, u} : Finset S).card = 2 := card_pair hvu
      have hcrest : (univ \ ({v, u} : Finset S)).card = 2 * k - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hS, hc2]
      rw [card_union_of_disjoint hdisj, card_product, card_product, hc2, hcrest]
      omega
    have hiff : ∀ ab ∈ Ord,
        s(v, u) ∉ (X.transpose ab.1 ab.2).pairs ↔ ab ∈ Rem := by
      rintro ⟨a, b⟩ hab
      have hab_ne : a ≠ b := (mem_filter.mp hab).2
      rw [Pairing.mem_pairs_iff, Pairing.transpose_partner]
      simp only [Rem, mem_union, mem_product, mem_sdiff, mem_univ, true_and, mem_insert,
        mem_singleton]
      by_cases ha : a = v ∨ a = u <;> by_cases hb : b = v ∨ b = u
      · -- Both a, b ∈ {v, u} with a ≠ b, so swap a b swaps v and u
        have hkeep : Equiv.swap a b (X.partner (Equiv.swap a b v)) = u := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab_ne
          · rw [Equiv.swap_apply_left, hpuv, Equiv.swap_apply_left]
          · rw [Equiv.swap_apply_right, hpuv, Equiv.swap_apply_right]
          · exact absurd rfl hab_ne
        simp [ha, hb, hkeep]
      · -- a ∈ {v, u}, b ∉ {v, u}
        simp only [not_or, ← ne_eq] at hb
        have hdrop : Equiv.swap a b (X.partner (Equiv.swap a b v)) ≠ u := by
          rcases ha with rfl | rfl
          · rw [Equiv.swap_apply_left]
            intro heq
            have hbu : X.partner b = u := by
              have := congrArg (Equiv.swap a b) heq
              rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hvu.symm hb.2.symm] at this
            exact hb.1 (X.partner_bijective.injective (hbu.trans hpvu.symm))
          · rw [Equiv.swap_apply_of_ne_of_ne hvu hb.1.symm, hpvu, Equiv.swap_apply_left]
            exact hb.2
        simp [ha, hb.1, hb.2, hdrop]
      · -- a ∉ {v, u}, b ∈ {v, u}
        simp only [not_or, ← ne_eq] at ha
        have hdrop : Equiv.swap a b (X.partner (Equiv.swap a b v)) ≠ u := by
          rcases hb with rfl | rfl
          · rw [Equiv.swap_apply_right]
            intro heq
            have hau : X.partner a = u := by
              have := congrArg (Equiv.swap a b) heq
              rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne ha.2.symm hvu.symm] at this
            exact ha.1 (X.partner_bijective.injective (hau.trans hpvu.symm))
          · rw [Equiv.swap_apply_of_ne_of_ne ha.1.symm hvu, hpvu, Equiv.swap_apply_right]
            exact ha.2
        simp [ha.1, ha.2, hb, hdrop]
      · -- Neither a nor b in {v, u}
        simp only [not_or, ← ne_eq] at ha hb
        have hkeep : Equiv.swap a b (X.partner (Equiv.swap a b v)) = u := by
          rw [Equiv.swap_apply_of_ne_of_ne ha.1.symm hb.1.symm, hpvu,
            Equiv.swap_apply_of_ne_of_ne ha.2.symm hb.2.symm]
        simp [ha.1, ha.2, hb.1, hb.2, hkeep]
    have hsum_eq :
        (∑ ab ∈ Ord, (1 - if s(v, u) ∈ (X.transpose ab.1 ab.2).pairs then (1 : ℝ) else 0)) =
          (Rem.card : ℝ) := by
      have hsub : Rem ⊆ Ord := fun ⟨a, b⟩ h ↦ by
        simp only [Ord, mem_filter, mem_product, mem_univ, true_and]
        rcases mem_union.mp h with h1 | h2
        · intro rfl; exact (mem_sdiff.mp (mem_product.mp h1).2).2 (mem_product.mp h1).1
        · intro rfl; exact (mem_sdiff.mp (mem_product.mp h2).1).2 (mem_product.mp h2).2
      rw [← sum_subset hsub]
      · trans (∑ _ab ∈ Rem, (1 : ℝ))
        · refine sum_congr rfl fun ab hab ↦ ?_
          have hnot_in := (hiff ab (hsub hab)).mpr hab
          simp [hnot_in]
        · rw [sum_const, nsmul_eq_mul, mul_one]
      · intro ab hab hnotR
        have hin : s(v, u) ∈ (X.transpose ab.1 ab.2).pairs := by
          by_contra hc; exact hnotR ((hiff ab hab).mp hc)
        simp [hin]
    rw [hsum_eq, hRem_card]
    have hc : ((4 * (2 * k - 2) : ℕ) : ℝ) = 4 * (2 * (k : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hc]; ring
  · -- Case s(v, u) ∉ X.pairs: exactly 4 ordered pairs {(v, w), (w, v), (u, z), (z, u)} introduce it
    set z := X.partner v
    set w := X.partner u
    have hzv : z ≠ v := X.loopless v
    have hwu : w ≠ u := X.loopless u
    have hzu : z ≠ u := fun h ↦ hm ((X.mem_pairs_iff v u).mpr h)
    have hwv : w ≠ v := fun h ↦ hm ((X.mem_pairs_iff v u).mpr
      (by have hp := X.partner_partner u; rw [show X.partner u = w from rfl, h] at hp; exact hp))
    have hzw : z ≠ w := fun h ↦ hvu (X.partner_bijective.injective h)
    simp only [hm, ↓reduceIte, mul_zero, zero_sub]
    let Intro : Finset (S × S) := {(v, w), (w, v), (u, z), (z, u)}
    have hIntro_card : Intro.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h; exact hzu.symm (Prod.mk.inj h).1
      · simp [Prod.mk.injEq, hzw.symm, hwu]
      · simp [Prod.mk.injEq, hwv.symm, hvu, hzv.symm]
    have hiff : ∀ ab ∈ Ord,
        s(v, u) ∈ (X.transpose ab.1 ab.2).pairs ↔ ab ∈ Intro := by
      rintro ⟨a, b⟩ hab
      have hab_ne : a ≠ b := (mem_filter.mp hab).2
      rw [Pairing.mem_pairs_iff, Pairing.transpose_partner]
      simp only [Intro, mem_insert, mem_singleton, Prod.mk.injEq]
      have hswap_iff : Equiv.swap a b (X.partner (Equiv.swap a b v)) = u ↔
          X.partner (Equiv.swap a b v) = Equiv.swap a b u :=
        ⟨fun h ↦ by have := congrArg (Equiv.swap a b) h; simpa using this,
         fun h ↦ by have := congrArg (Equiv.swap a b) h; simpa using this⟩
      rw [hswap_iff]
      refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
      · by_cases hav : a = v
        · rw [hav, Equiv.swap_apply_left] at hp
          by_cases hbu : b = u
          · rw [hbu, Equiv.swap_apply_right] at hp
            have hvu_p : X.partner v = u := by rw [← hp, X.partner_partner]
            exact absurd ((X.mem_pairs_iff v u).mpr hvu_p) hm
          · rw [Equiv.swap_apply_of_ne_of_ne hvu.symm (Ne.symm hbu)] at hp
            have hbw : b = w := by rw [← X.partner_partner b, hp]
            exact Or.inl ⟨hav, hbw⟩
        by_cases hbv : b = v
        · rw [hbv, Equiv.swap_apply_right] at hp
          by_cases hau : a = u
          · rw [hau, Equiv.swap_apply_left] at hp
            exact absurd hp hwv
          · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hau) hvu.symm] at hp
            have haw : a = w := by rw [← X.partner_partner a, hp]
            exact Or.inr (Or.inl ⟨haw, hbv⟩)
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hav) (Ne.symm hbv)] at hp
        by_cases hau : a = u
        · rw [hau, Equiv.swap_apply_left] at hp
          exact Or.inr (Or.inr (Or.inl ⟨hau, hp.symm⟩))
        by_cases hbu : b = u
        · rw [hbu, Equiv.swap_apply_right] at hp
          exact Or.inr (Or.inr (Or.inr ⟨hp.symm, hbu⟩))
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hau) (Ne.symm hbu)] at hp
        exact absurd hp hzu
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvu.symm hwu.symm,
            X.partner_partner u]
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwu.symm hvu.symm,
            X.partner_partner u]
        · rw [Equiv.swap_apply_of_ne_of_ne hvu hzv.symm, Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne hzv.symm hvu, Equiv.swap_apply_right]
    have hsub : Intro ⊆ Ord := by
      rintro ⟨a, b⟩ h
      simp only [Ord, mem_filter, mem_product, mem_univ, true_and]
      simp only [Intro, mem_insert, mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwv.symm
      · exact hwv
      · exact hzu.symm
      · exact hzu
    have hsum_eq :
        (∑ ab ∈ Ord, -(if s(v, u) ∈ (X.transpose ab.1 ab.2).pairs then (1 : ℝ) else 0)) =
          -(Intro.card : ℝ) := by
      rw [← sum_subset hsub]
      · trans (∑ _ab ∈ Intro, (-1 : ℝ))
        · refine sum_congr rfl fun ab hab ↦ ?_
          have hin := (hiff ab (hsub hab)).mpr hab
          simp [hin]
        · rw [sum_const, nsmul_eq_mul]; ring
      · intro ab hab hnotI
        have hnot_in : s(v, u) ∉ (X.transpose ab.1 ab.2).pairs :=
          fun hc ↦ hnotI ((hiff ab hab).mp hc)
        simp [hnot_in]
    rw [hsum_eq, hIntro_card]; norm_num

end PairingLaplacian

/-! ### 2. Lifted Laplacian Identity (Lemma 3.5) and Lift Increment (Lemma 3.6) -/

section LiftLaplacianAndIncrement
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Action of the transposition Laplacian $\mathbf{L}$ on lifted functions $\mathbf{T} f$:
$$(\mathbf{L} \mathbf{T} f)(X) = (2k - 1)(\mathbf{T} f)(X) -
\sum_{\alpha \in \binom{\mathcal{S}}{2}} \widehat{f}(\alpha).$$ -/
theorem gen_lift {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : Pairing (Stub d σ)) :
    pairingLap (liftOp f) X =
      (2 * (k : ℝ) - 1) * liftOp f X -
        ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag), stubPairExtend f α := by
  let Snd := univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag)
  have hlift_sum : ∀ Y : Pairing (Stub d σ),
      liftOp f Y = ∑ α ∈ Snd, stubPairExtend f α * (if α ∈ Y.pairs then 1 else 0) := fun Y ↦ by
    rw [liftOp_apply]
    refine (sum_congr rfl fun α (hα : α ∈ Y.pairs) ↦ ?_).trans
      (sum_subset (fun α hα ↦ mem_filter.mpr ⟨mem_univ _, Y.not_isDiag_of_mem_pairs hα⟩)
        fun α _ hnot ↦ by simp [hnot])
    simp [hα]
  have hlin : pairingLap (liftOp f) X =
      ∑ α ∈ Snd, stubPairExtend f α *
        pairingLap (fun Y ↦ if α ∈ Y.pairs then (1 : ℝ) else 0) X := by
    simp only [pairingLap_apply, hlift_sum]
    calc ∑ Y ∈ univ.filter (Pairing.Adj X),
          ((∑ α ∈ Snd, stubPairExtend f α * if α ∈ X.pairs then 1 else 0) -
           (∑ α ∈ Snd, stubPairExtend f α * if α ∈ Y.pairs then 1 else 0))
        = ∑ Y ∈ univ.filter (Pairing.Adj X), ∑ α ∈ Snd,
            stubPairExtend f α *
              ((if α ∈ X.pairs then (1 : ℝ) else 0) - (if α ∈ Y.pairs then 1 else 0)) :=
          sum_congr rfl fun Y _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ α ∈ Snd, stubPairExtend f α *
            ∑ Y ∈ univ.filter (Pairing.Adj X),
              ((if α ∈ X.pairs then (1 : ℝ) else 0) - (if α ∈ Y.pairs then 1 else 0)) := by
          rw [sum_comm]
          exact sum_congr rfl fun α _ ↦ (mul_sum _ _ _).symm
  rw [hlin]
  have hS := card_stub hd hk hσ
  have heach : ∀ α ∈ Snd,
      stubPairExtend f α * pairingLap (fun Y ↦ if α ∈ Y.pairs then (1 : ℝ) else 0) X =
        (2 * (k : ℝ) - 1) * (stubPairExtend f α * (if α ∈ X.pairs then 1 else 0)) -
          stubPairExtend f α := by
    intro α hα
    have hnd := (mem_filter.mp hα).2
    induction α using Sym2.ind with
    | _ pv pu =>
      have hpvu : pv ≠ pu := Sym2.mk_isDiag_iff.not.mp hnd
      rw [pairingLap_pairIndicator hk1 hS hpvu X]
      ring
  rw [sum_congr rfl heach, sum_sub_distrib, ← mul_sum, ← hlift_sum X]

/-- Increment formula for $\mathbf{T} f$ along a stub transposition $\theta_{\vec{v}, \vec{u}}$:
zero when $\{\vec{v}, \vec{u}\} \in X$, and
$\widehat{f}(\{\vec{v}, \vec{w}\}) + \widehat{f}(\{\vec{u}, \vec{z}\}) -
\widehat{f}(\{\vec{v}, \vec{z}\}) - \widehat{f}(\{\vec{u}, \vec{w}\})$ otherwise. -/
theorem increment_lift_f {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : Pairing (Stub d σ))
    {pv pu : Stub d σ} (hpvu : pv ≠ pu) :
    (s(pv, pu) ∈ X.pairs → liftOp f (X.transpose pv pu) - liftOp f X = 0) ∧
    (s(pv, pu) ∉ X.pairs →
      liftOp f (X.transpose pv pu) - liftOp f X =
        stubPairExtend f s(pv, X.partner pu) + stubPairExtend f s(pu, X.partner pv) -
          stubPairExtend f s(pv, X.partner pv) - stubPairExtend f s(pu, X.partner pu)) := by
  refine ⟨fun hm ↦ by rw [X.transpose_eq_self_of_mem hm, sub_self], fun hnot ↦ ?_⟩
  obtain ⟨_, _, hpairs_eq⟩ := X.transpose_pairs_of_notMem hpvu hnot
  set pz := X.partner pv
  set pw := X.partner pu
  have hzv : pz ≠ pv := X.loopless pv
  have hwu : pw ≠ pu := X.loopless pu
  have hzu : pz ≠ pu := fun h ↦ hnot ((X.mem_pairs_iff pv pu).mpr h)
  have hwv : pw ≠ pv := fun h ↦ hnot ((X.mem_pairs_iff pv pu).mpr
    (by have hp := X.partner_partner pu; rw [show X.partner pu = pw from rfl, h] at hp; exact hp))
  have hzw : pz ≠ pw := fun h ↦ hpvu (X.partner_bijective.injective h)
  have hsub_rem : ({s(pv, pz), s(pu, pw)} : Finset (Sym2 (Stub d σ))) ⊆ X.pairs := by
    intro α hα
    rcases mem_insert.mp hα with rfl | h2
    · exact (X.mem_pairs_iff pv pz).mpr rfl
    · rw [mem_singleton.mp h2]; exact (X.mem_pairs_iff pu pw).mpr rfl
  have hdisj_new : Disjoint (X.pairs \ {s(pv, pz), s(pu, pw)}) {s(pv, pw), s(pu, pz)} := by
    rw [disjoint_right]
    intro α hα hmem
    have hinX := (mem_sdiff.mp hmem).1
    rcases mem_insert.mp hα with rfl | h2
    · exact hzw (((X.mem_pairs_iff pv pw).mp hinX))
    · rw [mem_singleton.mp h2] at hinX
      exact hzw.symm (((X.mem_pairs_iff pu pz).mp hinX))
  have hne_rem : s(pv, pz) ≠ s(pu, pw) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
    · exact hpvu rfl
    · exact hwv h1.symm
  have hne_new : s(pv, pw) ≠ s(pu, pz) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
    · exact hpvu rfl
    · exact hzv h1.symm
  rw [liftOp_apply, liftOp_apply, hpairs_eq, sum_union hdisj_new,
    sum_sdiff_eq_sub hsub_rem, sum_pair hne_rem, sum_pair hne_new]
  ring

end LiftLaplacianAndIncrement

/-! ### 3. All-Pairings Energy $\mathcal{E}_{\mathrm{all}}$, Valid-Pairings Energy
$\mathcal{E}_{\mathrm{good}}$, and Lemma 3.7 -/

section PairingEnergiesDefs
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- All-pairings Dirichlet energy $\mathcal{E}_{\mathrm{all}}(g, g) =
\langle g, \mathbf{L} g \rangle_{\pi_{\mathcal{P}}}$ on `Pairing S`. -/
noncomputable def allPairingsEnergy (g : Pairing S → ℝ) : ℝ :=
  l2Inner (Pairing.uniformProb S) g (pairingLap g)

/-- Symmetrized transposition-square representation of $\mathcal{E}_{\mathrm{all}}(g, g)$:
$$\mathcal{E}_{\mathrm{all}}(g, g) = \frac{1}{4} \mathbb{E}_{X \sim \pi_{\mathcal{P}}}
\Bigl[\sum_{\alpha \in \binom{S}{2}} (g(\theta_\alpha X) - g(X))^2\Bigr].$$ -/
theorem allPairingsEnergy_eq (g : Pairing S → ℝ) :
    allPairingsEnergy g =
      (1 / 4 : ℝ) * probExpect (Pairing.uniformProb S)
        (fun X ↦ ∑ α ∈ univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag),
          (g (X.transposeSym2 α) - g X) ^ 2) := by
  unfold allPairingsEnergy
  rw [l2Inner_def, probExpect_def]
  simp only [pairingLap_eq_half_sum_sym2]
  let Snd := univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag)
  calc ∑ X : Pairing S, Pairing.uniformProb S X *
        (g X * ((1 / 2 : ℝ) * ∑ α ∈ Snd, (g X - g (X.transposeSym2 α))))
      = (1 / 2 : ℝ) * ∑ α ∈ Snd, ∑ X : Pairing S,
          (1 / (Fintype.card (Pairing S) : ℝ)) * (g X * (g X - g (X.transposeSym2 α))) := by
        simp only [Pairing.uniformProb_apply, ← mul_assoc, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun α _ ↦ sum_congr rfl fun X _ ↦ by ring
    _ = (1 / 4 : ℝ) * ∑ α ∈ Snd, ∑ X : Pairing S,
          (1 / (Fintype.card (Pairing S) : ℝ)) * (g (X.transposeSym2 α) - g X) ^ 2 := by
        have hhalf : (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 := by norm_num
        rw [hhalf, mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun α _ ↦ ?_
        have hbij : ∑ X : Pairing S,
            (1 / (Fintype.card (Pairing S) : ℝ)) * (g X * (g X - g (X.transposeSym2 α))) =
            ∑ X : Pairing S,
              (1 / (Fintype.card (Pairing S) : ℝ)) *
                (g (X.transposeSym2 α) * (g (X.transposeSym2 α) - g X)) := by
          refine Fintype.sum_bijective (fun X : Pairing S ↦ X.transposeSym2 α)
            ⟨fun _ _ h ↦ by
              have := congrArg (Pairing.transposeSym2 α) h; simpa using this,
             fun Y ↦ ⟨Y.transposeSym2 α, Y.transposeSym2_involutive α⟩⟩ _ _ fun X ↦ ?_
          rw [X.transposeSym2_involutive α]
        have htwo : ∀ s : ℝ, 2 * s = s + s := fun s ↦ two_mul s
        rw [htwo (∑ X : Pairing S, _)]
        conv_lhs => arg 2; rw [hbij]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun X _ ↦ by ring
    _ = (1 / 4 : ℝ) * ∑ X : Pairing S, Pairing.uniformProb S X *
          ∑ α ∈ Snd, (g (X.transposeSym2 α) - g X) ^ 2 := by
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun X _ ↦ by
          rw [Pairing.uniformProb_apply, mul_sum]

/-- Disjoint-pairs algebraic identity:
for any $g : \mathrm{Sym2}(S) \to \mathbb{R}$ vanishing on diagonal pairs,
$$\sum_{\alpha \cap \beta = \emptyset} g(\alpha) g(\beta) =
\Bigl(\sum_\alpha g(\alpha)\Bigr)^2 + \sum_\alpha g(\alpha)^2 -
\sum_{v \in S} \Bigl(\sum_{\alpha \ni v} g(\alpha)\Bigr)^2.$$ -/
theorem sum_disjoint_sym2_mul {g : Sym2 S → ℝ} (hdiag : ∀ s : S, g s(s, s) = 0) :
    (∑ α : Sym2 S, ∑ β : Sym2 S,
      if (∀ s : S, ¬ (s ∈ α ∧ s ∈ β)) then g α * g β else 0) =
      (∑ α : Sym2 S, g α) ^ 2 + (∑ α : Sym2 S, g α ^ 2) -
        ∑ v : S, (∑ α : Sym2 S, if v ∈ α then g α else 0) ^ 2 := by
  have hexp1 : (∑ α : Sym2 S, g α) ^ 2 = ∑ α : Sym2 S, ∑ β : Sym2 S, g α * g β := by
    rw [sq, sum_mul]; exact sum_congr rfl fun α _ ↦ mul_sum _ _ _
  have hexp2 : ∑ α : Sym2 S, g α ^ 2 =
      ∑ α : Sym2 S, ∑ β : Sym2 S, if α = β then g α * g β else 0 :=
    sum_congr rfl fun α _ ↦ by simp [sq]
  have hexp3 : ∑ v : S, (∑ α : Sym2 S, if v ∈ α then g α else 0) ^ 2 =
      ∑ α : Sym2 S, ∑ β : Sym2 S,
        ((univ.filter (fun v : S ↦ v ∈ α ∧ v ∈ β)).card : ℝ) * (g α * g β) := by
    calc ∑ v : S, (∑ α : Sym2 S, if v ∈ α then g α else 0) ^ 2
        = ∑ v : S, ∑ α : Sym2 S, ∑ β : Sym2 S,
            if v ∈ α ∧ v ∈ β then g α * g β else 0 := by
          refine sum_congr rfl fun v _ ↦ ?_
          rw [sq, sum_mul]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun β _ ↦ by
            by_cases h1 : v ∈ α <;> by_cases h2 : v ∈ β <;> simp [h1, h2]
      _ = ∑ α : Sym2 S, ∑ β : Sym2 S,
            ∑ v : S, if v ∈ α ∧ v ∈ β then g α * g β else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun α _ ↦ sum_comm
      _ = _ := sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hexp1, hexp2, hexp3, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun β _ ↦ ?_
  by_cases hαd : α.IsDiag
  · obtain ⟨s, rfl⟩ : ∃ s, α = s(s, s) := by
      induction α using Sym2.ind with | _ a b => exact ⟨a, Sym2.mk_isDiag_iff.mp hαd ▸ rfl⟩
    simp [hdiag s]
  by_cases hβd : β.IsDiag
  · obtain ⟨s, rfl⟩ : ∃ s, β = s(s, s) := by
      induction β using Sym2.ind with | _ a b => exact ⟨a, Sym2.mk_isDiag_iff.mp hβd ▸ rfl⟩
    simp [hdiag s]
  -- Both α and β are non-diagonal
  by_cases hab_eq : α = β
  · subst hab_eq
    induction α using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := Sym2.mk_isDiag_iff.not.mp hαd
      have hc2 : (univ.filter (fun v : S ↦ v ∈ s(u, w) ∧ v ∈ s(u, w))).card = 2 := by
        have hset : univ.filter (fun v : S ↦ v ∈ s(u, w) ∧ v ∈ s(u, w)) = {u, w} := by
          ext v; simp [Sym2.mem_iff]
        rw [hset, card_pair huw]
      have hnot_disj : ¬ ∀ s : S, ¬ (s ∈ s(u, w) ∧ s ∈ s(u, w)) :=
        fun h ↦ h u ⟨Sym2.mem_mk_left u w, Sym2.mem_mk_left u w⟩
      simp only [hnot_disj, ↓reduceIte, hc2, Nat.cast_ofNat]
      ring
  · by_cases hdisj : ∀ s : S, ¬ (s ∈ α ∧ s ∈ β)
    · rw [ite_eq_left hdisj, ite_eq_right hab_eq]
      have hc0 : (univ.filter (fun v : S ↦ v ∈ α ∧ v ∈ β)).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v _ ↦ hdisj v)
      rw [hc0, Nat.cast_zero]
      ring
    · push Not at hdisj
      obtain ⟨v₀, hvα, hvβ⟩ := hdisj
      have hc1 : (univ.filter (fun v : S ↦ v ∈ α ∧ v ∈ β)).card = 1 := by
        refine card_eq_one.mpr ⟨v₀, eq_singleton_iff_unique_mem.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hvα, hvβ⟩, fun v hv ↦ ?_⟩⟩
        by_contra hne
        obtain ⟨_, hv1, hv2⟩ := mem_filter.mp hv
        -- Two distinct elements v, v₀ in both non-diagonal Sym2's forces α = s(v, v₀) = β!
        have heq_pair : ∀ γ : Sym2 S, v ∈ γ → v₀ ∈ γ → γ = s(v, v₀) := by
          intro γ h1 h2
          induction γ using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp h1 with rfl | rfl <;>
              rcases Sym2.mem_iff.mp h2 with rfl | rfl
            · exact absurd rfl hne
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne
        exact hab_eq ((heq_pair α hv1 hvα).trans (heq_pair β hv2 hvβ).symm)
      simp only [hab_eq, ↓reduceIte, hc1, Nat.cast_one]
      have hnot_d : ¬ ∀ s : S, ¬ (s ∈ α ∧ s ∈ β) := fun h ↦ h v₀ ⟨hvα, hvβ⟩
      simp only [hnot_d, ↓reduceIte]
      ring

/-- Generic unrestricted pairing-sum variance bound:
for $|S| = 2k$ ($k \ge 2$), `[Nonempty (Pairing S)]`, and any $g : \mathrm{Sym2}(S) \to
\mathbb{R}$ vanishing on diagonal pairs,
$$\mathrm{Var}_{X \sim \pi_{\mathcal{P}}}\Bigl(\sum_{\alpha \in X} g(\alpha)\Bigr) \le
\frac{2k - 2}{(2k - 1)(2k - 3)} \sum_{\alpha \in \mathrm{Sym2}(S)} g(\alpha)^2.$$ -/
theorem unrestricted_pair_sum_var_le [Nonempty (Pairing S)] {k : ℕ} (hk : 2 ≤ k)
    (hS : Fintype.card S = 2 * k) {g : Sym2 S → ℝ} (hdiag : ∀ s : S, g s(s, s) = 0) :
    probVar (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, g α) ≤
      ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
        ∑ α : Sym2 S, g α ^ 2 := by
  let Snd := univ.filter (fun α : Sym2 S ↦ ¬ α.IsDiag)
  have hSnd_card : Snd.card = k * (2 * k - 1) := by
    have h2 := sum_sym2_not_isDiag_eq_half_sum_ordered (fun _ : Sym2 S ↦ (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _),
      card_univ, hS] at h2
    have hreal : (Snd.card : ℝ) = ((k * (2 * k - 1) : ℕ) : ℝ) := by
      have hc1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      conv_rhs => rw [Nat.cast_mul, hc1]
      rw [h2, hc1]; push_cast; ring
    exact Nat.cast_injective hreal
  have hSnd_pos : 0 < (Snd.card : ℝ) := by
    have hpos : 0 < k * (2 * k - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr (hSnd_card ▸ hpos)
  set μg : ℝ := (∑ α ∈ Snd, g α) / (Snd.card : ℝ)
  let g₀ : Sym2 S → ℝ := fun α ↦ if ¬ α.IsDiag then g α - μg else 0
  have hg₀_diag : ∀ s : S, g₀ s(s, s) = 0 := fun s ↦ by simp [g₀]
  have hg₀_sum : ∑ α : Sym2 S, g₀ α = 0 := by
    have hsub : ∑ α : Sym2 S, g₀ α = ∑ α ∈ Snd, (g α - μg) := by
      rw [← sum_subset (subset_univ Snd)]
      · exact sum_congr rfl fun α hα ↦ by simp [g₀, (mem_filter.mp hα).2]
      · intro α _ hnot
        have hd : α.IsDiag := by by_contra hc; exact hnot (mem_filter.mpr ⟨mem_univ _, hc⟩)
        simp [g₀, hd]
    rw [hsub, sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [μg]
    rw [mul_div_cancel₀ _ hSnd_pos.ne', sub_self]
  have hg₀_l2_le : ∑ α : Sym2 S, g₀ α ^ 2 ≤ ∑ α : Sym2 S, g α ^ 2 := by
    have hsplit_g : ∑ α : Sym2 S, g α ^ 2 = ∑ α ∈ Snd, g α ^ 2 := by
      refine (sum_subset (subset_univ Snd) fun α _ hnot ↦ ?_).symm
      have hd : α.IsDiag := by by_contra hc; exact hnot (mem_filter.mpr ⟨mem_univ _, hc⟩)
      induction α using Sym2.ind with
      | _ a b => rw [Sym2.mk_isDiag_iff.mp hd, hdiag b]; norm_num
    have hsplit_g0 : ∑ α : Sym2 S, g₀ α ^ 2 = ∑ α ∈ Snd, (g α - μg) ^ 2 := by
      rw [← sum_subset (subset_univ Snd)]
      · exact sum_congr rfl fun α hα ↦ by simp [g₀, (mem_filter.mp hα).2]
      · intro α _ hnot
        have hd : α.IsDiag := by by_contra hc; exact hnot (mem_filter.mpr ⟨mem_univ _, hc⟩)
        simp [g₀, hd]
    rw [hsplit_g, hsplit_g0]
    have horth : ∑ α ∈ Snd, (g α - μg) ^ 2 = (∑ α ∈ Snd, g α ^ 2) - (Snd.card : ℝ) * μg ^ 2 := by
      have hexp : ∑ α ∈ Snd, (g α - μg) ^ 2 =
          (∑ α ∈ Snd, g α ^ 2) - 2 * μg * (∑ α ∈ Snd, g α) + (Snd.card : ℝ) * μg ^ 2 := by
        calc ∑ α ∈ Snd, (g α - μg) ^ 2
            = ∑ α ∈ Snd, (g α ^ 2 - 2 * μg * g α + μg ^ 2) :=
              sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by
              rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have hsum_eq : ∑ α ∈ Snd, g α = (Snd.card : ℝ) * μg := by
        dsimp [μg]; rw [mul_comm, div_mul_cancel₀ _ hSnd_pos.ne']
      rw [hexp, hsum_eq]; ring
    rw [horth]
    nlinarith [mul_nonneg hSnd_pos.le (sq_nonneg μg)]
  -- Note ∑_{α ∈ X} g α = ∑_{α ∈ X} g₀ α + k * μg since |X.pairs| = k
  have hshift : ∀ X : Pairing S,
      (∑ α ∈ X.pairs, g α) = (∑ α ∈ X.pairs, g₀ α) + (k : ℝ) * μg := fun X ↦ by
    have hcardX : X.pairs.card = k := by
      have h2 := X.two_mul_card_pairs; rw [hS] at h2; omega
    have hcongr : ∑ α ∈ X.pairs, g₀ α = ∑ α ∈ X.pairs, (g α - μg) :=
      sum_congr rfl fun α hα ↦ by simp [g₀, X.not_isDiag_of_mem_pairs hα]
    rw [hcongr, sum_sub_distrib, sum_const, hcardX, nsmul_eq_mul]; ring
  have hvar_eq :
      probVar (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, g α) =
        probVar (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, g₀ α) := by
    have hfn : (fun X : Pairing S ↦ ∑ α ∈ X.pairs, g α) =
        fun X ↦ (∑ α ∈ X.pairs, g₀ α) + (k : ℝ) * μg := funext hshift
    rw [hfn, probVar_add_const Pairing.isProbDist_uniformProb]
  -- Compute E[∑_{α ∈ X} g₀ α] = 0
  have hexp_g₀ : probExpect (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, g₀ α) = 0 := by
    have hexp_any : ∀ h : Sym2 S → ℝ, (∀ s, h s(s, s) = 0) →
        probExpect (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, h α) =
          (1 / (2 * (k : ℝ) - 1)) * ∑ α : Sym2 S, h α := by
      intro h hh
      rw [probExpect_def]
      calc ∑ X : Pairing S, Pairing.uniformProb S X * ∑ α ∈ X.pairs, h α
          = ∑ α : Sym2 S, h α *
              probExpect (Pairing.uniformProb S) (fun X ↦ if α ∈ X.pairs then 1 else 0) := by
            simp only [probExpect_def, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun X _ ↦ ?_
            rw [← sum_subset (subset_univ X.pairs)]
            · exact sum_congr rfl fun α hα ↦ by simp [hα]; ring
            · intro α _ hnot; simp [hnot]
        _ = (1 / (2 * (k : ℝ) - 1)) * ∑ α : Sym2 S, h α := by
            rw [mul_sum]
            refine sum_congr rfl fun α _ ↦ ?_
            by_cases hd : α.IsDiag
            · induction α using Sym2.ind with
              | _ a b => rw [Sym2.mk_isDiag_iff.mp hd, hh b]; simp
            · induction α using Sym2.ind with
              | _ a b =>
                have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hd
                rw [Pairing.unrestricted_single_pair_marginal (by omega) hS hab]; ring
    rw [hexp_any g₀ hg₀_diag, hg₀_sum, mul_zero]
  rw [hvar_eq, probVar_eq_weightedNormSq_of_mean_zero Pairing.isProbDist_uniformProb hexp_g₀]
  -- Expand E_{π_P}[(∑_{α ∈ X} g₀ α)^2]
  have hsq_exp :
      weightedNormSq (Pairing.uniformProb S) (fun X ↦ ∑ α ∈ X.pairs, g₀ α) =
        (1 / (2 * (k : ℝ) - 1)) * (∑ α : Sym2 S, g₀ α ^ 2) +
          (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
            ∑ α : Sym2 S, ∑ β : Sym2 S,
              if (∀ s : S, ¬ (s ∈ α ∧ s ∈ β)) then g₀ α * g₀ β else 0 := by
    rw [weightedNormSq_def]
    calc ∑ X : Pairing S, Pairing.uniformProb S X * (∑ α ∈ X.pairs, g₀ α) ^ 2
        = ∑ α : Sym2 S, ∑ β : Sym2 S,
            (g₀ α * g₀ β) * probExpect (Pairing.uniformProb S)
              (fun X ↦ if α ∈ X.pairs ∧ β ∈ X.pairs then 1 else 0) := by
          simp only [probExpect_def]
          have h1 : ∀ X : Pairing S,
              Pairing.uniformProb S X * (∑ α ∈ X.pairs, g₀ α) ^ 2 =
                ∑ α : Sym2 S, ∑ β : Sym2 S,
                  (g₀ α * g₀ β) *
                    (Pairing.uniformProb S X * if α ∈ X.pairs ∧ β ∈ X.pairs then 1 else 0) := by
            intro X
            rw [sq, sum_mul, mul_sum]
            rw [← sum_subset (subset_univ X.pairs)]
            · refine sum_congr rfl fun α hα ↦ ?_
              rw [mul_sum, mul_sum, ← sum_subset (subset_univ X.pairs)]
              · exact sum_congr rfl fun β hβ ↦ by simp [hα, hβ]; ring
              · intro β _ hβ; simp [hβ]
            · intro α _ hα; simp [hα]
          rw [sum_congr rfl fun X _ ↦ h1 X, sum_comm]
          refine sum_congr rfl fun α _ ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun β _ ↦ (mul_sum _ _ _).symm
      _ = ∑ α : Sym2 S, ∑ β : Sym2 S,
            ((if α = β then (1 / (2 * (k : ℝ) - 1)) * (g₀ α * g₀ β) else 0) +
             (if (∀ s : S, ¬ (s ∈ α ∧ s ∈ β)) then
                (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) * (g₀ α * g₀ β)
              else 0)) := by
          refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
          by_cases hαd : α.IsDiag
          · induction α using Sym2.ind with
            | _ a b => rw [Sym2.mk_isDiag_iff.mp hαd, hg₀_diag b]; simp
          by_cases hβd : β.IsDiag
          · induction β using Sym2.ind with
            | _ a b => rw [Sym2.mk_isDiag_iff.mp hβd, hg₀_diag b]; simp
          by_cases heq : α = β
          · subst heq
            induction α using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hαd
              have hnot_d : ¬ ∀ s : S, ¬ (s ∈ s(u, v) ∧ s ∈ s(u, v)) :=
                fun h ↦ h u ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩
              rw [ite_eq_left rfl, ite_eq_right hnot_d, add_zero]
              simp only [and_self]
              rw [Pairing.unrestricted_single_pair_marginal (by omega) hS huv]; ring
          · by_cases hdisj : ∀ s : S, ¬ (s ∈ α ∧ s ∈ β)
            · induction α using Sym2.ind with
              | _ u v =>
                induction β using Sym2.ind with
                | _ z w =>
                  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hαd
                  have hzw : z ≠ w := Sym2.mk_isDiag_iff.not.mp hβd
                  have hdisj_fin : Disjoint ({u, v} : Finset S) {z, w} := by
                    rw [disjoint_left]
                    intro s hs1 hs2
                    have hm1 : s ∈ s(u, v) := by
                      rcases mem_insert.mp hs1 with hs | h2
                      · rw [hs]; exact Sym2.mem_mk_left u v
                      · rw [mem_singleton.mp h2]; exact Sym2.mem_mk_right u v
                    have hm2 : s ∈ s(z, w) := by
                      rcases mem_insert.mp hs2 with hs | h2
                      · rw [hs]; exact Sym2.mem_mk_left z w
                      · rw [mem_singleton.mp h2]; exact Sym2.mem_mk_right z w
                    exact hdisj s ⟨hm1, hm2⟩
                  rw [ite_eq_right heq, ite_eq_left hdisj, zero_add]
                  rw [Pairing.unrestricted_two_pair_marginal hk hS huv hzw hdisj_fin]; ring
            · -- Distinct pairs sharing a stub cannot both belong to any pairing X!
              push Not at hdisj
              obtain ⟨s₀, hsα, hsβ⟩ := hdisj
              have hzero : probExpect (Pairing.uniformProb S)
                  (fun X ↦ if α ∈ X.pairs ∧ β ∈ X.pairs then 1 else 0) = 0 := by
                rw [probExpect_def]
                refine sum_eq_zero fun X _ ↦ ?_
                have hnot_both : ¬ (α ∈ X.pairs ∧ β ∈ X.pairs) := by
                  rintro ⟨h1, h2⟩
                  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hsα
                  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hsβ
                  have ha := (X.mem_pairs_iff s₀ a).mp h1
                  have hb := (X.mem_pairs_iff s₀ b).mp h2
                  exact heq (by rw [← ha, ← hb])
                rw [ite_eq_right hnot_both, mul_zero]
              have hnot_d : ¬ ∀ s : S, ¬ (s ∈ α ∧ s ∈ β) := fun h ↦ h s₀ ⟨hsα, hsβ⟩
              rw [ite_eq_right heq, ite_eq_right hnot_d, hzero]; ring
      _ = _ := by
          simp only [sum_add_distrib]
          congr 1
          · rw [mul_sum]
            exact sum_congr rfl fun α _ ↦ by simp [sq]
          · rw [mul_sum]
            refine sum_congr rfl fun α _ ↦ ?_
            rw [mul_sum]
            exact sum_congr rfl fun β _ ↦ by split_ifs <;> ring
  rw [hsq_exp]
  have hdisj_le :
      (∑ α : Sym2 S, ∑ β : Sym2 S,
        if (∀ s : S, ¬ (s ∈ α ∧ s ∈ β)) then g₀ α * g₀ β else 0) ≤
        ∑ α : Sym2 S, g₀ α ^ 2 := by
    rw [sum_disjoint_sym2_mul hg₀_diag, hg₀_sum]
    have hnn : 0 ≤ ∑ v : S, (∑ α : Sym2 S, if v ∈ α then g₀ α else 0) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_pos : 0 < (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) := by nlinarith
  calc (1 / (2 * (k : ℝ) - 1)) * (∑ α : Sym2 S, g₀ α ^ 2) +
        (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
          (∑ α : Sym2 S, ∑ β : Sym2 S,
            if (∀ s : S, ¬ (s ∈ α ∧ s ∈ β)) then g₀ α * g₀ β else 0)
      ≤ (1 / (2 * (k : ℝ) - 1)) * (∑ α : Sym2 S, g₀ α ^ 2) +
          (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) * (∑ α : Sym2 S, g₀ α ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdisj_le (by positivity)) _
    _ = ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
          ∑ α : Sym2 S, g₀ α ^ 2 := by
        have hk1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
        have hk3 : 2 * (k : ℝ) - 3 ≠ 0 := by linarith
        field_simp [hk1, hk3]; ring
    _ ≤ ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
          ∑ α : Sym2 S, g α ^ 2 :=
        mul_le_mul_of_nonneg_left hg₀_l2_le (div_nonneg (by linarith) hd_pos.le)

end PairingEnergiesDefs

section ValidPairingsEnergy
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restricted valid-pairings energy $\mathcal{E}_{\mathrm{good}}(g, g) =
\frac{1}{4} \mathbb{E}_{X \sim \pi_{\mathcal{Q}}}
[\sum_{\alpha \in \binom{\mathcal{S}}{2}} (g(\theta_\alpha X) - g(X))^2]$. -/
noncomputable def validPairingsEnergy {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * probExpect (validPairingProb d σ)
    (fun X ↦ ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag),
      (g (X.1.transposeSym2 α) - g X.1) ^ 2)

theorem validPairingsEnergy_def {d : V → ℕ} {σ : Finset (Sym2 V)}
    (g : Pairing (Stub d σ) → ℝ) :
    validPairingsEnergy g =
      (1 / 4 : ℝ) * probExpect (validPairingProb d σ)
        (fun X ↦ ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag),
          (g (X.1.transposeSym2 α) - g X.1) ^ 2) := by
  unfold validPairingsEnergy; rfl

/-- Comparison between $\mathcal{E}_{\mathrm{good}}(\mathbf{T} f, \mathbf{T} f)$ and
$\mathcal{E}_{\mathrm{all}}(\mathbf{T} f, \mathbf{T} f)$. -/
theorem validPairingsEnergy_le_allPairingsEnergy {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    (hΔ : 1 ≤ maxDegree d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    validPairingsEnergy (liftOp f) ≤
      (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * allPairingsEnergy (liftOp f) := by
  have hneQ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have _ : Nonempty (Pairing (Stub d σ)) := ⟨hneQ.some.1⟩
  have hS := card_stub hd hk hσ
  have hk_ge2 : 2 ≤ k := by nlinarith
  have hΔ_r : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
  have hkΔ_r : 10 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
  have hk_pos : 0 < (k : ℝ) := by nlinarith
  unfold validPairingsEnergy
  rw [allPairingsEnergy_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let Snd := univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag)
  -- Swap sum over α ∈ Snd and expectation on both sides
  have hswapQ :
      probExpect (validPairingProb d σ)
        (fun X ↦ ∑ α ∈ Snd, (liftOp f (X.1.transposeSym2 α) - liftOp f X.1) ^ 2) =
        ∑ α ∈ Snd, probExpect (validPairingProb d σ)
          (fun X ↦ (liftOp f (X.1.transposeSym2 α) - liftOp f X.1) ^ 2) := by
    simp only [probExpect_def, mul_sum]; exact sum_comm
  have hswapP :
      probExpect (Pairing.uniformProb (Stub d σ))
        (fun X ↦ ∑ α ∈ Snd, (liftOp f (X.transposeSym2 α) - liftOp f X) ^ 2) =
        ∑ α ∈ Snd, probExpect (Pairing.uniformProb (Stub d σ))
          (fun X ↦ (liftOp f (X.transposeSym2 α) - liftOp f X) ^ 2) := by
    simp only [probExpect_def, mul_sum]; exact sum_comm
  rw [hswapQ, hswapP, mul_sum]
  refine sum_le_sum fun α hα ↦ ?_
  have hnd := (mem_filter.mp hα).2
  induction α using Sym2.ind with
  | _ pv pu =>
    have hpvu : pv ≠ pu := Sym2.mk_isDiag_iff.not.mp hnd
    simp only [Pairing.transposeSym2_mk]
    -- Group both expectations by ordered partner pair (pz, pw) ∈ ((univ \ {pv, pu}) ×ˢ ...)
    let ZW := ((univ \ {pv, pu}) ×ˢ (univ \ {pv, pu}) : Finset (Stub d σ × Stub d σ)).filter
      (fun zw ↦ zw.1 ≠ zw.2)
    let valTerm (zw : Stub d σ × Stub d σ) : ℝ :=
      (stubPairExtend f s(pv, zw.2) + stubPairExtend f s(pu, zw.1) -
        stubPairExtend f s(pv, zw.1) - stubPairExtend f s(pu, zw.2)) ^ 2
    have hexp_decomp_Q :
        probExpect (validPairingProb d σ)
          (fun X ↦ (liftOp f (X.1.transpose pv pu) - liftOp f X.1) ^ 2) =
          ∑ zw ∈ ZW, valTerm zw * probExpect (validPairingProb d σ)
            (fun X ↦ if s(pv, zw.1) ∈ X.1.pairs ∧ s(pu, zw.2) ∈ X.1.pairs then 1 else 0) := by
      simp only [probExpect_def, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun X _ ↦ ?_
      by_cases hm : s(pv, pu) ∈ X.1.pairs
      · rw [(increment_lift_f f X.1 hpvu).1 hm]; simp only [ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        symm; refine sum_eq_zero fun zw hzw ↦ ?_
        have hnot1 : ¬ (s(pv, zw.1) ∈ X.1.pairs ∧ s(pu, zw.2) ∈ X.1.pairs) := by
          rintro ⟨h1, _⟩
          have hpvu_X := (X.1.mem_pairs_iff pv pu).mp hm
          have hpvz_X := (X.1.mem_pairs_iff pv zw.1).mp h1
          have hzu : zw.1 = pu := hpvz_X.symm.trans hpvu_X
          exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hzw).1).1).2
            (by rw [hzu]; exact mem_insert_of_mem (mem_singleton_self pu))
        rw [ite_eq_right hnot1]; ring
      · rw [(increment_lift_f f X.1 hpvu).2 hm]
        set z := X.1.partner pv
        set w := X.1.partner pu
        have hzw_in : (z, w) ∈ ZW := by
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩,
            mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩, fun h ↦ hpvu (X.1.partner_bijective.injective h)⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨X.1.loopless pv, fun h ↦ hm ((X.1.mem_pairs_iff pv pu).mpr h)⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ hm ((X.1.mem_pairs_iff pv pu).mpr
              (by
                have hp := X.1.partner_partner pu
                rw [show X.1.partner pu = w from rfl, h] at hp
                exact hp)),
              X.1.loopless pu⟩
        symm; rw [sum_eq_single (z, w)]
        · have hz1 : s(pv, z) ∈ X.1.pairs := (X.1.mem_pairs_iff pv z).mpr rfl
          have hw1 : s(pu, w) ∈ X.1.pairs := (X.1.mem_pairs_iff pu w).mpr rfl
          simp only [hz1, hw1, and_self, ↓reduceIte, valTerm]; ring
        · intro zw _ hne
          have hnot_zw : ¬ (s(pv, zw.1) ∈ X.1.pairs ∧ s(pu, zw.2) ∈ X.1.pairs) := by
            rintro ⟨h1, h2⟩
            exact hne (Prod.ext ((X.1.mem_pairs_iff pv zw.1).mp h1).symm
              ((X.1.mem_pairs_iff pu zw.2).mp h2).symm)
          rw [ite_eq_right hnot_zw]; ring
        · intro habs; exact absurd hzw_in habs
    have hexp_decomp_P :
        probExpect (Pairing.uniformProb (Stub d σ))
          (fun X ↦ (liftOp f (X.transpose pv pu) - liftOp f X) ^ 2) =
          ∑ zw ∈ ZW, valTerm zw * probExpect (Pairing.uniformProb (Stub d σ))
            (fun X ↦ if s(pv, zw.1) ∈ X.pairs ∧ s(pu, zw.2) ∈ X.pairs then 1 else 0) := by
      simp only [probExpect_def, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun X _ ↦ ?_
      by_cases hm : s(pv, pu) ∈ X.pairs
      · rw [(increment_lift_f f X hpvu).1 hm]; simp only [ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        symm; refine sum_eq_zero fun zw hzw ↦ ?_
        have hnot1 : ¬ (s(pv, zw.1) ∈ X.pairs ∧ s(pu, zw.2) ∈ X.pairs) := by
          rintro ⟨h1, _⟩
          have hpvu_X := (X.mem_pairs_iff pv pu).mp hm
          have hpvz_X := (X.mem_pairs_iff pv zw.1).mp h1
          have hzu : zw.1 = pu := hpvz_X.symm.trans hpvu_X
          exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hzw).1).1).2
            (by rw [hzu]; exact mem_insert_of_mem (mem_singleton_self pu))
        rw [ite_eq_right hnot1]; ring
      · rw [(increment_lift_f f X hpvu).2 hm]
        set z := X.partner pv
        set w := X.partner pu
        have hzw_in : (z, w) ∈ ZW := by
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩,
            mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩, fun h ↦ hpvu (X.partner_bijective.injective h)⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨X.loopless pv, fun h ↦ hm ((X.mem_pairs_iff pv pu).mpr h)⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ hm ((X.mem_pairs_iff pv pu).mpr
              (by
                have hp := X.partner_partner pu
                rw [show X.partner pu = w from rfl, h] at hp
                exact hp)),
              X.loopless pu⟩
        symm; rw [sum_eq_single (z, w)]
        · have hz1 : s(pv, z) ∈ X.pairs := (X.mem_pairs_iff pv z).mpr rfl
          have hw1 : s(pu, w) ∈ X.pairs := (X.mem_pairs_iff pu w).mpr rfl
          simp only [hz1, hw1, and_self, ↓reduceIte, valTerm]; ring
        · intro zw _ hne
          have hnot_zw : ¬ (s(pv, zw.1) ∈ X.pairs ∧ s(pu, zw.2) ∈ X.pairs) := by
            rintro ⟨h1, h2⟩
            exact hne (Prod.ext ((X.mem_pairs_iff pv zw.1).mp h1).symm
              ((X.mem_pairs_iff pu zw.2).mp h2).symm)
          rw [ite_eq_right hnot_zw]; ring
        · intro habs; exact absurd hzw_in habs
    rw [hexp_decomp_Q, hexp_decomp_P, mul_sum]
    refine sum_le_sum fun zw hzw ↦ ?_
    obtain ⟨hprod, hzw_ne⟩ := mem_filter.mp hzw
    obtain ⟨hz_not, hw_not⟩ := mem_product.mp hprod
    have hzv_ne : pv ≠ zw.1 := fun h ↦ (mem_sdiff.mp hz_not).2
      (by rw [← h]; exact mem_insert_self pv _)
    have hzu_ne : zw.1 ≠ pu := fun h ↦ (mem_sdiff.mp hz_not).2
      (by rw [h]; exact mem_insert_of_mem (mem_singleton_self pu))
    have hwv_ne : zw.2 ≠ pv := fun h ↦ (mem_sdiff.mp hw_not).2
      (by rw [h]; exact mem_insert_self pv _)
    have hwu_ne : pu ≠ zw.2 := fun h ↦ (mem_sdiff.mp hw_not).2
      (by rw [← h]; exact mem_insert_of_mem (mem_singleton_self pu))
    have hdisj_pairs : Disjoint ({pv, zw.1} : Finset (Stub d σ)) {pu, zw.2} := by
      rw [disjoint_left]
      intro s hs1 hs2
      rcases mem_insert.mp hs1 with rfl | hs1' <;> rcases mem_insert.mp hs2 with rfl | hs2'
      · exact hpvu rfl
      · exact hwv_ne (mem_singleton.mp hs2').symm
      · exact hzu_ne (mem_singleton.mp hs1').symm
      · exact hzw_ne ((mem_singleton.mp hs1').symm.trans (mem_singleton.mp hs2'))
    have hQ_le := two_pair_valid_marginal_le hd hk hΔ (by omega) hσ hzv_ne hwu_ne hdisj_pairs
    have hP_eq := Pairing.unrestricted_two_pair_marginal hk_ge2 hS hzv_ne hwu_ne hdisj_pairs
    -- Ratio bound (2k - 1)(2k - 3) / ((2k - 2 - 4Δ^2)(2k - 4 - 4Δ^2)) ≤ 1 + 20 Δ^2 / k
    have hratio :
        1 / ((2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
          (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2)) ≤
          (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) := by
      have hΔ2_ge1 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by nlinarith
      have hp_kΔ : 0 ≤ ((k : ℝ) - 10 * (maxDegree d : ℝ) ^ 2) * (maxDegree d : ℝ) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hp_Δk : 0 ≤ ((maxDegree d : ℝ) ^ 2 - 1) * (k : ℝ) :=
        mul_nonneg (by linarith) hk_pos.le
      have hd1 : 0 < 2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2 := by nlinarith
      have hd2 : 0 < 2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2 := by nlinarith
      have hn1 : 0 < 2 * (k : ℝ) - 1 := by nlinarith
      have hn2 : 0 < 2 * (k : ℝ) - 3 := by nlinarith
      have hf1 : 2 * (k : ℝ) - 1 ≤
          (1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            (2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) := by
        have : (k : ℝ) * (2 * (k : ℝ) - 1) ≤
            ((k : ℝ) + 5 * (maxDegree d : ℝ) ^ 2) *
              (2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) := by
          nlinarith [hp_kΔ, hp_Δk]
        have heq_r : ((k : ℝ) + 5 * (maxDegree d : ℝ) ^ 2) / (k : ℝ) =
            1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by field_simp [hk_pos.ne']
        rw [← heq_r, div_mul_eq_mul_div, le_div_iff₀ hk_pos]
        linarith
      have hf2 : 2 * (k : ℝ) - 3 ≤
          (1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2) := by
        have : (k : ℝ) * (2 * (k : ℝ) - 3) ≤
            ((k : ℝ) + 5 * (maxDegree d : ℝ) ^ 2) *
              (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2) := by
          nlinarith [hp_kΔ, hp_Δk]
        have heq_r : ((k : ℝ) + 5 * (maxDegree d : ℝ) ^ 2) / (k : ℝ) =
            1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by field_simp [hk_pos.ne']
        rw [← heq_r, div_mul_eq_mul_div, le_div_iff₀ hk_pos]
        linarith
      have hprod_f : (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) ≤
          (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            ((2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
              (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2)) := by
        have hmul_f := mul_le_mul hf1 hf2 hn2.le (mul_nonneg (by positivity) hd1.le)
        have hsq_le : (1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) ^ 2 ≤
            1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by
          set u := 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)
          have hu_le1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hk_pos]; linarith
          have hu0 : 0 ≤ u := by positivity
          have h20 : 1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) = 1 + 4 * u := by
            dsimp [u]; ring
          rw [h20]
          nlinarith
        calc (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)
            ≤ (1 + 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) ^ 2 *
                ((2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
                  (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2)) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq_le (mul_pos hd1 hd2).le
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hn1 hn2)]
      linarith
    rw [hP_eq]
    calc valTerm zw * probExpect (validPairingProb d σ)
          (fun X ↦ if s(pv, zw.1) ∈ X.1.pairs ∧ s(pu, zw.2) ∈ X.1.pairs then 1 else 0)
        ≤ valTerm zw *
            (1 / ((2 * (k : ℝ) - 2 - 4 * (maxDegree d : ℝ) ^ 2) *
              (2 * (k : ℝ) - 4 - 4 * (maxDegree d : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hQ_le (sq_nonneg _)
      _ ≤ valTerm zw *
            ((1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
              (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)))) :=
          mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ = (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            (valTerm zw * (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)))) := by ring

/-- Unrestricted energy estimate:
$\mathcal{E}_{\mathrm{all}}(\mathbf{T} f, \mathbf{T} f) \le (1 + 1/k) \sum_\alpha
\widehat{f}(\alpha)^2$ for $k \ge 3$. -/
theorem allPairingsEnergy_liftOp_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    allPairingsEnergy (liftOp f) ≤
      (1 + 1 / (k : ℝ)) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 := by
  have hneQ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have _ : Nonempty (Pairing (Stub d σ)) := ⟨hneQ.some.1⟩
  have hS := card_stub hd hk hσ
  -- E_{π_P}[T f] = (1 / (2k - 1)) ∑_{α non-diag} f̂(α)
  have hexp_Tf : probExpect (Pairing.uniformProb (Stub d σ)) (liftOp f) =
      (1 / (2 * (k : ℝ) - 1)) *
        ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag), stubPairExtend f α := by
    rw [probExpect_def]
    calc ∑ X : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) X * liftOp f X
        = ∑ α ∈ univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag),
            stubPairExtend f α * probExpect (Pairing.uniformProb (Stub d σ))
              (fun X ↦ if α ∈ X.pairs then 1 else 0) := by
          simp only [probExpect_def, liftOp_apply, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun X _ ↦ ?_
          rw [← sum_subset (fun α hα ↦ mem_filter.mpr ⟨mem_univ _, X.not_isDiag_of_mem_pairs hα⟩)]
          · exact sum_congr rfl fun α hα ↦ by simp [hα]; ring
          · intro α _ hnot; simp [hnot]
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun α hα ↦ ?_
          have hnd := (mem_filter.mp hα).2
          induction α using Sym2.ind with
          | _ pv pu =>
            have hpvu := Sym2.mk_isDiag_iff.not.mp hnd
            rw [Pairing.unrestricted_single_pair_marginal (by omega) hS hpvu]; ring
  -- L (T f)(X) = (2k - 1) * (T f(X) - E_{π_P}[T f])
  have hLap_eq : ∀ X : Pairing (Stub d σ),
      pairingLap (liftOp f) X =
        (2 * (k : ℝ) - 1) *
          (liftOp f X - probExpect (Pairing.uniformProb (Stub d σ)) (liftOp f)) := fun X ↦ by
    rw [gen_lift hd (by omega) hk hσ f X, hexp_Tf]
    have hk_ne : 2 * (k : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    field_simp [hk_ne]
  -- Hence E_all(T f, T f) = (2k - 1) * Var_{π_P}(T f)
  have hall_var : allPairingsEnergy (liftOp f) =
      (2 * (k : ℝ) - 1) * probVar (Pairing.uniformProb (Stub d σ)) (liftOp f) := by
    unfold allPairingsEnergy
    rw [l2Inner_def, probVar_eq_weightedNormSq_sub_sq Pairing.isProbDist_uniformProb,
      weightedNormSq_def, probExpect_def]
    set μ := ∑ x : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) x * liftOp f x
    have hsum1 : ∑ x : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) x = 1 :=
      Pairing.isProbDist_uniformProb.sum_eq_one
    calc ∑ X : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) X *
          (liftOp f X * pairingLap (liftOp f) X)
        = (2 * (k : ℝ) - 1) *
            ((∑ X : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) X * liftOp f X ^ 2) -
              μ * ∑ X : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) X * liftOp f X) := by
          rw [mul_sub, mul_sum, mul_sum, mul_sum]
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun X _ ↦ ?_
          rw [hLap_eq X, probExpect_def]
          ring
      _ = (2 * (k : ℝ) - 1) *
            ((∑ X : Pairing (Stub d σ), Pairing.uniformProb (Stub d σ) X * liftOp f X ^ 2) -
              μ ^ 2) := by rw [sq]
  have hvar_le := unrestricted_pair_sum_var_le (by omega) hS
    (fun s ↦ stubPairExtend_of_isDiag f (Sym2.mk_isDiag_iff.mpr rfl))
  have hlhs_eq : (fun X : Pairing (Stub d σ) ↦ ∑ α ∈ X.pairs, stubPairExtend f α) = liftOp f :=
    funext fun X ↦ (liftOp_apply f X).symm
  rw [hlhs_eq] at hvar_le
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk1_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hk3_pos : 0 < 2 * (k : ℝ) - 3 := by linarith
  have hcoef : (2 * (k : ℝ) - 1) *
      ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) ≤
      1 + 1 / (k : ℝ) := by
    have heq1 : (2 * (k : ℝ) - 1) *
        ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) =
        (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 3) := by field_simp [hk1_pos.ne', hk3_pos.ne']
    have hk_ne0 : (k : ℝ) ≠ 0 := by linarith
    rw [heq1, show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_ne0],
      div_le_div_iff₀ hk3_pos (by linarith)]
    nlinarith
  rw [hall_var]
  calc (2 * (k : ℝ) - 1) * probVar (Pairing.uniformProb (Stub d σ)) (liftOp f)
      ≤ (2 * (k : ℝ) - 1) *
          (((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) *
            ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2) :=
        mul_le_mul_of_nonneg_left hvar_le hk1_pos.le
    _ = ((2 * (k : ℝ) - 1) * ((2 * (k : ℝ) - 2) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)))) *
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 := (mul_assoc ..).symm
    _ ≤ (1 + 1 / (k : ℝ)) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Main valid-pairings energy bound:
if $k \ge 10 \Delta^2$ and $k \le m$, then for every $f \in
\ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(1), \pi_1^\sigma)$ (note when $\Delta = 0$, $k = 0$ so
both sides vanish),
$$\mathcal{E}_{\mathrm{good}}(\mathbf{T} f, \mathbf{T} f) \le
(2k + 220 \Delta^2) k \|f\|_{\pi_1^\sigma}^2.$$ -/
theorem energy_estimate {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d) (hkΔ : 10 * maxDegree d ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    validPairingsEnergy (liftOp f) ≤
      (2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) *
        weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
  by_cases hΔ0 : maxDegree d = 0
  · -- If Δ = 0, then edgeCount d = 0, so k = 0 and Stub d σ is empty
    have hd_zero : ∀ v : V, d v = 0 := fun v ↦ Nat.eq_zero_of_le_zero (hΔ0 ▸ le_maxDegree d v)
    have hm0 : edgeCount d = 0 := by simp [edgeCount_def, hd_zero]
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ hk)
    subst hk0
    have hempty : IsEmpty (Stub d σ) := by
      refine ⟨fun p ↦ ?_⟩
      have h0 : resDeg d σ p.1 = 0 :=
        Nat.eq_zero_of_le_zero ((resDeg_le_maxDegree d σ p.1).trans hΔ0.le)
      exact Fin.elim0 (h0 ▸ p.2)
    have hSnd0 : univ.filter (fun α : Sym2 (Stub d σ) ↦ ¬ α.IsDiag) = ∅ :=
      eq_empty_of_isEmpty _
    unfold validPairingsEnergy
    rw [probExpect_def]
    simp_rw [hSnd0, sum_empty]
    simp
  have hΔ : 1 ≤ maxDegree d := Nat.pos_of_ne_zero hΔ0
  have hk10 : 10 ≤ k := by nlinarith
  have hΔ_r : (1 : ℝ) ≤ (maxDegree d : ℝ) := by exact_mod_cast hΔ
  have hkΔ_r : 10 * (maxDegree d : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hkΔ
  have hk_pos : 0 < (k : ℝ) := by positivity
  -- Bound ∑_α f̂(α)^2 ≤ (2k + 20 Δ^2) k ‖f‖_{π_1^σ}^2
  have hhat_le :
      (∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2) ≤
        (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) *
          weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
    have hlow_pos : 0 < (1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) / (2 * (k : ℝ)) := by
      have : 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) < 1 := by
        rw [div_lt_one hk_pos]; nlinarith
      positivity
    have hp_term : ∀ α : Sym2 (Stub d σ),
        ((1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) / (2 * (k : ℝ))) * (stubPairExtend f α) ^ 2 ≤
          validMarginal d σ α * (stubPairExtend f α) ^ 2 := by
      intro α
      by_cases hf0 : stubPairExtend f α = 0
      · simp [hf0]
      have hnd : ¬ α.IsDiag := fun hd_α ↦ hf0 (stubPairExtend_of_isDiag f hd_α)
      rw [stubPairExtend_of_not_isDiag f hnd] at hf0
      have hmem1 : ({Sym2.map Sigma.fst α} : Finset (Sym2 V)) ∈
          ((switchComplex d).link σ).level 1 := by
        by_contra hc; simp [hc] at hf0
      induction α using Sym2.ind with
      | _ pv pu =>
        simp only [Sym2.map_mk] at hmem1
        have hp_low := (single_pair_marginals hd hk (by omega) hσ hmem1).1
        exact mul_le_mul_of_nonneg_right hp_low (sq_nonneg _)
    have hsum_p := (mul_sum univ (fun α ↦ (stubPairExtend f α) ^ 2)
      ((1 - 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) / (2 * (k : ℝ)))).trans_le
      (sum_le_sum fun α _ ↦ hp_term α)
    rw [(uniform_projection_lift hd (by omega) hk hσ f).2.2.2] at hsum_p
    -- Use 1 / (1 - x) ≤ 1 + 2x for 0 ≤ x ≤ 1/2 with x = 5 Δ^2 / k
    set x := 5 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_half : x ≤ 1 / 2 := by
      dsimp [x]; rw [div_le_iff₀ hk_pos]; nlinarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hinv_le : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have hnorm_nn : 0 ≤ weightedNormSq (((switchComplex d).link σ).faceProb k 1) f :=
      weightedNormSq_nonneg
        (((switchComplex d).link σ).isProbDist_faceProb
          (by
            have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
              hσ (Nat.sub_le _ _)
            rwa [Nat.sub_sub_self hk] at hp)
          (by omega)).nonneg f
    have h1 : (1 - x) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 ≤
        2 * (k : ℝ) ^ 2 * weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
      have hm := mul_le_mul_of_nonneg_left hsum_p (by positivity : 0 ≤ 2 * (k : ℝ))
      have hl : (2 * (k : ℝ)) * (((1 - x) / (2 * (k : ℝ))) *
          ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2) =
          (1 - x) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [hl] at hm; nlinarith
    calc ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2
        ≤ ((1 - x) * (1 + 2 * x)) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2 :=
          le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ sq_nonneg _) hinv_le
      _ = (1 + 2 * x) * ((1 - x) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2) := by ring
      _ ≤ (1 + 2 * x) *
            (2 * (k : ℝ) ^ 2 * weightedNormSq (((switchComplex d).link σ).faceProb k 1) f) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) *
            weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
          dsimp [x]; field_simp [hk_pos.ne']; ring
  -- Combine the three estimates
  have he1 := validPairingsEnergy_le_allPairingsEnergy hd hk hkΔ hΔ hσ f
  have he2 := allPairingsEnergy_liftOp_le hd (by omega) hk hσ f
  have hnorm_nn : 0 ≤ weightedNormSq (((switchComplex d).link σ).faceProb k 1) f :=
    weightedNormSq_nonneg
      (((switchComplex d).link σ).isProbDist_faceProb
        (by
          have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
            hσ (Nat.sub_le _ _)
          rwa [Nat.sub_sub_self hk] at hp)
        (by omega)).nonneg f
  have hcoef_prod :
      (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) *
        (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) ≤
        2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2 := by
    have hstepA : (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) ≤
        1 + 50 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) := by
      rw [show (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) =
        1 + (20 * (maxDegree d : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) /
          (k : ℝ) ^ 2 by field_simp [hk_pos.ne']; ring]
      rw [show 1 + 50 * (maxDegree d : ℝ) ^ 2 / (k : ℝ) =
        1 + (50 * (maxDegree d : ℝ) ^ 2 * (k : ℝ)) / (k : ℝ) ^ 2 by field_simp [hk_pos.ne']]
      gcongr
      have hΔ2_ge1 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) *
          (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2)
        ≤ (1 + 50 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
            (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hstepA (by positivity)
      _ = 2 * (k : ℝ) + 120 * (maxDegree d : ℝ) ^ 2 +
            1000 * (maxDegree d : ℝ) ^ 4 / (k : ℝ) := by
          field_simp [hk_pos.ne']; ring
      _ ≤ 2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2 := by
          have hdiv : 1000 * (maxDegree d : ℝ) ^ 4 / (k : ℝ) ≤ 100 * (maxDegree d : ℝ) ^ 2 := by
            rw [div_le_iff₀ hk_pos]; nlinarith [sq_nonneg ((maxDegree d : ℝ) ^ 2)]
          linarith
  calc validPairingsEnergy (liftOp f)
      ≤ (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) *
          ((1 + 1 / (k : ℝ)) * ∑ α : Sym2 (Stub d σ), (stubPairExtend f α) ^ 2) :=
        he1.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
    _ ≤ (1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) *
          ((2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) *
            weightedNormSq (((switchComplex d).link σ).faceProb k 1) f) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hhat_le (by positivity)
    _ = ((1 + 20 * (maxDegree d : ℝ) ^ 2 / (k : ℝ)) * (1 + 1 / (k : ℝ)) *
          (2 * (k : ℝ) + 20 * (maxDegree d : ℝ) ^ 2)) *
          ((k : ℝ) * weightedNormSq (((switchComplex d).link σ).faceProb k 1) f) := by ring
    _ ≤ (2 * (k : ℝ) + 220 * (maxDegree d : ℝ) ^ 2) * (k : ℝ) *
          weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
        have hm := mul_le_mul_of_nonneg_right hcoef_prod (mul_nonneg hk_pos.le hnorm_nn)
        linarith

end ValidPairingsEnergy

end Papers.arxiv_2610_09506
