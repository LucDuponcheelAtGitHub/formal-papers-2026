module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Papers.arxiv_2606_15498.Defs

import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Counterexample to Associated-Prime Existence Without ACC

Counterexample to Section 4, Theorem 4.3 part `(2)` of `arXiv:2606.15498v1`
(*Inclusion graph of annihilators in a commutative ring* by Hana Safari, Farzad Shaveisi, and
Reza Nikandish) under standard Lean axioms.

The quotient $R = \mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$ is a non-reduced
commutative ring whose inclusion graph of annihilators $\Gamma'(R)$ is complete ($\top$), yet
`pointAssociatedPrimes R = ∅`, demonstrating that the paper's claim $\mathrm{Ass}(R) \neq
\emptyset$ requires an ascending chain condition on $\Sigma$ (see the ACC and Noetherian
repairs in `Papers.arxiv_2606_15498.CompleteGraphs`).

## Main declarations

* `Papers.arxiv_2606_15498.NonRedMonoid`, `Papers.arxiv_2606_15498.NonRedAlg`,
  `Papers.arxiv_2606_15498.tailIdeal`,
  `Papers.arxiv_2606_15498.NonReducedChainCounterexample`: construction of
  $\mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$.
* `Papers.arxiv_2606_15498.not_isReduced_nonReducedChainCounterexample`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_nonReducedChainCounterexample_eq_top`,
  `Papers.arxiv_2606_15498.pointAssociatedPrimes_nonReducedChainCounterexample_eq_empty`,
  `Papers.arxiv_2606_15498.associatedPrimes_nonReducedChainCounterexample_nonempty`:
  verification of non-reducedness, completeness of $\Gamma'(R)$, emptiness of
  `pointAssociatedPrimes R`, and nonemptiness of Mathlib's radical-based `associatedPrimes R R`.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  counterexample to Theorem 4.3 (Section 4) part `(2)` (lines 444–455).
-/

public section

namespace Papers.arxiv_2606_15498

section CompleteChainCounterexample

/-- The additive monoid $\mathbb{Q}_{\ge 0}$ of nonnegative rationals. -/
abbrev NonRedMonoid : Type := {q : ℚ // 0 ≤ q}

/-- The monoid algebra $\mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}]$. -/
abbrev NonRedAlg : Type := AddMonoidAlgebra (ZMod 2) NonRedMonoid

/-- The ideal $(t^{\ge 1}) \subseteq \mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}]$ of elements supported on
exponents $q \ge 1$. -/
@[expose] def tailIdeal : Ideal NonRedAlg where
  carrier := {f : NonRedAlg | ∀ q : NonRedMonoid, f.coeff q ≠ 0 → 1 ≤ q.1}
  zero_mem' q hq := by simp at hq
  add_mem' {f g} hf hg q hq := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hq
    by_cases hfq : f.coeff q = 0
    · rw [hfq, zero_add] at hq; exact hg q hq
    · exact hf q hfq
  smul_mem' c {f} hf q hq := by
    change (c * f).coeff q ≠ 0 at hq
    rw [AddMonoidAlgebra.coeff_mul] at hq
    by_contra hlt
    apply hq
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    dsimp only
    split_ifs with hab
    · by_cases hfb : f.coeff b = 0
      · simp [hfb]
      · have h1b : 1 ≤ b.1 := hf b hfb
        have ha0 : 0 ≤ a.1 := a.2
        exfalso; apply hlt; rw [← hab]; change 1 ≤ a.1 + b.1; linarith
    · rfl

/-- Counterexample to Section 4, Theorem 4.3 part `(2)` without ACC/Noetherianity:
$R = \mathbb{Z}_2[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$ is a non-reduced commutative ring whose
inclusion graph of annihilators $\Gamma'(R)$ is complete ($\top$), yet $\mathrm{Ass}(R) = \emptyset$
(`pointAssociatedPrimes R = ∅`).

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 part `(2)` (lines 449–455). -/
abbrev NonReducedChainCounterexample : Type := NonRedAlg ⧸ tailIdeal

private lemma exists_min_coeff_of_notMem_tailIdeal {f : NonRedAlg} (hf : f ∉ tailIdeal) :
    ∃ q₀ : NonRedMonoid, q₀.1 < 1 ∧ f.coeff q₀ ≠ 0 ∧
      ∀ q : NonRedMonoid, f.coeff q ≠ 0 → q₀.1 ≤ q.1 := by
  classical
  let s : Finset NonRedMonoid := f.coeff.support
  have hs : s.Nonempty := by
    by_contra hbot
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hbot
    apply hf; intro q hq; simp [hbot] at hq
  let q₀ : NonRedMonoid := s.min' hs
  have hq₀_mem : q₀ ∈ s := Finset.min'_mem s hs
  have hq₀_min : ∀ q : NonRedMonoid, f.coeff q ≠ 0 → q₀.1 ≤ q.1 := fun q hq ↦
    Finset.min'_le s q (Finsupp.mem_support_iff.mpr hq)
  have hq₀_lt : q₀.1 < 1 := by
    by_contra! hge
    exact hf fun q hq ↦ hge.trans (hq₀_min q hq)
  exact ⟨q₀, hq₀_lt, Finsupp.mem_support_iff.mp hq₀_mem, hq₀_min⟩

private lemma single_mul_mem_tailIdeal {m : NonRedMonoid} (hm : 1 ≤ m.1) :
    AddMonoidAlgebra.single m (1 : ZMod 2) ∈ tailIdeal := fun q hq ↦ by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
  split_ifs at hq with hmq
  · rwa [← hmq]
  · contradiction

private lemma pow_mem_tailIdeal_of_pos {g : NonRedAlg}
    (hg : ∀ q : NonRedMonoid, g.coeff q ≠ 0 → 0 < q.1) :
    ∃ n : ℕ, g ^ n ∈ tailIdeal := by
  classical
  let s : Finset NonRedMonoid := g.coeff.support
  by_cases hs : s.Nonempty
  · let δ : ℚ := (s.min' hs).1
    have hδ_pos : 0 < δ := hg (s.min' hs) (Finsupp.mem_support_iff.mp (Finset.min'_mem s hs))
    have hpow_min : ∀ (n : ℕ) (f : NonRedAlg),
        (∀ q : NonRedMonoid, f.coeff q ≠ 0 → (n : ℚ) * δ ≤ q.1) →
        ∀ q : NonRedMonoid, (g * f).coeff q ≠ 0 → ((n + 1 : ℕ) : ℚ) * δ ≤ q.1 := by
      intro n f hf q hq
      rw [AddMonoidAlgebra.coeff_mul] at hq
      by_contra hlt
      apply hq
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      dsimp only
      split_ifs with hab
      · by_cases hfb : f.coeff b = 0
        · simp [hfb]
        · have ha_ge : δ ≤ a.1 := Finset.min'_le s a (by simpa [s] using ha)
          have hb_ge : (n : ℚ) * δ ≤ b.1 := hf b hfb
          exfalso; apply hlt; rw [← hab]; push_cast
          change ((n : ℚ) + 1) * δ ≤ a.1 + b.1; linarith
      · rfl
    have hgn : ∀ n : ℕ, ∀ q : NonRedMonoid, (g ^ n).coeff q ≠ 0 → (n : ℚ) * δ ≤ q.1 := by
      intro n
      induction n with
      | zero =>
        intro q hq
        rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at hq
        split_ifs at hq with h0q
        · subst h0q; simp
        · contradiction
      | succ n ih =>
        rw [pow_succ']
        exact hpow_min n (g ^ n) ih
    have hnum_pos : 0 < δ.num := Rat.num_pos.mpr hδ_pos
    have hmul_den : ((δ.den : ℕ) : ℚ) * δ = (δ.num : ℚ) := by
      have hne : (δ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr δ.den_nz
      calc ((δ.den : ℕ) : ℚ) * δ = ((δ.den : ℕ) : ℚ) * ((δ.num : ℚ) / (δ.den : ℚ)) := by
            rw [Rat.num_div_den]
        _ = (δ.num : ℚ) := mul_div_cancel₀ _ hne
    refine ⟨δ.den, fun q hq ↦ ?_⟩
    have hle := hgn δ.den q hq
    have h1 : (1 : ℚ) ≤ (δ.num : ℚ) := by exact_mod_cast hnum_pos
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hs
    refine ⟨1, fun q hq ↦ ?_⟩
    rw [pow_one] at hq
    simp [hs] at hq

private lemma mul_mem_tailIdeal_iff_of_min {f g : NonRedAlg} {q₀ : NonRedMonoid}
    (_hq₀_lt : q₀.1 < 1) (hq₀_ne : f.coeff q₀ ≠ 0)
    (hf_min : ∀ q : NonRedMonoid, f.coeff q ≠ 0 → q₀.1 ≤ q.1) :
    g * f ∈ tailIdeal ↔ ∀ b : NonRedMonoid, g.coeff b ≠ 0 → 1 - q₀.1 ≤ b.1 := by
  classical
  constructor
  · intro hgf b hb
    by_contra hlt
    let s : Finset NonRedMonoid := g.coeff.support
    have hs : s.Nonempty := ⟨b, Finsupp.mem_support_iff.mpr hb⟩
    let b₀ : NonRedMonoid := s.min' hs
    have hb₀_ne : g.coeff b₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem s hs)
    have hb₀_min : ∀ a : NonRedMonoid, g.coeff a ≠ 0 → b₀.1 ≤ a.1 := fun a ha ↦
      Finset.min'_le s a (Finsupp.mem_support_iff.mpr ha)
    have hb₀_lt : b₀.1 < 1 - q₀.1 := lt_of_le_of_lt (hb₀_min b hb) (lt_of_not_ge hlt)
    let m : NonRedMonoid := b₀ + q₀
    have hm_lt : m.1 < 1 := by change b₀.1 + q₀.1 < 1; linarith
    have hcoeff : (g * f).coeff m = g.coeff b₀ * f.coeff q₀ := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single b₀]
      · rw [Finsupp.sum_eq_single q₀]
        · simp [m]
        · intro a ha haq
          split_ifs with hab
          · exfalso; apply haq
            ext; change a.1 = q₀.1
            have hm1 : b₀.1 + a.1 = b₀.1 + q₀.1 := congrArg Subtype.val hab
            linarith
          · rfl
        · intro _; simp
      · intro a ha hab₀
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        dsimp only
        split_ifs with hac
        · exfalso; apply hab₀
          have ha_min : b₀.1 ≤ a.1 := hb₀_min a ha
          have hc_min : q₀.1 ≤ c.1 := hf_min c (Finsupp.mem_support_iff.mp hc)
          have hsum : a.1 + c.1 = b₀.1 + q₀.1 := congrArg Subtype.val hac
          ext; change a.1 = b₀.1; linarith
        · rfl
      · intro _; simp
    have hnz : (g * f).coeff m ≠ 0 := by
      rw [hcoeff]
      have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      rw [hz2 _ hb₀_ne, hz2 _ hq₀_ne, one_mul]
      decide
    exact absurd (hgf m hnz) (not_le_of_gt hm_lt)
  · intro hg m hm
    rw [AddMonoidAlgebra.coeff_mul] at hm
    by_contra hlt
    apply hm
    refine Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a ha ↦ ?_
    dsimp only
    split_ifs with hba
    · exfalso; apply hlt
      have hb_ge := hg b (Finsupp.mem_support_iff.mp hb)
      have ha_ge := hf_min a (Finsupp.mem_support_iff.mp ha)
      rw [← hba]; change 1 ≤ b.1 + a.1; linarith
    · rfl

private lemma isUnit_mk_of_coeff_zero_ne_zero {g : NonRedAlg} (hg0 : g.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk tailIdeal g) := by
  have hg_one : g.coeff 0 = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) (g.coeff 0) hg0
  let g' : NonRedAlg := g - 1
  have hg'_pos : ∀ q : NonRedMonoid, g'.coeff q ≠ 0 → 0 < q.1 := fun q hq ↦ by
    by_cases hq_eq0 : q = 0
    · subst hq_eq0; exfalso; apply hq
      have h1 : (1 : NonRedAlg).coeff 0 = 1 := by
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      change g.coeff 0 - (1 : NonRedAlg).coeff 0 = 0
      rw [hg_one, h1, sub_self]
    · exact lt_of_le_of_ne q.2 (fun h ↦ hq_eq0 (Subtype.ext h.symm))
  obtain ⟨n, hn⟩ := pow_mem_tailIdeal_of_pos hg'_pos
  have hg_eq : Ideal.Quotient.mk tailIdeal g = 1 + Ideal.Quotient.mk tailIdeal g' := by
    rw [← map_one (Ideal.Quotient.mk tailIdeal), ← map_add]; congr 1; ring
  rw [hg_eq]
  exact IsNilpotent.isUnit_one_add ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

private lemma nonReducedChain_nzzd_iff (u : NonRedAlg ⧸ tailIdeal) :
    u ∈ Ring.nonZeroZeroDivisors (NonRedAlg ⧸ tailIdeal) ↔
      ∃ (f : NonRedAlg) (q₀ : NonRedMonoid),
        u = Ideal.Quotient.mk tailIdeal f ∧ 0 < q₀.1 ∧ q₀.1 < 1 ∧ f.coeff q₀ ≠ 0 ∧
        ∀ q : NonRedMonoid, f.coeff q ≠ 0 → q₀.1 ≤ q.1 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := tailIdeal) u
  constructor
  · rintro ⟨hu0, w, hw0, hfw⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := tailIdeal) w
    have hf : f ∉ tailIdeal := mt Ideal.Quotient.eq_zero_iff_mem.mpr hu0
    obtain ⟨q₀, hq₀_lt, hq₀_ne, hf_min⟩ := exists_min_coeff_of_notMem_tailIdeal hf
    have hq₀_pos : 0 < q₀.1 := by
      rcases lt_or_eq_of_le q₀.2 with hpos | h0
      · exact hpos
      · exfalso
        have hf0_ne : f.coeff 0 ≠ 0 := (Subtype.ext h0.symm : q₀ = 0) ▸ hq₀_ne
        exact Ring.not_isUnit_of_mem_zeroDivisors
          ⟨Ideal.Quotient.mk tailIdeal g, hw0, hfw⟩
          (isUnit_mk_of_coeff_zero_ne_zero hf0_ne)
    exact ⟨f, q₀, rfl, hq₀_pos, hq₀_lt, hq₀_ne, hf_min⟩
  · rintro ⟨f, q₀, hmk, _, hq₀_lt, hq₀_ne, hf_min⟩
    have hf : f ∉ tailIdeal := fun h ↦ absurd (h q₀ hq₀_ne) (not_le_of_gt hq₀_lt)
    let m : NonRedMonoid := ⟨1 - q₀.1, by linarith⟩
    let g : NonRedAlg := AddMonoidAlgebra.single m 1
    have hg : g ∉ tailIdeal := fun h ↦ by
      have hm1 : 1 ≤ m.1 :=
        h m (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
      change 1 ≤ 1 - q₀.1 at hm1; linarith
    refine ⟨hmk ▸ mt Ideal.Quotient.eq_zero_iff_mem.mp hf, Ideal.Quotient.mk tailIdeal g,
      mt Ideal.Quotient.eq_zero_iff_mem.mp hg, ?_⟩
    rw [hmk, mul_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      mul_mem_tailIdeal_iff_of_min hq₀_lt hq₀_ne hf_min]
    intro b hb
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hb
    split_ifs at hb with hmb
    · rw [← hmb]
    · contradiction

/-- `NonReducedChainCounterexample` is non-reduced: $[t^{1/2}] \neq 0$ yet $[t^{1/2}]^2 = 0$.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.3 (Section 4) part `(2)` (lines 449–455). -/
theorem not_isReduced_nonReducedChainCounterexample :
    ¬ IsReduced NonReducedChainCounterexample := by
  intro hred
  let half : NonRedMonoid := ⟨1 / 2, by norm_num⟩
  let x : NonRedAlg ⧸ tailIdeal := Ideal.Quotient.mk tailIdeal (AddMonoidAlgebra.single half 1)
  have hx2 : x ^ 2 = 0 := by
    rw [← map_pow, sq, AddMonoidAlgebra.single_mul_single, Ideal.Quotient.eq_zero_iff_mem]
    refine single_mul_mem_tailIdeal (m := half + half) ?_
    change 1 ≤ (1 / 2 : ℚ) + 1 / 2; norm_num
  have hx0 : x = 0 := IsNilpotent.eq_zero ⟨2, hx2⟩
  have hmem : AddMonoidAlgebra.single half (1 : ZMod 2) ∈ tailIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx0
  have h1 : (1 : ℚ) ≤ 1 / 2 := hmem half (by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
  norm_num at h1

/-- `NonReducedChainCounterexample` has complete inclusion graph of annihilators
($\Gamma'(R) = \top$).

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.3 (Section 4) part `(2)` (lines 449–455). -/
theorem inclusionAnnGraph_nonReducedChainCounterexample_eq_top :
    inclusionAnnGraph NonReducedChainCounterexample = ⊤ := by
  ext u v
  by_cases huv : u = v
  · simp [huv]
  simp only [SimpleGraph.top_adj, inclusionAnnGraph_adj, huv, ne_eq, not_false_eq_true,
    true_and, iff_true]
  obtain ⟨f₁, q₁, hmk₁, _, hq₁_lt, hq₁_ne, hf₁_min⟩ := (nonReducedChain_nzzd_iff u.1).mp u.2
  obtain ⟨f₂, q₂, hmk₂, _, hq₂_lt, hq₂_ne, hf₂_min⟩ := (nonReducedChain_nzzd_iff v.1).mp v.2
  have hle_of : ∀ {a b : NonRedAlg} {p q : NonRedMonoid},
      p.1 < 1 → q.1 < 1 → a.coeff p ≠ 0 → b.coeff q ≠ 0 →
      (∀ r, a.coeff r ≠ 0 → p.1 ≤ r.1) → (∀ r, b.coeff r ≠ 0 → q.1 ≤ r.1) → p.1 ≤ q.1 →
      elemAnn (NonRedAlg ⧸ tailIdeal) (Ideal.Quotient.mk tailIdeal a) ≤
      elemAnn (NonRedAlg ⧸ tailIdeal) (Ideal.Quotient.mk tailIdeal b) := by
    intro a b p q hp_lt hq_lt hp_ne hq_ne ha_min hb_min hpq z hz
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := tailIdeal) z
    rw [mem_elemAnn_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      mul_mem_tailIdeal_iff_of_min hp_lt hp_ne ha_min] at hz
    rw [mem_elemAnn_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      mul_mem_tailIdeal_iff_of_min hq_lt hq_ne hb_min]
    intro c hc; exact le_trans (by linarith) (hz c hc)
  rcases le_total q₁.1 q₂.1 with h12 | h21
  · exact Or.inl (hmk₁ ▸ hmk₂ ▸ hle_of hq₁_lt hq₂_lt hq₁_ne hq₂_ne hf₁_min hf₂_min h12)
  · exact Or.inr (hmk₁ ▸ hmk₂ ▸ hle_of hq₂_lt hq₁_lt hq₂_ne hq₁_ne hf₂_min hf₁_min h21)

/-- `NonReducedChainCounterexample` has `pointAssociatedPrimes NonReducedChainCounterexample = ∅`,
refuting Section 4, Theorem 4.3 part `(2)` without an ascending chain / Noetherian
assumption.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 (Section 4) part `(2)` (lines 449–455). -/
theorem pointAssociatedPrimes_nonReducedChainCounterexample_eq_empty :
    pointAssociatedPrimes NonReducedChainCounterexample = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro P hP
  obtain ⟨hP_prime, x, rfl⟩ := mem_pointAssociatedPrimes_iff.mp hP
  have hx0 : x ≠ 0 := by rintro rfl; exact hP_prime.ne_top elemAnn_zero
  have hxZ : x ∈ Ring.zeroDivisors (NonRedAlg ⧸ tailIdeal) := by
    rw [← elemAnn_ne_bot_iff_mem_zeroDivisors]
    intro hbot
    let half : NonRedMonoid := ⟨1 / 2, by norm_num⟩
    let s : NonRedAlg ⧸ tailIdeal := Ideal.Quotient.mk tailIdeal (AddMonoidAlgebra.single half 1)
    have hs2 : s * s = 0 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, Ideal.Quotient.eq_zero_iff_mem]
      refine single_mul_mem_tailIdeal (m := half + half) ?_
      change 1 ≤ (1 / 2 : ℚ) + 1 / 2; norm_num
    have hs_mem : s * s ∈ (⊥ : Ideal (NonRedAlg ⧸ tailIdeal)) := by
      rw [hs2]; exact Submodule.zero_mem _
    rw [← hbot] at hs_mem
    have hs_in : s ∈ elemAnn (NonRedAlg ⧸ tailIdeal) x :=
      (hP_prime.mem_or_mem hs_mem).elim id id
    rw [hbot, Submodule.mem_bot] at hs_in
    have h1 : (1 : ℚ) ≤ 1 / 2 := (Ideal.Quotient.eq_zero_iff_mem.mp hs_in) half (by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
    norm_num at h1
  obtain ⟨f, q₀, hmk, _, hq₀_lt, hq₀_ne, hf_min⟩ :=
    (nonReducedChain_nzzd_iff x).mp ⟨hx0, hxZ⟩
  let δ : ℚ := (1 - q₀.1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 - q₀.1 := by dsimp [δ]; linarith
  let mδ : NonRedMonoid := ⟨δ, hδ_pos.le⟩
  let y : NonRedAlg ⧸ tailIdeal :=
    Ideal.Quotient.mk tailIdeal (AddMonoidAlgebra.single mδ 1)
  have hy_sq : y * y ∈ elemAnn (NonRedAlg ⧸ tailIdeal) x := by
    rw [hmk, mem_elemAnn_iff, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      mul_mem_tailIdeal_iff_of_min hq₀_lt hq₀_ne hf_min]
    intro b hb
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      at hb
    split_ifs at hb with hmb
    · rw [← hmb]; change 1 - q₀.1 ≤ δ + δ; dsimp [δ]; linarith
    · contradiction
  have hy_mem : y ∈ elemAnn (NonRedAlg ⧸ tailIdeal) x :=
    (hP_prime.mem_or_mem hy_sq).elim id id
  rw [hmk, mem_elemAnn_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    mul_mem_tailIdeal_iff_of_min hq₀_lt hq₀_ne hf_min] at hy_mem
  have hle := hy_mem mδ (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
  exact absurd hle (not_le_of_gt hδ_lt)

/-- On `NonReducedChainCounterexample`, Mathlib's radical-based `associatedPrimes R R` is nonempty
(witnessed by `nilradical R = (elemAnn R [t^{1/2}]).radical`), contrasting with
`pointAssociatedPrimes R = ∅`.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.3 (Section 4) part `(2)` (lines 444–455). -/
theorem associatedPrimes_nonReducedChainCounterexample_nonempty :
    (associatedPrimes NonReducedChainCounterexample NonReducedChainCounterexample).Nonempty := by
  let half : NonRedMonoid := ⟨1 / 2, by norm_num⟩
  let u : NonRedAlg ⧸ tailIdeal := Ideal.Quotient.mk tailIdeal (AddMonoidAlgebra.single half 1)
  have hu_mem : u ∈ Ring.nonZeroZeroDivisors (NonRedAlg ⧸ tailIdeal) :=
    (nonReducedChain_nzzd_iff u).mpr ⟨AddMonoidAlgebra.single half 1, half, rfl,
      by norm_num, by norm_num,
      by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide,
      fun q hq ↦ by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hq
        split_ifs at hq with hmq
        · rw [← hmq]
        · contradiction⟩
  have : Nontrivial (NonRedAlg ⧸ tailIdeal) := ⟨⟨u, 0, hu_mem.1⟩⟩
  have hrad_prime : (elemAnn (NonRedAlg ⧸ tailIdeal) u).radical.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one] at htop
      obtain ⟨k, hk⟩ := htop
      rw [one_pow, mem_elemAnn_iff, one_mul] at hk
      have h1 : (1 : ℚ) ≤ 1 / 2 := (Ideal.Quotient.eq_zero_iff_mem.mp hk) half (by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
      norm_num at h1
    · have hmem_rad : ∀ {z : NonRedAlg ⧸ tailIdeal},
          z ∈ (elemAnn (NonRedAlg ⧸ tailIdeal) u).radical ↔
          z ∈ Ring.zeroDivisors (NonRedAlg ⧸ tailIdeal) := fun {z} ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := tailIdeal) z
        constructor
        · rintro ⟨n, hn⟩
          rw [← map_pow, mem_elemAnn_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hn
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [pow_zero, one_mul] at hn
            have h1 : (1 : ℚ) ≤ 1 / 2 := hn half (by
              rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide)
            norm_num at h1
          · by_contra hz_not
            have hz0 : Ideal.Quotient.mk tailIdeal g ≠ 0 := fun h ↦
              hz_not (h ▸ Ring.zero_mem_zeroDivisors)
            have hg_not_nzzd : Ideal.Quotient.mk tailIdeal g ∉
                Ring.nonZeroZeroDivisors (NonRedAlg ⧸ tailIdeal) := fun h ↦ hz_not h.2
            obtain ⟨q₀, hq₀_lt, hq₀_ne, hf_min⟩ := exists_min_coeff_of_notMem_tailIdeal
              fun h ↦ hz0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
            have hq₀0 : q₀.1 = 0 := by
              by_contra hpos
              exact hg_not_nzzd ((nonReducedChain_nzzd_iff _).mpr ⟨g, q₀, rfl,
                lt_of_le_of_ne q₀.2 (Ne.symm hpos), hq₀_lt, hq₀_ne, hf_min⟩)
            have hpow_unit : IsUnit (Ideal.Quotient.mk tailIdeal (g ^ n)) := by
              rw [map_pow]
              exact (isUnit_mk_of_coeff_zero_ne_zero
                ((Subtype.ext hq₀0 : q₀ = 0) ▸ hq₀_ne)).pow n
            have hgu : (Ideal.Quotient.mk tailIdeal (g ^ n)) * u = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr hn
            exact hu_mem.1 ((hpow_unit.mul_right_eq_zero).mp hgu)
        · intro hz
          by_cases hz0 : Ideal.Quotient.mk tailIdeal g = 0
          · rw [hz0]; exact (elemAnn (NonRedAlg ⧸ tailIdeal) u).radical.zero_mem
          · obtain ⟨f, _, hmk, hq₀_pos, _, _, hf_min⟩ :=
              (nonReducedChain_nzzd_iff _).mp ⟨hz0, hz⟩
            obtain ⟨m, hm⟩ := pow_mem_tailIdeal_of_pos fun q hq ↦
              lt_of_lt_of_le hq₀_pos (hf_min q hq)
            refine ⟨m, ?_⟩
            rw [mem_elemAnn_iff, hmk]
            have hm0 : (Ideal.Quotient.mk tailIdeal f) ^ m = 0 := by
              rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hm
            rw [hm0, zero_mul]
      rw [hmem_rad] at hab
      rw [hmem_rad, hmem_rad]
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨t, ht0, hab_t⟩ := hab
      have hbt0 : b * t ≠ 0 := fun h ↦ hnot.2 ⟨t, ht0, h⟩
      exact hnot.1 ⟨b * t, hbt0, by rw [← mul_assoc]; exact hab_t⟩
  refine ⟨(elemAnn (NonRedAlg ⧸ tailIdeal) u).radical, ?_⟩
  rw [AssociatedPrimes.mem_iff, IsAssociatedPrime, Submodule.isAssociatedPrime_def]
  refine ⟨hrad_prime, u, ?_⟩
  congr 1
  ext z
  simp [mem_elemAnn_iff, Submodule.mem_colon_singleton, mul_comm z u]

end CompleteChainCounterexample

end Papers.arxiv_2606_15498
