module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination

/-!
# Double Følner Sequences and Sums and Products in `ℚ` (`arXiv:2610.39637v1`, §14.3)

This module formalizes Subsection 14.3 (`sections/sumsproducts.tex`, lines 386–528) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), answering Question 5.6 of Kra, Moreira, Richter, and Robertson negatively
under standard Lean axioms:

* **Double Følner sequences in `ℚ` (`IsDoubleFolnerSeqRat`, `ratDoubleFolnerSeq`,
  `exists_isDoubleFolnerSeqRat`)**: simultaneous additive Følner sequences in `(ℚ, +)` and
  multiplicative invariance sequences under `(ℚˣ, ·)`, bridged to `AddCommGroup.IsFolnerSeq`,
  `AddCommGroup.folnerRelDensity`, and `AddCommGroup.folnerUpperDensity`, together with an explicit
  double Følner sequence construction proving intended-domain non-vacuity.
* **Asymptotic properties (`lem_folner_rat`)**: along any double Følner sequence `Φ = (F_N)` in
  `ℚ`, `(F_N).card → ∞`, bounded subsets of `ℚ` have relative density `0`, and `ℚ_{< 0}` has
  asymptotic density `1 / 2`.
* **Sign and local-finiteness obstruction (`lem_noconf`, `thm_q56`, `not_question_56`)**: if
  `A ⊆ ℚ_{< 0}` has finite intersection with `[-R, R]` for every `R > 0`, then no infinite
  `B, C ⊆ ℚ` satisfy `B + C ⊆ A` and `B * C ⊆ A`; deleting a `Φ`-null locally complements-finite
  union from `ℚ_{< 0}` yields `A ⊆ ℚ_{< 0}` of density `1 / 2` along `Φ` avoiding all infinite
  `B + C` and `B * C` simultaneously, resolving Question 5.6 negatively.
* **Contextual sharpness (`rem_q56easy`)**: `ℚ_{< 0}` itself contains `B + C` and `B * C` for
  `B = {-n : n ≥ 2}` and `C = {1 / m : m ≥ 1}`, whereas the diagonal (`B = C`) variant fails on
  `ℚ_{< 0}` even for restricted products `{b₁ * b₂ : b₁, b₂ ∈ B, b₁ ≠ b₂}` despite
  `d_Φ(ℚ_{< 0}) = 1 / 2`.

## Main declarations

* `Papers.arxiv_2610_39637.IsDoubleFolnerSeqRat`,
  `Papers.arxiv_2610_39637.IsDoubleFolnerSeqRat.isFolnerSeq`: double Følner sequences in `ℚ` and
  their bridge to `AddCommGroup.IsFolnerSeq`.
* `Papers.arxiv_2610_39637.ratDoubleFolnerSeq`,
  `Papers.arxiv_2610_39637.isDoubleFolnerSeqRat_ratDoubleFolnerSeq`,
  `Papers.arxiv_2610_39637.exists_isDoubleFolnerSeqRat`: explicit double Følner sequence in `ℚ`.
* `Papers.arxiv_2610_39637.lem_folner_rat_card`,
  `Papers.arxiv_2610_39637.lem_folner_rat_bounded`,
  `Papers.arxiv_2610_39637.lem_folner_rat_neg`,
  `Papers.arxiv_2610_39637.lem_folner_rat`: growth, nullity of bounded sets, and density `1 / 2`
  of `ℚ_{< 0}`.
* `Papers.arxiv_2610_39637.lem_noconf`: local-finiteness obstruction in `ℚ_{< 0}`.
* `Papers.arxiv_2610_39637.thm_q56`, `Papers.arxiv_2610_39637.Question56`,
  `Papers.arxiv_2610_39637.not_question_56`: counterexample for every double Følner sequence and
  negative resolution of Question 5.6.
* `Papers.arxiv_2610_39637.restrictedMul`, `Papers.arxiv_2610_39637.rem_q56easy_ii`,
  `Papers.arxiv_2610_39637.rem_q56easy_iii`, `Papers.arxiv_2610_39637.rem_q56easy`: contextual
  constructions and obstructions for `ℚ_{< 0}`.

## Source correspondence

* `sections/sumsproducts.tex`:
  * Subsection 14.3 (lines 391–403): `IsDoubleFolnerSeqRat`, `ratDoubleFolnerSeq`,
    `exists_isDoubleFolnerSeqRat`.
  * Question 5.6 (lines 405–408): `Question56`, `not_question_56`.
  * Lemma 14.12 (lines 413–440): `lem_folner_rat_card`, `lem_folner_rat_bounded`,
    `lem_folner_rat_neg`, `lem_folner_rat`.
  * Lemma 14.13 (lines 442–455): `lem_noconf`.
  * Theorem 14.14 (lines 457–484): `thm_q56`, `not_question_56`.
  * Remark 14.15 (lines 490–511, parts (ii)–(iii)): `rem_q56easy_ii`,
    `rem_q56easy_iii`, `rem_q56easy`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### Double Følner sequences in `ℚ` and canonical Følner bridges -/

/-- A *double Følner sequence* in `ℚ`: a sequence `Φ = (F_N)_{N ∈ ℕ}` of nonempty finite subsets of
`ℚ` satisfying `|F_N ∩ (x + F_N)| / |F_N| → 1` for every `x ∈ ℚ` and
`|F_N ∩ (x · F_N)| / |F_N| → 1` for every nonzero `x ∈ ℚ`. -/
structure IsDoubleFolnerSeqRat (Φ : ℕ → Finset ℚ) : Prop where
  /-- Every finite window `Φ N` is nonempty. -/
  nonempty : ∀ N : ℕ, (Φ N).Nonempty
  /-- Asymptotic additive invariance under every rational shift `x ∈ ℚ`. -/
  add_invariant : ∀ x : ℚ,
    Tendsto (fun N : ℕ ↦ ((Φ N ∩ (Φ N).image (x + ·)).card : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 1)
  /-- Asymptotic multiplicative invariance under every nonzero rational dilation `x ∈ ℚ \ {0}`. -/
  mul_invariant : ∀ x : ℚ, x ≠ 0 →
    Tendsto (fun N : ℕ ↦ ((Φ N ∩ (Φ N).image (x * ·)).card : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 1)

/-- Every double Følner sequence in `ℚ` is a Følner sequence in the additive group `(ℚ, +)`. -/
theorem IsDoubleFolnerSeqRat.isFolnerSeq {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    AddCommGroup.IsFolnerSeq Φ :=
  AddCommGroup.isFolnerSeq_iff_card_inter_image.2 ⟨hΦ.nonempty, hΦ.add_invariant⟩

/-- Characterization of `IsDoubleFolnerSeqRat` in terms of `AddCommGroup.IsFolnerSeq` and
`Set.ncard` multiplicative invariance. -/
theorem isDoubleFolnerSeqRat_iff_isFolnerSeq {Φ : ℕ → Finset ℚ} :
    IsDoubleFolnerSeqRat Φ ↔ AddCommGroup.IsFolnerSeq Φ ∧
      ∀ x : ℚ, x ≠ 0 → Tendsto (fun N : ℕ ↦
        (((Φ N : Set ℚ) ∩ ((x * ·) '' (Φ N : Set ℚ))).ncard : ℝ) / ((Φ N).card : ℝ))
        atTop (𝓝 1) := by
  have hmul : ∀ (F : Finset ℚ) (x : ℚ),
      ((F : Set ℚ) ∩ ((x * ·) '' (F : Set ℚ))).ncard = (F ∩ F.image (x * ·)).card := by
    intro F x
    rw [← Finset.coe_image, ← Finset.coe_inter, Set.ncard_coe_finset]
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  simp_rw [hmul]
  exact ⟨fun h ↦ ⟨⟨h.nonempty, h.add_invariant⟩, h.mul_invariant⟩,
    fun ⟨⟨hne, hadd⟩, hmul'⟩ ↦ ⟨hne, hadd, hmul'⟩⟩

/-! ### Explicit construction of a double Følner sequence in `ℚ` -/

private lemma card_inter_image_comp (F : Finset ℚ) {f : ℚ → ℚ} (g : ℚ → ℚ)
    (hf : Function.Injective f) :
    (F ∩ F.image f).card + (F ∩ F.image g).card ≤ (F ∩ F.image (f ∘ g)).card + F.card := by
  set U := F ∩ F.image f
  set V := (F ∩ F.image g).image f
  have hV : V.card = (F ∩ F.image g).card := card_image_of_injective _ hf
  have h1 : U ∩ V ⊆ F ∩ F.image (f ∘ g) := by
    intro y hy
    obtain ⟨hyU, hyV⟩ := mem_inter.1 hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hyV
    obtain ⟨-, hz⟩ := mem_inter.1 hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    exact mem_inter.2 ⟨(mem_inter.1 hyU).1, mem_image.2 ⟨w, hw, rfl⟩⟩
  have h2 : U ∪ V ⊆ F.image f := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (mem_inter.1 hy).2
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨z, (mem_inter.1 hz).1, rfl⟩
  have h3 := card_union_add_card_inter U V
  have h4 := card_le_card h1
  have h5 := (card_le_card h2).trans (card_image_le (s := F) (f := f))
  omega

private lemma card_inter_image_inv (F : Finset ℚ) {f g : ℚ → ℚ} (hfg : ∀ x, f (g x) = x)
    (hgf : ∀ x, g (f x) = x) : (F ∩ F.image g).card = (F ∩ F.image f).card := by
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  rw [← card_image_of_injective (F ∩ F.image g) hf, image_inter _ _ hf, image_image]
  have hcomp : f ∘ g = id := funext hfg
  rw [hcomp, image_id, inter_comm]

private lemma card_le_card_inter_image {F F' : Finset ℚ} {f : ℚ → ℚ} (hf : Function.Injective f)
    (hF' : F' ⊆ F) (hmap : ∀ y ∈ F', f y ∈ F) : F'.card ≤ (F ∩ F.image f).card := by
  rw [← card_image_of_injective F' hf]
  refine card_le_card fun y hy ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  exact mem_inter.2 ⟨hmap z hz, mem_image.2 ⟨z, hF' hz, rfl⟩⟩

private lemma ratio_le_one (F : Finset ℚ) (f : ℚ → ℚ) :
    ((F ∩ F.image f).card : ℝ) / (F.card : ℝ) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [div_le_one (by exact_mod_cast hF.card_pos)]
    exact_mod_cast card_le_card inter_subset_left

private lemma tendsto_ratio_of_lower {F : ℕ → Finset ℚ} {f : ℚ → ℚ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 1))
    (hle : ∀ᶠ N in atTop, g N ≤ ((F N ∩ (F N).image f).card : ℝ) / ((F N).card : ℝ)) :
    Tendsto (fun N ↦ ((F N ∩ (F N).image f).card : ℝ) / ((F N).card : ℝ)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds hle
    (Eventually.of_forall fun N ↦ ratio_le_one (F N) f)

private lemma card_divisors_not_dvd_mul_le {p n K : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hK : p ^ K ∣ n) : (n.divisors.filter (fun d ↦ ¬ p ∣ d)).card * (K + 1) ≤ n.divisors.card := by
  rw [← card_range (K + 1), ← card_product]
  refine card_le_card_of_injOn (fun x : ℕ × ℕ ↦ x.1 * p ^ x.2) ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_product, mem_filter, mem_range, Nat.mem_divisors] at hx
    obtain ⟨⟨⟨hd, -⟩, hpd⟩, hi⟩ := hx
    simp only [mem_coe, Nat.mem_divisors]
    refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hd ((pow_dvd_pow p (by omega)).trans hK), hn⟩
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm
  · rintro ⟨d, i⟩ hx ⟨d', j⟩ hy hxy
    simp only [mem_coe, mem_product, mem_filter, mem_range, Nat.mem_divisors] at hx hy
    simp only at hxy
    have hd0 : d ≠ 0 := fun h ↦ hx.1.2 (h ▸ dvd_zero p)
    have hd0' : d' ≠ 0 := fun h ↦ hy.1.2 (h ▸ dvd_zero p)
    have hp0 : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hp0' : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
    have e := congrArg (fun m ↦ m.factorization p) hxy
    simp only [Nat.factorization_mul hd0 hp0, Nat.factorization_mul hd0' hp0',
      Finsupp.add_apply, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hx.1.2,
      Nat.factorization_eq_zero_of_not_dvd hy.1.2, zero_add] at e
    subst e
    have hmul_eq := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp0) hxy
    rw [hmul_eq]

private def ratFolnerDivBase (N : ℕ) : ℕ :=
  N.factorial ^ N

private def ratFolnerLen (N : ℕ) : ℤ :=
  ((N : ℤ) + 1) * (N.factorial : ℤ) * (ratFolnerDivBase N : ℤ)

private def ratFolnerIdx (N : ℕ) : Finset (ℤ × ℕ × ℤ) :=
  ({1, -1} : Finset ℤ) ×ˢ (ratFolnerDivBase N).divisors ×ˢ Finset.Ico 0 (ratFolnerLen N)

private def ratFolnerElt (N : ℕ) (i : ℤ × ℕ × ℤ) : ℚ :=
  (i.1 : ℚ) * (1 + (N.factorial : ℚ) * (i.2.2 : ℚ)) /
    ((N.factorial : ℚ) ^ 2 * (i.2.1 : ℚ))

/-- Explicit double Følner sequence in `ℚ` given by
`F_N = {σ (1 + N! k) / ((N!)^2 d) : σ ∈ {1, -1}, d ∣ (N!)^N, 0 ≤ k < (N + 1) N! (N!)^N}`. -/
def ratDoubleFolnerSeq (N : ℕ) : Finset ℚ :=
  (ratFolnerIdx N).image (ratFolnerElt N)

private lemma ratFolnerDivBase_pos (N : ℕ) : 0 < ratFolnerDivBase N :=
  pow_pos (Nat.factorial_pos N) N

private lemma ratFolnerLen_pos (N : ℕ) : 0 < ratFolnerLen N := by
  have h1 := ratFolnerDivBase_pos N
  have h2 := Nat.factorial_pos N
  unfold ratFolnerLen
  positivity

private lemma mem_ratFolnerIdx {N : ℕ} {i : ℤ × ℕ × ℤ} :
    i ∈ ratFolnerIdx N ↔ (i.1 = 1 ∨ i.1 = -1) ∧ i.2.1 ∣ ratFolnerDivBase N ∧
      0 ≤ i.2.2 ∧ i.2.2 < ratFolnerLen N := by
  have hne : ratFolnerDivBase N ≠ 0 := (ratFolnerDivBase_pos N).ne'
  simp [ratFolnerIdx, mem_product, hne]

private lemma isCoprime_of_dvd_ratFolnerDivBase {N d : ℕ} (hd : d ∣ ratFolnerDivBase N) (k : ℤ) :
    IsCoprime (d : ℤ) (1 + (N.factorial : ℤ) * k) := by
  have h1 : IsCoprime (N.factorial : ℤ) (1 + (N.factorial : ℤ) * k) := ⟨-k, 1, by ring⟩
  refine (h1.pow_left (m := N)).of_isCoprime_of_dvd_left ?_
  have hd' := Int.natCast_dvd_natCast.2 hd
  simpa [ratFolnerDivBase] using hd'

private lemma ratFolnerElt_injOn (N : ℕ) : Set.InjOn (ratFolnerElt N) (ratFolnerIdx N) := by
  rintro ⟨σ, d, k⟩ hi ⟨σ', d', k'⟩ hi' h
  rw [mem_coe, mem_ratFolnerIdx] at hi hi'
  simp only at hi hi'
  obtain ⟨hσ, hd, hk0, -⟩ := hi
  obtain ⟨hσ', hd', hk0', -⟩ := hi'
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (ratFolnerDivBase_pos N)
  have hdpos' : 0 < d' := Nat.pos_of_dvd_of_pos hd' (ratFolnerDivBase_pos N)
  have hf : (0 : ℚ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  simp only [ratFolnerElt] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : σ * (1 + (N.factorial : ℤ) * k) * (d' : ℤ) =
      σ' * (1 + (N.factorial : ℤ) * k') * (d : ℤ) := by
    have h2 : ((σ * (1 + (N.factorial : ℤ) * k) * (d' : ℤ) : ℤ) : ℚ) * (N.factorial : ℚ) ^ 2 =
        ((σ' * (1 + (N.factorial : ℤ) * k') * (d : ℤ) : ℤ) : ℚ) * (N.factorial : ℚ) ^ 2 := by
      push_cast
      linear_combination h
    exact_mod_cast mul_right_cancel₀ (by positivity) h2
  have hf' : (0 : ℤ) ≤ N.factorial := by positivity
  have hp : 0 < (1 + (N.factorial : ℤ) * k) * (d' : ℤ) := by positivity
  have hp' : 0 < (1 + (N.factorial : ℤ) * k') * (d : ℤ) := by positivity
  have hσσ : σ = σ' := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | nlinarith
  subst hσσ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : (1 + (N.factorial : ℤ) * k) * (d' : ℤ) = (1 + (N.factorial : ℤ) * k') * (d : ℤ) := by
    rw [mul_assoc, mul_assoc] at h'
    exact mul_left_cancel₀ hσ0 h'
  have hdd' : (d : ℤ) ∣ (d' : ℤ) :=
    (isCoprime_of_dvd_ratFolnerDivBase hd k).dvd_of_dvd_mul_left
      ⟨1 + (N.factorial : ℤ) * k', by linear_combination h3⟩
  have hd'd : (d' : ℤ) ∣ (d : ℤ) :=
    (isCoprime_of_dvd_ratFolnerDivBase hd' k').dvd_of_dvd_mul_left
      ⟨1 + (N.factorial : ℤ) * k, by linear_combination -h3⟩
  have hdeq : (d : ℤ) = (d' : ℤ) := Int.dvd_antisymm (by positivity) (by positivity) hdd' hd'd
  have hdeq' : d = d' := by exact_mod_cast hdeq
  subst hdeq'
  have hk : (N.factorial : ℤ) * k = (N.factorial : ℤ) * k' := by
    have h4 := mul_right_cancel₀ (by positivity : (d : ℤ) ≠ 0) h3
    linarith
  have hk_eq := mul_left_cancel₀ (by positivity : (N.factorial : ℤ) ≠ 0) hk
  rw [hk_eq]

private lemma card_ratDoubleFolnerSeq (N : ℕ) :
    (ratDoubleFolnerSeq N).card =
      2 * (ratFolnerDivBase N).divisors.card * (ratFolnerLen N).toNat := by
  rw [ratDoubleFolnerSeq, card_image_of_injOn (ratFolnerElt_injOn N), ratFolnerIdx,
    card_product, card_product, Int.card_Ico, sub_zero]
  have h2 : ({1, -1} : Finset ℤ).card = 2 := by decide
  rw [h2, mul_assoc]

private lemma ratDoubleFolnerSeq_nonempty (N : ℕ) : (ratDoubleFolnerSeq N).Nonempty := by
  rw [← card_pos, card_ratDoubleFolnerSeq]
  have h1 : 0 < (ratFolnerDivBase N).divisors.card :=
    card_pos.2 ⟨1, by simp [(ratFolnerDivBase_pos N).ne']⟩
  have h2 : 0 < (ratFolnerLen N).toNat := by have := ratFolnerLen_pos N; omega
  positivity

private lemma card_ratDoubleFolnerSeq_real (N : ℕ) :
    ((ratDoubleFolnerSeq N).card : ℝ) =
      2 * ((ratFolnerDivBase N).divisors.card : ℝ) * (ratFolnerLen N : ℝ) := by
  rw [card_ratDoubleFolnerSeq]
  have h : (((ratFolnerLen N).toNat : ℕ) : ℝ) = (ratFolnerLen N : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (ratFolnerLen_pos N).le]
  push_cast
  rw [h]

private lemma ratDoubleFolnerSeq_add_ratio_ge (x : ℚ) {N : ℕ} (hN : x.den ≤ N) :
    1 - 2 * |(x.num : ℝ)| / ((N : ℝ) + 1) ≤
      ((ratDoubleFolnerSeq N ∩ (ratDoubleFolnerSeq N).image (x + ·)).card : ℝ) /
        ((ratDoubleFolnerSeq N).card : ℝ) := by
  set f := N.factorial with hfdef
  set M : ℤ := |x.num| * (f : ℤ) * (ratFolnerDivBase N : ℤ) with hM
  set G : Finset (ℤ × ℕ × ℤ) :=
    ({1, -1} : Finset ℤ) ×ˢ (ratFolnerDivBase N).divisors ×ˢ
      Finset.Ico M (ratFolnerLen N - M) with hG
  have hM0 : 0 ≤ M := by positivity
  have hGsub : G ⊆ ratFolnerIdx N := by
    refine product_subset_product_right (product_subset_product_right ?_)
    intro k hk
    rw [mem_Ico] at hk ⊢
    constructor <;> linarith
  obtain ⟨c, hc⟩ : x.den ∣ f := Nat.dvd_factorial x.pos hN
  have hmap : ∀ y ∈ G.image (ratFolnerElt N), x + y ∈ ratDoubleFolnerSeq N := by
    intro y hy
    obtain ⟨⟨σ, d, k⟩, hi, rfl⟩ := mem_image.1 hy
    have hi' := mem_ratFolnerIdx.1 (hGsub hi)
    simp only at hi'
    obtain ⟨hσ, hd, -, -⟩ := hi'
    simp only [hG, mem_product, mem_Ico] at hi
    obtain ⟨-, -, hk1, hk2⟩ := hi
    set s : ℤ := x.num * (c : ℤ) * (d : ℤ) with hs
    have hdle : d ≤ ratFolnerDivBase N := Nat.le_of_dvd (ratFolnerDivBase_pos N) hd
    have hfd : c ≤ f := by
      rw [hc]
      exact Nat.le_mul_of_pos_left c x.pos
    have hsM : |σ * s| ≤ M := by
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, hσ1, one_mul, hs, abs_mul, abs_mul, hM, Nat.abs_cast, Nat.abs_cast]
      have h1 : (c : ℤ) ≤ f := by exact_mod_cast hfd
      have h2 : (d : ℤ) ≤ ratFolnerDivBase N := by exact_mod_cast hdle
      have h3 : (0 : ℤ) ≤ |x.num| := abs_nonneg _
      calc |x.num| * (c : ℤ) * (d : ℤ) ≤ |x.num| * (f : ℤ) * (d : ℤ) := by gcongr
        _ ≤ |x.num| * (f : ℤ) * (ratFolnerDivBase N : ℤ) := by gcongr
    refine mem_image.2 ⟨(σ, d, k + σ * s), mem_ratFolnerIdx.2 ⟨hσ, hd, ?_, ?_⟩, ?_⟩
    · have hna := neg_abs_le (σ * s)
      simp only
      linarith
    · have hla := le_abs_self (σ * s)
      simp only
      linarith
    · have hσ2 : (σ : ℚ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hdpos : (0 : ℚ) < d := by
        exact_mod_cast Nat.pos_of_dvd_of_pos hd (ratFolnerDivBase_pos N)
      have hfpos : (0 : ℚ) < f := by exact_mod_cast Nat.factorial_pos N
      have hcq : (f : ℚ) = (x.den : ℚ) * c := by exact_mod_cast hc
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      simp only [ratFolnerElt, hs]
      push_cast
      rw [← hfdef]
      conv_rhs => rw [hx]
      have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
      field_simp
      rw [hcq]
      linear_combination ((x.num : ℚ) * (x.den : ℚ) * (c : ℚ) * (d : ℚ) * (x.den : ℚ) * (c : ℚ)) *
        hσ2
  have hcard : G.card ≤
      (ratDoubleFolnerSeq N ∩ (ratDoubleFolnerSeq N).image (x + ·)).card := by
    rw [← card_image_of_injOn ((ratFolnerElt_injOn N).mono (by exact_mod_cast hGsub))]
    exact card_le_card_inter_image (add_right_injective x) (image_subset_image hGsub) hmap
  have hcardG :
      2 * ((ratFolnerDivBase N).divisors.card : ℝ) * ((ratFolnerLen N : ℝ) - 2 * (M : ℝ)) ≤
        (G.card : ℝ) := by
    rw [hG, card_product, card_product, Int.card_Ico]
    have h2 : ({1, -1} : Finset ℤ).card = 2 := by decide
    rw [h2]
    push_cast
    have h := Int.self_le_toNat (ratFolnerLen N - M - M)
    have h' : ((ratFolnerLen N - M - M : ℤ) : ℝ) ≤ ((ratFolnerLen N - M - M).toNat : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    have hdiv0 : (0 : ℝ) ≤ 2 * ((ratFolnerDivBase N).divisors.card : ℝ) := by positivity
    nlinarith
  have hFpos : (0 : ℝ) < ((ratDoubleFolnerSeq N).card : ℝ) := by
    exact_mod_cast (ratDoubleFolnerSeq_nonempty N).card_pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (a := (G.card : ℝ)) (by exact_mod_cast hcard)
    hFpos.le)
  rw [le_div_iff₀ hFpos, card_ratDoubleFolnerSeq_real]
  have hL : (ratFolnerLen N : ℝ) = ((N : ℝ) + 1) * (f : ℝ) * (ratFolnerDivBase N : ℝ) := by
    simp [ratFolnerLen, hfdef]
  have hMr : (M : ℝ) = |(x.num : ℝ)| * (f : ℝ) * (ratFolnerDivBase N : ℝ) := by simp [hM]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e : (1 - 2 * |(x.num : ℝ)| / ((N : ℝ) + 1)) *
      (2 * ((ratFolnerDivBase N).divisors.card : ℝ) * (ratFolnerLen N : ℝ)) =
      2 * ((ratFolnerDivBase N).divisors.card : ℝ) * ((ratFolnerLen N : ℝ) - 2 * (M : ℝ)) := by
    rw [hL, hMr]
    field_simp
  rw [e]
  exact hcardG

private lemma ratDoubleFolnerSeq_add_invariant (x : ℚ) :
    Tendsto (fun N : ℕ ↦
      ((ratDoubleFolnerSeq N ∩ (ratDoubleFolnerSeq N).image (x + ·)).card : ℝ) /
        ((ratDoubleFolnerSeq N).card : ℝ)) atTop (𝓝 1) := by
  refine tendsto_ratio_of_lower (g := fun N : ℕ ↦ 1 - 2 * |(x.num : ℝ)| / ((N : ℝ) + 1)) ?_ ?_
  · have h : Tendsto (fun N : ℕ ↦ 2 * |(x.num : ℝ)| / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · filter_upwards [eventually_ge_atTop x.den] with N hN
    exact ratDoubleFolnerSeq_add_ratio_ge x hN

private def ratMulGood (F : ℕ → Finset ℚ) (x : ℚ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((F N ∩ (F N).image (x * ·)).card : ℝ) / ((F N).card : ℝ)) atTop (𝓝 1)

private lemma ratMulGood_mul {F : ℕ → Finset ℚ} (hF : ∀ N, (F N).Nonempty) {x y : ℚ}
    (hx0 : x ≠ 0) (hx : ratMulGood F x) (hy : ratMulGood F y) : ratMulGood F (x * y) := by
  refine tendsto_ratio_of_lower (g := fun N ↦
    ((F N ∩ (F N).image (x * ·)).card : ℝ) / ((F N).card : ℝ) +
      ((F N ∩ (F N).image (y * ·)).card : ℝ) / ((F N).card : ℝ) - 1)
    ?_ (Eventually.of_forall fun N ↦ ?_)
  · simpa using (hx.add hy).sub_const 1
  · have hc : (0 : ℝ) < ((F N).card : ℝ) := by exact_mod_cast (hF N).card_pos
    have h := card_inter_image_comp (F N) (y * ·) (mul_right_injective₀ hx0) (f := (x * ·))
    have e : ((x * ·) ∘ (y * ·)) = ((x * y) * ·) := funext fun z ↦ (mul_assoc x y z).symm
    rw [e] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    rw [← add_div, div_sub_one hc.ne', div_le_div_iff_of_pos_right hc]
    linarith

private lemma ratMulGood_inv {F : ℕ → Finset ℚ} {x : ℚ} (hx0 : x ≠ 0) (hx : ratMulGood F x) :
    ratMulGood F x⁻¹ := by
  unfold ratMulGood at hx ⊢
  refine hx.congr fun N ↦ ?_
  rw [card_inter_image_inv (F N) (f := (x * ·)) (g := (x⁻¹ * ·))
    (fun z ↦ by simp [hx0]) (fun z ↦ by simp [hx0])]

private lemma ratMulGood_neg_one : ratMulGood ratDoubleFolnerSeq (-1) := by
  refine tendsto_ratio_of_lower (g := fun _ ↦ 1) tendsto_const_nhds
    (Eventually.of_forall fun N ↦ ?_)
  have hFpos : (0 : ℝ) < ((ratDoubleFolnerSeq N).card : ℝ) := by
    exact_mod_cast (ratDoubleFolnerSeq_nonempty N).card_pos
  rw [le_div_iff₀ hFpos, one_mul]
  refine Nat.cast_le.2 (card_le_card_inter_image (mul_right_injective₀ (by norm_num))
    subset_rfl fun y hy ↦ ?_)
  obtain ⟨⟨σ, d, k⟩, hi, rfl⟩ := mem_image.1 hy
  obtain ⟨hσ, hd, hk⟩ := mem_ratFolnerIdx.1 hi
  refine mem_image.2 ⟨(-σ, d, k), mem_ratFolnerIdx.2 ⟨?_, hd, hk⟩, ?_⟩
  · simp only at hσ ⊢
    omega
  · simp only [ratFolnerElt]
    push_cast
    ring

private lemma ratDoubleFolnerSeq_mul_prime_ratio_ge {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    1 - 1 / ((N : ℝ) + 1) ≤
      ((ratDoubleFolnerSeq N ∩ (ratDoubleFolnerSeq N).image ((p : ℚ) * ·)).card : ℝ) /
        ((ratDoubleFolnerSeq N).card : ℝ) := by
  set D := (ratFolnerDivBase N).divisors with hD
  set G : Finset (ℤ × ℕ × ℤ) :=
    ({1, -1} : Finset ℤ) ×ˢ (D.filter (fun d ↦ p ∣ d)) ×ˢ
      Finset.Ico 0 (ratFolnerLen N) with hG
  have hGsub : G ⊆ ratFolnerIdx N :=
    product_subset_product_right (product_subset_product_left (filter_subset _ _))
  have hmap : ∀ y ∈ G.image (ratFolnerElt N), (p : ℚ) * y ∈ ratDoubleFolnerSeq N := by
    intro y hy
    obtain ⟨⟨σ, d, k⟩, hi, rfl⟩ := mem_image.1 hy
    obtain ⟨hσ, hd, hk⟩ := mem_ratFolnerIdx.1 (hGsub hi)
    simp only [hG, mem_product, mem_filter] at hi
    obtain ⟨-, ⟨-, e, rfl⟩, -⟩ := hi
    refine mem_image.2 ⟨(σ, e, k), mem_ratFolnerIdx.2 ⟨hσ, (dvd_mul_left e p).trans hd, hk⟩, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [ratFolnerElt]
    push_cast
    field_simp
  have hcard : G.card ≤
      (ratDoubleFolnerSeq N ∩ (ratDoubleFolnerSeq N).image ((p : ℚ) * ·)).card := by
    rw [← card_image_of_injOn ((ratFolnerElt_injOn N).mono (by exact_mod_cast hGsub))]
    exact card_le_card_inter_image (mul_right_injective₀ (by exact_mod_cast hp.ne_zero))
      (image_subset_image hGsub) hmap
  have hcnt := card_divisors_not_dvd_mul_le hp (ratFolnerDivBase_pos N).ne'
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpN) N : p ^ N ∣ ratFolnerDivBase N)
  have hsplit := card_filter_add_card_filter_not (s := D) (fun d ↦ p ∣ d)
  have hcntR : (D.card : ℝ) - (D.card : ℝ) / ((N : ℝ) + 1) ≤
      ((D.filter (fun d ↦ p ∣ d)).card : ℝ) := by
    have h1 : ((D.filter (fun d ↦ ¬ p ∣ d)).card : ℝ) * ((N : ℝ) + 1) ≤ (D.card : ℝ) := by
      exact_mod_cast hcnt
    have h2 : ((D.filter (fun d ↦ p ∣ d)).card : ℝ) +
        ((D.filter (fun d ↦ ¬ p ∣ d)).card : ℝ) = (D.card : ℝ) := by exact_mod_cast hsplit
    have h3 : ((D.filter (fun d ↦ ¬ p ∣ d)).card : ℝ) ≤ (D.card : ℝ) / ((N : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact h1
    linarith
  have hcardG : (G.card : ℝ) =
      2 * ((D.filter (fun d ↦ p ∣ d)).card : ℝ) * (ratFolnerLen N : ℝ) := by
    rw [hG, card_product, card_product, Int.card_Ico, sub_zero]
    have h2 : ({1, -1} : Finset ℤ).card = 2 := by decide
    rw [h2]
    have h : (((ratFolnerLen N).toNat : ℕ) : ℝ) = (ratFolnerLen N : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (ratFolnerLen_pos N).le]
    push_cast
    rw [h]
    ring
  have hFpos : (0 : ℝ) < ((ratDoubleFolnerSeq N).card : ℝ) := by
    exact_mod_cast (ratDoubleFolnerSeq_nonempty N).card_pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (a := (G.card : ℝ)) (by exact_mod_cast hcard)
    hFpos.le)
  rw [le_div_iff₀ hFpos, card_ratDoubleFolnerSeq_real, hcardG]
  have hL : (0 : ℝ) < (ratFolnerLen N : ℝ) := by exact_mod_cast ratFolnerLen_pos N
  have e : (1 - 1 / ((N : ℝ) + 1)) * (2 * (D.card : ℝ) * (ratFolnerLen N : ℝ)) =
      2 * ((D.card : ℝ) - (D.card : ℝ) / ((N : ℝ) + 1)) * (ratFolnerLen N : ℝ) := by ring
  rw [e]
  gcongr

private lemma ratMulGood_prime {p : ℕ} (hp : p.Prime) : ratMulGood ratDoubleFolnerSeq (p : ℚ) := by
  refine tendsto_ratio_of_lower (g := fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) ?_ ?_
  · have h : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · filter_upwards [eventually_ge_atTop p] with N hN
    exact ratDoubleFolnerSeq_mul_prime_ratio_ge hp hN

private lemma ratMulGood_natCast (n : ℕ) (hn : n ≠ 0) : ratMulGood ratDoubleFolnerSeq (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · refine tendsto_ratio_of_lower (g := fun _ ↦ 1) tendsto_const_nhds
        (Eventually.of_forall fun N ↦ ?_)
      have hFpos : (0 : ℝ) < ((ratDoubleFolnerSeq N).card : ℝ) := by
        exact_mod_cast (ratDoubleFolnerSeq_nonempty N).card_pos
      simp [hFpos.ne']
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨m, hm_eq⟩ : p ∣ n := Nat.minFac_dvd n
      have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm_eq; exact hn hm_eq
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hm0]
      rw [hm_eq, Nat.cast_mul]
      exact ratMulGood_mul ratDoubleFolnerSeq_nonempty (by exact_mod_cast hp.ne_zero)
        (ratMulGood_prime hp) (ih m hm_lt hm0)

private lemma ratDoubleFolnerSeq_mul_invariant (x : ℚ) (hx : x ≠ 0) :
    ratMulGood ratDoubleFolnerSeq x := by
  have hden : ratMulGood ratDoubleFolnerSeq (x.den : ℚ)⁻¹ :=
    ratMulGood_inv (by exact_mod_cast x.pos.ne') (ratMulGood_natCast x.den x.pos.ne')
  have hnum_ne : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
  have hnum : ratMulGood ratDoubleFolnerSeq (x.num.natAbs : ℚ) :=
    ratMulGood_natCast x.num.natAbs hnum_ne
  have hx' : x = (x.num : ℚ) * (x.den : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rcases Int.natAbs_eq x.num with h | h
  · rw [hx', h, Int.cast_natCast]
    exact ratMulGood_mul ratDoubleFolnerSeq_nonempty (by exact_mod_cast hnum_ne) hnum hden
  · rw [hx', h, Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, mul_assoc]
    exact ratMulGood_mul ratDoubleFolnerSeq_nonempty (by norm_num) ratMulGood_neg_one
      (ratMulGood_mul ratDoubleFolnerSeq_nonempty (by exact_mod_cast hnum_ne) hnum hden)

/-- `ratDoubleFolnerSeq` is a double Følner sequence in `ℚ`. -/
theorem isDoubleFolnerSeqRat_ratDoubleFolnerSeq : IsDoubleFolnerSeqRat ratDoubleFolnerSeq where
  nonempty := ratDoubleFolnerSeq_nonempty
  add_invariant := ratDoubleFolnerSeq_add_invariant
  mul_invariant := ratDoubleFolnerSeq_mul_invariant

/-- Non-vacuity of `IsDoubleFolnerSeqRat`: there exists a double Følner sequence in `ℚ`. -/
theorem exists_isDoubleFolnerSeqRat : ∃ Φ : ℕ → Finset ℚ, IsDoubleFolnerSeqRat Φ :=
  ⟨ratDoubleFolnerSeq, isDoubleFolnerSeqRat_ratDoubleFolnerSeq⟩

/-! ### Asymptotic properties of double Følner sequences (`lem_folner_rat`) -/

private lemma card_filter_le_transfer (F G : Finset ℚ) (φ : ℚ → ℚ) (hφ : Function.Injective φ)
    (hG : ∀ x ∈ F, x ∈ G → φ x ∈ F) (P Q : ℚ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q (φ x)) :
    ((F.filter P).card : ℝ) ≤ ((F.filter Q).card : ℝ) + ((F.card : ℝ) - ((F ∩ G).card : ℝ)) := by
  have h1 : F.filter P ⊆ (F ∩ G).filter P ∪ F.filter (fun x ↦ x ∉ G) := by
    intro x hx
    rw [mem_filter] at hx
    simp only [mem_union, mem_filter, mem_inter]
    by_cases h : x ∈ G
    · exact Or.inl ⟨⟨hx.1, h⟩, hx.2⟩
    · exact Or.inr ⟨hx.1, h⟩
  have h2 : ((F ∩ G).filter P).card ≤ (F.filter Q).card := by
    refine card_le_card_of_injOn φ ?_ hφ.injOn
    intro x hx
    simp only [coe_filter, mem_inter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hG x hx.1.1 hx.1.2, hPQ x hx.2⟩
  have h3 := card_union_le ((F ∩ G).filter P) (F.filter (fun x ↦ x ∉ G))
  have h4 := card_le_card h1
  have h5 := card_filter_add_card_filter_not (s := F) (fun x ↦ x ∈ G)
  rw [filter_mem_eq_inter] at h5
  have hnat : (F.filter P).card + (F ∩ G).card ≤ (F.filter Q).card + F.card := by omega
  have hreal := (Nat.cast_le (α := ℝ)).2 hnat
  push_cast at hreal
  linarith

/-- For any double Følner sequence `Φ` in `ℚ`, the window cardinalities `(Φ N).card` tend to
`∞`. -/
theorem lem_folner_rat_card {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    Tendsto (fun N : ℕ ↦ (Φ N).card) atTop atTop :=
  hΦ.isFolnerSeq.tendsto_card_atTop

/-- Along any double Følner sequence `Φ` in `ℚ`, every bounded set `X ⊆ ℚ` has relative density
tending to `0`. -/
theorem lem_folner_rat_bounded {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) {X : Set ℚ}
    (hX : ∃ R : ℚ, ∀ x ∈ X, |x| ≤ R) :
    Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) X) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ := hX
  set R' : ℚ := max R 0
  have hR' : ∀ x ∈ X, |x| ≤ R' := fun x hx ↦ (hR x hx).trans (le_max_left _ _)
  have hR0 : 0 ≤ R' := le_max_right _ _
  set t : ℕ → ℚ := fun j ↦ (j : ℚ) * (2 * R' + 1) with ht
  set d : ℕ → ℕ → ℝ := fun j N ↦ ((Φ N ∩ (Φ N).image ((-t j) + ·)).card : ℝ)
  have key : ∀ k N : ℕ, (k : ℝ) * (((Φ N).filter (· ∈ X)).card : ℝ) ≤
      ((Φ N).card : ℝ) + ∑ j ∈ Finset.range k, (((Φ N).card : ℝ) - d j N) := by
    intro k N
    have hj : ∀ j : ℕ, (((Φ N).filter (· ∈ X)).card : ℝ) ≤
        (((Φ N).filter (fun y ↦ y - t j ∈ X)).card : ℝ) + (((Φ N).card : ℝ) - d j N) := by
      intro j
      refine card_filter_le_transfer (Φ N) ((Φ N).image ((-t j) + ·)) (· + t j)
        (add_left_injective _) ?_ _ _ ?_
      · intro x _ hx
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hx
        simpa using hf
      · intro x hx
        simpa using hx
    have hdisj : (((Finset.range k).biUnion
        (fun j ↦ (Φ N).filter (fun y ↦ y - t j ∈ X))).card : ℝ) =
        ∑ j ∈ Finset.range k, (((Φ N).filter (fun y ↦ y - t j ∈ X)).card : ℝ) := by
      rw [card_biUnion]
      · push_cast; rfl
      · intro i _ j _ hij
        rw [Function.onFun, disjoint_left]
        intro y hyi hyj
        simp only [mem_filter] at hyi hyj
        have hi := abs_le.1 (hR' _ hyi.2)
        have hj' := abs_le.1 (hR' _ hyj.2)
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · have h' : (i : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast h
          have hmul : ((i : ℚ) + 1) * (2 * R' + 1) ≤ (j : ℚ) * (2 * R' + 1) :=
            mul_le_mul_of_nonneg_right h' (by linarith)
          simp only [ht] at hi hj'
          nlinarith
        · have h' : (j : ℚ) + 1 ≤ (i : ℚ) := by exact_mod_cast h
          have hmul : ((j : ℚ) + 1) * (2 * R' + 1) ≤ (i : ℚ) * (2 * R' + 1) :=
            mul_le_mul_of_nonneg_right h' (by linarith)
          simp only [ht] at hi hj'
          nlinarith
    have hsub : (((Finset.range k).biUnion
        (fun j ↦ (Φ N).filter (fun y ↦ y - t j ∈ X))).card : ℝ) ≤ ((Φ N).card : ℝ) := by
      exact_mod_cast card_le_card (biUnion_subset.2 fun _ _ ↦ filter_subset _ _)
    have hsum := sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hj j
    rw [sum_add_distrib] at hsum
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun N ↦
    lt_of_lt_of_le ha (AddCommGroup.folnerRelDensity_nonneg (Φ N) X), fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set h : ℕ → ℝ := fun N ↦
    (1 / ((k : ℝ) + 1)) *
      (1 + ∑ j ∈ Finset.range (k + 1), (1 - d j N / ((Φ N).card : ℝ))) with hh
  have hlim : Tendsto h atTop
      (𝓝 ((1 / ((k : ℝ) + 1)) * (1 + ∑ _j ∈ Finset.range (k + 1), (1 - 1)))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ ↦ ?_))
    exact tendsto_const_nhds.sub (hΦ.add_invariant (-t j))
  simp only [sub_self, sum_const_zero, add_zero, mul_one] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hk)] with N hN
  refine lt_of_le_of_lt ?_ hN
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
  have hc : (0 : ℝ) < ((Φ N).card : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkey := key (k + 1) N
  push_cast at hkey
  simp only [hh]
  rw [div_le_iff₀ hc]
  have e : (1 / ((k : ℝ) + 1)) *
      (1 + ∑ j ∈ Finset.range (k + 1), (1 - d j N / ((Φ N).card : ℝ))) * ((Φ N).card : ℝ) =
      (1 / ((k : ℝ) + 1)) *
        (((Φ N).card : ℝ) + ∑ j ∈ Finset.range (k + 1), (((Φ N).card : ℝ) - d j N)) := by
    rw [mul_assoc, add_mul, sum_mul]
    congr 2
    · ring
    · refine sum_congr rfl fun j _ ↦ ?_
      field_simp
  rw [e, div_mul_eq_mul_div, one_mul, le_div_iff₀ hk1]
  linarith

/-- Along any double Følner sequence `Φ` in `ℚ`, the negative rationals `{x : ℚ | x < 0}` have
asymptotic density `1 / 2`. -/
theorem lem_folner_rat_neg {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0})
      atTop (𝓝 (1 / 2)) := by
  have hG : ∀ N : ℕ, ∀ x ∈ Φ N, x ∈ (Φ N).image ((-1 : ℚ) * ·) → -x ∈ Φ N := by
    intro N x _ hx
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hx
    simpa using hf
  have key : ∀ N : ℕ, ∀ n p c d : ℝ,
      n = (((Φ N).filter (fun x : ℚ ↦ x < 0)).card : ℝ) →
      p = (((Φ N).filter (fun x : ℚ ↦ 0 < x)).card : ℝ) →
      c = ((Φ N).card : ℝ) →
      d = ((Φ N ∩ (Φ N).image ((-1 : ℚ) * ·)).card : ℝ) →
      n ≤ p + (c - d) ∧ p ≤ n + (c - d) ∧ n + p ≤ c ∧ c - 1 ≤ n + p := by
    intro N n p c d hn hp hc hd
    subst hn hp hc hd
    refine ⟨card_filter_le_transfer (Φ N) _ (fun x ↦ -x) neg_injective (hG N) _ _
      (fun x hx ↦ by simpa using hx),
      card_filter_le_transfer (Φ N) _ (fun x ↦ -x) neg_injective (hG N) _ _
      (fun x hx ↦ by simpa using hx), ?_, ?_⟩
    · have h := card_filter_add_card_filter_not (s := Φ N) (fun x : ℚ ↦ x < 0)
      have h2 : ((Φ N).filter (fun x : ℚ ↦ 0 < x)).card ≤
          ((Φ N).filter (fun x : ℚ ↦ ¬ x < 0)).card :=
        card_le_card (monotone_filter_right _ fun _ _ hx ↦ not_lt.2 (le_of_lt hx))
      have hle : ((Φ N).filter (fun x : ℚ ↦ x < 0)).card +
          ((Φ N).filter (fun x : ℚ ↦ 0 < x)).card ≤ (Φ N).card := by omega
      exact_mod_cast hle
    · have h := card_filter_add_card_filter_not (s := Φ N) (fun x : ℚ ↦ x < 0)
      have h2 : (Φ N).filter (fun x : ℚ ↦ ¬ x < 0) ⊆
          insert 0 ((Φ N).filter (fun x : ℚ ↦ 0 < x)) := by
        intro x hx
        simp only [mem_filter, not_lt, mem_insert] at hx ⊢
        rcases hx.2.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · exact Or.inr ⟨hx.1, h0⟩
      have h3 := (card_le_card h2).trans (card_insert_le _ _)
      have hle : (Φ N).card ≤ ((Φ N).filter (fun x : ℚ ↦ x < 0)).card +
          ((Φ N).filter (fun x : ℚ ↦ 0 < x)).card + 1 := by omega
      have hreal := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hreal
      linarith
  have hdc := hΦ.mul_invariant (-1) (by norm_num)
  have hinv : Tendsto (fun N : ℕ ↦ 1 / ((Φ N).card : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (lem_folner_rat_card hΦ)
  have hlow : Tendsto (fun N : ℕ ↦
      (((Φ N ∩ (Φ N).image ((-1 : ℚ) * ·)).card : ℝ) / ((Φ N).card : ℝ) -
        1 / ((Φ N).card : ℝ)) / 2) atTop (𝓝 (1 / 2)) := by
    have h := (hdc.sub hinv).div_const 2
    rwa [sub_zero] at h
  have hup : Tendsto (fun N : ℕ ↦
      (2 - ((Φ N ∩ (Φ N).image ((-1 : ℚ) * ·)).card : ℝ) / ((Φ N).card : ℝ)) / 2)
      atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub hdc).div_const 2
    rwa [show ((2 : ℝ) - 1) = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun N ↦ ?_) (fun N ↦ ?_)
  · rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
    obtain ⟨h1, h2, h3, h4⟩ := key N _ _ _ _ rfl rfl rfl rfl
    have hcN : (0 : ℝ) < ((Φ N).card : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    simp only [Set.mem_ofPred_eq]
    generalize (((Φ N).filter (fun x : ℚ ↦ x < 0)).card : ℝ) = n at *
    generalize (((Φ N).filter (fun x : ℚ ↦ 0 < x)).card : ℝ) = p at *
    generalize ((Φ N ∩ (Φ N).image ((-1 : ℚ) * ·)).card : ℝ) = d at *
    generalize ((Φ N).card : ℝ) = c at *
    rw [show (d / c - 1 / c) / 2 = (d - 1) / (2 * c) by field_simp,
      div_le_div_iff₀ (by positivity) hcN]
    have h5 : d - 1 ≤ 2 * n := by linarith
    nlinarith
  · rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
    obtain ⟨h1, h2, h3, h4⟩ := key N _ _ _ _ rfl rfl rfl rfl
    have hcN : (0 : ℝ) < ((Φ N).card : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    simp only [Set.mem_ofPred_eq]
    generalize (((Φ N).filter (fun x : ℚ ↦ x < 0)).card : ℝ) = n at *
    generalize (((Φ N).filter (fun x : ℚ ↦ 0 < x)).card : ℝ) = p at *
    generalize ((Φ N ∩ (Φ N).image ((-1 : ℚ) * ·)).card : ℝ) = d at *
    generalize ((Φ N).card : ℝ) = c at *
    rw [show (2 - d / c) / 2 = (2 * c - d) / (2 * c) by field_simp,
      div_le_div_iff₀ hcN (by positivity)]
    have h5 : 2 * n ≤ 2 * c - d := by linarith
    nlinarith

/-- Combined statement of the three asymptotic properties of any double Følner sequence `Φ` in `ℚ`:
(i) `(Φ N).card → ∞`, (ii) bounded sets have density `0`, and (iii) `ℚ_{< 0}` has density
`1 / 2`. -/
theorem lem_folner_rat {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    Tendsto (fun N : ℕ ↦ (Φ N).card) atTop atTop ∧
      (∀ X : Set ℚ, (∃ R : ℚ, ∀ x ∈ X, |x| ≤ R) →
        Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) X) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0})
        atTop (𝓝 (1 / 2)) :=
  ⟨lem_folner_rat_card hΦ, fun _ hX ↦ lem_folner_rat_bounded hΦ hX, lem_folner_rat_neg hΦ⟩

/-! ### Local-finiteness obstruction and negative resolution of Question 5.6 -/

private lemma lem_noconf_aux {A : Set ℚ} (hneg : A ⊆ {x : ℚ | x < 0})
    (hfin : ∀ R : ℚ, 0 < R → (A ∩ Set.Icc (-R) R).Finite) {b : ℚ} (hb : b < 0) {C : Set ℚ}
    (hC : C.Infinite) (hsum : ∀ c ∈ C, b + c ∈ A) (hprod : ∀ c ∈ C, b * c ∈ A)
    (hpos : ∀ c ∈ C, 0 < c) : False := by
  have hsub : (fun c : ℚ ↦ b * c) '' C ⊆ A ∩ Set.Icc (-(b ^ 2)) (b ^ 2) := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨hprod c hc, ?_, ?_⟩
    · have h1 : b + c < 0 := hneg (hsum c hc)
      have h2 := hpos c hc
      nlinarith
    · have h1 : b + c < 0 := hneg (hsum c hc)
      have h2 := hpos c hc
      nlinarith
  have hinf : ((fun c : ℚ ↦ b * c) '' C).Infinite := hC.image (mul_right_injective₀ hb.ne).injOn
  exact hinf ((hfin (b ^ 2) (by nlinarith)).subset hsub)

/-- If `A ⊆ ℚ_{< 0}` has finite intersection with `[-R, R]` for every `R > 0`, then there do not
exist infinite sets `B, C ⊆ ℚ` with `B + C ⊆ A` and `B * C ⊆ A`. -/
theorem lem_noconf {A : Set ℚ} (hneg : A ⊆ {x : ℚ | x < 0})
    (hfin : ∀ R : ℚ, 0 < R → (A ∩ Set.Icc (-R) R).Finite) :
    ¬ ∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A ∧ B * C ⊆ A := by
  rintro ⟨B, C, hB, hC, hs, hp⟩
  have hprod : ∀ b ∈ B, ∀ c ∈ C, b * c < 0 := fun b hb c hc ↦ hneg (hp (Set.mul_mem_mul hb hc))
  have hsum : ∀ b ∈ B, ∀ c ∈ C, b + c ∈ A := fun b hb c hc ↦ hs (Set.add_mem_add hb hc)
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  rcases lt_or_ge b₀ 0 with hb₀_neg | hb₀_nonneg
  · exact lem_noconf_aux hneg hfin hb₀_neg hC (fun c hc ↦ hsum b₀ hb₀ c hc)
      (fun c hc ↦ hp (Set.mul_mem_mul hb₀ hc))
      (fun c hc ↦ pos_of_mul_neg_right (hprod b₀ hb₀ c hc) hb₀_neg.le)
  · obtain ⟨c₀, hc₀⟩ := hC.nonempty
    have hc₀_neg : c₀ < 0 := neg_of_mul_neg_right (hprod b₀ hb₀ c₀ hc₀) hb₀_nonneg
    exact lem_noconf_aux hneg hfin hc₀_neg hB
      (fun b hb ↦ by rw [add_comm]; exact hsum b hb c₀ hc₀)
      (fun b hb ↦ by rw [mul_comm]; exact hp (Set.mul_mem_mul hb hc₀))
      (fun b hb ↦ pos_of_mul_neg_left (hprod b hb c₀ hc₀) hc₀_neg.le)

/-- For every double Følner sequence `Φ` in `ℚ`, there exists a set `A ⊆ ℚ_{< 0}` of asymptotic
density `d_Φ(A) = 1 / 2` along `Φ` such that no infinite sets `B, C ⊆ ℚ` satisfy `B + C ⊆ A` and
`B * C ⊆ A`. -/
theorem thm_q56 {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    ∃ A : Set ℚ, A ⊆ {x : ℚ | x < 0} ∧
      Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) A) atTop (𝓝 (1 / 2)) ∧
      ¬ ∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A ∧ B * C ⊆ A := by
  classical
  have h2 : ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | |x| ≤ (R : ℚ)} < 1 / ((R : ℝ) + 1) :=
    fun R ↦ eventually_atTop.1
      ((lem_folner_rat_bounded hΦ ⟨(R : ℚ), fun _ hx ↦ hx⟩).eventually
        (gt_mem_nhds (by positivity)))
  choose T₀ hT₀ using h2
  set T : ℕ → ℕ := fun R ↦ R + ∑ r ∈ Finset.range (R + 1), T₀ r with hT
  have hTmono : Monotone T := by
    intro a b hab
    simp only [hT]
    have hsum : ∑ r ∈ Finset.range (a + 1), T₀ r ≤ ∑ r ∈ Finset.range (b + 1), T₀ r :=
      sum_le_sum_of_subset (range_subset_range.2 (by omega))
    omega
  have hTge : ∀ R : ℕ, R ≤ T R := fun R ↦ Nat.le_add_right _ _
  have hT₀le : ∀ R : ℕ, T₀ R ≤ T R := fun R ↦
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (self_mem_range_succ R)).trans (Nat.le_add_left _ _)
  set A : Set ℚ := {x : ℚ | x < 0 ∧ ∃ N < T ⌈|x|⌉₊, x ∈ Φ N} with hA
  have hneg : A ⊆ {x : ℚ | x < 0} := fun _ hx ↦ hx.1
  refine ⟨A, hneg, ?_, ?_⟩
  swap
  · refine lem_noconf hneg fun R _ ↦ ?_
    refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_lt_nat (T ⌈R⌉₊))
      fun N _ ↦ (Φ N).finite_toSet) ?_
    rintro x ⟨⟨hx_neg, N, hN, hxN⟩, hxR⟩
    have habs_le : |x| ≤ R := abs_le.2 hxR
    exact Set.mem_biUnion (lt_of_lt_of_le hN (hTmono (Nat.ceil_mono habs_le))) hxN
  set Rf : ℕ → ℕ := fun N ↦ Nat.findGreatest (fun R ↦ T R ≤ N) N
  have hRf_tend : Tendsto (fun N : ℕ ↦ ((Rf N : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp ?_)
    rw [tendsto_atTop]
    intro R₀
    filter_upwards [eventually_ge_atTop (T R₀)] with N hN
    exact Nat.le_findGreatest ((hTge R₀).trans hN) hN
  have hbad : ∀ N : ℕ, T 0 ≤ N →
      (((Φ N).filter (fun x : ℚ ↦ x < 0 ∧ x ∉ A)).card : ℝ) / ((Φ N).card : ℝ) ≤
        1 / ((Rf N : ℝ) + 1) := by
    intro N hN
    have hspec : T (Rf N) ≤ N := Nat.findGreatest_spec (P := fun R ↦ T R ≤ N) (Nat.zero_le N) hN
    have hlt := hT₀ (Rf N) N ((hT₀le _).trans hspec)
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div] at hlt
    have hsub : (Φ N).filter (fun x : ℚ ↦ x < 0 ∧ x ∉ A) ⊆
        (Φ N).filter (fun x : ℚ ↦ x ∈ {y : ℚ | |y| ≤ (Rf N : ℚ)}) := by
      intro x hx
      simp only [mem_filter, Set.mem_ofPred_eq, hA, not_and, not_exists] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h1 : T ⌈|x|⌉₊ ≤ N := by
        by_contra hc
        exact hx.2.2 hx.2.1 N (not_le.1 hc) hx.1
      have h2 : ⌈|x|⌉₊ ≤ Rf N := Nat.le_findGreatest ((hTge _).trans h1) h1
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub)
      (by positivity)).trans hlt.le
  have hbad0 : Tendsto
      (fun N : ℕ ↦ (((Φ N).filter (fun x : ℚ ↦ x < 0 ∧ x ∉ A)).card : ℝ) / ((Φ N).card : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hRf_tend)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (T 0)] with N hN
    exact hbad N hN
  have hsplit : ∀ N : ℕ, AddCommGroup.folnerRelDensity (Φ N) A =
      AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0} -
        (((Φ N).filter (fun x : ℚ ↦ x < 0 ∧ x ∉ A)).card : ℝ) / ((Φ N).card : ℝ) := by
    intro N
    have h := card_filter_add_card_filter_not
      (s := (Φ N).filter (fun x : ℚ ↦ x < 0)) (fun x ↦ x ∈ A)
    rw [filter_filter, filter_filter] at h
    have e : (Φ N).filter (fun x : ℚ ↦ x < 0 ∧ x ∈ A) = (Φ N).filter (· ∈ A) :=
      filter_congr fun _ _ ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hneg hx, hx⟩⟩
    rw [e] at h
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div (Φ N) A,
      AddCommGroup.folnerRelDensity_eq_card_filter_div (Φ N) {x : ℚ | x < 0}]
    have hfilt : (Φ N).filter (· ∈ ({x : ℚ | x < 0} : Set ℚ)) =
        (Φ N).filter (fun x : ℚ ↦ x < 0) := rfl
    rw [hfilt, ← h]
    push_cast
    ring
  simp_rw [hsplit]
  simpa using (lem_folner_rat_neg hΦ).sub hbad0

/-- Proposition encoding Question 5.6 of Kra, Moreira, Richter, and Robertson: whether every subset
`A ⊆ ℚ` of positive density `d_Φ(A) > 0` along some double Følner sequence `Φ` in `ℚ` contains
`B + C` and `B * C` for some infinite sets `B, C ⊆ ℚ`. -/
def Question56 : Prop :=
  ∀ A : Set ℚ,
    (∃ Φ : ℕ → Finset ℚ, IsDoubleFolnerSeqRat Φ ∧
      ∃ d : ℝ, 0 < d ∧ Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) A) atTop (𝓝 d)) →
    ∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A ∧ B * C ⊆ A

/-- Definitional unfolding of `Question56`. -/
theorem question56_def :
    Question56 = (∀ A : Set ℚ,
      (∃ Φ : ℕ → Finset ℚ, IsDoubleFolnerSeqRat Φ ∧
        ∃ d : ℝ, 0 < d ∧
          Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) A) atTop (𝓝 d)) →
      ∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A ∧ B * C ⊆ A) := by
  unfold Question56
  rfl

/-- Unconditional negative answer to Question 5.6 (`¬ Question56`). -/
theorem not_question_56 : ¬ Question56 := by
  rw [question56_def]
  intro hq
  obtain ⟨A, -, hAdens, hAno⟩ := thm_q56 isDoubleFolnerSeqRat_ratDoubleFolnerSeq
  exact hAno (hq A ⟨ratDoubleFolnerSeq, isDoubleFolnerSeqRat_ratDoubleFolnerSeq,
    1 / 2, by norm_num, hAdens⟩)

/-! ### Contextual facts on `ℚ_{< 0}` (`rem_q56easy`) -/

/-- Restricted product set `{b₁ * b₂ : b₁ ∈ B, b₂ ∈ C, b₁ ≠ b₂}` of two subsets of a multiplicative
type. -/
def restrictedMul {α : Type*} [Mul α] (B C : Set α) : Set α :=
  {x : α | ∃ b₁ ∈ B, ∃ b₂ ∈ C, b₁ ≠ b₂ ∧ b₁ * b₂ = x}

/-- Definitional unfolding of `restrictedMul`. -/
theorem restrictedMul_def {α : Type*} [Mul α] (B C : Set α) :
    restrictedMul B C = {x : α | ∃ b₁ ∈ B, ∃ b₂ ∈ C, b₁ ≠ b₂ ∧ b₁ * b₂ = x} := by
  unfold restrictedMul
  rfl

/-- Membership characterization for `restrictedMul`. -/
@[simp, grind =]
lemma mem_restrictedMul_iff {α : Type*} [Mul α] {B C : Set α} {x : α} :
    x ∈ restrictedMul B C ↔ ∃ b₁ ∈ B, ∃ b₂ ∈ C, b₁ ≠ b₂ ∧ b₁ * b₂ = x := by
  unfold restrictedMul
  rfl

/-- The set `ℚ_{< 0}` itself contains `B + C` and `B * C` for the explicit infinite sets
`B = {-(n : ℚ) : n ≥ 2}` and `C = {1 / (m : ℚ) : m ≥ 1}`, showing that deleting the density-zero
set `Z` in `thm_q56` is essential. -/
theorem rem_q56easy_ii :
    let B : Set ℚ := (fun n : ℕ ↦ -(n : ℚ)) '' Set.Ici 2
    let C : Set ℚ := (fun m : ℕ ↦ 1 / (m : ℚ)) '' Set.Ici 1
    B.Infinite ∧ C.Infinite ∧ B + C ⊆ {x : ℚ | x < 0} ∧ B * C ⊆ {x : ℚ | x < 0} := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Set.Ici_infinite 2).image ?_
    intro a _ b _ hab
    exact Nat.cast_injective (neg_injective hab)
  · refine (Set.Ici_infinite 1).image ?_
    intro a _ b _ hab
    dsimp only at hab
    rw [one_div, one_div, inv_inj] at hab
    exact Nat.cast_injective hab
  · rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hn hm ⊢
    have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hinv : 1 / (m : ℚ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
    linarith
  · rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hn hm ⊢
    have hn_pos : (0 : ℚ) < (n : ℚ) := by
      have hn2 : 2 ≤ n := hn
      exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      have hm1 : 1 ≤ m := hm
      exact_mod_cast (by omega : 0 < m)
    have hneg_n : -(n : ℚ) < 0 := neg_lt_zero.2 hn_pos
    exact mul_neg_of_neg_of_pos hneg_n (one_div_pos.2 hm_pos)

/-- The `B = C` variant of Question 5.6 fails on `ℚ_{< 0}` even for restricted products: every
infinite set `B ⊆ ℚ` contains two distinct nonzero elements of the same sign, so `restrictedMul B B`
always contains a strictly positive (hence nonnegative) rational and is never contained in
`ℚ_{< 0}`, whereas `d_Φ(ℚ_{< 0}) = 1 / 2` along every double Følner sequence `Φ`. -/
theorem rem_q56easy_iii {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0}) atTop (𝓝 (1 / 2)) ∧
      AddCommGroup.folnerUpperDensity Φ {x : ℚ | x < 0} = 1 / 2 ∧
      ∀ B : Set ℚ, B.Infinite →
        (∃ y ∈ restrictedMul B B, 0 < y) ∧ ¬ restrictedMul B B ⊆ {x : ℚ | x < 0} := by
  refine ⟨lem_folner_rat_neg hΦ,
    AddCommGroup.folnerUpperDensity_eq_of_tendsto (lem_folner_rat_neg hΦ), fun B hB ↦ ?_⟩
  have hB0 : (B \ {0}).Infinite := hB.sdiff (Set.finite_singleton 0)
  have hcov : B \ {0} ⊆ {b ∈ B | 0 < b} ∪ {b ∈ B | b < 0} := by
    intro b ⟨hb, hb0⟩
    rcases lt_or_gt_of_ne hb0 with hlt | hgt
    · exact Or.inr ⟨hb, hlt⟩
    · exact Or.inl ⟨hb, hgt⟩
  have hinf_sign : {b ∈ B | 0 < b}.Infinite ∨ {b ∈ B | b < 0}.Infinite := by
    by_contra hcon
    push Not at hcon
    exact hB0 ((hcon.1.union hcon.2).subset hcov)
  have hex_pos : ∃ y ∈ restrictedMul B B, 0 < y := by
    rcases hinf_sign with hpos_inf | hneg_inf
    · obtain ⟨b₁, hb₁⟩ := hpos_inf.nonempty
      obtain ⟨b₂, hb₂, hne⟩ := (hpos_inf.sdiff (Set.finite_singleton b₁)).nonempty
      exact ⟨b₁ * b₂, ⟨b₁, hb₁.1, b₂, hb₂.1, Ne.symm hne, rfl⟩, mul_pos hb₁.2 hb₂.2⟩
    · obtain ⟨b₁, hb₁⟩ := hneg_inf.nonempty
      obtain ⟨b₂, hb₂, hne⟩ := (hneg_inf.sdiff (Set.finite_singleton b₁)).nonempty
      exact ⟨b₁ * b₂, ⟨b₁, hb₁.1, b₂, hb₂.1, Ne.symm hne, rfl⟩, mul_pos_of_neg_of_neg hb₁.2 hb₂.2⟩
  refine ⟨hex_pos, fun hsub ↦ ?_⟩
  obtain ⟨y, hy, hy_pos⟩ := hex_pos
  exact not_lt.2 hy_pos.le (hsub hy)

/-- Combined statement of the contextual constructions and obstructions on `ℚ_{< 0}`:
(ii) `ℚ_{< 0}` contains `B + C` and `B * C` for infinite `B, C ⊆ ℚ`, while (iii) for every infinite
`B ⊆ ℚ`, `restrictedMul B B` is not contained in `ℚ_{< 0}` even though `d_Φ(ℚ_{< 0}) = 1 / 2`. -/
theorem rem_q56easy {Φ : ℕ → Finset ℚ} (hΦ : IsDoubleFolnerSeqRat Φ) :
    (∃ B C : Set ℚ, B.Infinite ∧ C.Infinite ∧
      B + C ⊆ {x : ℚ | x < 0} ∧ B * C ⊆ {x : ℚ | x < 0}) ∧
    (Tendsto (fun N : ℕ ↦ AddCommGroup.folnerRelDensity (Φ N) {x : ℚ | x < 0}) atTop (𝓝 (1 / 2)) ∧
      ∀ B : Set ℚ, B.Infinite → ¬ restrictedMul B B ⊆ {x : ℚ | x < 0}) := by
  obtain ⟨hB, hC, hsum, hprod⟩ := rem_q56easy_ii
  obtain ⟨hdens, -, hno⟩ := rem_q56easy_iii hΦ
  exact ⟨⟨_, _, hB, hC, hsum, hprod⟩, ⟨hdens, fun B hBinf ↦ (hno B hBinf).2⟩⟩

end Papers.arxiv_2610_39637
