module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_11523.OptimalSymmetric

import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimized Count Mean Sketch (OCMS): Hash Family and Mixture Equivalence (`arXiv:2603.11523v2`)

Formalization of the affine prime-modulo hash family and conditional mixture equivalence of
Optimized Count Mean Sketch (Section 5.2 and Appendix D) from Mingen Pan, *"Strict Optimality of
Frequency and Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`):

- `OCMSHash`, `ocmsRawHash`, `ocmsBucketHash`, `ocmsRawHash_unique_for_distinct_pairs`
  (`lem:uniform_pairwise_distinctness`), exact bucket collision counts and probability.
- `ocmsPerturb`, `ocmsHighBucketPerturb`, `ocmsLowBucketPerturb`, `ocmsHighWeight`,
  `ocmsHighWeight_eq_mod_div_iff`, `ocmsPerturb_eq_mixture` (repaired `thm:cms_equivalance`).

## Source correspondence
- `usenix.tex` lines 674–705 and 1269–1294 (`arXiv:2603.11523v2`).

## Formalization Notes
- In `thm:cms_equivalance` (`usenix.tex:697-698`), the conditional mixture weight is
  `ocmsHighWeight`, which equals $(d' \bmod B) / B$ iff $B \mid d'$ or $\varepsilon = 0$.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Convexity

namespace Papers.arxiv_2603_11523

section OCMSHashFamily

/-- Affine hash parameters $(a, b) \in (\mathbb{Z}/d'\mathbb{Z})^\times \times
\mathbb{Z}/d'\mathbb{Z}$ for OCMS. -/
abbrev OCMSHash (dp : ℕ) : Type := {a : ZMod dp // a ≠ 0} × ZMod dp

/-- Number of affine hashes in `OCMSHash dp` for prime $d'$ equals $d'(d' - 1)$. -/
lemma card_ocmsHash (dp : ℕ) [Fact (Nat.Prime dp)] :
    Fintype.card (OCMSHash dp) = dp * (dp - 1) := by
  rw [Fintype.card_prod, Fintype.card_subtype_compl, ZMod.card,
    Fintype.card_subtype_eq (0 : ZMod dp), mul_comm]

/-- Raw affine hash $h'(x) = a x + b \pmod{d'}$ on $\mathbb{Z}/d'\mathbb{Z}$. -/
def ocmsRawHash {dp : ℕ} (h : OCMSHash dp) (x : ZMod dp) : ZMod dp := h.1.1 * x + h.2

/-- Pointwise evaluation of `ocmsRawHash`. -/
@[simp, grind =] lemma ocmsRawHash_apply {dp : ℕ} (h : OCMSHash dp) (x : ZMod dp) :
    ocmsRawHash h x = h.1.1 * x + h.2 := by rfl

/-- Bucket hash $h(x) = ((a x + b) \bmod d') \bmod B \in \mathrm{Fin}\,B$ for $B \ge 1$. -/
def ocmsBucketHash {dp B : ℕ} (hB : 0 < B) (h : OCMSHash dp) (x : Fin dp) : Fin B :=
  ⟨(ocmsRawHash h (x.1 : ZMod dp)).val % B, Nat.mod_lt _ hB⟩

/-- Pointwise evaluation of `ocmsBucketHash`. -/
@[simp, grind =] lemma ocmsBucketHash_apply {dp B : ℕ} (hB : 0 < B) (h : OCMSHash dp)
    (x : Fin dp) :
    ocmsBucketHash hB h x = ⟨(ocmsRawHash h (x.1 : ZMod dp)).val % B, Nat.mod_lt _ hB⟩ := by rfl

/-- Each raw affine hash `ocmsRawHash h` is a bijection on $\mathbb{Z}/d'\mathbb{Z}$. -/
lemma ocmsRawHash_bijective {dp : ℕ} [Fact (Nat.Prime dp)] (h : OCMSHash dp) :
    Function.Bijective (ocmsRawHash h) :=
  ⟨fun _ _ hx ↦ mul_left_cancel₀ h.1.2 (add_right_cancel hx), fun y ↦ ⟨h.1.1⁻¹ * (y - h.2), by
    rw [ocmsRawHash_apply, ← mul_assoc, mul_inv_cancel₀ h.1.2, one_mul, sub_add_cancel]⟩⟩

/-- Lemma (`lem:uniform_pairwise_distinctness`): for prime $d'$, distinct $x_1 \ne x_2$ and
distinct $y_1 \ne y_2$ in $\mathbb{Z}/d'\mathbb{Z}$ determine a unique $h \in \mathrm{OCMSHash}$. -/
theorem ocmsRawHash_unique_for_distinct_pairs {dp : ℕ} [Fact (Nat.Prime dp)]
    {x₁ x₂ y₁ y₂ : ZMod dp} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃! h : OCMSHash dp, ocmsRawHash h x₁ = y₁ ∧ ocmsRawHash h x₂ = y₂ := by
  have hxs : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  let a : ZMod dp := (y₁ - y₂) * (x₁ - x₂)⁻¹; let b : ZMod dp := y₁ - a * x₁
  refine ⟨(⟨a, mul_ne_zero (sub_ne_zero.mpr hy) (inv_ne_zero hxs)⟩, b), ⟨by simp [b], ?_⟩,
    fun h' ⟨h1, h2⟩ ↦ ?_⟩
  · simp only [ocmsRawHash_apply, b, a]
    rw [show (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁) =
      y₁ - (y₁ - y₂) * ((x₁ - x₂)⁻¹ * (x₁ - x₂)) by ring, inv_mul_cancel₀ hxs, mul_one]; ring
  · simp only [ocmsRawHash_apply] at h1 h2
    have ha : h'.1.1 = a := by
      have hd : h'.1.1 * (x₁ - x₂) = y₁ - y₂ := by linear_combination h1 - h2
      dsimp only [a]; rw [← hd, mul_assoc, mul_inv_cancel₀ hxs, mul_one]
    exact Prod.ext (Subtype.ext ha) (by dsimp only [b]; rw [← ha]; linear_combination h1)

private lemma card_fin_lt {n B : ℕ} (hn : n ≤ B) :
    (Finset.univ.filter fun z : Fin B ↦ z.1 < n).card = n :=
  (Fintype.card_subtype _).symm.trans ((Fintype.card_congr ⟨fun z ↦ ⟨z.1.1, z.2⟩,
    fun j ↦ ⟨⟨j.1, j.2.trans_le hn⟩, j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin n))

private lemma card_fin_ge {n B : ℕ} (hn : n ≤ B) :
    (Finset.univ.filter fun z : Fin B ↦ n ≤ z.1).card = B - n := by
  have h := Finset.card_filter_add_card_filter_not (fun z : Fin B ↦ z.1 < n) (s := Finset.univ)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin, card_fin_lt hn] at h; omega

private lemma card_zmod_bucket {dp B : ℕ} [NeZero dp] (hB : 0 < B) (z : Fin B) :
    (Finset.univ.filter fun y : ZMod dp ↦ y.val % B = z.1).card =
      if z.1 < dp % B then dp / B + 1 else dp / B := by
  let k := if z.1 < dp % B then dp / B + 1 else dp / B
  have hdp_eq : B * (dp / B) + dp % B = dp := Nat.div_add_mod dp B
  have hmod_lt := Nat.mod_lt dp hB
  have hlt : ∀ j < k, j * B + z.1 < dp := fun j hj ↦ by
    have hzB := z.2; by_cases hz : z.1 < dp % B <;> simp only [k, hz, ↓reduceIte] at hj
    · have := Nat.mul_le_mul_right B (Nat.lt_succ_iff.mp hj); rw [mul_comm B] at hdp_eq; omega
    · have h1 := Nat.mul_le_mul_right B (by omega : j + 1 ≤ dp / B)
      rw [Nat.add_mul, one_mul] at h1; rw [mul_comm B] at hdp_eq; omega
  refine (Finset.card_nbij' (fun y ↦ y.val / B) (fun j ↦ ((j * B + z.1 : ℕ) : ZMod dp))
      (fun y hy ↦ ?_) (fun j hj ↦ ?_) (fun y hy ↦ ?_) (fun j hj ↦ ?_)).trans (Finset.card_range k)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy_lt := ZMod.val_lt y; have hy_eq := Nat.div_add_mod y.val B; rw [hy] at hy_eq
    rw [Finset.mem_coe, Finset.mem_range]
    by_cases hz : z.1 < dp % B <;> simp only [k, hz, ↓reduceIte]
    · by_contra h; push Not at h
      have h1 := Nat.mul_le_mul_left B h; rw [Nat.mul_add, mul_one] at h1; omega
    · exact Nat.lt_of_mul_lt_mul_left (by nlinarith : B * (y.val / B) < B * (dp / B))
  · have hjlt := hlt j (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_cast_of_lt hjlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.2]
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    dsimp; rw [← hy, Nat.div_add_mod', ZMod.natCast_zmod_val]
  · have hjlt := hlt j (Finset.mem_range.mp (Finset.mem_coe.mp hj)); dsimp
    rw [ZMod.val_cast_of_lt hjlt, add_comm, Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt z.2, zero_add]

/-- Exact per-bucket collision count for distinct $x_1 \ne x_2$. -/
theorem card_ocmsHash_bucket_eq_pair {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    {x₁ x₂ : Fin dp} (hxx : x₁ ≠ x₂) (z : Fin B) :
    (Finset.univ.filter fun h : OCMSHash dp ↦
        ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card =
      (if z.1 < dp % B then dp / B + 1 else dp / B) *
        ((if z.1 < dp % B then dp / B + 1 else dp / B) - 1) := by
  have hxz : (x₁.1 : ZMod dp) ≠ (x₂.1 : ZMod dp) := fun h ↦ hxx (Fin.ext (by
    rw [← ZMod.val_cast_of_lt x₁.2, ← ZMod.val_cast_of_lt x₂.2, h]))
  let S : Finset (ZMod dp) := Finset.univ.filter fun y : ZMod dp ↦ y.val % B = z.1
  have hbij : (Finset.univ.filter fun h : OCMSHash dp ↦
      ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card = S.offDiag.card := by
    refine Finset.card_nbij (fun h ↦ (ocmsRawHash h (x₁.1 : ZMod dp),
      ocmsRawHash h (x₂.1 : ZMod dp))) (fun h hh ↦ ?_) (fun h₁ _ h₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag, S] at hh ⊢
      exact ⟨congrArg Fin.val hh.1, congrArg Fin.val hh.2, (ocmsRawHash_bijective h).1.ne hxz⟩
    · obtain ⟨_, _, hu⟩ :=
        ocmsRawHash_unique_for_distinct_pairs hxz ((ocmsRawHash_bijective h₁).1.ne hxz)
      exact (hu h₁ ⟨rfl, rfl⟩).trans
        (hu h₂ ⟨(Prod.ext_iff.mp heq).1.symm, (Prod.ext_iff.mp heq).2.symm⟩).symm
    · simp only [Finset.mem_coe, Finset.mem_offDiag, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨h, ⟨hh1, hh2⟩, _⟩ := ocmsRawHash_unique_for_distinct_pairs hxz hp.2.2
      exact ⟨h, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.ext (by dsimp [ocmsBucketHash]; rw [hh1, hp.1]),
        Fin.ext (by dsimp [ocmsBucketHash]; rw [hh2, hp.2.1])⟩), Prod.ext hh1 hh2⟩
  rw [hbij, Finset.offDiag_card, card_zmod_bucket hB z, Nat.mul_sub_left_distrib, mul_one]

/-- Exact collision count into high-capacity buckets $z < d' \bmod B$. -/
theorem card_ocmsHash_high_collision {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    {x₁ x₂ : Fin dp} (hxx : x₁ ≠ x₂) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin B ↦ z.1 < dp % B), (Finset.univ.filter fun
      h : OCMSHash dp ↦ ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card =
      (dp % B) * (dp / B + 1) * (dp / B) := by
  rw [Finset.sum_congr rfl fun z hz ↦ by
      rw [card_ocmsHash_bucket_eq_pair hB hxx z,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hz).2 h, Nat.add_sub_cancel],
    Finset.sum_const, card_fin_lt (Nat.mod_lt dp hB).le, smul_eq_mul, mul_assoc]

/-- Exact collision count into low-capacity buckets $z \ge d' \bmod B$. -/
theorem card_ocmsHash_low_collision {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    {x₁ x₂ : Fin dp} (hxx : x₁ ≠ x₂) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin B ↦ dp % B ≤ z.1), (Finset.univ.filter fun
      h : OCMSHash dp ↦ ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card =
      (B - dp % B) * (dp / B) * (dp / B - 1) := by
  rw [Finset.sum_congr rfl fun z hz ↦ by
      rw [card_ocmsHash_bucket_eq_pair hB hxx z,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (Finset.mem_filter.mp hz).2)],
    Finset.sum_const, card_fin_ge (Nat.mod_lt dp hB).le, smul_eq_mul, mul_assoc]

/-- Exact collision probability $\mathbb{P}_{h \sim \mathcal{H}}[h(x_1) = h(x_2)]$. -/
theorem ocmsCollisionProb_eq {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    {x₁ x₂ : Fin dp} (hxx : x₁ ≠ x₂) :
    ((Finset.univ.filter fun h : OCMSHash dp ↦
          ocmsBucketHash hB h x₁ = ocmsBucketHash hB h x₂).card : ℝ) /
        (Fintype.card (OCMSHash dp) : ℝ) =
      (((dp % B : ℕ) * (dp / B + 1) * (dp / B) +
          (B - dp % B) * (dp / B) * (dp / B - 1) : ℕ) : ℝ) / ((dp * (dp - 1) : ℕ) : ℝ) := by
  have hpart : (Finset.univ.filter fun h : OCMSHash dp ↦
      ocmsBucketHash hB h x₁ = ocmsBucketHash hB h x₂).card = ∑ z : Fin B,
      (Finset.univ.filter fun h : OCMSHash dp ↦
        ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin B)))
      (f := fun h ↦ ocmsBucketHash hB h x₁) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ ↦ congrArg Finset.card (Finset.ext fun h ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨heq, h1⟩ ↦ ⟨h1, h1 ▸ heq.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩⟩
  have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin B))
    (fun z : Fin B ↦ z.1 < dp % B) (fun z : Fin B ↦ (Finset.univ.filter fun h : OCMSHash dp ↦
      ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card)
  simp only [not_lt] at hsp
  rw [hpart, ← hsp, card_ocmsHash_high_collision hB hxx, card_ocmsHash_low_collision hB hxx,
    card_ocmsHash]

end OCMSHashFamily

section OCMSMixture

/-- Base probability $p_0 = 1 / (d'(d' - 1)(e^\varepsilon + B - 1))$ of OCMS. -/
noncomputable def ocmsBaseProb (dp B : ℕ) (ε : ℝ) : ℝ :=
  1 / ((dp : ℝ) * ((dp : ℝ) - 1) * (Real.exp ε + (B : ℝ) - 1))

/-- Base probability $p_1$ of high-capacity sub-configuration $S^{(1)}$. -/
noncomputable def ocmsHighBaseProb (dp B : ℕ) (ε : ℝ) : ℝ :=
  1 / (((dp % B : ℕ) : ℝ) * ((dp : ℝ) - 1) * (((dp / B + 1 : ℕ) : ℝ) * (Real.exp ε - 1) + dp))

/-- Base probability $p_2$ of low-capacity sub-configuration $S^{(2)}$. -/
noncomputable def ocmsLowBaseProb (dp B : ℕ) (ε : ℝ) : ℝ :=
  1 / (((B - dp % B : ℕ) : ℝ) * ((dp : ℝ) - 1) * (((dp / B : ℕ) : ℝ) * (Real.exp ε - 1) + dp))

/-- Exact conditional mixture weight $w_1$ for $S^{(1)}$ in `thm:cms_equivalance`. -/
noncomputable def ocmsHighWeight (dp B : ℕ) (ε : ℝ) : ℝ :=
  ((dp % B : ℕ) : ℝ) * (((dp / B + 1 : ℕ) : ℝ) * (Real.exp ε - 1) + (dp : ℝ)) /
    ((dp : ℝ) * (Real.exp ε + (B : ℝ) - 1))

/-- Unfolding formula for `ocmsHighWeight`. -/
lemma ocmsHighWeight_def (dp B : ℕ) (ε : ℝ) : ocmsHighWeight dp B ε =
    ((dp % B : ℕ) : ℝ) * (((dp / B + 1 : ℕ) : ℝ) * (Real.exp ε - 1) + (dp : ℝ)) /
      ((dp : ℝ) * (Real.exp ε + (B : ℝ) - 1)) := by rfl

/-- Real cast of Euclidean division identity `B * (dp / B) + dp % B = dp`. -/
lemma ocms_div_add_mod_cast (dp B : ℕ) :
    (B : ℝ) * ((dp / B : ℕ) : ℝ) + ((dp % B : ℕ) : ℝ) = (dp : ℝ) := by
  exact_mod_cast Nat.div_add_mod dp B

private lemma ocms_pos_facts {dp B : ℕ} {ε : ℝ} (hdp : 1 ≤ dp) (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    (0 : ℝ) < dp ∧ (0 : ℝ) < B ∧ 1 ≤ Real.exp ε ∧ 0 < Real.exp ε + (B : ℝ) - 1 ∧
      0 < ((dp / B : ℕ) : ℝ) * (Real.exp ε - 1) + (dp : ℝ) ∧
      0 < ((dp / B + 1 : ℕ) : ℝ) * (Real.exp ε - 1) + (dp : ℝ) := by
  have hdp0 : (0 : ℝ) < dp := by positivity
  have hB0 : (0 : ℝ) < B := by positivity
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp := Real.one_le_exp hε
  exact ⟨hdp0, hB0, hexp, by linarith,
    by nlinarith [show (0 : ℝ) ≤ ((dp / B : ℕ) : ℝ) by positivity],
    by nlinarith [show (0 : ℝ) ≤ ((dp / B + 1 : ℕ) : ℝ) by positivity]⟩

/-- Exact identity for $1 - w_1$ in terms of low-capacity parameters. -/
lemma one_sub_ocmsHighWeight {dp B : ℕ} {ε : ℝ} (hdp : 1 ≤ dp) (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    1 - ocmsHighWeight dp B ε =
      ((B - dp % B : ℕ) : ℝ) * (((dp / B : ℕ) : ℝ) * (Real.exp ε - 1) + (dp : ℝ)) /
        ((dp : ℝ) * (Real.exp ε + (B : ℝ) - 1)) := by
  obtain ⟨hdp0, _, _, hden1, _, _⟩ := ocms_pos_facts hdp hB hε
  rw [ocmsHighWeight_def, one_sub_div (mul_pos hdp0 hden1).ne']; congr 1; push_cast
  rw [← ocms_div_add_mod_cast dp B, Nat.cast_sub (Nat.mod_lt dp hB).le]; ring

/-- Conditional mixture weight $w_1$ lies in $[0, 1]$. -/
lemma ocmsHighWeight_nonneg_and_le_one {dp B : ℕ} {ε : ℝ} (hdp : 1 ≤ dp) (hB : 1 ≤ B)
    (hε : 0 ≤ ε) : 0 ≤ ocmsHighWeight dp B ε ∧ ocmsHighWeight dp B ε ≤ 1 := by
  obtain ⟨_, _, _, hden1, hlo, hhi⟩ := ocms_pos_facts hdp hB hε
  have hw0 : 0 ≤ ocmsHighWeight dp B ε := by rw [ocmsHighWeight_def]; positivity
  have hw1 : 0 ≤ 1 - ocmsHighWeight dp B ε := by rw [one_sub_ocmsHighWeight hdp hB hε]; positivity
  exact ⟨hw0, by linarith⟩

/-- Exact discrepancy: $w_1 = (d' \bmod B) / B$ iff $B \mid d'$ or $\varepsilon = 0$. -/
theorem ocmsHighWeight_eq_mod_div_iff {dp B : ℕ} {ε : ℝ} (hdp : 1 ≤ dp) (hB : 1 ≤ B)
    (hε : 0 ≤ ε) :
    ocmsHighWeight dp B ε = ((dp % B : ℕ) : ℝ) / (B : ℝ) ↔ dp % B = 0 ∨ ε = 0 := by
  obtain ⟨hdp0, hB0, _, hden1, _, _⟩ := ocms_pos_facts hdp hB hε
  have hdiff : ocmsHighWeight dp B ε - ((dp % B : ℕ) : ℝ) / (B : ℝ) =
      (((dp % B : ℕ) : ℝ) * ((B - dp % B : ℕ) : ℝ) * (Real.exp ε - 1)) /
        ((B : ℝ) * (dp : ℝ) * (Real.exp ε + (B : ℝ) - 1)) := by
    rw [ocmsHighWeight_def, Nat.cast_sub (Nat.mod_lt dp hB).le]
    field_simp [hB0.ne', hdp0.ne', hden1.ne']; push_cast; rw [← ocms_div_add_mod_cast dp B]; ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
  have hsub_pos : (0 : ℝ) < ((B - dp % B : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mod_lt dp hB)
  simp [mul_ne_zero (mul_ne_zero hB0.ne' hdp0.ne') hden1.ne', hsub_pos.ne', sub_eq_zero,
    Real.exp_eq_one_iff]

private lemma ocmsHighWeight_mul_highBaseProb {dp B : ℕ} {ε : ℝ} (hdp : 2 ≤ dp) (hB : 1 ≤ B)
    (hε : 0 ≤ ε) (hr : 0 < dp % B) :
    ocmsHighWeight dp B ε * ocmsHighBaseProb dp B ε = ocmsBaseProb dp B ε := by
  obtain ⟨hdp0, _, _, hden1, _, hhi⟩ := ocms_pos_facts (by omega) hB hε
  have hr0 : (0 : ℝ) < ((dp % B : ℕ) : ℝ) := by exact_mod_cast hr
  have hdp1 : (0 : ℝ) < (dp : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ dp by exact_mod_cast hdp]
  dsimp only [ocmsHighBaseProb, ocmsBaseProb]; rw [ocmsHighWeight_def]
  field_simp [hr0.ne', hdp1.ne', hdp0.ne', hhi.ne', hden1.ne']

private lemma one_sub_ocmsHighWeight_mul_lowBaseProb {dp B : ℕ} {ε : ℝ} (hdp : 2 ≤ dp) (hB : 1 ≤ B)
    (hε : 0 ≤ ε) :
    (1 - ocmsHighWeight dp B ε) * ocmsLowBaseProb dp B ε = ocmsBaseProb dp B ε := by
  obtain ⟨hdp0, _, _, hden1, hlo, _⟩ := ocms_pos_facts (by omega) hB hε
  have hs0 : (0 : ℝ) < ((B - dp % B : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mod_lt dp hB)
  have hdp1 : (0 : ℝ) < (dp : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ dp by exact_mod_cast hdp]
  dsimp only [ocmsLowBaseProb, ocmsBaseProb]; rw [one_sub_ocmsHighWeight (by omega) hB hε]
  field_simp [hs0.ne', hdp1.ne', hdp0.ne', hlo.ne', hden1.ne']

/-- Canonical equivalence between `OCMSHash dp × Fin k` and `Fin (dp * (dp - 1) * k)`. -/
noncomputable def ocmsPairEquiv (dp k : ℕ) [Fact (Nat.Prime dp)] :
    OCMSHash dp × Fin k ≃ Fin (dp * (dp - 1) * k) :=
  (Equiv.prodCongr (Fintype.equivFinOfCardEq (card_ocmsHash dp)) (Equiv.refl (Fin k))).trans
    finProdFinEquiv

/-- Bucket-splitting equivalence `Fin (dp % B) ⊕ Fin (B - dp % B) ≃ Fin B`. -/
def ocmsBucketSplitEquiv (dp B : ℕ) (hB : 0 < B) :
    Fin (dp % B) ⊕ Fin (B - dp % B) ≃ Fin B where
  toFun | Sum.inl z₁ => ⟨z₁.1, z₁.2.trans (Nat.mod_lt dp hB)⟩
        | Sum.inr z₂ => ⟨dp % B + z₂.1, by have := Nat.mod_lt dp hB; omega⟩
  invFun z := if hz : z.1 < dp % B then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1 - dp % B, by have := z.2; omega⟩
  left_inv x := by
    rcases x with z₁ | z₂; · simp [z₁.2]
    · simp [show ¬(dp % B + z₂.1 < dp % B) by omega]
  right_inv z := by
    by_cases hz : z.1 < dp % B; · simp [hz]
    · simp only [hz, ↓reduceDIte]; exact Fin.ext (Nat.add_sub_cancel' (not_lt.mp hz))

/-- Row embedding from $S^{(1)}$ into full OCMS rows. -/
noncomputable def ocmsHighRowEmbed (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B)
    (o₁ : Fin (dp * (dp - 1) * (dp % B))) : Fin (dp * (dp - 1) * B) :=
  let p := (ocmsPairEquiv dp (dp % B)).symm o₁
  ocmsPairEquiv dp B (p.1, ocmsBucketSplitEquiv dp B hB (Sum.inl p.2))

/-- Row embedding from $S^{(2)}$ into full OCMS rows. -/
noncomputable def ocmsLowRowEmbed (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B)
    (o₂ : Fin (dp * (dp - 1) * (B - dp % B))) : Fin (dp * (dp - 1) * B) :=
  let p := (ocmsPairEquiv dp (B - dp % B)).symm o₂
  ocmsPairEquiv dp B (p.1, ocmsBucketSplitEquiv dp B hB (Sum.inr p.2))

/-- Bucket index of `ocmsHighRowEmbed` after `ocmsPairEquiv.symm`. -/
@[simp] lemma ocmsPairEquiv_symm_highRowEmbed {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (h : OCMSHash dp) (z₁ : Fin (dp % B)) :
    ((ocmsPairEquiv dp B).symm
      (ocmsHighRowEmbed dp B hB (ocmsPairEquiv dp (dp % B) (h, z₁)))).2.1 = z₁.1 := by
  simp [ocmsHighRowEmbed, ocmsBucketSplitEquiv]

/-- Bucket index of `ocmsLowRowEmbed` after `ocmsPairEquiv.symm`. -/
@[simp] lemma ocmsPairEquiv_symm_lowRowEmbed {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (h : OCMSHash dp) (z₂ : Fin (B - dp % B)) :
    ((ocmsPairEquiv dp B).symm
      (ocmsLowRowEmbed dp B hB (ocmsPairEquiv dp (B - dp % B) (h, z₂)))).2.1 = dp % B + z₂.1 := by
  simp [ocmsLowRowEmbed, ocmsBucketSplitEquiv]

/-- Sum over all OCMS rows splits into sums over high-capacity and low-capacity rows. -/
lemma sum_ocmsRow_split {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (f : Fin (dp * (dp - 1) * B) → ℝ) : ∑ o, f o =
      (∑ o₁, f (ocmsHighRowEmbed dp B hB o₁)) + ∑ o₂, f (ocmsLowRowEmbed dp B hB o₂) := by
  let e := ((Equiv.sumCongr (ocmsPairEquiv dp (dp % B)).symm
      (ocmsPairEquiv dp (B - dp % B)).symm).trans
    (Equiv.prodSumDistrib (OCMSHash dp) (Fin (dp % B)) (Fin (B - dp % B))).symm).trans
    ((Equiv.prodCongr (Equiv.refl (OCMSHash dp)) (ocmsBucketSplitEquiv dp B hB)).trans
      (ocmsPairEquiv dp B))
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl

/-- Binary support matrix $S_{(h, z), x} = \mathbf{1}[h(x) = z]$ of OCMS. -/
noncomputable def ocmsSupportMat (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) :
    Matrix (Fin (dp * (dp - 1) * B)) (Fin dp) ℝ :=
  Matrix.of fun o x ↦
    let p := (ocmsPairEquiv dp B).symm o; if ocmsBucketHash hB p.1 x = p.2 then 1 else 0

private lemma ocmsSupportMat_pair {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B) (h : OCMSHash dp)
    (z : Fin B) (x : Fin dp) : ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, z)) x =
      if ocmsBucketHash hB h x = z then 1 else 0 := by simp [ocmsSupportMat]

private lemma ocmsSupportMat_pair_mul {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (h : OCMSHash dp) (z : Fin B) (x₁ x₂ : Fin dp) :
    ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, z)) x₁ *
      ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, z)) x₂ =
      if ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z then (1 : ℝ) else 0 := by
  simp only [ocmsSupportMat_pair]; split_ifs <;> simp_all

/-- Perturbation matrix $P \in \mathbb{R}^{(d'(d'-1)B) \times d'}$ of OCMS. -/
noncomputable def ocmsPerturb (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) (ε : ℝ) :
    Matrix (Fin (dp * (dp - 1) * B)) (Fin dp) ℝ :=
  Matrix.diagonal (fun _ ↦ ocmsBaseProb dp B ε) *
    ((Real.exp ε - 1) • ocmsSupportMat dp B hB + allOnesMat (dp * (dp - 1) * B) dp)

/-- Support matrix $S^{(1)}$ restricted to high-capacity buckets $z < d' \bmod B$. -/
noncomputable def ocmsHighBucketSupportMat (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) :
    Matrix (Fin (dp * (dp - 1) * (dp % B))) (Fin dp) ℝ :=
  Matrix.of fun o₁ x ↦ ocmsSupportMat dp B hB (ocmsHighRowEmbed dp B hB o₁) x

/-- Pointwise evaluation of `ocmsHighBucketSupportMat`. -/
@[simp] lemma ocmsSupportMat_highRowEmbed {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (o₁ : Fin (dp * (dp - 1) * (dp % B))) (x : Fin dp) :
    ocmsSupportMat dp B hB (ocmsHighRowEmbed dp B hB o₁) x =
      ocmsHighBucketSupportMat dp B hB o₁ x := by simp [ocmsHighBucketSupportMat]

/-- Perturbation matrix $P^{(1)}$ of high-capacity sub-configuration $S^{(1)}$. -/
noncomputable def ocmsHighBucketPerturb (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) (ε : ℝ) :
    Matrix (Fin (dp * (dp - 1) * (dp % B))) (Fin dp) ℝ :=
  Matrix.diagonal (fun _ ↦ ocmsHighBaseProb dp B ε) *
    ((Real.exp ε - 1) • ocmsHighBucketSupportMat dp B hB + allOnesMat (dp * (dp - 1) * (dp % B)) dp)

/-- Support matrix $S^{(2)}$ restricted to low-capacity buckets $z \ge d' \bmod B$. -/
noncomputable def ocmsLowBucketSupportMat (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) :
    Matrix (Fin (dp * (dp - 1) * (B - dp % B))) (Fin dp) ℝ :=
  Matrix.of fun o₂ x ↦ ocmsSupportMat dp B hB (ocmsLowRowEmbed dp B hB o₂) x

/-- Pointwise evaluation of `ocmsLowBucketSupportMat`. -/
@[simp] lemma ocmsSupportMat_lowRowEmbed {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (o₂ : Fin (dp * (dp - 1) * (B - dp % B))) (x : Fin dp) :
    ocmsSupportMat dp B hB (ocmsLowRowEmbed dp B hB o₂) x =
      ocmsLowBucketSupportMat dp B hB o₂ x := by simp [ocmsLowBucketSupportMat]

/-- Perturbation matrix $P^{(2)}$ of low-capacity sub-configuration $S^{(2)}$. -/
noncomputable def ocmsLowBucketPerturb (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) (ε : ℝ) :
    Matrix (Fin (dp * (dp - 1) * (B - dp % B))) (Fin dp) ℝ :=
  Matrix.diagonal (fun _ ↦ ocmsLowBaseProb dp B ε) *
    ((Real.exp ε - 1) • ocmsLowBucketSupportMat dp B hB +
      allOnesMat (dp * (dp - 1) * (B - dp % B)) dp)

private lemma ocmsSupportMat_binary {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (o : Fin (dp * (dp - 1) * B)) (x : Fin dp) :
    ocmsSupportMat dp B hB o x = 0 ∨ ocmsSupportMat dp B hB o x = 1 := by
  dsimp only [ocmsSupportMat, Matrix.of_apply]; split_ifs <;> simp

private lemma ocmsSupportMat_col_sum {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B) (x : Fin dp) :
    ∑ o : Fin (dp * (dp - 1) * B), ocmsSupportMat dp B hB o x = (dp : ℝ) * ((dp : ℝ) - 1) := by
  rw [← Fintype.sum_equiv (ocmsPairEquiv dp B) _
      (fun o ↦ ocmsSupportMat dp B hB o x) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hrow : ∀ h : OCMSHash dp,
      ∑ z : Fin B, ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, z)) x = 1 := fun h ↦ by
    simp [ocmsSupportMat_pair]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, card_ocmsHash, nsmul_eq_mul, mul_one]
  push_cast [Nat.cast_sub (Fact.out : Nat.Prime dp).one_le]; ring

private lemma support_prod_eq_of_const_sums {m dp : ℕ} (S : Matrix (Fin m) (Fin dp) ℝ) (p ε : ℝ)
    (hbin : ∀ o x, S o x = 0 ∨ S o x = 1) (C₁ C₂ : ℝ)
    (hcol : ∀ x, ∑ o, S o x = C₁) (hinner : ∀ {x₁ x₂}, x₁ ≠ x₂ → ∑ o, S o x₁ * S o x₂ = C₂)
    (pStar qStar : ℝ) (hp : p * Real.exp ε * C₁ = pStar)
    (hq : p * ((Real.exp ε - 1) * C₂ + C₁) = qStar) :
    let P := Matrix.diagonal (fun _ ↦ p) * ((Real.exp ε - 1) • S + allOnesMat m dp)
    Sᵀ * P = (pStar - qStar) • 1 + qStar • allOnesMat dp dp := by
  intro P; ext x₁ x₂
  have hent : ∀ o, P o x₂ = p * ((Real.exp ε - 1) * S o x₂ + 1) := fun o ↦ by
    dsimp only [P]; rw [Matrix.diagonal_mul]; simp
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, allOnesMat_apply, smul_eq_mul, hent]
  by_cases hx : x₁ = x₂
  · subst hx; have hsq : ∀ o, S o x₁ * (p * ((Real.exp ε - 1) * S o x₁ + 1)) =
        p * Real.exp ε * S o x₁ := fun o ↦ by
      rcases hbin o x₁ with h0 | h1 <;> [simp [h0]; (rw [h1]; ring)]
    simp_rw [hsq, ← Finset.mul_sum, hcol x₁, hp]; simp only [↓reduceIte, mul_one]; ring
  · have hsum : ∑ o, S o x₁ * (p * ((Real.exp ε - 1) * S o x₂ + 1)) =
        p * ((Real.exp ε - 1) * ∑ o, S o x₁ * S o x₂ + ∑ o, S o x₁) := by
      calc ∑ o, S o x₁ * (p * ((Real.exp ε - 1) * S o x₂ + 1))
          = p * ∑ o, ((Real.exp ε - 1) * (S o x₁ * S o x₂) + S o x₁) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, hinner hx, hcol x₁, hq]; simp [hx]

private lemma ocmsSlice_support_sums {dp B s : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B)
    (g : Fin s → Fin B) (c : ℕ)
    (hc : ∀ i, (if (g i).1 < dp % B then dp / B + 1 else dp / B) = c)
    (S : Matrix (Fin (dp * (dp - 1) * s)) (Fin dp) ℝ)
    (hS : ∀ h i x, S (ocmsPairEquiv dp s (h, i)) x =
      ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, g i)) x) :
    (∀ o, ∑ x : Fin dp, S o x = (c : ℝ)) ∧
      (∀ x, ∑ o, S o x = (s : ℝ) * ((dp : ℝ) - 1) * (c : ℝ)) ∧
      (∀ {x₁ x₂ : Fin dp}, x₁ ≠ x₂ → ∑ o, S o x₁ * S o x₂ = (s : ℝ) * (c : ℝ) * ((c : ℝ) - 1)) := by
  have hc1 : ∀ i, (if (g i).1 < dp % B then ((dp / B + 1 : ℕ) : ℝ) else ((dp / B : ℕ) : ℝ)) = c :=
    fun i ↦ by have h := hc i; split_ifs at h ⊢ <;> exact_mod_cast h
  have hcol_b : ∀ x z, ∑ h : OCMSHash dp, ocmsSupportMat dp B hB (ocmsPairEquiv dp B (h, z)) x =
      ((dp : ℝ) - 1) * (if z.1 < dp % B then ((dp / B + 1 : ℕ) : ℝ) else ((dp / B : ℕ) : ℝ)) := by
    intro x z
    have hbij : (Finset.univ.filter fun h : OCMSHash dp ↦ ocmsBucketHash hB h x = z).card =
        ((Finset.univ : Finset {a : ZMod dp // a ≠ 0}) ×ˢ
          Finset.univ.filter fun y : ZMod dp ↦ y.val % B = z.1).card :=
      Finset.card_nbij' (fun h ↦ (h.1, ocmsRawHash h (x.1 : ZMod dp)))
        (fun p ↦ (p.1, p.2 - p.1.1 * (x.1 : ZMod dp)))
        (fun _ hh ↦ by simpa using congrArg Fin.val (Finset.mem_filter.mp hh).2)
        (fun _ hp ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          simpa [ocmsBucketHash_apply, ocmsRawHash_apply] using
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2).2)⟩))
        (fun _ _ ↦ by ext <;> simp [ocmsRawHash_apply])
        (fun _ _ ↦ by ext <;> simp [ocmsRawHash_apply])
    simp_rw [ocmsSupportMat_pair, Finset.sum_boole, hbij, Finset.card_product, Finset.card_univ,
      Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq (0 : ZMod dp),
      card_zmod_bucket hB z]
    push_cast [Nat.cast_sub (Fact.out : Nat.Prime dp).one_le]; split_ifs <;> ring
  refine ⟨fun o ↦ ?_, fun x ↦ ?_, fun {x₁ x₂} hxx ↦ ?_⟩
  · obtain ⟨⟨h, i⟩, rfl⟩ := (ocmsPairEquiv dp s).surjective o
    simp_rw [hS, ocmsSupportMat_pair, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun x : Fin dp ↦ ocmsBucketHash hB h x = g i).card =
        (Finset.univ.filter fun y : ZMod dp ↦ y.val % B = (g i).1).card :=
      Finset.card_nbij' (fun x ↦ ocmsRawHash h (x.1 : ZMod dp))
        (fun y ↦ ⟨(h.1.1⁻¹ * (y - h.2)).val, ZMod.val_lt _⟩)
        (fun _ hx ↦ by simpa using congrArg Fin.val (Finset.mem_filter.mp hx).2)
        (fun _ hy ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          dsimp only [ocmsBucketHash]; rw [ZMod.natCast_zmod_val, ocmsRawHash_apply, ← mul_assoc,
            mul_inv_cancel₀ h.1.2, one_mul, sub_add_cancel]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)⟩))
        (fun x _ ↦ Fin.ext (by dsimp; rw [ocmsRawHash_apply, add_sub_cancel_right, ← mul_assoc,
          inv_mul_cancel₀ h.1.2, one_mul, ZMod.val_cast_of_lt x.2]))
        (fun _ _ ↦ by dsimp; rw [ocmsRawHash_apply, ZMod.natCast_zmod_val, ← mul_assoc,
          mul_inv_cancel₀ h.1.2, one_mul, sub_add_cancel])
    rw [hcard, card_zmod_bucket hB (g i), ← hc i]
  · rw [← Fintype.sum_equiv (ocmsPairEquiv dp s) _ (fun o ↦ S o x) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hS, hcol_b x, hc1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  · rw [← Fintype.sum_equiv (ocmsPairEquiv dp s) _ (fun o ↦ S o x₁ * S o x₂) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hc2 : ∀ i, ((Finset.univ.filter fun h : OCMSHash dp ↦
        ocmsBucketHash hB h x₁ = g i ∧ ocmsBucketHash hB h x₂ = g i).card : ℝ) =
        (c : ℝ) * ((c : ℝ) - 1) := fun i ↦ by
      rw [card_ocmsHash_bucket_eq_pair hB hxx (g i)]
      have h := hc i; split_ifs at h ⊢ <;> [subst h; subst h] <;>
        [simp; (rcases Nat.eq_zero_or_pos (dp / B) with h0 | hpos <;>
          [simp [h0]; simp [Nat.cast_sub hpos]])]
    simp_rw [hS, ocmsSupportMat_pair_mul, Finset.sum_boole, hc2, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring

private noncomputable def ocmsSlice_osc {dp s c : ℕ} [Fact (Nat.Prime dp)] (hs : 0 < s)
    {ε p : ℝ} (hε : 0 ≤ ε)
    (hp : p = 1 / ((s : ℝ) * ((dp : ℝ) - 1) * ((c : ℝ) * (Real.exp ε - 1) + (dp : ℝ))))
    {S P : Matrix (Fin (dp * (dp - 1) * s)) (Fin dp) ℝ} (hbin : ∀ o x, S o x = 0 ∨ S o x = 1)
    (hrow : ∀ o, ∑ x, S o x = (c : ℝ)) (hcol : ∀ x, ∑ o, S o x = (s : ℝ) * ((dp : ℝ) - 1) * (c : ℝ))
    (hinner : ∀ {x₁ x₂ : Fin dp}, x₁ ≠ x₂ →
      ∑ o, S o x₁ * S o x₂ = (s : ℝ) * (c : ℝ) * ((c : ℝ) - 1))
    (hP : P = Matrix.diagonal (fun _ ↦ p) *
      ((Real.exp ε - 1) • S + allOnesMat (dp * (dp - 1) * s) dp)) :
    OSCMechanism P ε c (oscSelfProb dp ε (c : ℝ)) (oscCrossProb dp ε (c : ℝ)) :=
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hdp1 : (0 : ℝ) < (dp : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ dp by exact_mod_cast (Fact.out : Nat.Prime dp).two_le]
  have hden : 0 < (c : ℝ) * (Real.exp ε - 1) + (dp : ℝ) := by
    nlinarith [Real.one_le_exp hε, show (0 : ℝ) ≤ (c : ℝ) by positivity]
  { toExtremal :=
      { baseProb := fun _ ↦ p, supportMat := S,
        baseProb_nonneg := fun _ ↦ by rw [hp]; positivity,
        supportMat_binary := hbin, matrix_eq := hP },
    toSymmetric :=
      { supportMat := S, supportMat_binary := hbin,
        support_prod_eq := by
          rw [hP]; refine support_prod_eq_of_const_sums S p ε hbin _ _ hcol hinner _ _ ?_ ?_
          · rw [hp, oscSelfProb_def]; field_simp [hs0.ne', hdp1.ne', hden.ne']
          · rw [hp, oscCrossProb_def]; field_simp [hs0.ne', hdp1.ne', hden.ne'] },
    supportMat_eq := rfl,
    const_support := fun o ↦ by rw [ExtremalMechanism.supportSize_def]; exact hrow o }

private lemma ocms_extremal_markov {m dp : ℕ} {P S : Matrix (Fin m) (Fin dp) ℝ} (p : ℝ)
    {ε C : ℝ} (hε : 0 ≤ ε) (E : ExtremalMechanism P ε) (hEp : E.baseProb = fun _ ↦ p)
    (hES : E.supportMat = S) (hcol : ∀ x, ∑ o, S o x = C)
    (hsum1 : p * ((Real.exp ε - 1) * C + (m : ℝ)) = 1) :
    IsDiscreteMarkovKernel (kernelOfMatrix P) :=
  (isLDPMechanism_def _ _).mp (E.isLDPMechanism (fun x ↦ by
    have hent : ∀ o, P o x = p * ((Real.exp ε - 1) * S o x + 1) := fun o ↦ by
      rw [E.entry_eq o x, hES, hEp]
    simp_rw [hent, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcol x,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hsum1]) hε) |>.1

/-- Full OCMS perturbation matrix `ocmsPerturb` is an extremal mechanism. -/
noncomputable def ocmsPerturb_extremal {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) : ExtremalMechanism (ocmsPerturb dp B hB ε) ε where
  baseProb _ := ocmsBaseProb dp B ε
  supportMat := ocmsSupportMat dp B hB
  baseProb_nonneg _ := by
    have hdp : (2 : ℝ) ≤ dp := by exact_mod_cast (Fact.out : Nat.Prime dp).two_le
    obtain ⟨_, _, _, hden, _, _⟩ := ocms_pos_facts (by omega) hB hε
    dsimp only [ocmsBaseProb]
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hden.le)
  supportMat_binary := ocmsSupportMat_binary hB
  matrix_eq := rfl

/-- Full OCMS perturbation matrix is a symmetric configuration. -/
noncomputable def ocmsPerturb_symmetric {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) (ε : ℝ) :
    SymmetricMechanism (ocmsPerturb dp B hB ε) (Real.exp ε / (Real.exp ε + (B : ℝ) - 1))
      (ocmsBaseProb dp B ε * ((Real.exp ε - 1) *
        ((((dp % B : ℕ) * (dp / B + 1) * (dp / B) +
          (B - dp % B) * (dp / B) * (dp / B - 1) : ℕ) : ℝ)) + (dp : ℝ) * ((dp : ℝ) - 1))) where
  supportMat := ocmsSupportMat dp B hB
  supportMat_binary := ocmsSupportMat_binary hB
  support_prod_eq := by
    have hdp_ge : (2 : ℝ) ≤ dp := by exact_mod_cast (Fact.out : Nat.Prime dp).two_le
    have hdp0 : (0 : ℝ) < dp := by positivity
    have hdp1 : (0 : ℝ) < (dp : ℝ) - 1 := by linarith
    refine support_prod_eq_of_const_sums _ _ _ (ocmsSupportMat_binary hB) _ _
      (ocmsSupportMat_col_sum hB) (fun {x₁ x₂} hxx ↦ ?_) _ _ ?_ rfl
    · rw [← Fintype.sum_equiv (ocmsPairEquiv dp B) _
          (fun o ↦ ocmsSupportMat dp B hB o x₁ * ocmsSupportMat dp B hB o x₂) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [ocmsSupportMat_pair_mul, Finset.sum_boole]
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin B))
        (fun z : Fin B ↦ z.1 < dp % B) (fun z : Fin B ↦ (Finset.univ.filter fun h : OCMSHash dp ↦
          ocmsBucketHash hB h x₁ = z ∧ ocmsBucketHash hB h x₂ = z).card)
      simp only [not_lt] at hsp
      rw [← Nat.cast_sum, ← hsp, card_ocmsHash_high_collision hB hxx,
        card_ocmsHash_low_collision hB hxx]
    · dsimp only [ocmsBaseProb]; field_simp [hdp0.ne', hdp1.ne']

/-- Full OCMS perturbation matrix defines a valid discrete Markov kernel. -/
lemma ocmsPerturb_isDiscreteMarkovKernel {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) : IsDiscreteMarkovKernel (kernelOfMatrix (ocmsPerturb dp B hB ε)) := by
  have hdp_ge : (2 : ℝ) ≤ dp := by exact_mod_cast (Fact.out : Nat.Prime dp).two_le
  obtain ⟨hdp0, _, _, hden, _, _⟩ := ocms_pos_facts (by omega) hB hε
  refine ocms_extremal_markov (ocmsBaseProb dp B ε) hε (ocmsPerturb_extremal hB hε) rfl rfl
    (ocmsSupportMat_col_sum hB) ?_
  dsimp only [ocmsBaseProb]; push_cast [Nat.cast_sub (Fact.out : Nat.Prime dp).one_le]
  field_simp [hdp0.ne', (show (dp : ℝ) - 1 ≠ 0 by linarith), hden.ne']; ring

/-- Full OCMS perturbation matrix is $\varepsilon$-pure LDP. -/
lemma ocmsPerturb_isLDPMechanism {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) : IsLDPMechanism (kernelOfMatrix (ocmsPerturb dp B hB ε)) ε :=
  (ocmsPerturb_extremal hB hε).isLDPMechanism (fun x ↦ by
    simpa using (ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB hε).sum_eq_one x) hε

private lemma ocmsSlice_markov {dp s c : ℕ} [Fact (Nat.Prime dp)] (hs : 0 < s) {ε p : ℝ}
    (hε : 0 ≤ ε) (hp : p = 1 / ((s : ℝ) * ((dp : ℝ) - 1) * ((c : ℝ) * (Real.exp ε - 1) + dp)))
    {S P : Matrix (Fin (dp * (dp - 1) * s)) (Fin dp) ℝ} (E : ExtremalMechanism P ε)
    (hEp : E.baseProb = fun _ ↦ p) (hES : E.supportMat = S)
    (hcol : ∀ x, ∑ o, S o x = (s : ℝ) * ((dp : ℝ) - 1) * (c : ℝ)) :
    IsDiscreteMarkovKernel (kernelOfMatrix P) := by
  have hdp_ge : (2 : ℝ) ≤ dp := by exact_mod_cast (Fact.out : Nat.Prime dp).two_le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hden : 0 < (c : ℝ) * (Real.exp ε - 1) + dp := by
    nlinarith [Real.one_le_exp hε, show (0 : ℝ) ≤ (c : ℝ) by positivity]
  refine ocms_extremal_markov p hε E hEp hES hcol ?_
  rw [hp]; push_cast [Nat.cast_sub (Fact.out : Nat.Prime dp).one_le]
  field_simp [hs0.ne', (show (dp : ℝ) - 1 ≠ 0 by linarith), hden.ne']

private lemma ocmsHighBucket_sums {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B) :
    (∀ o, ∑ x : Fin dp, ocmsHighBucketSupportMat dp B hB o x = ((dp / B + 1 : ℕ) : ℝ)) ∧
      (∀ x, ∑ o, ocmsHighBucketSupportMat dp B hB o x =
        ((dp % B : ℕ) : ℝ) * ((dp : ℝ) - 1) * ((dp / B + 1 : ℕ) : ℝ)) ∧
      (∀ {x₁ x₂ : Fin dp}, x₁ ≠ x₂ → ∑ o, ocmsHighBucketSupportMat dp B hB o x₁ *
        ocmsHighBucketSupportMat dp B hB o x₂ =
        ((dp % B : ℕ) : ℝ) * ((dp / B + 1 : ℕ) : ℝ) * (((dp / B + 1 : ℕ) : ℝ) - 1)) :=
  ocmsSlice_support_sums hB (fun z₁ : Fin (dp % B) ↦ ⟨z₁.1, z₁.2.trans (Nat.mod_lt dp hB)⟩)
    (dp / B + 1) (fun z₁ ↦ by simp [z₁.2]) (ocmsHighBucketSupportMat dp B hB)
    (fun h z₁ x ↦ by simp [ocmsHighBucketSupportMat, ocmsHighRowEmbed, ocmsBucketSplitEquiv])

private lemma ocmsLowBucket_sums {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 0 < B) :
    (∀ o, ∑ x : Fin dp, ocmsLowBucketSupportMat dp B hB o x = ((dp / B : ℕ) : ℝ)) ∧
      (∀ x, ∑ o, ocmsLowBucketSupportMat dp B hB o x =
        ((B - dp % B : ℕ) : ℝ) * ((dp : ℝ) - 1) * ((dp / B : ℕ) : ℝ)) ∧
      (∀ {x₁ x₂ : Fin dp}, x₁ ≠ x₂ → ∑ o, ocmsLowBucketSupportMat dp B hB o x₁ *
        ocmsLowBucketSupportMat dp B hB o x₂ =
        ((B - dp % B : ℕ) : ℝ) * ((dp / B : ℕ) : ℝ) * (((dp / B : ℕ) : ℝ) - 1)) :=
  ocmsSlice_support_sums hB
    (fun z₂ : Fin (B - dp % B) ↦ ⟨dp % B + z₂.1, by have := Nat.mod_lt dp hB; omega⟩)
    (dp / B) (fun z₂ ↦ by simp [show ¬(dp % B + z₂.1 < dp % B) by omega])
    (ocmsLowBucketSupportMat dp B hB)
    (fun h z₂ x ↦ by simp [ocmsLowBucketSupportMat, ocmsLowRowEmbed, ocmsBucketSplitEquiv])

/-- High-capacity sub-configuration $S^{(1)}$ is an $\varepsilon$-LDP `OSCMechanism` with
support size $k_1 = \lfloor d'/B \rfloor + 1$ when $d' \bmod B > 0$. -/
noncomputable def ocmsHighBucket_oscMechanism {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) (hr : 0 < dp % B) :
    OSCMechanism (ocmsHighBucketPerturb dp B hB ε) ε (dp / B + 1)
      (oscSelfProb dp ε ((dp / B + 1 : ℕ) : ℝ))
      (oscCrossProb dp ε ((dp / B + 1 : ℕ) : ℝ)) :=
  let s := ocmsHighBucket_sums (dp := dp) hB
  ocmsSlice_osc hr hε rfl (fun _ x ↦ ocmsSupportMat_binary hB _ x) s.1 s.2.1 s.2.2 rfl

/-- Underlying support matrix of `ocmsHighBucket_oscMechanism` equals `ocmsHighBucketSupportMat`.
-/
@[simp] lemma ocmsHighBucket_oscMechanism_supportMat {dp B : ℕ} [Fact (Nat.Prime dp)]
    (hB : 1 ≤ B) {ε : ℝ} (hε : 0 ≤ ε) (hr : 0 < dp % B) :
    (ocmsHighBucket_oscMechanism hB hε hr).toSymmetric.supportMat =
      ocmsHighBucketSupportMat dp B hB := by
  dsimp only [ocmsHighBucket_oscMechanism, ocmsSlice_osc]; rfl

/-- High-capacity sub-configuration defines a valid discrete Markov kernel. -/
lemma ocmsHighBucket_isDiscreteMarkovKernel {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) (hr : 0 < dp % B) :
    IsDiscreteMarkovKernel (kernelOfMatrix (ocmsHighBucketPerturb dp B hB ε)) :=
  ocmsSlice_markov hr hε rfl (ocmsHighBucket_oscMechanism (dp := dp) hB hε hr).toExtremal rfl rfl
    (ocmsHighBucket_sums (dp := dp) hB).2.1

/-- High-capacity sub-configuration is $\varepsilon$-pure LDP. -/
lemma ocmsHighBucket_isLDPMechanism {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) (hr : 0 < dp % B) :
    IsLDPMechanism (kernelOfMatrix (ocmsHighBucketPerturb dp B hB ε)) ε :=
  (ocmsHighBucket_oscMechanism (dp := dp) hB hε hr).toExtremal.isLDPMechanism (fun x ↦ by
    simpa using (ocmsHighBucket_isDiscreteMarkovKernel (dp := dp) hB hε hr).sum_eq_one x) hε

/-- Low-capacity sub-configuration $S^{(2)}$ is an $\varepsilon$-LDP `OSCMechanism` with
support size $k_2 = \lfloor d'/B \rfloor$. -/
noncomputable def ocmsLowBucket_oscMechanism {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) :
    OSCMechanism (ocmsLowBucketPerturb dp B hB ε) ε (dp / B)
      (oscSelfProb dp ε ((dp / B : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B : ℕ) : ℝ)) :=
  let s := ocmsLowBucket_sums (dp := dp) hB
  ocmsSlice_osc (Nat.sub_pos_of_lt (Nat.mod_lt dp hB)) hε rfl
    (fun _ x ↦ ocmsSupportMat_binary hB _ x) s.1 s.2.1 s.2.2 rfl

/-- Underlying support matrix of `ocmsLowBucket_oscMechanism` equals `ocmsLowBucketSupportMat`. -/
@[simp] lemma ocmsLowBucket_oscMechanism_supportMat {dp B : ℕ} [Fact (Nat.Prime dp)]
    (hB : 1 ≤ B) {ε : ℝ} (hε : 0 ≤ ε) :
    (ocmsLowBucket_oscMechanism hB hε).toSymmetric.supportMat =
      ocmsLowBucketSupportMat dp B hB := by
  dsimp only [ocmsLowBucket_oscMechanism, ocmsSlice_osc]; rfl

/-- Low-capacity sub-configuration defines a valid discrete Markov kernel. -/
lemma ocmsLowBucket_isDiscreteMarkovKernel {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsDiscreteMarkovKernel (kernelOfMatrix (ocmsLowBucketPerturb dp B hB ε)) :=
  ocmsSlice_markov (Nat.sub_pos_of_lt (Nat.mod_lt dp hB)) hε rfl
    (ocmsLowBucket_oscMechanism (dp := dp) hB hε).toExtremal rfl rfl
    (ocmsLowBucket_sums (dp := dp) hB).2.1

/-- Low-capacity sub-configuration is $\varepsilon$-pure LDP. -/
lemma ocmsLowBucket_isLDPMechanism {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) : IsLDPMechanism (kernelOfMatrix (ocmsLowBucketPerturb dp B hB ε)) ε :=
  (ocmsLowBucket_oscMechanism (dp := dp) hB hε).toExtremal.isLDPMechanism (fun x ↦ by
    simpa using (ocmsLowBucket_isDiscreteMarkovKernel (dp := dp) hB hε).sum_eq_one x) hε

/-- Exact rowwise mixture equality for `ocmsPerturb` on high-capacity and low-capacity rows. -/
lemma ocmsPerturb_row_mixture {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (dp % B = 0 ∨ ∀ o₁ x, ocmsPerturb dp B hB ε (ocmsHighRowEmbed dp B hB o₁) x =
        ocmsHighWeight dp B ε * ocmsHighBucketPerturb dp B hB ε o₁ x) ∧
      (∀ o₂ x, ocmsPerturb dp B hB ε (ocmsLowRowEmbed dp B hB o₂) x =
        (1 - ocmsHighWeight dp B ε) * ocmsLowBucketPerturb dp B hB ε o₂ x) := by
  have hdp2 : 2 ≤ dp := (Fact.out : Nat.Prime dp).two_le
  refine ⟨?_, fun o₂ x ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (dp % B) with h0 | hr
    · exact Or.inl h0
    · refine Or.inr fun o₁ x ↦ ?_
      dsimp only [ocmsPerturb, ocmsHighBucketPerturb]; rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMat_apply, smul_eq_mul, ← mul_assoc,
        ocmsHighWeight_mul_highBaseProb hdp2 hB hε hr]; rfl
  · dsimp only [ocmsPerturb, ocmsLowBucketPerturb]; rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMat_apply, smul_eq_mul, ← mul_assoc,
      one_sub_ocmsHighWeight_mul_lowBaseProb hdp2 hB hε]; rfl

/-- Theorem (`thm:cms_equivalance`, with exact conditional weight `ocmsHighWeight`): the output
distribution of OCMS is the exact conditional mixture of $S^{(1)}$ ($k_1 = \lfloor d'/B \rfloor
+ 1$) with weight $w_1$ and $S^{(2)}$ ($k_2 = \lfloor d'/B \rfloor$) with weight $1 - w_1$. -/
theorem ocmsPerturb_eq_mixture {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) (hr : 0 < dp % B) (x : Fin dp) (g : Fin (dp * (dp - 1) * B) → ℝ) :
    let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB hε
    let hM₁ := ocmsHighBucket_isDiscreteMarkovKernel (dp := dp) hB hε hr
    let hM₂ := ocmsLowBucket_isDiscreteMarkovKernel (dp := dp) hB hε
    ∫ o, g o ∂(hM.toMeasure x) =
      ocmsHighWeight dp B ε * (∫ o₁, g (ocmsHighRowEmbed dp B hB o₁) ∂(hM₁.toMeasure x)) +
        (1 - ocmsHighWeight dp B ε) *
          (∫ o₂, g (ocmsLowRowEmbed dp B hB o₂) ∂(hM₂.toMeasure x)) := by
  intro hM hM₁ hM₂
  have h1 := ((ocmsPerturb_row_mixture (dp := dp) hB hε).1.resolve_left hr.ne')
  have h2 := (ocmsPerturb_row_mixture (dp := dp) hB hε).2
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp_rw [IsDiscreteMarkovKernel.measureReal_toMeasure_singleton, kernelOfMatrix_apply,
    smul_eq_mul]
  rw [sum_ocmsRow_split hB]
  simp_rw [fun o₁ ↦ h1 o₁ x, fun o₂ ↦ h2 o₂ x, mul_assoc, ← Finset.mul_sum]

/-- When $B \mid d'$, `ocmsHighWeight` vanishes and `ocmsPerturb` is `OSC(d' / B)`. -/
noncomputable def ocmsPerturb_oscMechanism_of_dvd {dp B : ℕ} [Fact (Nat.Prime dp)]
    (hB : 1 ≤ B) {ε : ℝ} (hε : 0 ≤ ε) (hdvd : dp % B = 0) :
    OSCMechanism (ocmsPerturb dp B hB ε) ε (dp / B)
      (oscSelfProb dp ε ((dp / B : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B : ℕ) : ℝ)) :=
  let s := ocmsSlice_support_sums hB id (dp / B) (fun _ ↦ by simp [hdvd])
    (ocmsSupportMat dp B hB) (fun _ _ _ ↦ rfl)
  have hq : (dp : ℝ) = (B : ℝ) * ((dp / B : ℕ) : ℝ) := by
    have h := ocms_div_add_mod_cast dp B; rw [hdvd, Nat.cast_zero, add_zero] at h; exact h.symm
  ocmsSlice_osc hB hε (by dsimp only [ocmsBaseProb]; congr 1; rw [hq]; ring)
    (ocmsSupportMat_binary hB) s.1 s.2.1 s.2.2 rfl

end OCMSMixture

end Papers.arxiv_2603_11523
