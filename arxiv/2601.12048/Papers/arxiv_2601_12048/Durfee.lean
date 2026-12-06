module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooneh Afsharijoo, Pedro D. González
   Pérez, Hussein Mourtada, "Partition identities associated with $A_r$-Surface singularities",
   arXiv:2601.12048, https://arxiv.org/abs/2601.12048. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12048.Gordon
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Successive Durfee Decomposition and Fixed-Length Generating Series

This module establishes the generating series of rectangle-bounded and length-bounded integer
partitions (`qBinom_partition_genFun`, `P_le_genFun`), defines the antitone-chain multi-sum series
`durfeeChainSum`, and proves bijectively via successive horizontal Durfee rectangles and Durfee
squares that the fixed-length generating series of $\mathcal{D}_{r,i}(n)$ equals `durfeeChainSum`
(`d_fixed_length_genFun`), yielding Equation (`\ref{D}`) (`eq_D_durfee_genFun`).

## Main declarations

* `invQPochSeries`, `qBinom_partition_genFun`, `P_le_genFun`, `P_le_series_eq`.
* `antitoneSumFinset`, `durfeeChainInvPoch`, `durfeeChainSum`, `d_fixed_length_genFun`,
  `X_m_series_eq_durfeeChainSum`.
* `hasSum_D_durfee_genFun`, `eq_D_durfee_genFun`.

## Source correspondence

- `Afsharijoo_Gonzalez_Mourtada_Pune_v3.tex` (`arXiv:2601.12048`):
  - Section 3: generating series $P_{\le k}$ of non-empty
    length-bounded partitions (`P_le_series_eq`), fixed-length Durfee generating series
    (`durfeeChainSum`, `d_fixed_length_genFun`, `X_m_series_eq_durfeeChainSum`), and multi-sum
    generating series of $\mathcal{D}_{r,i}(n)$ (`hasSum_D_durfee_genFun`, `eq_D_durfee_genFun`).

## Formalization Notes

In printed Proposition `\ref{m}`, the factor $(1 - q^{\partial_{r-i}})$ is written uniformly for
$1 \le i \le r$; when $i = r$ ($r - i = 0$), Equation (`\ref{D}`) omits that factor (as there is no
$\partial_0$ index). `durfeeChainSum` separates $i < r$ and $i = r$ accordingly; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Reciprocal finite $q$-Pochhammer series and rectangle/length generating functions -/

/-- Reciprocal $(q)_k^{-1} \in R\llbracket X \rrbracket$ of `qPoch_series R k`. -/
noncomputable def invQPochSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

theorem invQPochSeries_def (R : Type*) [CommRing R] (k : ℕ) :
    invQPochSeries R k = (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := rfl

@[simp] theorem qPoch_series_mul_invQPochSeries (R : Type*) [CommRing R] (k : ℕ) :
    qPoch_series R k * invQPochSeries R k = 1 := by simp [invQPochSeries_def]

@[simp] theorem invQPochSeries_mul_qPoch_series (R : Type*) [CommRing R] (k : ℕ) :
    invQPochSeries R k * qPoch_series R k = 1 := by rw [mul_comm, qPoch_series_mul_invQPochSeries]

@[simp] theorem invQPochSeries_zero (R : Type*) [CommRing R] : invQPochSeries R 0 = 1 := by
  simpa [qPoch_series_zero] using invQPochSeries_mul_qPoch_series R 0

theorem one_sub_X_pow_mul_invQPochSeries_succ (R : Type*) [CommRing R] (k : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) * invQPochSeries R (k + 1) = invQPochSeries R k := by
  refine (Units.mul_left_inj (qPoch_unit R (k + 1))).mp ?_
  rw [coe_qPoch_unit, mul_assoc, invQPochSeries_mul_qPoch_series, mul_one, qPoch_series_succ,
    ← mul_assoc, invQPochSeries_mul_qPoch_series, one_mul]

theorem map_qPoch_series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (qPoch_series R k) = qPoch_series S k := by
  induction k with | zero => simp [qPoch_series_zero] | succ k ih => simp [qPoch_series_succ, ih]

theorem map_invQPochSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (invQPochSeries R k) = invQPochSeries S k := by
  refine (Units.mul_left_inj (qPoch_unit S k)).mp ?_
  rw [coe_qPoch_unit, invQPochSeries_mul_qPoch_series, ← map_qPoch_series φ k, ← map_mul,
    invQPochSeries_mul_qPoch_series, map_one]

theorem qBinom_X_eq_qPoch_mul_inv (R : Type*) [CommRing R] (a b : ℕ) :
    QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a =
      qPoch_series R (a + b) * invQPochSeries R a * invQPochSeries R b := by
  have hrel : QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a *
      qPoch_series R a * qPoch_series R b = qPoch_series R (a + b) := by
    have h0 := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (PowerSeries.X : R⟦X⟧)
      (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h0; exact h0
  calc QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a
      = QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a *
          (qPoch_series R a * invQPochSeries R a) * (qPoch_series R b * invQPochSeries R b) := by
          simp
    _ = qPoch_series R (a + b) * invQPochSeries R a * invQPochSeries R b := by rw [← hrel]; ring

/-- Number of partitions of `n` with at most `a` parts, each at most `b`. -/
def rectPartitionCard (a b n : ℕ) : ℕ :=
  #{p : n.Partition | p.parts.card ≤ a ∧ ∀ x ∈ p.parts, x ≤ b}

theorem rectPartitionCard_def (a b n : ℕ) :
    rectPartitionCard a b n = #{p : n.Partition | p.parts.card ≤ a ∧ ∀ x ∈ p.parts, x ≤ b} :=
  rfl

private theorem rectPartitionCard_zero_of_or {a b : ℕ} (h : a = 0 ∨ b = 0) (n : ℕ) :
    rectPartitionCard a b n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, rectPartitionCard]
    exact Finset.card_eq_one.mpr ⟨default, by ext p; simp [Subsingleton.elim p default]⟩
  · simp only [hn.ne', ↓reduceIte, rectPartitionCard, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hp; rcases Multiset.empty_or_exists_mem p.parts with h0 | ⟨x, hx⟩
    · have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    · rcases h with rfl | rfl
      · have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx⟩; omega
      · have := p.parts_pos hx; have := hp.2 x hx; omega

private theorem rectPartitionCard_succ_succ (a b n : ℕ) :
    rectPartitionCard (a + 1) (b + 1) n = rectPartitionCard (a + 1) b n +
      if b + 1 ≤ n then rectPartitionCard a (b + 1) (n - (b + 1)) else 0 := by
  have hsplit : rectPartitionCard (a + 1) (b + 1) n =
      #{p : n.Partition | (p.parts.card ≤ a + 1 ∧ ∀ x ∈ p.parts, x ≤ b + 1) ∧ b + 1 ∉ p.parts} +
      #{p : n.Partition | (p.parts.card ≤ a + 1 ∧ ∀ x ∈ p.parts, x ≤ b + 1) ∧ b + 1 ∈ p.parts} := by
    rw [rectPartitionCard, ← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h : b + 1 ∈ p.parts <;> tauto
    · rw [Finset.disjoint_filter]; exact fun _ _ h1 h2 ↦ h1.2 h2.2
  have h1 : #{p : n.Partition |
      (p.parts.card ≤ a + 1 ∧ ∀ x ∈ p.parts, x ≤ b + 1) ∧ b + 1 ∉ p.parts} =
      rectPartitionCard (a + 1) b n := by
    rw [rectPartitionCard]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hc, hle⟩, hnot⟩ ↦ ⟨hc, fun x hx ↦ by
        have := hle x hx; have : x ≠ b + 1 := fun he ↦ hnot (he ▸ hx); omega⟩,
      fun ⟨hc, hle⟩ ↦ ⟨⟨hc, fun x hx ↦ (hle x hx).trans (Nat.le_succ b)⟩,
        fun hb ↦ by have := hle (b + 1) hb; omega⟩⟩
  rw [hsplit, h1]; congr 1; split_ifs with hbn
  · rw [rectPartitionCard]; refine Finset.card_bij
      (fun p hp ↦ ⟨p.parts.erase (b + 1), fun {_} hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx),
        by have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2.2)
           rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩)
      (fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨⟨hc, hle⟩, hmem⟩
        have hcard := congrArg Multiset.card (Multiset.cons_erase hmem)
        simp only [Multiset.card_cons, Finset.mem_filter, Finset.mem_univ, true_and] at hcard ⊢
        exact ⟨by omega, fun x hx ↦ hle x (Multiset.mem_of_mem_erase hx)⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hp_eq : p₁.parts.erase (b + 1) = p₂.parts.erase (b + 1) :=
          congrArg Nat.Partition.parts heq
        ext1; rw [← Multiset.cons_erase (Finset.mem_filter.mp hp₁).2.2,
          ← Multiset.cons_erase (Finset.mem_filter.mp hp₂).2.2, hp_eq])
      (fun q hq ↦ by
        rcases (Finset.mem_filter.mp hq).2 with ⟨hc, hle⟩
        refine ⟨⟨(b + 1) ::ₘ q.parts,
          fun {_} hx ↦ (Multiset.mem_cons.mp hx).elim (fun _ ↦ by omega) q.parts_pos,
          by rw [Multiset.sum_cons, q.parts_sum]; omega⟩, ?_, by ext1; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨by simp; omega, fun x hx ↦
          (Multiset.mem_cons.mp hx).elim (fun _ ↦ by omega) (hle x)⟩, Multiset.mem_cons_self _ _⟩)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; have hle := Multiset.le_sum_of_mem hp.2; rw [p.parts_sum] at hle; omega

/-- Gaussian $q$-binomial generating function of partitions fitting in an $a \times b$ rectangle. -/
theorem qBinom_partition_genFun_qBinom (R : Type*) [Semiring R] (a b : ℕ) :
    PowerSeries.mk (fun n ↦ (rectPartitionCard a b n : R)) =
      QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b) a := by
  induction s : a + b using Nat.strong_induction_on generalizing a b with | _ s ih =>
  subst s; cases a with
  | zero =>
    rw [QAnalogue.qBinom_zero_right]; ext n
    rw [PowerSeries.coeff_mk, rectPartitionCard_zero_of_or (Or.inl rfl), PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ a => cases b with
    | zero =>
      rw [Nat.add_zero, QAnalogue.qBinom_self]; ext n
      rw [PowerSeries.coeff_mk, rectPartitionCard_zero_of_or (Or.inr rfl), PowerSeries.coeff_one]
      split_ifs <;> simp
    | succ b =>
      rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, QAnalogue.qBinom_succ_succ',
        show a + 1 + b - a = b + 1 by omega, ← ih (a + 1 + b) (by omega) (a + 1) b rfl,
        show a + 1 + b = a + (b + 1) by omega, ← ih (a + (b + 1)) (by omega) a (b + 1) rfl]
      ext n; rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
        rectPartitionCard_succ_succ, Nat.cast_add]; congr 1; split_ifs <;> simp

/-- Generating series of partitions fitting inside an $a \times b$ rectangle in $(q)_n$ form. -/
theorem qBinom_partition_genFun (R : Type*) [CommRing R] (a b : ℕ) :
    PowerSeries.mk (fun n ↦ (#{p : n.Partition | p.parts.card ≤ a ∧ ∀ x ∈ p.parts, x ≤ b} : R)) =
      qPoch_series R (a + b) *
        (((qPoch_unit R a)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * (((qPoch_unit R b)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  simpa [rectPartitionCard, invQPochSeries_def] using
    (qBinom_partition_genFun_qBinom R a b).trans (qBinom_X_eq_qPoch_mul_inv R a b)

private theorem X_pow_dvd_qPoch_mul_invQPoch_sub_one {R : Type*} [CommRing R] {M B : ℕ}
    (hMB : M ≤ B) :
    (PowerSeries.X : R⟦X⟧) ^ (M + 1) ∣ qPoch_series R B * invQPochSeries R M - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMB; clear hMB
  have h := QAnalogue.qPochhammer_add (PowerSeries.X : R⟦X⟧) PowerSeries.X M d
  rw [← pow_succ'] at h; change qPoch_series R (M + d) = qPoch_series R M * _ at h
  rw [h, mul_right_comm, qPoch_series_mul_invQPochSeries, one_mul]; clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [QAnalogue.qPochhammer_succ_right]
    set P := QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ (M + 1)) PowerSeries.X d
    rw [show P * (1 - (PowerSeries.X : R⟦X⟧) ^ (M + 1) * PowerSeries.X ^ d) - 1 =
      (P - 1) - (PowerSeries.X : R⟦X⟧) ^ (M + 1) * (P * PowerSeries.X ^ d) by ring]
    exact dvd_sub ih (dvd_mul_right _ _)

private theorem coeff_eq_of_X_pow_dvd_sub_local {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g :=
  sub_eq_zero.mp (map_sub (PowerSeries.coeff n) f g ▸
    PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n))

/-- Generating series of partitions of length at most `k`:
$\sum_{n \ge 0} |\{p \vdash n \mid \ell(p) \le k\}| X^n = (q)_k^{-1}$. -/
theorem P_le_genFun (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (#{p : n.Partition | p.parts.card ≤ k} : R)) =
      (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_mk]
  have hcard : #{p : n.Partition | p.parts.card ≤ k} = rectPartitionCard k n n := by
    rw [rectPartitionCard]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
    exact fun _ x hx ↦ (Multiset.le_sum_of_mem hx).trans_eq p.parts_sum
  have hqb := congrArg (PowerSeries.coeff n) (qBinom_partition_genFun R k n)
  rw [PowerSeries.coeff_mk] at hqb; rw [hcard]; change (rectPartitionCard k n n : R) = _ at hqb
  rw [hqb]; refine coeff_eq_of_X_pow_dvd_sub_local ?_
  change (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
    qPoch_series R (k + n) * invQPochSeries R k * invQPochSeries R n - invQPochSeries R k
  rw [show qPoch_series R (k + n) * invQPochSeries R k * invQPochSeries R n - invQPochSeries R k =
    (qPoch_series R (k + n) * invQPochSeries R n - 1) * invQPochSeries R k by ring]
  exact dvd_mul_of_dvd_left (X_pow_dvd_qPoch_mul_invQPoch_sub_one (Nat.le_add_left n k)) _

/-- Generating series of non-empty partitions of length at most `k`:
$\sum_{n \ge 1} |\{p \vdash n \mid \ell(p) \le k\}| X^n = (q)_k^{-1} - 1$. -/
theorem P_le_series_eq (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk
        (fun n ↦ if n = 0 then (0 : R) else (#{p : n.Partition | p.parts.card ≤ k} : R)) =
      P_le_series R k := by
  change _ = (((qPoch_unit R k)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - 1
  rw [← P_le_genFun]; ext n
  rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.card_eq_one.mpr ⟨default, by ext p; simp [Subsingleton.elim p default]⟩]; simp
  · simp [hn.ne']

/-! ### 2. Antitone chain sums `durfeeChainSum` -/

/-- Finite set of antitone tuples $\partial : \mathrm{Fin}\, l \to \mathbb{N}$ summing to `S`. -/
def antitoneSumFinset (l S : ℕ) : Finset (Fin l → ℕ) :=
  ((Finset.univ : Finset (Fin l → Fin (S + 1))).map
    ⟨fun f j ↦ (f j).1, fun _ _ h ↦ funext fun j ↦ Fin.ext (congr_fun h j)⟩).filter
    fun d ↦ Antitone d ∧ ∑ j : Fin l, d j = S

@[simp] theorem mem_antitoneSumFinset {l S : ℕ} {d : Fin l → ℕ} :
    d ∈ antitoneSumFinset l S ↔ Antitone d ∧ ∑ j : Fin l, d j = S := by
  simp only [antitoneSumFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨And.right, fun ⟨hant, hsum⟩ ↦ ⟨⟨fun j ↦ ⟨d j, Nat.lt_succ_of_le <| hsum ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩, rfl⟩, hant, hsum⟩⟩

theorem card_filter_lt_fin {l t : ℕ} (htl : t ≤ l) :
    #(Finset.univ.filter fun j : Fin l ↦ j.1 < t) = t := by
  have heq : (Finset.univ.filter fun j : Fin l ↦ j.1 < t) =
      (Finset.range t).attach.map ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le htl⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach]
    exact ⟨fun hj ↦ ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩,
      by rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

theorem antitone_zero_of_sum_lt {l : ℕ} {d : Fin l → ℕ} (hant : Antitone d) {t : ℕ}
    (ht1 : 1 ≤ t) (htl : t ≤ l) (hsum : ∑ j : Fin l, d j < t) :
    d ⟨t - 1, by omega⟩ = 0 := by
  by_contra hpos
  have hle1 : t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < t), d j := by
    have hmul := Finset.card_nsmul_le_sum (Finset.univ.filter fun j : Fin l ↦ j.1 < t) d 1
      fun j hj ↦ by
        have := hant (show j ≤ ⟨t - 1, by omega⟩ from
          Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)); omega
    rwa [card_filter_lt_fin htl, smul_eq_mul, mul_one] at hmul
  have hle2 := Finset.sum_le_sum_of_subset (f := d)
    (Finset.filter_subset (fun j : Fin l ↦ j.1 < t) Finset.univ)
  omega

/-- Product of reciprocal finite $q$-Pochhammer symbols for $\partial : \mathrm{Fin}\, l \to
\mathbb{N}$. -/
noncomputable def durfeeTupleInvPoch (R : Type*) [CommRing R] (l : ℕ) (d : Fin l → ℕ) : R⟦X⟧ :=
  ∏ j : Fin l, invQPochSeries R (if h : j.1 + 1 < l then d j - d ⟨j.1 + 1, h⟩ else d j)

@[simp] theorem durfeeTupleInvPoch_zero (R : Type*) [CommRing R] (l : ℕ) :
    durfeeTupleInvPoch R l 0 = 1 := by simp [durfeeTupleInvPoch]

/-- Specialization of `durfeeTupleInvPoch` to length $r - 1$. -/
noncomputable abbrev durfeeChainInvPoch (R : Type*) [CommRing R] (r : ℕ)
    (d : Fin (r - 1) → ℕ) : R⟦X⟧ := durfeeTupleInvPoch R (r - 1) d

theorem durfeeChainInvPoch_eq_prod_mul (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    (d : Fin (r - 1) → ℕ) :
    durfeeChainInvPoch R r d =
      (∏ j : Fin (r - 2), invQPochSeries R (d ⟨j.1, by omega⟩ - d ⟨j.1 + 1, by omega⟩)) *
        invQPochSeries R (d ⟨r - 2, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  unfold durfeeChainInvPoch durfeeTupleInvPoch
  change (∏ j : Fin (m + 1), _) = (∏ j : Fin m, _) * _
  rw [Fin.prod_univ_castSucc]; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by
      have hj : (Fin.castSucc j).1 + 1 < m + 2 - 1 := by simp [j.isLt]
      simp only [hj, ↓reduceDIte]; rfl
  · have hl : ¬ (Fin.last m).1 + 1 < m + 2 - 1 := by simp [Fin.last]
    simp only [hl, ↓reduceDIte]; rfl

theorem map_durfeeTupleInvPoch {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : ℕ) (d : Fin l → ℕ) :
    PowerSeries.map φ (durfeeTupleInvPoch R l d) = durfeeTupleInvPoch S l d := by
  simp only [durfeeTupleInvPoch, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> exact map_invQPochSeries φ _

/-- Fixed-length Durfee multi-sum generating series separating $1 \le i < r$ and $i = r$. -/
noncomputable def durfeeChainSum (R : Type*) [CommRing R] (r i m : ℕ) : R⟦X⟧ :=
  if h : i < r ∧ 1 ≤ i then
    ∑ d ∈ antitoneSumFinset (r - 1) (m + (r - i)),
      PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) -
          ∑ j ∈ Finset.univ.filter (·.1 < r - i), d j) *
        (1 - PowerSeries.X ^ d ⟨r - i - 1, by omega⟩) * durfeeChainInvPoch R r d
  else if i = r then
    ∑ d ∈ antitoneSumFinset (r - 1) m,
      PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d
  else 0

theorem durfeeChainSum_lt (R : Type*) [CommRing R] {r i : ℕ} (hi1 : 1 ≤ i) (hir : i < r) (m : ℕ) :
    durfeeChainSum R r i m = ∑ d ∈ antitoneSumFinset (r - 1) (m + (r - i)),
      PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) -
          ∑ j ∈ Finset.univ.filter (·.1 < r - i), d j) *
        (1 - PowerSeries.X ^ d ⟨r - i - 1, by omega⟩) * durfeeChainInvPoch R r d := by
  simp [durfeeChainSum, hi1, hir]

theorem durfeeChainSum_eq_self (R : Type*) [CommRing R] (r m : ℕ) :
    durfeeChainSum R r r m = ∑ d ∈ antitoneSumFinset (r - 1) m,
      PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d := by
  simp [durfeeChainSum]

theorem map_durfeeChainSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r i m : ℕ) :
    PowerSeries.map φ (durfeeChainSum R r i m) = durfeeChainSum S r i m := by
  unfold durfeeChainSum; split_ifs <;> simp [map_durfeeTupleInvPoch]

/-! ### 3. Bijective Durfee rectangle and square decomposition -/

private def partitionOfSorted {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = n) : n.Partition :=
  ⟨↑l, fun {_} hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩

private theorem descParts_partitionOfSorted {n : ℕ} {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    descParts (partitionOfSorted l hpos hsum) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1) (Multiset.pairwise_sort _ _)
    hsort (Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≥ ·)) (l : Multiset ℕ)))

private theorem partition_eq_iff_descParts {n : ℕ} {p₁ p₂ : n.Partition} :
    p₁ = p₂ ↔ descParts p₁ = descParts p₂ :=
  ⟨congrArg descParts, fun h ↦ by ext1; rw [← Multiset.sort_eq (r := (· ≥ ·)) p₁.parts,
    ← Multiset.sort_eq (r := (· ≥ ·)) p₂.parts, ← descParts_def, ← descParts_def, h]⟩

private theorem peelDurfeeCount_append_of_bounds {o : ℕ} {top bot : List ℕ}
    (htop : ∀ i (hi : i < top.length), o + i ≤ top[i]) (hbot : ∀ y ∈ bot, y < o + top.length) :
    peelDurfeeCount o (top ++ bot) = top.length := by
  induction top generalizing o with
  | nil => cases bot with
    | nil => simp
    | cons y ys =>
      simp [peelDurfeeCount_cons, not_le.mpr (by simpa using hbot y List.mem_cons_self)]
  | cons x xs ih =>
    have hx : o ≤ x := by simpa using htop 0 (Nat.zero_lt_succ _)
    rw [List.cons_append, peelDurfeeCount_cons]; simp only [hx, ↓reduceIte, List.length_cons]
    rw [Nat.add_comm 1]; exact congrArg (· + 1) <| ih
      (fun i hi ↦ by have h := htop (i + 1) (Nat.succ_lt_succ hi); simp at h; omega)
      (fun y hy ↦ by have h := hbot y hy; simp at h; omega)

private theorem peelDurfeeCount_bounds {o : ℕ} {l : List ℕ} (hsort : l.Pairwise (· ≥ ·)) :
    (∀ x ∈ l.take (peelDurfeeCount o l), peelDurfeeCount o l + o - 1 ≤ x) ∧
      (∀ y ∈ l.drop (peelDurfeeCount o l), y < o + peelDurfeeCount o l) := by
  induction l generalizing o with
  | nil => simp
  | cons a as ih =>
    rw [peelDurfeeCount_cons]; split_ifs with hoa
    · obtain ⟨has_le, has_sort⟩ := List.pairwise_cons.mp hsort
      obtain ⟨htk, hdr⟩ := ih (o := o + 1) has_sort; set c' := peelDurfeeCount (o + 1) as
      rw [Nat.add_comm 1 c', List.take_succ_cons, List.drop_succ_cons]
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ by have := hdr y hy; omega⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · rcases Nat.eq_zero_or_pos c' with hc0 | hcpos
        · omega
        · have hlt_as : 0 < as.length := by have := peelDurfeeCount_le_length (o + 1) as; omega
          have hlt_tk : 0 < (as.take c').length := by
            rw [List.length_take]; have := peelDurfeeCount_le_length (o + 1) as; omega
          have := htk as[0] (by simpa using List.getElem_mem hlt_tk)
          have := has_le as[0] (List.getElem_mem hlt_as); omega
      · have := htk x hmem; omega
    · simp only [List.take_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.drop_zero, Nat.add_zero, true_and]
      intro y hy; rcases List.mem_cons.mp hy with rfl | hmem
      · omega
      · have := (List.pairwise_cons.mp hsort).1 y hmem; omega

private theorem sum_map_sub_of_ge {w : ℕ} {l : List ℕ} (hge : ∀ x ∈ l, w ≤ x) :
    (l.map (· - w)).sum + l.length * w = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := hge x List.mem_cons_self; have := ih fun y hy ↦ hge y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

private theorem sum_filter_pos_eq_sum (l : List ℕ) : (l.filter (0 < ·)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]; split_ifs with hx
    · simp [ih]
    · rw [decide_eq_true_eq] at hx; simp [show x = 0 by omega, ih]

private theorem sorted_ge_eq_pos_append_zeros {w : ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· ≥ ·)) (hge : ∀ x ∈ l, w ≤ x) :
    l = ((l.map (· - w)).filter (0 < ·)).map (· + w) ++
      List.replicate (l.length - ((l.map (· - w)).filter (0 < ·)).length) w := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hge x List.mem_cons_self
    have hxs_ge : ∀ y ∈ xs, w ≤ y := fun y hy ↦ hge y (List.mem_cons_of_mem x hy)
    obtain ⟨hxs_le, hxs_sort⟩ := List.pairwise_cons.mp hsort
    by_cases hxw : w < x
    · have hpos : (0 < x - w) = True := eq_true (by omega)
      have hle : ((xs.map (· - w)).filter (0 < ·)).length ≤ xs.length :=
        (List.length_filter_le _ _).trans_eq (List.length_map _)
      simp only [List.map_cons, List.filter_cons, hpos, decide_true, ↓reduceIte,
        List.length_cons, List.cons_append]
      exact congrArg₂ List.cons (by omega) <| by
        rw [show xs.length + 1 - (((xs.map (· - w)).filter (0 < ·)).length + 1) =
          xs.length - ((xs.map (· - w)).filter (0 < ·)).length by omega]
        exact ih hxs_sort hxs_ge
    · obtain rfl : x = w := by omega
      have hall_w : ∀ y ∈ xs, y = x := fun y hy ↦ Nat.le_antisymm (hxs_le y hy) (hxs_ge y hy)
      have hflt_nil : ((x :: xs).map (· - x)).filter (0 < ·) = [] := by
        rw [List.filter_eq_nil_iff]; rintro z hz; rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · simp
        · simp [hall_w y hy']
      rw [hflt_nil]; simp only [List.map_nil, List.length_nil, Nat.sub_zero, List.nil_append,
        List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact List.ext_getElem (by simp) fun i hi1 _ ↦ by
        rw [List.getElem_replicate]; exact hall_w xs[i] (List.getElem_mem hi1)

/-- Count of partitions of `n` with length `m`, parts $\le B$, and vanishing `peelDurfeeSteps k s`.
-/
def durfeeBoundedCount (k s B m n : ℕ) : ℕ :=
  #{p : n.Partition | (∀ x ∈ p.parts, x ≤ B) ∧
    peelDurfeeSteps k s (descParts p) = [] ∧ p.parts.card = m}

/-- Generating series $\sum_{n \ge 0} \mathrm{durfeeBoundedCount}(k, s, B, m, n) X^n$. -/
noncomputable def durfeeBoundedGenFun (R : Type*) [Semiring R] (k s B m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (durfeeBoundedCount k s B m n : R)

private theorem durfeeBoundedGenFun_zero_zero (R : Type*) [Semiring R] (B m : ℕ) :
    durfeeBoundedGenFun R 0 0 B m = if m = 0 then 1 else 0 := by
  ext n; rw [durfeeBoundedGenFun, PowerSeries.coeff_mk, durfeeBoundedCount]; split_ifs with hm
  · subst hm; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [PowerSeries.coeff_one, ↓reduceIte, show (1 : R) = ((1 : ℕ) : R) by simp]; congr 1
      refine Finset.card_eq_one.mpr ⟨default, ?_⟩
      ext p; simp [Subsingleton.elim p default, peelDurfeeSteps_zero_zero, descParts_def]
    · simp only [PowerSeries.coeff_one, hn.ne', ↓reduceIte, show (0 : R) = ((0 : ℕ) : R) by simp]
      congr 1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp
      have hs := p.parts_sum; rw [Multiset.card_eq_zero.mp hp.2.2, Multiset.sum_zero] at hs; omega
  · rw [map_zero, show (0 : R) = ((0 : ℕ) : R) by simp]; congr 1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hp
    have hlen := congrArg List.length hp.2.1
    rw [peelDurfeeSteps_zero_zero, length_descParts, List.length_nil] at hlen
    exact hm (hp.2.2.symm.trans hlen)

private theorem durfee_take_bounds_of_eq {offset c m : ℕ} {n : ℕ} {p : n.Partition}
    (hpc : peelDurfeeCount offset (descParts p) = c) (hm : p.parts.card = m) (hcm : c ≤ m) :
    (∀ x ∈ (descParts p).take c, c + offset - 1 ≤ x) ∧ ((descParts p).take c).length = c ∧
      c * (c + offset - 1) ≤ ((descParts p).take c).sum ∧
      ((descParts p).take c).sum + ((descParts p).drop c).sum = n := by
  have htk : ∀ x ∈ (descParts p).take c, c + offset - 1 ≤ x := by
    simpa [hpc] using (peelDurfeeCount_bounds (o := offset) (pairwise_ge_descParts p)).1
  have hlen : ((descParts p).take c).length = c := by
    rw [List.length_take, length_descParts, hm, min_eq_left hcm]
  have hsum := sum_map_sub_of_ge htk; rw [hlen] at hsum
  have htot := congrArg List.sum (List.take_append_drop c (descParts p))
  rw [List.sum_append, sum_descParts] at htot; exact ⟨htk, hlen, by omega, htot⟩

private theorem durfee_step_count_eq {offset k' s' : ℕ} (ho : 1 ≤ offset) (B m n : ℕ) :
    #{p : n.Partition | (∀ x ∈ p.parts, x ≤ B) ∧
        peelDurfeeSteps k' s' (peelDurfee offset (descParts p)) = [] ∧ p.parts.card = m} =
      ∑ c ∈ (Finset.range (m + 1)).filter
          (fun c ↦ (c = 0 ∨ c + offset - 1 ≤ B) ∧ c * (c + offset - 1) ≤ n),
        ∑ ab ∈ Finset.antidiagonal (n - c * (c + offset - 1)),
          rectPartitionCard c (B - (c + offset - 1)) ab.1 *
            durfeeBoundedCount k' s' (min B (c + offset - 1)) (m - c) ab.2 := by
  set Pset : Finset n.Partition := {p | (∀ x ∈ p.parts, x ≤ B) ∧
    peelDurfeeSteps k' s' (peelDurfee offset (descParts p)) = [] ∧ p.parts.card = m}
  set Cset := (Finset.range (m + 1)).filter
    fun c ↦ (c = 0 ∨ c + offset - 1 ≤ B) ∧ c * (c + offset - 1) ≤ n
  have hmapsC : ∀ p ∈ Pset, peelDurfeeCount offset (descParts p) ∈ Cset := by
    intro p hp; rcases (Finset.mem_filter.mp hp).2 with ⟨hB, _, hm⟩
    have hclen : peelDurfeeCount offset (descParts p) ≤ m :=
      hm ▸ length_descParts p ▸ peelDurfeeCount_le_length _ _
    obtain ⟨htk, hlen, hcw, htot⟩ := durfee_take_bounds_of_eq rfl hm hclen
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨?_, by omega⟩⟩
    rcases Nat.eq_zero_or_pos (peelDurfeeCount offset (descParts p)) with h0 | hcpos
    · exact Or.inl h0
    · have hm0 := List.getElem_mem
        (by omega : 0 < ((descParts p).take (peelDurfeeCount offset (descParts p))).length)
      exact Or.inr ((htk _ hm0).trans (hB _ (mem_descParts_iff.mp (List.mem_of_mem_take hm0))))
  rw [Finset.card_eq_sum_card_fiberwise hmapsC]; refine Finset.sum_congr rfl fun c hc ↦ ?_
  rcases Finset.mem_filter.mp hc with ⟨hcm_lt, hwB, hcw_le⟩
  have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcm_lt); set w := c + offset - 1
  let fib₂ (p : n.Partition) : ℕ × ℕ :=
    (((descParts p).take c).sum - c * w, ((descParts p).drop c).sum)
  have hmapsAB : ∀ p ∈ Pset.filter (fun p ↦ peelDurfeeCount offset (descParts p) = c),
      fib₂ p ∈ Finset.antidiagonal (n - c * w) := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpP, hpc⟩
    obtain ⟨_, _, hcw, htot⟩ := durfee_take_bounds_of_eq hpc (Finset.mem_filter.mp hpP).2.2.2 hcm
    rw [Finset.mem_antidiagonal]; dsimp only [fib₂, w]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmapsAB]; refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab; dsimp only at hab
  rw [rectPartitionCard, durfeeBoundedCount, ← Finset.card_product]
  have hsub_sort : ∀ p : n.Partition,
      (((descParts p).take c).map (· - w) |>.filter (0 < ·)).Pairwise (· ≥ ·) := fun p ↦
    (((pairwise_ge_descParts p).sublist (List.take_sublist _ _)).map _
      fun _ _ (h : _ ≥ _) ↦ Nat.sub_le_sub_right h w).filter _
  refine Finset.card_bij
    (fun p hp ↦
      let ⟨hp_c, hp_ab⟩ := Finset.mem_filter.mp hp
      let ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp_c
      let ⟨htk, hlen, _, _⟩ := durfee_take_bounds_of_eq hpc (Finset.mem_filter.mp hpP).2.2.2 hcm
      (partitionOfSorted (((descParts p).take c).map (· - w) |>.filter (0 < ·))
        (fun _ hx ↦ by simpa using (List.mem_filter.mp hx).2)
        (by rw [sum_filter_pos_eq_sum]; have h1 := sum_map_sub_of_ge htk; rw [hlen] at h1
            have h3 := (Prod.mk.inj hp_ab).1; dsimp only [fib₂, w] at h3 ⊢; omega),
       partitionOfSorted ((descParts p).drop c)
        (fun _ hx ↦ pos_of_mem_descParts (List.mem_of_mem_drop hx)) (Prod.mk.inj hp_ab).2))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_c, hp_ab⟩
      rcases Finset.mem_filter.mp hp_c with ⟨hpP, hpc⟩
      rcases (Finset.mem_filter.mp hpP).2 with ⟨hB, hpeel, hm⟩
      have hdr : ∀ y ∈ (descParts p).drop c, y < offset + c := by
        simpa [hpc] using (peelDurfeeCount_bounds (o := offset) (pairwise_ge_descParts p)).2
      have hdesc_bot := descParts_partitionOfSorted
        ((pairwise_ge_descParts p).sublist (List.drop_sublist _ _))
        (fun _ hx ↦ pos_of_mem_descParts (List.mem_of_mem_drop hx)) (Prod.mk.inj hp_ab).2
      rw [peelDurfee_eq_drop, hpc] at hpeel
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, hdesc_bot]
      refine ⟨⟨(List.length_filter_le _ _).trans (by simp [List.length_take]), fun y hy ↦ ?_⟩,
        fun y hy ↦ ?_, hpeel, by change ((descParts p).drop c).length = _; simp [hm]⟩
      · rcases List.mem_map.mp (List.mem_filter.mp (Multiset.mem_coe.mp hy)).1 with ⟨x, hxt, rfl⟩
        have := hB x (mem_descParts_iff.mp (List.mem_of_mem_take hxt)); omega
      · have hyd := Multiset.mem_coe.mp hy; have := hdr y hyd
        exact le_min (hB y (mem_descParts_iff.mp (List.mem_of_mem_drop hyd))) (by omega))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1 with ⟨hpP₁, hpc₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1 with ⟨hpP₂, hpc₂⟩
      obtain ⟨htk₁, hlen₁, _, _⟩ :=
        durfee_take_bounds_of_eq hpc₁ (Finset.mem_filter.mp hpP₁).2.2.2 hcm
      obtain ⟨htk₂, hlen₂, _, _⟩ :=
        durfee_take_bounds_of_eq hpc₂ (Finset.mem_filter.mp hpP₂).2.2.2 hcm
      have harm_eq : (((descParts p₁).take c).map (· - w) |>.filter (0 < ·)) =
          (((descParts p₂).take c).map (· - w) |>.filter (0 < ·)) := by
        have h := partition_eq_iff_descParts.mp (Prod.mk.inj heq).1
        rwa [descParts_partitionOfSorted (hsub_sort p₁),
          descParts_partitionOfSorted (hsub_sort p₂)] at h
      have hbot_eq : (descParts p₁).drop c = (descParts p₂).drop c := by
        have h := partition_eq_iff_descParts.mp (Prod.mk.inj heq).2
        rwa [descParts_partitionOfSorted
            ((pairwise_ge_descParts p₁).sublist (List.drop_sublist _ _)),
          descParts_partitionOfSorted
            ((pairwise_ge_descParts p₂).sublist (List.drop_sublist _ _))] at h
      have htop_eq : (descParts p₁).take c = (descParts p₂).take c := by
        rw [sorted_ge_eq_pos_append_zeros
            ((pairwise_ge_descParts p₁).sublist (List.take_sublist _ _)) htk₁,
          sorted_ge_eq_pos_append_zeros
            ((pairwise_ge_descParts p₂).sublist (List.take_sublist _ _)) htk₂,
          hlen₁, hlen₂, harm_eq]
      rw [partition_eq_iff_descParts, ← List.take_append_drop c (descParts p₁),
        ← List.take_append_drop c (descParts p₂), htop_eq, hbot_eq])
    (fun ⟨α, q⟩ ht ↦ by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨⟨hαc, hαB⟩, hqB, hqpeel, hqm⟩
      let top := (descParts α).map (· + w) ++ List.replicate (c - α.parts.card) w
      let full := top ++ descParts q
      have htop_len : top.length = c := by simp [top, length_descParts]; omega
      have htop_ge : ∀ x ∈ top, w ≤ x := fun x hx ↦ by
        simp only [top, List.mem_append, List.mem_map, List.mem_replicate] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have htop_pos : ∀ x ∈ top, 0 < x := fun x hx ↦ by
        rcases Nat.eq_zero_or_pos c with rfl | _
        · rw [List.length_eq_zero_iff.mp htop_len] at hx; simp at hx
        · have := htop_ge x hx; omega
      have htop_B : ∀ x ∈ top, x ≤ B := fun x hx ↦ by
        rcases hwB with rfl | hw_le_B
        · rw [List.length_eq_zero_iff.mp htop_len] at hx; simp at hx
        · simp only [top, List.mem_append, List.mem_map, List.mem_replicate] at hx
          rcases hx with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
          · have := hαB y (mem_descParts_iff.mp hy); omega
          · exact hw_le_B
      have hfull_sort : full.Pairwise (· ≥ ·) := by
        dsimp only [full, top]; rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨(pairwise_ge_descParts α).map _ fun _ _ (h : _ ≥ _) ↦ Nat.add_le_add_right h w,
          List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx z hz ↦ ?_⟩,
          pairwise_ge_descParts q, fun x hx y hy ↦ ?_⟩
        · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_replicate.mp hz with ⟨_, rfl⟩; omega
        · have := htop_ge x hx; have := (le_min_iff.mp (hqB y (mem_descParts_iff.mp hy))).2; omega
      have hmap_sub : ∀ l : List ℕ, (l.map (· + w)).map (· - w) = l := fun l ↦ by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]
      have htop_sum : top.sum = n₁ + c * w := by
        dsimp only [top]; rw [List.sum_append, List.sum_replicate, smul_eq_mul]
        have h1 := sum_map_sub_of_ge (w := w) (l := (descParts α).map (· + w))
          fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
        rw [hmap_sub, sum_descParts, List.length_map, length_descParts] at h1
        have : α.parts.card * w + (c - α.parts.card) * w = c * w := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hαc]
        omega
      have hfull_sum : full.sum = n := by
        dsimp only [full]; rw [List.sum_append, htop_sum, sum_descParts]; omega
      have hfull_pos : ∀ z ∈ full, 0 < z := fun z hz ↦
        (List.mem_append.mp hz).elim (htop_pos z) pos_of_mem_descParts
      let p := partitionOfSorted full hfull_pos hfull_sum
      have hp_desc : descParts p = full :=
        descParts_partitionOfSorted hfull_sort hfull_pos hfull_sum
      have hpeel_c : peelDurfeeCount offset full = c := by
        dsimp only [full]; rw [peelDurfeeCount_append_of_bounds]
        · exact htop_len
        · intro i hi; have := htop_ge top[i] (List.getElem_mem hi); rw [htop_len] at hi; omega
        · intro y hy; have := (le_min_iff.mp (hqB y (mem_descParts_iff.mp hy))).2
          rw [htop_len]; omega
      have htk_full : full.take c = top := by dsimp [full]; rw [← htop_len, List.take_left]
      have hdr_full : full.drop c = descParts q := by dsimp [full]; rw [← htop_len, List.drop_left]
      refine ⟨p, ?_, Prod.ext ?_ ?_⟩
      · simp only [Pset, fib₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨fun z hz ↦ ?_,
          by rw [hp_desc, peelDurfee_eq_drop, hpeel_c, hdr_full]; exact hqpeel,
          by rw [← length_descParts, hp_desc]; dsimp [full]
             rw [List.length_append, htop_len, length_descParts, hqm]; omega⟩,
          by rw [hp_desc, hpeel_c]⟩, by simp [hp_desc, htk_full, hdr_full, htop_sum]⟩
        rw [← mem_descParts_iff, hp_desc] at hz
        exact (List.mem_append.mp hz).elim (htop_B z)
          fun hzq ↦ (le_min_iff.mp (hqB z (mem_descParts_iff.mp hzq))).1
      · rw [partition_eq_iff_descParts, descParts_partitionOfSorted (hsub_sort p)]
        simp only [hp_desc, htk_full]; dsimp only [top]
        rw [List.map_append, List.filter_append, hmap_sub,
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (pos_of_mem_descParts hx),
          List.map_replicate, Nat.sub_self, List.filter_eq_nil_iff.mpr fun _ hz ↦ by
            rcases List.mem_replicate.mp hz with ⟨_, rfl⟩; simp, List.append_nil]
      · rw [partition_eq_iff_descParts, descParts_partitionOfSorted
          ((pairwise_ge_descParts p).sublist (List.drop_sublist ..))]
        simp [hp_desc, hdr_full])

private theorem durfeeBoundedGenFun_step {R : Type*} [CommRing R] {offset k' s' : ℕ}
    (ho : 1 ≤ offset) (B m : ℕ)
    (hstep : ∀ p : List ℕ, peelDurfeeSteps k' s' (peelDurfee offset p) = [] ↔
      peelDurfeeSteps (if offset = 2 then k' + 1 else k')
        (if offset = 2 then s' else s' + 1) p = []) :
    durfeeBoundedGenFun R (if offset = 2 then k' + 1 else k')
        (if offset = 2 then s' else s' + 1) B m =
      ∑ c ∈ (Finset.range (m + 1)).filter (fun c ↦ c = 0 ∨ c + offset - 1 ≤ B),
        PowerSeries.X ^ (c * (c + offset - 1)) *
          QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (c + (B - (c + offset - 1))) c *
          durfeeBoundedGenFun R k' s' (min B (c + offset - 1)) (m - c) := by
  ext n; rw [durfeeBoundedGenFun, PowerSeries.coeff_mk, durfeeBoundedCount]
  have hcongr : #{p : n.Partition | (∀ x ∈ p.parts, x ≤ B) ∧
      peelDurfeeSteps (if offset = 2 then k' + 1 else k')
        (if offset = 2 then s' else s' + 1) (descParts p) = [] ∧ p.parts.card = m} =
    #{p : n.Partition | (∀ x ∈ p.parts, x ≤ B) ∧
      peelDurfeeSteps k' s' (peelDurfee offset (descParts p)) = [] ∧ p.parts.card = m} := by
    congr 1; ext p; simp [hstep (descParts p)]
  rw [hcongr, durfee_step_count_eq ho B m n, Nat.cast_sum, map_sum]; symm
  rw [← Finset.sum_filter_of_ne (p := fun c ↦ c * (c + offset - 1) ≤ n)]
  · refine Finset.sum_congr (by ext c; simp [and_assoc]) fun c hc ↦ ?_
    have hcn : c * (c + offset - 1) ≤ n := (Finset.mem_filter.mp hc).2.2
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    simp only [hcn, ↓reduceIte, PowerSeries.coeff_mul, ← qBinom_partition_genFun_qBinom R,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [durfeeBoundedGenFun]
  · intro c _ hne; by_contra hgt
    exact hne (by rw [mul_assoc, PowerSeries.coeff_X_pow_mul']; simp [hgt])

private def headVal {l : ℕ} (d : Fin l → ℕ) : ℕ := if h : 0 < l then d ⟨0, h⟩ else 0

@[simp] private theorem headVal_cons {l : ℕ} (d₀ : ℕ) (d' : Fin l → ℕ) :
    headVal (Fin.cons d₀ d') = d₀ := by
  simp [headVal, show (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = 0 from rfl]

private theorem antitone_cons_iff_headVal {l : ℕ} (d₀ : ℕ) (d' : Fin l → ℕ) :
    Antitone (Fin.cons d₀ d') ↔ headVal d' ≤ d₀ ∧ Antitone d' := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [headVal, Antitone]
  · simp only [headVal, hl, ↓reduceDIte]
    refine ⟨fun h ↦ ⟨h (Fin.zero_le (Fin.succ ⟨0, hl⟩)),
      fun _ _ hij ↦ by simpa using h (Fin.succ_le_succ_iff.mpr hij)⟩, ?_⟩
    rintro ⟨hd0, hant⟩ a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact fun _ ↦ le_rfl
    · exact fun _ ↦ (hant (Fin.le_def.mpr (Nat.zero_le j.1))).trans hd0
    · exact fun h ↦ (Nat.not_succ_le_zero i.1 (Fin.le_def.mp h)).elim
    · exact fun hij ↦ by simpa using hant (Fin.succ_le_succ_iff.mp hij)

private theorem durfeeTupleInvPoch_cons_headVal (R : Type*) [CommRing R] (l d₀ : ℕ)
    (d' : Fin l → ℕ) :
    durfeeTupleInvPoch R (l + 1) (Fin.cons d₀ d') =
      invQPochSeries R (d₀ - headVal d') * durfeeTupleInvPoch R l d' := by
  unfold durfeeTupleInvPoch; rw [Fin.prod_univ_succ]; rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [headVal]
  · congr 1
    · have h0 : (0 : Fin (l + 1)).1 + 1 < l + 1 := by simp [hl]
      simp only [h0, ↓reduceDIte, Fin.cons_zero, headVal, hl]; rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 + 1 < l
      · have hjs : (j.succ).1 + 1 < l + 1 := by simp [hj]
        simp only [hj, hjs, ↓reduceDIte, Fin.cons_succ]; rfl
      · simp [hj]

private theorem sum_antitoneSumFinset_cons_headVal {M : Type*} [AddCommMonoid M] (l B S : ℕ)
    (F : (Fin (l + 1) → ℕ) → M) :
    ∑ d ∈ (antitoneSumFinset (l + 1) S).filter (fun d ↦ headVal d ≤ B), F d =
      ∑ d₀ ∈ Finset.range (min B S + 1),
        ∑ d' ∈ (antitoneSumFinset l (S - d₀)).filter (fun d' ↦ headVal d' ≤ d₀),
          F (Fin.cons d₀ d') := by
  rw [Finset.sum_sigma']; symm
  refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun d ↦ ⟨d 0, Fin.tail d⟩) ?_ ?_ ?_
    (fun d _ ↦ Fin.cons_self_tail d) (fun _ _ ↦ rfl)
  · rintro ⟨d₀, d'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_antitoneSumFinset] at hp ⊢
    rcases hp with ⟨_, ⟨hant, hsum⟩, hd'0⟩
    refine ⟨⟨(antitone_cons_iff_headVal d₀ d').mpr ⟨hd'0, hant⟩, ?_⟩, by simp; omega⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hsum]; omega
  · intro d hd
    simp only [Finset.mem_filter, mem_antitoneSumFinset, Finset.mem_sigma, Finset.mem_range] at hd ⊢
    rcases hd with ⟨⟨hant, hsum⟩, hdB⟩
    simp only [headVal, Nat.succ_pos, ↓reduceDIte, show (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = 0
      from rfl] at hdB
    have hdS : d 0 ≤ S := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have hant' := (antitone_cons_iff_headVal (d 0) (Fin.tail d)).mp
      ((Fin.cons_self_tail d).symm ▸ hant)
    have hsum_tail : ∑ j : Fin l, Fin.tail d j = S - d 0 := by
      have := Fin.sum_univ_succ d; rw [hsum] at this; dsimp [Fin.tail]; omega
    exact ⟨by omega, ⟨hant'.2, hsum_tail⟩, hant'.1⟩
  · rintro ⟨d₀, d'⟩ _; exact Sigma.ext (Fin.cons_zero (α := fun _ ↦ ℕ) d₀ d')
      (heq_of_eq (Fin.tail_cons (α := fun _ ↦ ℕ) d₀ d'))

private theorem filter_lt_succ_cons_sum {l t : ℕ} (d₀ : ℕ) (d' : Fin l → ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ j.1 < t + 1), Fin.cons d₀ d' j =
      d₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < t), d' j := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]; simp

private theorem durfeeBoundedGenFun_squares (R : Type*) [CommRing R] (s B m : ℕ) :
    durfeeBoundedGenFun R 0 s B m = qPoch_series R B *
      ∑ d ∈ (antitoneSumFinset s m).filter (fun d ↦ headVal d ≤ B),
        PowerSeries.X ^ (∑ j : Fin s, d j ^ 2) * invQPochSeries R (B - headVal d) *
          durfeeTupleInvPoch R s d := by
  induction s generalizing B m with
  | zero =>
    rw [durfeeBoundedGenFun_zero_zero]; split_ifs with hm
    · subst hm
      have hfin : (antitoneSumFinset 0 0).filter (fun d ↦ headVal d ≤ B) = {Fin.elim0} := by
        ext d; simp [headVal, Subsingleton.elim d Fin.elim0, Antitone]
      rw [hfin, Finset.sum_singleton]; simp [headVal, durfeeTupleInvPoch]
    · simp [show (antitoneSumFinset 0 m).filter (fun d ↦ headVal d ≤ B) = ∅ by
        ext d; simp [Ne.symm hm]]
  | succ s' ih =>
    have hrec := durfeeBoundedGenFun_step (R := R) (offset := 1) (k' := 0) (s' := s')
      le_rfl B m (fun _ ↦ by simp [peelDurfeeSteps_zero_succ])
    simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.add_sub_cancel] at hrec
    rw [hrec, show ((Finset.range (m + 1)).filter fun c ↦ c = 0 ∨ c ≤ B) =
        Finset.range (min B m + 1) by ext c; simp; omega,
      sum_antitoneSumFinset_cons_headVal s' B m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcB : c ≤ B := by rw [Finset.mem_range] at hc; omega
    rw [min_eq_right hcB, qBinom_X_eq_qPoch_mul_inv, Nat.add_sub_of_le hcB, ih c (m - c),
      ← mul_assoc _ (qPoch_series R c), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Fin.sum_univ_succ, Fin.cons_zero, ← sq c, pow_add,
      durfeeTupleInvPoch_cons_headVal R s' c d']
    simp only [Fin.cons_succ, headVal_cons]
    linear_combination ((PowerSeries.X : R⟦X⟧) ^ (c ^ 2) * qPoch_series R B *
      invQPochSeries R (B - c) * (PowerSeries.X : R⟦X⟧) ^ (∑ x : Fin s', d' x ^ 2) *
      invQPochSeries R (c - headVal d') * durfeeTupleInvPoch R s' d') *
      invQPochSeries_mul_qPoch_series R c

private theorem durfeeBoundedGenFun_rects (R : Type*) [CommRing R] {k s l B : ℕ}
    (hl : k + s = l) (hk : 1 ≤ k) (hB : 1 ≤ B) (m : ℕ) :
    durfeeBoundedGenFun R k s B m = qPoch_series R (B - 1) *
      ∑ d ∈ (antitoneSumFinset l (m + k)).filter (fun d ↦ headVal d ≤ B),
        PowerSeries.X ^ ((∑ j : Fin l, d j ^ 2) - ∑ j ∈ Finset.univ.filter (·.1 < k), d j) *
          (1 - PowerSeries.X ^ d ⟨k - 1, by omega⟩) *
          invQPochSeries R (B - headVal d) * durfeeTupleInvPoch R l d := by
  induction k generalizing l B m with
  | zero => omega
  | succ k' ih =>
    have hrec := durfeeBoundedGenFun_step (R := R) (offset := 2) (k' := k') (s' := s)
      (by omega) B m (fun _ ↦ by simp [peelDurfeeSteps_succ_left])
    simp only [↓reduceIte] at hrec
    rw [hrec, show ((Finset.range (m + 1)).filter fun c ↦ c = 0 ∨ c + 2 - 1 ≤ B) =
      Finset.range (min (B - 1) m + 1) by ext c; simp; omega]
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · obtain rfl : l = s + 1 := by omega
      rw [sum_antitoneSumFinset_cons_headVal s B (m + 1),
        Finset.sum_range_succ' _ (min B (m + 1)),
        Finset.sum_eq_zero (s := (antitoneSumFinset s _).filter _) (fun _ _ ↦ by simp),
        add_zero, show min B (m + 1) = min (B - 1) m + 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcB : c + 1 ≤ B := by rw [Finset.mem_range] at hc; omega
      rw [show c + 2 - 1 = c + 1 by omega, min_eq_right hcB, qBinom_X_eq_qPoch_mul_inv,
        show c + (B - (c + 1)) = B - 1 by omega, show m + 1 - (c + 1) = m - c by omega,
        durfeeBoundedGenFun_squares R s (c + 1) (m - c),
        ← mul_assoc _ (qPoch_series R (c + 1)), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      have hqp : invQPochSeries R c * qPoch_series R (c + 1) = 1 - PowerSeries.X ^ (c + 1) := by
        rw [qPoch_series_succ, ← mul_assoc, invQPochSeries_mul_qPoch_series, one_mul]
      rw [Fin.sum_univ_succ, filter_lt_succ_cons_sum (t := 0), durfeeTupleInvPoch_cons_headVal]
      simp only [Fin.cons_zero, Fin.cons_succ, not_lt_zero, Finset.filter_false,
        Finset.sum_empty, add_zero, show (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 from rfl,
        headVal_cons]
      have hexp : c * (c + 1) + ∑ j : Fin s, d' j ^ 2 =
          (c + 1) ^ 2 + (∑ j : Fin s, d' j ^ 2) - (c + 1) := by
        have : c * (c + 1) + (c + 1) = (c + 1) ^ 2 := by ring
        omega
      have hpow : (PowerSeries.X : R⟦X⟧) ^ (c * (c + 1)) * PowerSeries.X ^ (∑ j : Fin s, d' j ^ 2) =
          PowerSeries.X ^ ((c + 1) ^ 2 + (∑ j : Fin s, d' j ^ 2) - (c + 1)) := by
        rw [← pow_add, hexp]
      linear_combination (qPoch_series R (B - 1) * invQPochSeries R (B - (c + 1)) *
          invQPochSeries R (c + 1 - headVal d') * durfeeTupleInvPoch R s d') *
        ((PowerSeries.X : R⟦X⟧) ^ (c * (c + 1)) * (PowerSeries.X : R⟦X⟧) ^ (∑ j : Fin s, d' j ^ 2) *
          hqp + (1 - (PowerSeries.X : R⟦X⟧) ^ (c + 1)) * hpow)
    · obtain rfl : l = (k' + s) + 1 := by omega
      rw [sum_antitoneSumFinset_cons_headVal (k' + s) B (m + (k' + 1)),
        Finset.sum_range_succ' _ (min B (m + (k' + 1)))]
      let idx_k : Fin (k' + s + 1) := ⟨k' + 1 - 1, by omega⟩
      let rectSummand (c₀ : ℕ) (d' : Fin (k' + s) → ℕ) : R⟦X⟧ :=
        PowerSeries.X ^ ((∑ j : Fin (k' + s + 1), Fin.cons (α := fun _ ↦ ℕ) c₀ d' j ^ 2) -
            ∑ j ∈ Finset.univ.filter (·.1 < k' + 1), Fin.cons (α := fun _ ↦ ℕ) c₀ d' j) *
          (1 - PowerSeries.X ^ (Fin.cons (α := fun _ ↦ ℕ) c₀ d' idx_k)) *
          invQPochSeries R (B - headVal (Fin.cons (α := fun _ ↦ ℕ) c₀ d')) *
          durfeeTupleInvPoch R (k' + s + 1) (Fin.cons (α := fun _ ↦ ℕ) c₀ d')
      have hvan : ∀ c₀, (c₀ = 0 ∨ m + (k' + 1) - c₀ < k') →
          ∑ d' ∈ (antitoneSumFinset (k' + s) (m + (k' + 1) - c₀)).filter
              (fun d' ↦ headVal d' ≤ c₀), rectSummand c₀ d' = 0 := by
        intro c₀ hc₀; refine Finset.sum_eq_zero fun d' hd' ↦ ?_
        rcases Finset.mem_filter.mp hd' with ⟨hd'mem, hd'le⟩
        rcases mem_antitoneSumFinset.mp hd'mem with ⟨hant, hsum⟩
        have hzk : d' ⟨k' - 1, by omega⟩ = 0 := by
          rcases hc₀ with rfl | hlt
          · simp only [headVal, show 0 < k' + s by omega, ↓reduceDIte] at hd'le
            have := hant (show (⟨0, by omega⟩ : Fin (k' + s)) ≤ ⟨k' - 1, by omega⟩ from
              Fin.le_def.mpr (Nat.zero_le _)); omega
          · exact antitone_zero_of_sum_lt hant hk' (by omega) (by omega)
        have hcons_k : Fin.cons (α := fun _ ↦ ℕ) c₀ d' idx_k = d' ⟨k' - 1, by omega⟩ := by
          dsimp only [idx_k]; obtain ⟨u, rfl⟩ : ∃ u, k' = u + 1 := ⟨k' - 1, by omega⟩; rfl
        dsimp only [rectSummand]
        rw [hcons_k, hzk, pow_zero, sub_self, mul_zero, zero_mul, zero_mul]
      change _ = qPoch_series R (B - 1) * ((∑ c ∈ Finset.range (min B (m + (k' + 1))),
          ∑ d' ∈ (antitoneSumFinset (k' + s) (m + (k' + 1) - (c + 1))).filter
              (fun d' ↦ headVal d' ≤ c + 1), rectSummand (c + 1) d') +
        ∑ d' ∈ (antitoneSumFinset (k' + s) (m + (k' + 1) - 0)).filter
            (fun d' ↦ headVal d' ≤ 0), rectSummand 0 d')
      have hsub := Finset.sum_subset (s₁ := Finset.range (min (B - 1) m + 1))
        (Finset.range_mono (by omega : min (B - 1) m + 1 ≤ min B (m + (k' + 1))))
        fun c hc1 hc2 ↦ hvan (c + 1) (Or.inr (by simp only [Finset.mem_range] at hc1 hc2; omega))
      rw [hvan 0 (Or.inl rfl), add_zero, ← hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcB : c + 1 ≤ B := by rw [Finset.mem_range] at hc; omega
      have hcm : c ≤ m := by rw [Finset.mem_range] at hc; omega
      rw [show c + 2 - 1 = c + 1 by omega, min_eq_right hcB, qBinom_X_eq_qPoch_mul_inv,
        show c + (B - (c + 1)) = B - 1 by omega,
        ih (l := k' + s) (B := c + 1) rfl hk' (by omega) (m - c), Nat.add_sub_cancel,
        show m + (k' + 1) - (c + 1) = m - c + k' by omega,
        ← mul_assoc _ (qPoch_series R c), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      have hsq_ge : ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + s) ↦ j.1 < k'), d' j ≤
          ∑ j : Fin (k' + s), d' j ^ 2 :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          (Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (d' j))
      have hexp : c * (c + 1) + ((∑ j : Fin (k' + s), d' j ^ 2) -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + s) ↦ j.1 < k'), d' j) =
          ((c + 1) ^ 2 + ∑ j : Fin (k' + s), d' j ^ 2) -
            ((c + 1) + ∑ j ∈ Finset.univ.filter (fun j : Fin (k' + s) ↦ j.1 < k'), d' j) := by
        have : c * (c + 1) + (c + 1) = (c + 1) ^ 2 := by ring
        omega
      let km1 : Fin (k' + s) := ⟨k' - 1, by omega⟩
      have hcons_k : Fin.cons (α := fun _ ↦ ℕ) (c + 1) d' idx_k = d' km1 := by
        dsimp only [idx_k, km1]; obtain ⟨u, rfl⟩ : ∃ u, k' = u + 1 := ⟨k' - 1, by omega⟩; rfl
      dsimp only [rectSummand]
      rw [Fin.sum_univ_succ, filter_lt_succ_cons_sum, durfeeTupleInvPoch_cons_headVal, hcons_k]
      simp only [Fin.cons_zero, Fin.cons_succ, headVal_cons]; rw [← hexp, pow_add]
      linear_combination (qPoch_series R (B - 1) * (PowerSeries.X : R⟦X⟧) ^ (c * (c + 1)) *
        (PowerSeries.X : R⟦X⟧) ^ ((∑ j : Fin (k' + s), d' j ^ 2) -
          ∑ j ∈ Finset.univ.filter (·.1 < k'), d' j) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ d' km1) * invQPochSeries R (B - (c + 1)) *
        invQPochSeries R (c + 1 - headVal d') * durfeeTupleInvPoch R (k' + s) d') *
        invQPochSeries_mul_qPoch_series R c

private theorem headVal_le_of_mem_antitoneSumFinset {l S : ℕ} {d : Fin l → ℕ}
    (hd : d ∈ antitoneSumFinset l S) : headVal d ≤ S := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [headVal]
  · simp only [headVal, hl, ↓reduceDIte]
    exact (mem_antitoneSumFinset.mp hd).2 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hl⟩ : Fin l))

/-- Bijective Durfee generating series identity: for $r \ge 2$, $1 \le i \le r$, and $m \ge 0$,
$\sum_{n \ge 0} d_{r,i}(m,n) X^n = \mathrm{durfeeChainSum}(R, r, i, m)$. -/
theorem d_fixed_length_genFun (R : Type*) [CommRing R] {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i)
    (hir : i ≤ r) (m : ℕ) :
    PowerSeries.mk (fun n ↦ (d_card r i m n : R)) = durfeeChainSum R r i m := by
  ext n; rw [PowerSeries.coeff_mk]; set B := m + r + n + 2
  have hd_eq : d_card r i m n = durfeeBoundedCount (r - i) (i - 1) B m n := by
    rw [d_card_def, durfeeBoundedCount]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDurfeeD_iff]
    exact ⟨fun h ↦ ⟨fun x hx ↦ ((Multiset.le_sum_of_mem hx).trans_eq p.parts_sum).trans
      (by omega), h⟩, And.right⟩
  rw [hd_eq, ← PowerSeries.coeff_mk n (fun n' ↦ (durfeeBoundedCount (r - i) (i - 1) B m n' : R))]
  change PowerSeries.coeff n (durfeeBoundedGenFun R (r - i) (i - 1) B m) = _
  rcases eq_or_lt_of_le hir with hir_eq | hlt
  · obtain rfl := hir_eq.symm
    rw [Nat.sub_self, durfeeBoundedGenFun_squares, durfeeChainSum_eq_self,
      Finset.filter_eq_self.mpr (fun d hd ↦ (headVal_le_of_mem_antitoneSumFinset hd).trans
        (by omega)), Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ coeff_eq_of_X_pow_dvd_sub_local ?_
    have hd_le := headVal_le_of_mem_antitoneSumFinset hd
    rw [show qPoch_series R B * (PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) *
          invQPochSeries R (B - headVal d) * durfeeTupleInvPoch R (r - 1) d) -
        PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d =
      (qPoch_series R B * invQPochSeries R (B - headVal d) - 1) *
        (PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeTupleInvPoch R (r - 1) d) by
        unfold durfeeChainInvPoch; ring]
    exact dvd_mul_of_dvd_left
      ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ B - headVal d + 1)).trans
        (X_pow_dvd_qPoch_mul_invQPoch_sub_one (Nat.sub_le B _))) _
  · rw [durfeeBoundedGenFun_rects R (l := r - 1) (by omega) (by omega) (by omega) m,
      durfeeChainSum_lt R hi1 hlt,
      Finset.filter_eq_self.mpr (fun d hd ↦ (headVal_le_of_mem_antitoneSumFinset hd).trans
        (by omega)), Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ coeff_eq_of_X_pow_dvd_sub_local ?_
    have hd_le := headVal_le_of_mem_antitoneSumFinset hd
    rcases mem_antitoneSumFinset.mp hd with ⟨hant, hsum⟩
    have hd_pos : 1 ≤ headVal d := by
      simp only [headVal, show 0 < r - 1 by omega, ↓reduceDIte]; by_contra h0
      have hall : ∀ j : Fin (r - 1), d j = 0 := fun j ↦ by
        have := hant (show (⟨0, by omega⟩ : Fin (r - 1)) ≤ j from Fin.le_def.mpr (Nat.zero_le _))
        omega
      simp [hall] at hsum; omega
    set core : R⟦X⟧ := (PowerSeries.X : R⟦X⟧) ^ ((∑ j : Fin (r - 1), d j ^ 2) -
        ∑ j ∈ Finset.univ.filter (·.1 < r - i), d j) * (1 - PowerSeries.X ^ d ⟨r - i - 1, by omega⟩)
    rw [show qPoch_series R (B - 1) *
          (core * invQPochSeries R (B - headVal d) * durfeeTupleInvPoch R (r - 1) d) -
        core * durfeeChainInvPoch R r d =
      (qPoch_series R (B - 1) * invQPochSeries R (B - headVal d) - 1) *
        (core * durfeeTupleInvPoch R (r - 1) d) by unfold durfeeChainInvPoch; ring]
    exact dvd_mul_of_dvd_left
      ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ B - headVal d + 1)).trans
        (X_pow_dvd_qPoch_mul_invQPoch_sub_one (by omega))) _

theorem X_m_series_eq_durfeeChainSum (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    X_m_series R r m = durfeeChainSum R r r m :=
  d_fixed_length_genFun R hr (by omega) le_rfl m

/-! ### 4. Equation (`\ref{D}`): generating series of $D_{r,i}(n)$ -/

theorem d_card_eq_zero_of_lt {r i m n : ℕ} (hmn : n < m) : d_card r i m n = 0 := by
  rw [← c_card_eq_d_card]; exact c_card_eq_zero_of_lt hmn

theorem D_card_eq_sum_d_card (r i n : ℕ) :
    D_card r i n = ∑ m ∈ Finset.range (n + 1), d_card r i m n := by
  rw [D_card_def]
  have hmaps : ∀ p ∈ ({p : n.Partition | isDurfeeD r i p} : Finset n.Partition),
      p.parts.card ∈ Finset.range (n + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_of_partition p))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [d_card_def]; congr 1; ext p; simp

/-- Individual Durfee multi-sum summand indexed by an antitone tuple
$\partial : \mathrm{Fin}(r - 1) \to \mathbb{N}$. -/
noncomputable def durfeeChainTerm (R : Type*) [CommRing R] (r i : ℕ)
    (d : {d : Fin (r - 1) → ℕ // Antitone d}) : R⟦X⟧ :=
  if h : i < r ∧ 1 ≤ i then
    PowerSeries.X ^ ((∑ j : Fin (r - 1), d.1 j ^ 2) -
        ∑ j ∈ Finset.univ.filter (·.1 < r - i), d.1 j) *
      (1 - PowerSeries.X ^ d.1 ⟨r - i - 1, by omega⟩) * durfeeChainInvPoch R r d.1
  else if i = r then PowerSeries.X ^ (∑ j : Fin (r - 1), d.1 j ^ 2) * durfeeChainInvPoch R r d.1
  else 0

/-- Formal `HasSum` identity for $\sum_{n \ge 0} D_{r,i}(n) X^n$ in `R⟦X⟧` under
`PowerSeries.WithPiTopology` for $r \ge 2$ and $1 \le i \le r$. -/
theorem hasSum_D_durfee_genFun (R : Type*) [CommRing R] [TopologicalSpace R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    HasSum (durfeeChainTerm R r i) (PowerSeries.mk fun n ↦ (D_card r i n : R)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [PowerSeries.coeff_mk, D_card_eq_sum_d_card, Nat.cast_sum]
  let emb (S : ℕ) : {d // d ∈ antitoneSumFinset (r - 1) S} ↪ {d : Fin (r - 1) → ℕ // Antitone d} :=
    ⟨fun d ↦ ⟨d.1, (mem_antitoneSumFinset.mp d.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  set Sfin := (Finset.range ((r - i) + (n + 1))).biUnion fun S ↦
    (antitoneSumFinset (r - 1) S).attach.map (emb S)
  have hsupp : ∀ d ∉ Sfin, PowerSeries.coeff n (durfeeChainTerm R r i d) = 0 := by
    intro d hd_not
    have hsum_ge : (r - i) + (n + 1) ≤ ∑ j : Fin (r - 1), d.1 j := by
      by_contra hlt; apply hd_not
      simp only [Sfin, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_attach,
        true_and]
      exact ⟨∑ j, d.1 j, by omega, ⟨d.1, mem_antitoneSumFinset.mpr ⟨d.2, rfl⟩⟩, rfl⟩
    rcases eq_or_lt_of_le hir with hir_eq | hlt
    · obtain rfl := hir_eq.symm
      simp only [durfeeChainTerm, lt_irrefl, false_and, ↓reduceDIte, ↓reduceIte]
      have hsq : n + 1 ≤ ∑ j : Fin (r - 1), d.1 j ^ 2 :=
        (by omega : n + 1 ≤ ∑ j, d.1 j).trans
          (Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero _)
      exact PowerSeries.X_pow_dvd_iff.mp
        ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hsq).trans (dvd_mul_right _ _)) n (Nat.lt_succ_self n)
    · simp only [durfeeChainTerm, hlt, hi1, and_self, ↓reduceDIte]
      by_cases hzk : d.1 ⟨r - i - 1, by omega⟩ = 0
      · simp [hzk]
      · have hq_split := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (r - 1) ↦ j.1 < r - i) (fun j ↦ d.1 j ^ 2)).symm
        have hl_split := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (r - 1) ↦ j.1 < r - i) d.1).symm
        have hF : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ j.1 < r - i), d.1 j ≤
            (∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ j.1 < r - i), d.1 j ^ 2) +
              (r - i) := by
          have hle := Finset.sum_le_sum (s := Finset.univ.filter fun j : Fin (r - 1) ↦ j.1 < r - i)
            fun j hj ↦ (by
              have hjlt := (Finset.mem_filter.mp hj).2
              have := d.2 (show j ≤ ⟨r - i - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
              nlinarith : 2 * d.1 j ≤ d.1 j ^ 2 + 1)
          rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            card_filter_lt_fin (l := r - 1) (t := r - i) (by omega)] at hle
        have hG : ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ ¬ j.1 < r - i), d.1 j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ ¬ j.1 < r - i), d.1 j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero _
        have hexp : n + 1 ≤ (∑ j : Fin (r - 1), d.1 j ^ 2) -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ j.1 < r - i), d.1 j := by omega
        exact PowerSeries.X_pow_dvd_iff.mp
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hexp) _) _) n (Nat.lt_succ_self n)
  have hsum_eq : ∑ d ∈ Sfin, PowerSeries.coeff n (durfeeChainTerm R r i d) =
      ∑ m ∈ Finset.range (n + 1), (d_card r i m n : R) := by
    rw [Finset.sum_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨a₁, _, ha₁⟩
      rcases Finset.mem_map.mp hx₂ with ⟨a₂, _, ha₂⟩
      have heq : a₁.1 = a₂.1 := congrArg Subtype.val (ha₁.trans ha₂.symm)
      exact hne ((mem_antitoneSumFinset.mp a₁.2).2.symm.trans
        (heq ▸ (mem_antitoneSumFinset.mp a₂.2).2))), Finset.sum_range_add]
    have hemb_val : ∀ (S : ℕ) (x : {d // d ∈ antitoneSumFinset (r - 1) S}),
        (emb S x).1 = x.1 := fun _ _ ↦ rfl
    have hlow : ∑ S ∈ Finset.range (r - i),
        ∑ d ∈ (antitoneSumFinset (r - 1) S).attach.map (emb S),
          PowerSeries.coeff n (durfeeChainTerm R r i d) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Finset.mem_range] at hS; have hlt : i < r := by omega
      rw [Finset.sum_map]; refine Finset.sum_eq_zero fun d _ ↦ ?_
      rcases mem_antitoneSumFinset.mp d.2 with ⟨hant, hsum⟩
      simp [durfeeChainTerm, hlt, hi1, hemb_val,
        antitone_zero_of_sum_lt hant (by omega) (by omega) (hsum.symm ▸ hS)]
    rw [hlow, zero_add]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_map, ← PowerSeries.coeff_mk n (fun n' ↦ (d_card r i m n' : R)),
      d_fixed_length_genFun R hr hi1 hir m]
    rcases eq_or_lt_of_le hir with hir_eq | hlt
    · obtain rfl := hir_eq.symm
      rw [Nat.sub_self, zero_add, durfeeChainSum_eq_self, map_sum]
      exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun d hd ↦ ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ ↦ by simp [durfeeChainTerm, hemb_val])
    · rw [Nat.add_comm (r - i) m, durfeeChainSum_lt R hi1 hlt, map_sum]
      exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun d hd ↦ ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ ↦ by simp [durfeeChainTerm, hlt, hi1, hemb_val])
  rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- Multi-sum `tsum` identity for $\sum_{n \ge 0} D_{r,i}(n) X^n$ over any Hausdorff topological
commutative ring `R` for $r \ge 2$ and $1 \le i \le r$. -/
theorem eq_D_durfee_genFun (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.mk (fun n ↦ (D_card r i n : R)) = ∑' d, durfeeChainTerm R r i d :=
  (hasSum_D_durfee_genFun R hr hi1 hir).tsum_eq.symm

end Papers.arxiv_2601_12048
