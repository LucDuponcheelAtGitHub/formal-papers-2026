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

public import Papers.arxiv_2601_12048.GordonIdentity
import PaperLib.Combinatorics.Enumerative.WeightedPartition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Section 3 Generating Series: Lemmas `\ref{black}`, `\ref{H}`, `\ref{red2}`, `\ref{G}`, and
`\ref{X}`

This module formalizes Section 3 generating-series identities (`\ref{black}`, `\ref{H}`,
`\ref{red2}`, `\ref{G}`, `\ref{lamdag}`, `\ref{X}`) of `arXiv:2601.12048`:
- Generating series of partitions with smallest part $k$ (`lemma_black`).
- Partial-sum identity $\sum_{k \ge m} q^k (q)_{k-1} = (q)_{m-1} - \mathbf{H}^{-1}$
  (`X_pow_dvd_sum_range_qPoch_sub`, `hasSum_lemma_H`).
- Generating series of partitions of length $\ge k$ with $k$-th smallest part $i_k$ (`lemma_red2`).
- Generating series $G_{r,\ell}(q)$ of green-restricted Gordon partitions $\mathcal{G}_{r,\ell}(n)$
  (`prop_G`), Remark `\ref{lamdag}` (`remark_lamdag`), and the $X_m$ column-sum identity
  (`X_pow_dvd_sum_range_X_m_column_sub`, `hasSum_lemma_X`).
-/

@[expose] public section

namespace Papers.arxiv_2601_12048

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Basic `R⟦X⟧` identities and unit/pentagonal helpers -/

theorem inv_H_series_mul_H_series (R : Type*) [CommRing R] :
    (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * H_series R = 1 :=
  (isUnit_H_series R).unit.inv_mul

theorem H_series_mul_inv_H_series (R : Type*) [CommRing R] :
    H_series R * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 :=
  (isUnit_H_series R).unit.mul_inv

@[simp]
theorem inv_H_series_eq_pentagonalSeries (R : Type*) [CommRing R] :
    (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = PowerSeries.pentagonalSeries R := by
  have hmul : H_series R * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      H_series R * PowerSeries.pentagonalSeries R := by
    rw [H_series_mul_inv_H_series, H_series_def, Nat.Partition.partitionSeries_mul_pentagonalSeries]
  exact (isUnit_H_series R).mul_left_cancel hmul

private theorem coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {N n : ℕ} {f : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f) (hn : n < N) :
    PowerSeries.coeff n f = 0 :=
  PowerSeries.X_pow_dvd_iff.mp h n hn

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {N n : ℕ} {f g : R⟦X⟧}
    (h : (PowerSeries.X : R⟦X⟧) ^ N ∣ f - g) (hn : n < N) :
    PowerSeries.coeff n f = PowerSeries.coeff n g :=
  sub_eq_zero.mp (map_sub (PowerSeries.coeff n) f g ▸ coeff_eq_zero_of_X_pow_dvd h hn)

theorem hasSum_of_X_pow_dvd_sub {R ι : Type*} [CommRing R] [TopologicalSpace R]
    (f : ι → R⟦X⟧) (g : R⟦X⟧)
    (hcut : ∀ n : ℕ, ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s →
      (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ (∑ i ∈ s, f i) - g) :
    HasSum f g := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  obtain ⟨s₀, hs₀⟩ := hcut n
  exact tendsto_atTop_of_eventually_const (i₀ := s₀) fun s hs ↦
    coeff_eq_of_X_pow_dvd_sub (hs₀ s hs) (Nat.lt_succ_self n)

theorem hasSum_nat_of_X_pow_dvd_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R⟦X⟧) (g : R⟦X⟧)
    (hvan : ∀ n k : ℕ, n + 1 ≤ k → (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ f k)
    (hpar : ∀ n N : ℕ, n < N →
      (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ (∑ k ∈ Finset.range N, f k) - g) :
    HasSum f g := by
  refine hasSum_of_X_pow_dvd_sub f g fun n ↦ ⟨Finset.range (n + 1), fun s hs ↦ ?_⟩
  let N := s.sup id + 1
  have hsN : s ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hdiff : (∑ k ∈ s, f k) - g =
      ((∑ k ∈ Finset.range N, f k) - g) - ∑ k ∈ Finset.range N \ s, f k := by
    rw [← Finset.sum_sdiff hsN]; ring
  rw [hdiff]
  refine dvd_sub (hpar n N (by
    have h0 : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hn_le : n ≤ s.sup id := Finset.le_sup (f := id) (hs h0)
    omega)) ?_
  refine Finset.dvd_sum fun k hk ↦ hvan n k ?_
  have hk_not : k ∉ Finset.range (n + 1) := fun hmem ↦ (Finset.mem_sdiff.mp hk).2 (hs hmem)
  rw [Finset.mem_range, not_lt] at hk_not
  exact hk_not

private theorem mul_one_sub_X_pow_eq_restricted (m : ℕ) :
    PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ)) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) =
      PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (m + 2 ≤ ·)) : ℤ)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (m + 1 ≤ ·),
    Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (m + 2 ≤ ·)]
  have hf_has : HasProd
      (fun i : ℕ ↦ if i = m then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) else 1)
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) := by
    simpa using hasProd_single m
      (f := fun i : ℕ ↦ if i = m then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) else 1)
      fun i hi ↦ ite_eq_right hi
  have hf_tprod : (∏' i : ℕ, if i = m then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) else 1) =
      1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) :=
    hf_has.tprod_eq
  have hmult_m := Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (m + 1 ≤ ·)
  rw [← hf_tprod, ← hmult_m.tprod_mul hf_has.multipliable]
  refine tprod_congr fun i ↦ ?_
  by_cases him : i = m
  · subst him
    simp only [show ¬ (i + 2 ≤ i + 1) by omega, le_rfl, ↓reduceIte]
    have hconst : ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)).constantCoeff = 0 := by
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero i)]
    have hpow : (fun j : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)) =
        fun j : ℕ ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j := by
      funext j; rw [pow_mul]
    rw [hpow]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hconst
  · have hle_iff : m + 2 ≤ i + 1 ↔ m + 1 ≤ i + 1 := by omega
    simp only [him, ↓reduceIte, mul_one]
    by_cases h1 : m + 1 ≤ i + 1
    · have h2 : m + 2 ≤ i + 1 := hle_iff.mpr h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ (m + 2 ≤ i + 1) := fun h ↦ h1 (hle_iff.mp h)
      simp only [h1, h2, ↓reduceIte]

private theorem X_pow_dvd_qPoch_series_sub_pentagonal (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ qPoch_series R k - PowerSeries.pentagonalSeries R := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  have hZ : PowerSeries.coeff n (qPoch_series ℤ k) =
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hmul : H_series ℤ * qPoch_series ℤ k =
        PowerSeries.mk fun m ↦ (#(Nat.Partition.restricted m (k + 1 ≤ ·)) : ℤ) := by
      clear hn
      induction k with
      | zero =>
        rw [qPoch_series_zero, mul_one, H_series_def, Nat.Partition.partitionSeries_eq_tprod ℤ,
          Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (1 ≤ ·)]
        exact tprod_congr fun i ↦ by simp
      | succ k ih =>
        rw [qPoch_series_succ, ← mul_assoc, ih]
        exact mul_one_sub_X_pow_eq_restricted k
    have hdiff_le : ∀ m < k + 1, PowerSeries.coeff m (H_series ℤ * qPoch_series ℤ k - 1) = 0 := by
      intro m hm
      rw [map_sub, sub_eq_zero, hmul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [↓reduceIte]
        have hcard1 : #(Nat.Partition.restricted 0 (k + 1 ≤ ·)) = 1 :=
          Finset.card_eq_one.mpr ⟨default, by
            ext p; simp [Nat.Partition.restricted, Subsingleton.elim p default]⟩
        rw [hcard1]; simp
      · simp only [hm0.ne', ↓reduceIte, Nat.cast_eq_zero]
        rw [Nat.Partition.restricted, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hp
        rcases Multiset.empty_or_exists_mem p.parts with h0 | ⟨x, hx⟩
        · have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
        · have := Nat.Partition.le_of_mem_parts hx
          have := hp x hx
          omega
    have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) ∣ H_series ℤ * qPoch_series ℤ k - 1 :=
      PowerSeries.X_pow_dvd_iff.mpr hdiff_le
    have hp : PowerSeries.pentagonalSeries ℤ * H_series ℤ = 1 := by
      rw [H_series_def]; exact Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ
    have hdvd2 : (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) ∣
        qPoch_series ℤ k - PowerSeries.pentagonalSeries ℤ := by
      have heq : qPoch_series ℤ k - PowerSeries.pentagonalSeries ℤ =
          PowerSeries.pentagonalSeries ℤ * (H_series ℤ * qPoch_series ℤ k - 1) := by
        calc qPoch_series ℤ k - PowerSeries.pentagonalSeries ℤ
            = (PowerSeries.pentagonalSeries ℤ * H_series ℤ) * qPoch_series ℤ k -
                PowerSeries.pentagonalSeries ℤ * 1 := by rw [hp, one_mul, mul_one]
          _ = PowerSeries.pentagonalSeries ℤ * (H_series ℤ * qPoch_series ℤ k - 1) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_right hdvd _
    exact sub_eq_zero.mp (map_sub (PowerSeries.coeff n) (qPoch_series ℤ k)
      (PowerSeries.pentagonalSeries ℤ) ▸ PowerSeries.X_pow_dvd_iff.mp hdvd2 n hn)
  have hmZ : PowerSeries.map (Int.castRingHom R) (qPoch_series ℤ k) = qPoch_series R k :=
    map_qPoch_series (Int.castRingHom R) k
  have hmP : PowerSeries.map (Int.castRingHom R) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries R := by
    ext m
    rw [PowerSeries.coeff_map]
    classical
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hm; simp
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero _ hm]
  rw [← hmZ, ← hmP, PowerSeries.coeff_map, PowerSeries.coeff_map, hZ]

/-! ### 2. `Lemma \ref{black}`: partitions with smallest part `k` -/

/-- Cardinality of partitions of $n$ whose smallest part is `k` (for $k \ge 1$). -/
def smallestPartCount (k n : ℕ) : ℕ :=
  #{p : n.Partition | (ascParts p).headD 0 = k}

theorem smallestPartCount_def (k n : ℕ) :
    smallestPartCount k n = #{p : n.Partition | (ascParts p).headD 0 = k} := rfl

/-- Bijection between partitions of $n$ with smallest part $k \ge 1$ and partitions of $n - k$
with all parts $\ge k$ (for $k \le n$). -/
theorem smallestPartCount_eq_card_ge {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    smallestPartCount k n = #{q : (n - k).Partition | ∀ x ∈ q.parts, k ≤ x} := by
  rw [smallestPartCount]
  refine Finset.card_bij
    (fun p hp ↦
      have hp' := (Finset.mem_filter.mp hp).2
      have hmem : k ∈ p.parts := by
        rw [← mem_ascParts_iff]
        cases h : ascParts p with
        | nil => simp only [h, List.headD_nil] at hp'; omega
        | cons a as =>
          simp only [h, List.headD_cons] at hp'; subst hp'; exact List.mem_cons_self
      Nat.Partition.partitionWithPartEquiv hk hkn ⟨p, hmem⟩)
    (fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.Partition.partitionWithPartEquiv_apply_parts]
      intro x hx
      have hxm : x ∈ ascParts p := mem_ascParts_iff.mpr (Multiset.mem_of_mem_erase hx)
      cases h : ascParts p with
      | nil => rw [h] at hxm; simp at hxm
      | cons a as =>
        simp only [h, List.headD_cons] at hp'
        subst hp'
        rcases List.mem_cons.mp (h ▸ hxm) with rfl | hmem'
        · exact le_rfl
        · exact (List.pairwise_cons.mp (h ▸ pairwise_le_ascParts p)).1 x hmem')
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hmem1 : k ∈ p₁.parts := by
        rw [← mem_ascParts_iff]
        cases h : ascParts p₁ with
        | nil =>
          have hp' := (Finset.mem_filter.mp hp₁).2; simp only [h, List.headD_nil] at hp'; omega
        | cons a as =>
          have hp' := (Finset.mem_filter.mp hp₁).2
          simp only [h, List.headD_cons] at hp'; subst hp'; exact List.mem_cons_self
      have hmem2 : k ∈ p₂.parts := by
        rw [← mem_ascParts_iff]
        cases h : ascParts p₂ with
        | nil =>
          have hp' := (Finset.mem_filter.mp hp₂).2; simp only [h, List.headD_nil] at hp'; omega
        | cons a as =>
          have hp' := (Finset.mem_filter.mp hp₂).2
          simp only [h, List.headD_cons] at hp'; subst hp'; exact List.mem_cons_self
      have hp_eq : (Nat.Partition.partitionWithPartEquiv hk hkn ⟨p₁, hmem1⟩).parts =
          (Nat.Partition.partitionWithPartEquiv hk hkn ⟨p₂, hmem2⟩).parts :=
        congrArg Nat.Partition.parts heq
      simp only [Nat.Partition.partitionWithPartEquiv_apply_parts] at hp_eq
      ext1
      rw [← Multiset.cons_erase hmem1, ← Multiset.cons_erase hmem2, hp_eq])
    (fun q hq ↦ by
      have hq' := (Finset.mem_filter.mp hq).2
      let p : n.Partition :=
        { parts := k ::ₘ q.parts
          parts_pos := fun {_} hx ↦
            (Multiset.mem_cons.mp hx).elim (fun h ↦ h.symm ▸ hk) q.parts_pos
          parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega }
      have hhead : (ascParts p).headD 0 = k := by
        cases h : ascParts p with
        | nil =>
          have hlen := congrArg List.length h
          rw [length_ascParts] at hlen
          simp [p] at hlen
        | cons a as =>
          have ha_mem : a ∈ p.parts := mem_ascParts_iff.mp (h ▸ List.mem_cons_self)
          have hk_mem : k ∈ ascParts p := mem_ascParts_iff.mpr (Multiset.mem_cons_self k q.parts)
          have hk_le : a ≤ k := by
            rcases List.mem_cons.mp (h ▸ hk_mem) with rfl | hmem'
            · exact le_rfl
            · exact (List.pairwise_cons.mp (h ▸ pairwise_le_ascParts p)).1 k hmem'
          have ha_ge : k ≤ a := (Multiset.mem_cons.mp ha_mem).elim (fun h ↦ h ▸ le_rfl) (hq' a)
          simp only [List.headD_cons]; omega
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead⟩, ?_⟩
      ext1; simp [Nat.Partition.partitionWithPartEquiv_apply_parts, p])

theorem smallestPartCount_eq_zero_of_lt {k n : ℕ} (hk : 1 ≤ k) (hnk : n < k) :
    smallestPartCount k n = 0 := by
  rw [smallestPartCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  cases h : ascParts p with
  | nil => simp [h] at hp; omega
  | cons a as =>
    simp only [h, List.headD_cons] at hp
    subst hp
    have hmem : a ∈ p.parts := mem_ascParts_iff.mp (h ▸ List.mem_cons_self)
    have := Nat.Partition.le_of_mem_parts hmem
    omega

/-- Generating series of partitions with all parts $\ge k$ ($k \ge 1$) equals
$\mathbf{H} \cdot (q)_{k-1} = \prod_{j \ge k} (1 - q^j)^{-1}$. -/
theorem ge_part_genFun (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (#{q : n.Partition | ∀ x ∈ q.parts, k ≤ x} : R)) =
      H_series R * qPoch_series R (k - 1) := by
  have hZ : PowerSeries.mk (fun n ↦ (#{q : n.Partition | ∀ x ∈ q.parts, k ≤ x} : ℤ)) =
      H_series ℤ * qPoch_series ℤ (k - 1) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hpow : ∀ m : ℕ,
        PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ)) =
          H_series ℤ * qPoch_series ℤ m := fun m ↦ by
      induction m with
      | zero =>
        rw [Nat.zero_add, qPoch_series_zero, mul_one, H_series_def,
          Nat.Partition.partitionSeries_eq_tprod ℤ,
          Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (1 ≤ ·)]
        exact tprod_congr fun i ↦ by simp
      | succ m ih =>
        rw [qPoch_series_succ, ← mul_assoc, ← ih]
        exact (mul_one_sub_X_pow_eq_restricted m).symm
    have hkm : (k - 1) + 1 = k := by omega
    have hres : (PowerSeries.mk fun n ↦ (#{q : n.Partition | ∀ x ∈ q.parts, k ≤ x} : ℤ)) =
        PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n ((k - 1) + 1 ≤ ·)) : ℤ) := by
      ext n; simp only [PowerSeries.coeff_mk, hkm]; rfl
    rw [hres]
    exact hpow (k - 1)
  have happly := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hLHS : PowerSeries.map (Int.castRingHom R)
      (PowerSeries.mk (fun n ↦ (#{q : n.Partition | ∀ x ∈ q.parts, k ≤ x} : ℤ))) =
      PowerSeries.mk (fun n ↦ (#{q : n.Partition | ∀ x ∈ q.parts, k ≤ x} : R)) := by
    ext n; simp
  rw [hLHS, map_mul, H_series_def, Nat.Partition.map_partitionSeries, ← H_series_def,
    map_qPoch_series] at happly
  exact happly

/-- **Lemma `\ref{black}`**: for any $k \ge 1$, the generating series of partitions whose smallest
part equals $k$ is $q^k (q)_{k-1} \mathbf{H} = \frac{q^k}{\prod_{j \ge k}(1 - q^j)}$. -/
theorem lemma_black (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (smallestPartCount k n : R)) =
      PowerSeries.X ^ k * (H_series R * qPoch_series R (k - 1)) := by
  rw [← ge_part_genFun R hk]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with hkn
  · rw [smallestPartCount_eq_card_ge hk hkn]
  · rw [smallestPartCount_eq_zero_of_lt hk (not_le.mp hkn), Nat.cast_zero]

/-! ### 3. `Lemma \ref{H}`: $\sum_{k \ge m} q^k (q)_{k-1} = (q)_{m-1} - \mathbf{H}^{-1}$ -/

/-- Finite-cutoff congruence for `Lemma \ref{H}` in an arbitrary commutative ring `R`:
for $m \ge 1$ and $N > n$,
$X^{n+1} \mid \sum_{k=0}^{N-1} q^{m+k} (q)_{m+k-1} - \bigl((q)_{m-1} - \mathbf{H}^{-1}\bigr)$. -/
theorem X_pow_dvd_sum_range_qPoch_sub (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    {n N : ℕ} (hN : n < N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ k ∈ Finset.range N, (PowerSeries.X : R⟦X⟧) ^ (m + k) * qPoch_series R (m + k - 1)) -
        (qPoch_series R (m - 1) - (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      (PowerSeries.X : R⟦X⟧) ^ (m + k) * qPoch_series R (m + k - 1) =
      qPoch_series R (m - 1) - qPoch_series R (m - 1 + M) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show m + M - 1 = m - 1 + M by omega,
        show m + M = (m - 1 + M) + 1 by omega, show m - 1 + (M + 1) = (m - 1 + M) + 1 by omega,
        qPoch_series_succ]
      ring
  rw [htel N, inv_H_series_eq_pentagonalSeries, show qPoch_series R (m - 1) -
      qPoch_series R (m - 1 + N) - (qPoch_series R (m - 1) - PowerSeries.pentagonalSeries R) =
    -(qPoch_series R (m - 1 + N) - PowerSeries.pentagonalSeries R) by ring]
  exact dvd_neg.mpr ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ m - 1 + N + 1)).trans
    (X_pow_dvd_qPoch_series_sub_pentagonal R (m - 1 + N)))

/-- **Lemma `\ref{H}`**: for every $m \ge 1$ and commutative topological ring $R$,
$\sum_{k \ge 0} X^{m + k} (q)_{m + k - 1} = (q)_{m - 1} - \mathbf{H}^{-1}$ in $R\llbracket X
\rrbracket$ (formal version of $\sum_{k \ge m} q^k (q)_{k-1} = (q)_{m-1} - \mathbf{H}^{-1}$). -/
theorem hasSum_lemma_H (R : Type*) [CommRing R] [TopologicalSpace R] {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (m + k) * qPoch_series R (m + k - 1))
      (qPoch_series R (m - 1) - (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) :=
  hasSum_nat_of_X_pow_dvd_sub _ _
    (fun _ k hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega)) _)
    (fun _ _ hN ↦ X_pow_dvd_sum_range_qPoch_sub R hm hN)

/-! ### 4. `Lemma \ref{red2}`: partitions of length $\ge k$ with $k$-th smallest part $i_k$ -/

/-- Number of ordinary partitions of $n$ having length at least $k$ and whose $k$-th smallest part
equals $i_k$ (`1`-indexed). -/
def kthSmallestPartCount (k ik n : ℕ) : ℕ :=
  #{p : n.Partition | k ≤ p.parts.card ∧ (ascParts p).getD (k - 1) 0 = ik}

theorem kthSmallestPartCount_def (k ik n : ℕ) :
    kthSmallestPartCount k ik n =
      #{p : n.Partition | k ≤ p.parts.card ∧ (ascParts p).getD (k - 1) 0 = ik} := rfl

private theorem drop_eq_getElem_cons_tail {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a as => simp
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a as =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp only [List.length_cons] at hi; omega)

private theorem kthSmallestPartCount_eq_zero_of_lt {k ik n : ℕ} (hk : 1 ≤ k) (_hik : 1 ≤ ik)
    (hlt : n < k + ik - 1) : kthSmallestPartCount k ik n = 0 := by
  rw [kthSmallestPartCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨hlen, hik_eq⟩
  have hlt_len : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
  rw [List.getD_eq_getElem _ _ hlt_len] at hik_eq
  have hdrop : (ascParts p).drop (k - 1) = (ascParts p)[k - 1] :: (ascParts p).drop k := by
    simpa [Nat.sub_add_cancel hk] using drop_eq_getElem_cons_tail hlt_len
  have hsplit := congrArg List.sum (List.take_append_drop (k - 1) (ascParts p))
  rw [List.sum_append, sum_ascParts, hdrop, List.sum_cons, hik_eq] at hsplit
  have htake_ge : k - 1 ≤ ((ascParts p).take (k - 1)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have := hl x List.mem_cons_self
        have := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
        simp; omega
    have hlen_take : ((ascParts p).take (k - 1)).length = k - 1 := by
      rw [List.length_take, length_ascParts]; omega
    calc k - 1 = ((ascParts p).take (k - 1)).length := hlen_take.symm
      _ ≤ ((ascParts p).take (k - 1)).sum :=
        h1 ((ascParts p).take (k - 1)) fun x hx ↦ pos_of_mem_ascParts (List.mem_of_mem_take hx)
  omega

private theorem kthSmallestPartCount_eq_sum_triple {k ik n : ℕ} (hk : 1 ≤ k) (hik : 1 ≤ ik)
    (hle : k + ik - 1 ≤ n) :
    kthSmallestPartCount k ik n =
      ∑ ab ∈ Finset.antidiagonal (n - (k + ik - 1)),
        #{μ : ab.1.Partition | ∀ x ∈ μ.parts, ik ≤ x} *
          rectPartitionCard (k - 1) (ik - 1) ab.2 := by
  rw [kthSmallestPartCount]
  let Pset : Finset n.Partition :=
    Finset.univ.filter fun p ↦ k ≤ p.parts.card ∧ (ascParts p).getD (k - 1) 0 = ik
  change #Pset = _
  let splitLen (p : n.Partition) : ℕ × ℕ :=
    (((ascParts p).drop k).sum, (((ascParts p).take (k - 1)).map (· - 1)).sum)
  have hmaps : ∀ p ∈ Pset, splitLen p ∈ Finset.antidiagonal (n - (k + ik - 1)) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlen, hik_eq⟩
    have hlt_len : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
    rw [List.getD_eq_getElem _ _ hlt_len] at hik_eq
    have hdrop : (ascParts p).drop (k - 1) = (ascParts p)[k - 1] :: (ascParts p).drop k := by
      simpa [Nat.sub_add_cancel hk] using drop_eq_getElem_cons_tail hlt_len
    have hsplit := congrArg List.sum (List.take_append_drop (k - 1) (ascParts p))
    rw [List.sum_append, sum_ascParts, hdrop, List.sum_cons, hik_eq] at hsplit
    have htk_ge : ∀ x ∈ (ascParts p).take (k - 1), 1 ≤ x :=
      fun x hx ↦ pos_of_mem_ascParts (List.mem_of_mem_take hx)
    have htk_len : ((ascParts p).take (k - 1)).length = k - 1 := by
      rw [List.length_take, length_ascParts]; omega
    have hsum_sub : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map (· - 1)).sum + l.length = l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        have := hl x List.mem_cons_self
        have := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
        simp; omega
    have hs := hsum_sub _ htk_ge
    rw [htk_len] at hs
    rw [Finset.mem_antidiagonal]
    dsimp only [splitLen]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  change #(_) = #{μ : n₁.Partition | ∀ x ∈ μ.parts, ik ≤ x} * rectPartitionCard (k - 1) (ik - 1) n₂
  rw [rectPartitionCard_def, ← Finset.card_product]
  let toTriple (p : n.Partition) (hp : p ∈ Pset.filter (fun p ↦ splitLen p = (n₁, n₂))) :
      n₁.Partition × n₂.Partition :=
    have hp_ab := (Finset.mem_filter.mp hp).2
    (⟨↑((ascParts p).drop k),
      fun {_} hx ↦ pos_of_mem_ascParts (List.mem_of_mem_drop (Multiset.mem_coe.mp hx)),
      by simpa using (Prod.mk.inj hp_ab).1⟩,
     ⟨↑((((ascParts p).take (k - 1)).map (· - 1)).filter (0 < ·)),
      fun {_} hx ↦ by simpa using (List.mem_filter.mp (Multiset.mem_coe.mp hx)).2,
      by
        have hsum_filt : ∀ l : List ℕ, (l.filter (0 < ·)).sum = l.sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.filter_cons]; split_ifs with h
            · simp [ih]
            · rw [decide_eq_true_eq] at h; simp [show x = 0 by omega, ih]
        simpa [hsum_filt] using (Prod.mk.inj hp_ab).2⟩)
  refine Finset.card_bij toTriple
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, _⟩
      rcases (Finset.mem_filter.mp hpP).2 with ⟨hlen, hik_eq⟩
      have hlt_len : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
      rw [List.getD_eq_getElem _ _ hlt_len] at hik_eq
      have hpair := List.pairwise_iff_getElem.mp (pairwise_le_ascParts p)
      simp only [toTriple, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x hx ↦ ?_, (List.length_filter_le _ _).trans (by
          simp [List.length_take, length_ascParts]), fun x hx ↦ ?_⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Multiset.mem_coe.mp hx)
        rw [List.getElem_drop]
        rw [List.length_drop, length_ascParts] at hidx
        have hlt_k : k + idx < (ascParts p).length := by rw [length_ascParts]; omega
        rw [← hik_eq]
        exact hpair (k - 1) (k + idx) hlt_len hlt_k (by omega)
      · rcases List.mem_map.mp (List.mem_filter.mp (Multiset.mem_coe.mp hx)).1 with ⟨y, hy, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        rw [List.length_take, length_ascParts] at hidx
        rw [List.getElem_take, ← hik_eq]
        have hle_y := hpair idx (k - 1) (by rw [length_ascParts]; omega) hlt_len (by omega)
        omega)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1 with ⟨_, hlen₁, hik₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1 with ⟨_, hlen₂, hik₂⟩
      have hlt₁ : k - 1 < (ascParts p₁).length := by rw [length_ascParts]; omega
      have hlt₂ : k - 1 < (ascParts p₂).length := by rw [length_ascParts]; omega
      rw [List.getD_eq_getElem _ _ hlt₁] at hik₁
      rw [List.getD_eq_getElem _ _ hlt₂] at hik₂
      have hdrop_eq : (ascParts p₁).drop k = (ascParts p₂).drop k := by
        have h := congrArg Nat.Partition.parts (Prod.mk.inj heq).1
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
          ((pairwise_le_ascParts p₁).sublist (List.drop_sublist _ _))
          ((pairwise_le_ascParts p₂).sublist (List.drop_sublist _ _))
          (Multiset.coe_eq_coe.mp h)
      have hfilt_eq : (((ascParts p₁).take (k - 1)).map (· - 1)).filter (0 < ·) =
          (((ascParts p₂).take (k - 1)).map (· - 1)).filter (0 < ·) := by
        have h := congrArg Nat.Partition.parts (Prod.mk.inj heq).2
        have hsort₁ :
            List.Pairwise (fun x1 x2 : ℕ ↦ x1 ≤ x2)
              ((((ascParts p₁).take (k - 1)).map (· - 1)).filter (0 < ·)) :=
          (((pairwise_le_ascParts p₁).sublist (List.take_sublist _ _)).map (· - 1)
            (fun _ _ hsub ↦ Nat.sub_le_sub_right hsub 1)).filter _
        have hsort₂ :
            List.Pairwise (fun x1 x2 : ℕ ↦ x1 ≤ x2)
              ((((ascParts p₂).take (k - 1)).map (· - 1)).filter (0 < ·)) :=
          (((pairwise_le_ascParts p₂).sublist (List.take_sublist _ _)).map (· - 1)
            (fun _ _ hsub ↦ Nat.sub_le_sub_right hsub 1)).filter _
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
          hsort₁ hsort₂ (Multiset.coe_eq_coe.mp h)
      have htake_eq : (ascParts p₁).take (k - 1) = (ascParts p₂).take (k - 1) := by
        have hrec : ∀ {l : List ℕ} {m : ℕ}, l.Pairwise (· ≤ ·) → (∀ x ∈ l, 1 ≤ x) → l.length = m →
            l = List.replicate (m - ((l.map (· - 1)).filter (0 < ·)).length) 1 ++
              ((l.map (· - 1)).filter (0 < ·)).map (· + 1) := by
          intro l m hl_sort hl_pos hl_len
          induction l generalizing m with
          | nil => simp at hl_len; simp [← hl_len]
          | cons a as ih =>
            obtain ⟨ha_le, has_sort⟩ := List.pairwise_cons.mp hl_sort
            have ha1 := hl_pos a List.mem_cons_self
            by_cases ha_eq : a = 1
            · subst ha_eq
              have hlen_le : ((as.map (· - 1)).filter (0 < ·)).length ≤ as.length :=
                (List.length_filter_le _ _).trans_eq (List.length_map _)
              simp only [List.map_cons, Nat.sub_self, List.filter_cons, lt_self_iff_false,
                decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [show m - ((as.map (· - 1)).filter (0 < ·)).length =
                  (as.length - ((as.map (· - 1)).filter (0 < ·)).length) + 1 by
                  simp only [List.length_cons] at hl_len; omega,
                List.replicate_succ, List.cons_append]
              congr 1
              exact @ih as.length has_sort (fun x hx ↦ hl_pos x (List.mem_cons_of_mem _ hx)) rfl
            · have hall_gt : ∀ x ∈ a :: as, 2 ≤ x := fun x hx ↦ by
                rcases List.mem_cons.mp hx with rfl | hmem
                · omega
                · have := ha_le x hmem; omega
              have hfilt_all : ((a :: as).map (· - 1)).filter (0 < ·) = (a :: as).map (· - 1) :=
                List.filter_eq_self.mpr fun z hz ↦ by
                  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
                  have := hall_gt x hx; simp; omega
              rw [hfilt_all, List.length_map, hl_len, Nat.sub_self, List.replicate_zero,
                List.nil_append, List.map_map]
              have hmap_eq : List.map ((· + 1) ∘ (· - 1)) (a :: as) =
                  List.map id (a :: as) := by
                refine List.map_congr_left fun x hx ↦ ?_
                have hx2 := hall_gt x hx
                change (x - 1) + 1 = x
                omega
              rw [List.map_id] at hmap_eq
              exact hmap_eq.symm
        have hl1 : ((ascParts p₁).take (k - 1)).length = k - 1 := by
          rw [List.length_take, length_ascParts]; omega
        have hl2 : ((ascParts p₂).take (k - 1)).length = k - 1 := by
          rw [List.length_take, length_ascParts]; omega
        rw [hrec ((pairwise_le_ascParts p₁).sublist (List.take_sublist _ _))
            (fun x hx ↦ pos_of_mem_ascParts (List.mem_of_mem_take hx)) hl1,
          hrec ((pairwise_le_ascParts p₂).sublist (List.take_sublist _ _))
            (fun x hx ↦ pos_of_mem_ascParts (List.mem_of_mem_take hx)) hl2,
          hfilt_eq]
      have hcons_eq : (ascParts p₁).drop (k - 1) = (ascParts p₂).drop (k - 1) := by
        have hd1 : (ascParts p₁).drop (k - 1) = (ascParts p₁)[k - 1] :: (ascParts p₁).drop k := by
          simpa [Nat.sub_add_cancel hk] using drop_eq_getElem_cons_tail hlt₁
        have hd2 : (ascParts p₂).drop (k - 1) = (ascParts p₂)[k - 1] :: (ascParts p₂).drop k := by
          simpa [Nat.sub_add_cancel hk] using drop_eq_getElem_cons_tail hlt₂
        rw [hd1, hd2, hik₁, hik₂, hdrop_eq]
      have hasc_eq : ascParts p₁ = ascParts p₂ := by
        rw [← List.take_append_drop (k - 1) (ascParts p₁),
          ← List.take_append_drop (k - 1) (ascParts p₂), htake_eq, hcons_eq]
      ext1
      rw [← Multiset.sort_eq (r := (· ≤ ·)) p₁.parts, ← Multiset.sort_eq (r := (· ≤ ·)) p₂.parts]
      exact congrArg Multiset.ofList hasc_eq)
    (fun μγ hμγ ↦ by
      rcases μγ with ⟨μ, γ⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hμγ
      rcases hμγ with ⟨hμ_ge, hγ_len, hγ_le⟩
      let low := List.replicate (k - 1 - γ.parts.card) 1 ++ (ascParts γ).map (· + 1)
      let full := low ++ [ik] ++ ascParts μ
      have hlow_len : low.length = k - 1 := by
        dsimp only [low]
        rw [List.length_append, List.length_replicate, List.length_map, length_ascParts]
        omega
      have hlow_sum : low.sum = n₂ + (k - 1) := by
        dsimp only [low]
        rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
        have hm_sum : ((ascParts γ).map (· + 1)).sum = n₂ + γ.parts.card := by
          have hadd : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ih => simp [ih]; omega
          rw [hadd (ascParts γ), sum_ascParts, length_ascParts]
        rw [hm_sum]
        omega
      have hfull_sum : full.sum = n := by
        dsimp only [full]
        rw [List.sum_append, List.sum_append, List.sum_singleton, hlow_sum, sum_ascParts]
        omega
      have hfull_pos : ∀ z : ℕ, z ∈ full → 0 < z := by
        intro z hz
        dsimp only [full, low] at hz
        rw [List.mem_append, List.mem_append, List.mem_append, List.mem_replicate,
          List.mem_map, List.mem_singleton] at hz
        rcases hz with ((⟨_, rfl⟩ | ⟨y, _, rfl⟩) | rfl) | hxμ
        · omega
        · omega
        · exact hik
        · exact pos_of_mem_ascParts hxμ
      have hfull_sort : full.Pairwise (· ≤ ·) := by
        have hlow_le : ∀ z : ℕ, z ∈ low → z ≤ ik := by
          intro z hz
          dsimp only [low] at hz
          rw [List.mem_append, List.mem_replicate, List.mem_map] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
          · exact hik
          · have := hγ_le y (mem_ascParts_iff.mp hy); omega
        have hlow_sort : low.Pairwise (· ≤ ·) := by
          dsimp only [low]
          rw [List.pairwise_append]
          refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
            (pairwise_le_ascParts γ).map (· + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1), ?_⟩
          intro a ha b hb
          rw [List.mem_replicate] at ha
          rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
          omega
        dsimp only [full]
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hlow_sort, List.pairwise_singleton _ _, fun a ha b hb ↦ by
            rw [List.mem_singleton] at hb; subst hb; exact hlow_le a ha⟩,
          pairwise_le_ascParts μ, ?_⟩
        intro a ha b hb
        have hb_ge : ik ≤ b := hμ_ge b (mem_ascParts_iff.mp hb)
        rcases List.mem_append.mp ha with hal | har
        · exact (hlow_le a hal).trans hb_ge
        · rw [List.mem_singleton] at har; subst har; exact hb_ge
      let p : n.Partition :=
        { parts := ↑full
          parts_pos := fun {z} hz ↦ hfull_pos z (Multiset.mem_coe.mp hz)
          parts_sum := by simpa using hfull_sum }
      have hp_asc : ascParts p = full :=
        List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
          (pairwise_le_ascParts p) hfull_sort (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
      have hget_ik : (ascParts p)[k - 1]'(by rw [hp_asc]; simp [full, hlow_len]) = ik := by
        have hidx : k - 1 < full.length := by simp [full, hlow_len]
        have heq1 : (ascParts p)[k - 1]'(by rw [hp_asc]; exact hidx) = full[k - 1]'hidx := by
          congr 1
        refine heq1.trans ?_
        have hidx2 : k - 1 < (low ++ ([ik] ++ ascParts μ)).length := by simp [hlow_len]
        calc full[k - 1]'hidx = (low ++ ([ik] ++ ascParts μ))[k - 1]'hidx2 := by
              congr 1; simp [full, List.append_assoc]
          _ = ([ik] ++ ascParts μ)[k - 1 - low.length]'(by rw [hlow_len]; simp) := by
              rw [List.getElem_append_right (by omega)]
          _ = ik := by simp [hlow_len]
      have hdrop_k : (ascParts p).drop k = ascParts μ := by
        rw [hp_asc]
        dsimp only [full]
        rw [List.append_assoc, show low ++ ([ik] ++ ascParts μ) = (low ++ [ik]) ++ ascParts μ by
            rw [← List.append_assoc],
          show (k : ℕ) = (low ++ [ik]).length by simp [hlow_len]; omega, List.drop_left]
      have htake_km1 : (ascParts p).take (k - 1) = low := by
        rw [hp_asc]
        dsimp only [full]
        rw [List.append_assoc, ← hlow_len, List.take_left]
      have hfilt_eq : (low.map (· - 1)).filter (0 < ·) = ascParts γ := by
        dsimp only [low]
        rw [List.map_append, List.filter_append, List.map_replicate, Nat.sub_self,
          List.filter_eq_nil_iff.mpr fun _ hz ↦ by
            rcases List.mem_replicate.mp hz with ⟨_, rfl⟩; simp,
          List.nil_append, List.map_map]
        have hmap_id : ((ascParts γ).map ((· - 1) ∘ (· + 1))) = ascParts γ :=
          (List.map_congr_left fun x _ ↦ Nat.add_sub_cancel x 1).trans (List.map_id _)
        rw [hmap_id]
        exact List.filter_eq_self.mpr fun x hx ↦
          decide_eq_true (pos_of_mem_ascParts hx)
      have hp_mem : p ∈ Pset.filter (fun p ↦ splitLen p = (n₁, n₂)) := by
        simp only [Finset.mem_filter, Pset, Finset.mem_univ, true_and, splitLen]
        have hlen_p : k ≤ p.parts.card := by
          rw [← length_ascParts, hp_asc]
          simp [full, hlow_len]; omega
        have hlt_p : k - 1 < (ascParts p).length := by rw [length_ascParts]; omega
        refine ⟨⟨hlen_p, ?_⟩, Prod.ext ?_ ?_⟩
        · rw [List.getD_eq_getElem _ _ hlt_p, hget_ik]
        · rw [hdrop_k, sum_ascParts]
        · rw [htake_km1]
          have hsum_filt : (low.map (· - 1)).sum = ((low.map (· - 1)).filter (0 < ·)).sum := by
            clear hfilt_eq
            induction low.map (· - 1) with
            | nil => simp
            | cons x xs ih =>
              rw [List.filter_cons]; split_ifs with h
              · simp [ih]
              · rw [decide_eq_true_eq] at h; simp [show x = 0 by omega, ih]
          rw [hsum_filt, hfilt_eq, sum_ascParts]
      refine ⟨p, hp_mem, ?_⟩
      dsimp only [toTriple]
      refine Prod.ext ?_ ?_
      · ext1
        change ↑((ascParts p).drop k) = μ.parts
        rw [hdrop_k, ascParts_def, Multiset.sort_eq]
      · ext1
        change ↑((((ascParts p).take (k - 1)).map (· - 1)).filter (0 < ·)) = γ.parts
        rw [htake_km1, hfilt_eq, ascParts_def, Multiset.sort_eq])

/-- **Lemma `\ref{red2}`**: for $k, i_k \ge 1$, the generating series of ordinary partitions of
length at least $k$ whose $k$-th smallest part equals $i_k$ is
$\mathbf{H} \cdot q^{k + i_k - 1} \frac{(q)_{k + i_k - 2}}{(q)_{k - 1}}$. -/
theorem lemma_red2 (R : Type*) [CommRing R] {k ik : ℕ} (hk : 1 ≤ k) (hik : 1 ≤ ik) :
    PowerSeries.mk (fun n ↦ (kthSmallestPartCount k ik n : R)) =
      H_series R *
        ((PowerSeries.X : R⟦X⟧) ^ (k + ik - 1) * qPoch_series R (k + ik - 2) *
          invQPochSeries R (k - 1)) := by
  have hrhs : H_series R *
      ((PowerSeries.X : R⟦X⟧) ^ (k + ik - 1) * qPoch_series R (k + ik - 2) *
        invQPochSeries R (k - 1)) =
      PowerSeries.X ^ (k + ik - 1) *
        ((H_series R * qPoch_series R (ik - 1)) *
          PowerSeries.mk (fun n ↦ (rectPartitionCard (k - 1) (ik - 1) n : R))) := by
    rw [qBinom_partition_genFun_qBinom R (k - 1) (ik - 1),
      qBinom_X_eq_qPoch_mul_inv R (k - 1) (ik - 1)]
    have hadd : (k - 1) + (ik - 1) = k + ik - 2 := by omega
    rw [hadd]
    calc H_series R * ((PowerSeries.X : R⟦X⟧) ^ (k + ik - 1) * qPoch_series R (k + ik - 2) *
            invQPochSeries R (k - 1))
        = PowerSeries.X ^ (k + ik - 1) *
            ((H_series R * (qPoch_series R (ik - 1) * invQPochSeries R (ik - 1))) *
              (qPoch_series R (k + ik - 2) * invQPochSeries R (k - 1))) := by
          rw [qPoch_series_mul_invQPochSeries, mul_one]; ring
      _ = _ := by ring
  rw [hrhs, ← ge_part_genFun R hik]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [kthSmallestPartCount_eq_sum_triple hk hik hle, PowerSeries.coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp [rectPartitionCard_def]
  · rw [kthSmallestPartCount_eq_zero_of_lt hk hik (not_le.mp hle), Nat.cast_zero]

/-! ### 5. `Proposition \ref{G}`, `Remark \ref{lamdag}`, and `Lemma \ref{X}` -/

/-- Additive cardinality balance
$G_{r,\ell}(n) + \sum_{i = 1}^{r - 1} b_{r,i}(\ell + i, n) = \sum_{m = 0}^{\ell + r - 1}
b_{r,r}(m, n)$ from the proof of `Proposition \ref{G}` (`r ≥ 2`). -/
theorem G_card_add_sum_b_card {r : ℕ} (hr : 2 ≤ r) (l n : ℕ) :
    G_card r l n + ∑ i ∈ Finset.Icc 1 (r - 1), b_card r i (l + i) n =
      ∑ m ∈ Finset.range (l + r), b_card r r m n := by
  have hdisj_i : ∀ i : ℕ, 1 ≤ i → i ≤ r →
      #{p : n.Partition | isGordonB r r p ∧ p.parts.count 1 = i - 1 ∧
          p.parts.card - p.parts.count 1 ≤ l} =
        ∑ m ∈ Finset.range (l + i), (b_card r i m n - b_card r (i - 1) m n) := by
    intro i hi1 hir
    have hsplit : ∀ m : ℕ, b_card r i m n =
        b_card r (i - 1) m n +
          #{p : n.Partition | isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1} := by
      intro m
      rcases eq_or_ne i 1 with rfl | hi_ne
      · rw [Nat.sub_self, b_card_zero_i, zero_add, b_card_def]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hB, hm⟩ ↦ ⟨hB, hm, by
            have hc := (isGordonB_iff.mp hB).1
            rw [count_descParts] at hc
            omega⟩,
          fun ⟨hB, hm, _⟩ ↦ ⟨hB, hm⟩⟩
      · have hi2 : 2 ≤ i := by omega
        rw [b_card_def]
        have hu : (Finset.univ.filter fun p : n.Partition ↦ isGordonB r i p ∧ p.parts.card = m) =
            (Finset.univ.filter fun p : n.Partition ↦
              isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 ≤ i - 2) ∪
            (Finset.univ.filter fun p : n.Partition ↦
              isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨hB, hm⟩
            have hc := (isGordonB_iff.mp hB).1
            rw [count_descParts] at hc
            by_cases h1 : p.parts.count 1 = i - 1
            · exact Or.inr ⟨hB, hm, h1⟩
            · exact Or.inl ⟨hB, hm, by omega⟩
          · rintro (⟨hB, hm, _⟩ | ⟨hB, hm, _⟩) <;> exact ⟨hB, hm⟩
        have hd : Disjoint
            (Finset.univ.filter fun p : n.Partition ↦
              isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 ≤ i - 2)
            (Finset.univ.filter fun p : n.Partition ↦
              isGordonB r i p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2
          rcases h1 with ⟨_, _, hle⟩
          rcases h2 with ⟨_, _, heq⟩
          omega
        rw [hu, Finset.card_union_of_disjoint hd]
        congr 1
        rw [b_card_def]; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, isGordonList_iff,
          count_descParts]
        exact ⟨fun ⟨⟨_, hl⟩, hm, hle⟩ ↦ ⟨⟨by omega, hl⟩, hm⟩,
          fun ⟨⟨hc, hl⟩, hm⟩ ↦ ⟨⟨by omega, hl⟩, hm, by omega⟩⟩
    have hdiff : ∀ m : ℕ, b_card r i m n - b_card r (i - 1) m n =
        #{p : n.Partition | isGordonB r r p ∧ p.parts.card = m ∧ p.parts.count 1 = i - 1} :=
      fun m ↦ by
        rw [hsplit m, Nat.add_sub_cancel_left]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff, isGordonList_iff,
          count_descParts]
        exact ⟨fun ⟨⟨_, hl⟩, hm, hc⟩ ↦ ⟨⟨by omega, hl⟩, hm, hc⟩,
          fun ⟨⟨_, hl⟩, hm, hc⟩ ↦ ⟨⟨by omega, hl⟩, hm, hc⟩⟩
    simp_rw [hdiff]
    have hmaps : ∀ p ∈ (Finset.univ.filter fun p : n.Partition ↦
          isGordonB r r p ∧ p.parts.count 1 = i - 1 ∧ p.parts.card - p.parts.count 1 ≤ l),
        p.parts.card ∈ Finset.range (l + i) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hc1, hsub⟩
      rw [Finset.mem_range]
      have hpos : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hB, hc1, _⟩, hcard⟩ ↦ ⟨hB, hcard, hc1⟩,
      fun ⟨hB, hcard, hc1⟩ ↦ ⟨⟨hB, hc1, by omega⟩, hcard⟩⟩
  have hG_part : G_card r l n =
      ∑ i ∈ Finset.Icc 1 r,
        #{p : n.Partition | isGordonB r r p ∧ p.parts.count 1 = i - 1 ∧
          p.parts.card - p.parts.count 1 ≤ l} := by
    rw [G_card_def]
    have hmaps : ∀ p ∈ (Finset.univ.filter fun p : n.Partition ↦ isG r l p),
        p.parts.count 1 + 1 ∈ Finset.Icc 1 r := by
      intro p hp
      have hB := (Finset.mem_filter.mp hp).2.1
      have hc1 := (isGordonB_iff.mp hB).1
      rw [count_descParts] at hc1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isG_iff]
    exact ⟨fun ⟨⟨hB, hsub⟩, h1⟩ ↦ ⟨hB, by omega, hsub⟩,
      fun ⟨hB, h1, hsub⟩ ↦ ⟨⟨hB, hsub⟩, by omega⟩⟩
  have hsum_eq : G_card r l n =
      ∑ i ∈ Finset.Icc 1 r,
        ∑ m ∈ Finset.range (l + i), (b_card r i m n - b_card r (i - 1) m n) := by
    rw [hG_part]
    exact Finset.sum_congr rfl fun i hi ↦
      hdisj_i i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hle_b : ∀ i m : ℕ, 1 ≤ i → b_card r (i - 1) m n ≤ b_card r i m n := by
    intro i m hi1
    rw [b_card_def, b_card_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGordonB_iff,
      isGordonList_iff] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  suffices hZ : (G_card r l n : ℤ) + ∑ i ∈ Finset.Icc 1 (r - 1), (b_card r i (l + i) n : ℤ) =
      ∑ m ∈ Finset.range (l + r), (b_card r r m n : ℤ) by
    exact Nat.cast_injective (R := ℤ) (by push_cast; exact hZ)
  have hZ_sum : (G_card r l n : ℤ) =
      ∑ i ∈ Finset.Icc 1 r,
        ∑ m ∈ Finset.range (l + i), ((b_card r i m n : ℤ) - (b_card r (i - 1) m n : ℤ)) := by
    rw [hsum_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Nat.cast_sub (hle_b i m (Finset.mem_Icc.mp hi).1)
  rw [hZ_sum]
  have hind : ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ Finset.Icc 1 k,
        ∑ m ∈ Finset.range (l + i), ((b_card r i m n : ℤ) - (b_card r (i - 1) m n : ℤ))) +
      ∑ i ∈ Finset.Icc 1 (k - 1), (b_card r i (l + i) n : ℤ) =
      ∑ m ∈ Finset.range (l + k), (b_card r k m n : ℤ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hk1 : 1 ≤ k := hkpos
        have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hmem1 : k + 1 ∉ Finset.Icc 1 k := by simp
        have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hmem2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        rw [Nat.add_sub_cancel, hIcc1, Finset.sum_insert hmem1, hIcc2, Finset.sum_insert hmem2]
        have ih' := ih hk1
        have hsub1 :
            ∑ m ∈ Finset.range (l + (k + 1)), ((b_card r (k + 1) m n : ℤ) -
              (b_card r (k + 1 - 1) m n : ℤ)) =
            (∑ m ∈ Finset.range (l + (k + 1)), (b_card r (k + 1) m n : ℤ)) -
              ∑ m ∈ Finset.range (l + (k + 1)), (b_card r k m n : ℤ) := by
          rw [Finset.sum_sub_distrib (s := Finset.range (l + (k + 1)))
            (f := fun m ↦ (b_card r (k + 1) m n : ℤ))
            (g := fun m ↦ (b_card r (k + 1 - 1) m n : ℤ))]
          simp
        have hrng : ∑ m ∈ Finset.range (l + (k + 1)), (b_card r k m n : ℤ) =
            (∑ m ∈ Finset.range (l + k), (b_card r k m n : ℤ)) + (b_card r k (l + k) n : ℤ) :=
          Finset.sum_range_succ (fun m ↦ (b_card r k m n : ℤ)) (l + k)
        have hsplit : ∑ i ∈ Finset.Icc 1 k,
              ∑ m ∈ Finset.range (l + i), ((b_card r i m n : ℤ) - (b_card r (i - 1) m n : ℤ)) =
            ∑ m ∈ Finset.range (l + k), ((b_card r k m n : ℤ) - (b_card r (k - 1) m n : ℤ)) +
              ∑ i ∈ Finset.Icc 1 (k - 1), ∑ m ∈ Finset.range (l + i),
                ((b_card r i m n : ℤ) - (b_card r (i - 1) m n : ℤ)) := by
          rw [hIcc2, Finset.sum_insert hmem2]
        have hsum_k :
            ∑ m ∈ Finset.range (l + k), (b_card r k m n : ℤ) =
              (∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.range (l + i),
                ((b_card r i m n : ℤ) - (b_card r (i - 1) m n : ℤ))) +
              ∑ i ∈ Finset.Icc 1 (k - 1), (b_card r i (l + i) n : ℤ) :=
          ih'.symm
        rw [hsub1, hrng, hsum_k, hsplit, Finset.sum_insert hmem2]
        ring
  exact hind r (by omega)

/-- Cardinality subtraction formula
$G_{r,\ell}(n) =
\sum_{m = 0}^{\ell + r - 1} b_{r,r}(m, n) - \sum_{i = 1}^{r - 1} b_{r,i}(\ell + i, n)$
from the proof of `Proposition \ref{G}`. -/
theorem G_card_eq_sum_b_card {r : ℕ} (hr : 2 ≤ r) (l n : ℕ) :
    G_card r l n =
      (∑ m ∈ Finset.range (l + r), b_card r r m n) -
        ∑ i ∈ Finset.Icc 1 (r - 1), b_card r i (l + i) n := by
  have hadd := G_card_add_sum_b_card hr l n
  omega

/-- **Proposition `\ref{G}`**: generating series of $\mathcal{G}_{r,\ell}(n)$ for $r \ge 2$ and
$\ell \ge 0$, expressed in terms of the Durfee multi-sums:
$G_{r,\ell}(q) = \sum_{m=0}^{\ell+r-1} X_m -
\sum_{\partial_1 + \dots + \partial_{r-1} = \ell+r}
\frac{q^{\sum \partial_j^2 - (\ell+r)} (1 - q^{\ell+r})}{\prod (q)_{\partial_j - \partial_{j+1}}}$.
-/
theorem prop_G (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) (l : ℕ) :
    G_rl_series R r l =
      ∑ m ∈ Finset.range (l + r), X_m_series R r m -
        ∑ d ∈ antitoneSumFinset (r - 1) (l + r),
          PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) *
            (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d := by
  have h1 : G_rl_series R r l =
      ∑ m ∈ Finset.range (l + r), X_m_series R r m -
        ∑ i ∈ Finset.Icc 1 (r - 1), durfeeChainSum R r i (l + i) := by
    refine eq_sub_of_add_eq ?_
    ext n
    rw [map_add, coeff_G_rl_series, map_sum, map_sum]
    have hX_lhs : ∑ i ∈ Finset.Icc 1 (r - 1), PowerSeries.coeff n (durfeeChainSum R r i (l + i)) =
        ∑ i ∈ Finset.Icc 1 (r - 1), (b_card r i (l + i) n : R) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      rw [← prop_m_fixed_length_genFun R hr hi_mem.1 (by omega) (l + i), PowerSeries.coeff_mk]
    have hX_rhs : ∑ m ∈ Finset.range (l + r), PowerSeries.coeff n (X_m_series R r m) =
        ∑ m ∈ Finset.range (l + r), (b_card r r m n : R) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [coeff_X_m_series, b_card_eq_d_card hr (by omega) le_rfl]
    rw [hX_lhs, hX_rhs]
    have hnat := congrArg (Nat.cast (R := R)) (G_card_add_sum_b_card hr l n)
    push_cast at hnat
    exact hnat
  rw [h1]
  congr 1
  have hXlr : PowerSeries.X ^ (l + r) *
      ∑ i ∈ Finset.Icc 1 (r - 1), durfeeChainSum R r i (l + i) =
      PowerSeries.X ^ (l + r) *
        ∑ d ∈ antitoneSumFinset (r - 1) (l + r),
          PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) *
            (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d := by
    rw [Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.Icc 1 (r - 1),
        PowerSeries.X ^ (l + r) * durfeeChainSum R r i (l + i) =
        ∑ i ∈ Finset.Icc 1 (r - 1),
          (agFixedSeries R r (r - i + 1) (l + r) - agFixedSeries R r (r - i) (l + r)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      have hir : i < r := by omega
      have hli : l + i + (r - i) = l + r := by omega
      have hs := X_pow_mul_durfeeChainSum_eq_agFixedSeries_sub R hr hi_mem.1 hir (l + i)
      rwa [hli] at hs
    rw [hterm]
    have htel : ∑ i ∈ Finset.Icc 1 (r - 1),
        (agFixedSeries R r (r - i + 1) (l + r) - agFixedSeries R r (r - i) (l + r)) =
        agFixedSeries R r r (l + r) - agFixedSeries R r 1 (l + r) := by
      have hreidx : ∑ i ∈ Finset.Icc 1 (r - 1),
          (agFixedSeries R r (r - i + 1) (l + r) - agFixedSeries R r (r - i) (l + r)) =
          ∑ k ∈ Finset.Icc 1 (r - 1),
            (agFixedSeries R r (k + 1) (l + r) - agFixedSeries R r k (l + r)) := by
        refine Finset.sum_nbij' (fun i ↦ r - i) (fun k ↦ r - k) ?_ ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro _ _; rfl
      rw [hreidx]
      have hind_tel : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Icc 1 M,
            (agFixedSeries R r (k + 1) (l + r) - agFixedSeries R r k (l + r)) =
            agFixedSeries R r (M + 1) (l + r) - agFixedSeries R r 1 (l + r) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          rcases Nat.eq_zero_or_pos M with rfl | hMpos
          · simp
          · have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih hMpos]
            ring
      rw [hind_tel (r - 1) (by omega), Nat.sub_add_cancel (by omega)]
    rw [htel, agFixedSeries_one_i, ← durfeeChainSum_eq_agFixedSeries_self,
      durfeeChainSum_eq_self, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsum := (mem_antitoneSumFinset.mp hd).2
    have hsq : l + r ≤ ∑ j : Fin (r - 1), d j ^ 2 :=
      hsum ▸ Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (d j)
    have hexp : (l + r) + ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) =
        ∑ j : Fin (r - 1), d j ^ 2 := Nat.add_sub_cancel' hsq
    calc (PowerSeries.X : R⟦X⟧) ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d -
          (PowerSeries.X : R⟦X⟧) ^ (l + r) *
            ((PowerSeries.X : R⟦X⟧) ^ (∑ j : Fin (r - 1), d j ^ 2) * durfeeChainInvPoch R r d)
        = (PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2)) *
            (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d := by ring
      _ = PowerSeries.X ^ (l + r) * (PowerSeries.X ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r)) *
            (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d) := by
          calc (PowerSeries.X ^ (∑ j : Fin (r - 1), d j ^ 2)) *
                (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d
              = ((PowerSeries.X : R⟦X⟧) ^ (l + r) *
                  (PowerSeries.X : R⟦X⟧) ^ ((∑ j : Fin (r - 1), d j ^ 2) - (l + r))) *
                  (1 - PowerSeries.X ^ (l + r)) * durfeeChainInvPoch R r d := by
                rw [← pow_add, hexp]
            _ = _ := by ring
  ext n
  have hc := congrArg (PowerSeries.coeff (n + (l + r))) hXlr
  simpa only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel] using hc

/-- **Remark `\ref{lamdag}`**: for any $r \ge 2$ and any $3$-colored partition $\lambda$ of Type
4.b in $\mathcal{F}_r(n)$, its green sub-partition $\lambda_g$ belongs to
$\mathcal{G}_{r,\, k + i_k - r}(n_g)$, where $k$ is the smallest black part and $i_k$ is the $k$-th
smallest red part of $\lambda$. -/
theorem remark_lamdag {r n : ℕ} {p : ThreeColoredPartition n} (h4b : isType4b r p) :
    isG r (p.smallestBlack + p.kthSmallestRed p.smallestBlack - r) p.green := by
  rw [isType4b_iff] at h4b
  rw [isG_iff]
  refine ⟨h4b.1, ?_⟩
  rw [← ThreeColoredPartition.lenGreen_def, ← ThreeColoredPartition.greenOnes_def]
  omega

private theorem isDurfeeD_self_of_card_lt {r n : ℕ} (p : n.Partition)
    (hlt : p.parts.card < r) : isDurfeeD r r p := by
  rw [isDurfeeD_iff, Nat.sub_self]
  have hlen_le : ∀ s : ℕ, ∀ l : List ℕ, l.length ≤ s → (∀ x ∈ l, 1 ≤ x) →
      l.Pairwise (· ≥ ·) → peelDurfeeSteps 0 s l = [] := by
    intro s
    induction s with
    | zero =>
      intro l hl _ _
      rw [peelDurfeeSteps_zero_zero]
      exact List.length_eq_zero_iff.mp (by omega)
    | succ s ih =>
      intro l hl hpos hsort
      cases l with
      | nil =>
        rw [peelDurfeeSteps_zero_succ, peelDurfee_nil]
        exact ih [] (by simp) (by simp) (by simp)
      | cons a as =>
        rw [peelDurfeeSteps_zero_succ, peelDurfee_cons]
        have ha1 : 1 ≤ a := hpos a List.mem_cons_self
        simp only [ha1, ↓reduceIte]
        have hdrop_le : (peelDurfee 2 as).length ≤ s := by
          rw [peelDurfee_eq_drop, List.length_drop]
          simp only [List.length_cons] at hl
          omega
        refine ih (peelDurfee 2 as) hdrop_le ?_ ?_
        · rw [peelDurfee_eq_drop]
          exact fun x hx ↦ hpos x (List.mem_cons_of_mem a (List.mem_of_mem_drop hx))
        · rw [peelDurfee_eq_drop]
          exact ((List.pairwise_cons.mp hsort).2).sublist (List.drop_sublist _ _)
  refine hlen_le (r - 1) (descParts p) ?_ (fun _ hx ↦ pos_of_mem_descParts hx)
    (pairwise_ge_descParts p)
  rw [length_descParts]
  exact Nat.le_sub_one_of_lt hlt

/-- Partial sum $\sum_{m=0}^{r-1} X_m = (q)_{r-1}^{-1}$ (`Eq. (\ref{X})` preliminary identity
over any commutative ring `R`). -/
theorem sum_range_X_m_series_eq_invQPochSeries (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) :
    ∑ m ∈ Finset.range r, X_m_series R r m = invQPochSeries R (r - 1) := by
  rw [invQPochSeries_def, ← P_le_genFun R (r - 1)]
  ext n
  rw [map_sum, PowerSeries.coeff_mk]
  have hsum : ∑ m ∈ Finset.range r, PowerSeries.coeff n (X_m_series R r m) =
      ((∑ m ∈ Finset.range r, d_card r r m n : ℕ) : R) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_X_m_series R r m n
  rw [hsum]
  congr 1
  have hmaps : ∀ p ∈ (Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ r - 1),
      p.parts.card ∈ Finset.range r :=
    fun p hp ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [d_card_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hm_eq⟩ ↦ ⟨Nat.le_sub_one_of_lt (hm_eq ▸ hm), hm_eq⟩,
    fun ⟨_, hm_eq⟩ ↦ ⟨isDurfeeD_self_of_card_lt p (hm_eq ▸ hm), hm_eq⟩⟩

/-- Finite-cutoff identity for `Lemma \ref{X}` in an arbitrary commutative ring `R`:
for any $r \ge 2$ and $N > n$,
$X^{n+1} \mid \sum_{\ell=0}^{N-1} q^{r+\ell}(q)_{r+\ell-1} \sum_{m=0}^{\ell+r-1} X_m -
\Bigl(1 - \frac{\mathbf{G}_r}{\mathbf{H}} + \sum_{m=r}^{N+r-1} X_m (q)_m\Bigr)$. -/
theorem X_pow_dvd_sum_range_X_m_column_sub (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    {n N : ℕ} (hN : n < N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (∑ l ∈ Finset.range N, (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
          ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
        ((1 - G_r_series R r * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
          ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m) := by
  let invH : R⟦X⟧ := (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hcol : ∑ l ∈ Finset.range N, (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
        ∑ m ∈ Finset.range (l + r), X_m_series R r m =
      (∑ m ∈ Finset.range r, X_m_series R r m) *
        (∑ l ∈ Finset.range N, (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) +
      ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m *
        (∑ k ∈ Finset.range (r + N - (m + 1)),
          (PowerSeries.X : R⟦X⟧) ^ ((m + 1) + k) * qPoch_series R ((m + 1) + k - 1)) := by
    have hsplit : ∀ l ∈ Finset.range N,
        (∑ m ∈ Finset.range (l + r), X_m_series R r m) =
          (∑ m ∈ Finset.range r, X_m_series R r m) +
          ∑ m ∈ Finset.Ico r (l + r), X_m_series R r m := fun l _ ↦ by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : r ≤ l + r)]
    have hsum1 : ∑ l ∈ Finset.range N,
          (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ m ∈ Finset.range (l + r), X_m_series R r m =
        (∑ m ∈ Finset.range r, X_m_series R r m) *
          (∑ l ∈ Finset.range N, (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) +
        ∑ l ∈ Finset.range N, ∑ m ∈ Finset.Ico r (l + r),
          X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) := by
      have hrw : ∑ l ∈ Finset.range N,
            (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
              ∑ m ∈ Finset.range (l + r), X_m_series R r m =
          ∑ l ∈ Finset.range N,
            ((∑ m ∈ Finset.range r, X_m_series R r m) *
              ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) +
            ∑ m ∈ Finset.Ico r (l + r),
              X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1))) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [hsplit l hl, mul_add, mul_comm ((PowerSeries.X : R⟦X⟧) ^ _ * _), Finset.sum_mul]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1]; congr 1
    have hswap : (∑ l ∈ Finset.range N, ∑ m ∈ Finset.Ico r (l + r),
          X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1))) =
        ∑ m ∈ Finset.Ico r (r + N), ∑ l ∈ Finset.Ico (m + 1 - r) N,
          X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) := by
      have hcomm := Finset.sum_comm (s := Finset.range N) (t := Finset.Ico r (r + N))
        (f := fun l m ↦ if m ∈ Finset.Ico r (l + r) then
          X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)) else 0)
      calc (∑ l ∈ Finset.range N, ∑ m ∈ Finset.Ico r (l + r),
              X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1)))
          = ∑ l ∈ Finset.range N, ∑ m ∈ Finset.Ico r (r + N),
              if m ∈ Finset.Ico r (l + r) then
                X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1))
              else 0 := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              rw [Finset.mem_range] at hl
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext m; simp; omega) fun _ _ ↦ rfl
        _ = ∑ m ∈ Finset.Ico r (r + N), ∑ l ∈ Finset.range N,
              if m ∈ Finset.Ico r (l + r) then
                X_m_series R r m * ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1))
              else 0 := hcomm
        _ = _ := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [Finset.mem_Ico] at hm
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext l; simp; omega) fun _ _ ↦ rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_nbij' (fun l ↦ r + l - (m + 1)) (fun k ↦ m + 1 + k - r) ?_ ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro l hl; rw [Finset.mem_Ico] at hl; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      rw [show (m + 1) + (r + l - (m + 1)) = r + l by omega]
  have htel : ∀ a M : ℕ, 1 ≤ a →
      (∑ k ∈ Finset.range M, (PowerSeries.X : R⟦X⟧) ^ (a + k) * qPoch_series R (a + k - 1)) =
        qPoch_series R (a - 1) - qPoch_series R (a - 1 + M) := fun a M ha ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show a + M - 1 = a - 1 + M by omega,
        show a + M = (a - 1 + M) + 1 by omega, show a - 1 + (M + 1) = (a - 1 + M) + 1 by omega,
        qPoch_series_succ]
      ring
  rw [hcol, sum_range_X_m_series_eq_invQPochSeries R hr, htel r N (by omega)]
  have hterm1 : invQPochSeries R (r - 1) * (qPoch_series R (r - 1) - qPoch_series R (r - 1 + N)) =
      1 - invQPochSeries R (r - 1) * qPoch_series R (r - 1 + N) := by
    rw [mul_sub, invQPochSeries_mul_qPoch_series]
  have hterm2 : (∑ m ∈ Finset.Ico r (r + N), X_m_series R r m *
        ∑ k ∈ Finset.range (r + N - (m + 1)),
          (PowerSeries.X : R⟦X⟧) ^ ((m + 1) + k) * qPoch_series R ((m + 1) + k - 1)) =
      (∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m) -
        (∑ m ∈ Finset.Ico r (r + N), X_m_series R r m) * qPoch_series R (r - 1 + N) := by
    have hsplit_m : ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m *
          (∑ k ∈ Finset.range (r + N - (m + 1)),
            (PowerSeries.X : R⟦X⟧) ^ ((m + 1) + k) * qPoch_series R ((m + 1) + k - 1)) =
        ∑ m ∈ Finset.Ico r (r + N),
          (X_m_series R r m * qPoch_series R m -
            X_m_series R r m * qPoch_series R (r - 1 + N)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      rw [htel (m + 1) (r + N - (m + 1)) (by omega), Nat.add_sub_cancel,
        show m + (r + N - (m + 1)) = r - 1 + N by omega, mul_sub]
    rw [hsplit_m, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hterm1, hterm2]
  have hsum_X : (invQPochSeries R (r - 1) + ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m) =
      ∑ m ∈ Finset.range (r + N), X_m_series R r m := by
    rw [← sum_range_X_m_series_eq_invQPochSeries R hr,
      Finset.sum_range_add_sum_Ico _ (by omega : r ≤ r + N)]
  have heq_diff : (1 - invQPochSeries R (r - 1) * qPoch_series R (r - 1 + N) +
        (∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m -
          (∑ m ∈ Finset.Ico r (r + N), X_m_series R r m) * qPoch_series R (r - 1 + N))) -
      (1 - G_r_series R r * invH +
        ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m) =
      G_r_series R r * invH -
        (∑ m ∈ Finset.range (r + N), X_m_series R r m) * qPoch_series R (r - 1 + N) := by
    calc _ = (G_r_series R r * invH -
            (invQPochSeries R (r - 1) + ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m) *
              qPoch_series R (r - 1 + N)) := by ring
      _ = G_r_series R r * invH -
            (∑ m ∈ Finset.range (r + N), X_m_series R r m) * qPoch_series R (r - 1 + N) := by
          rw [hsum_X]
  rw [heq_diff]
  have hG_dvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      G_r_series R r - ∑ m ∈ Finset.range (r + N), X_m_series R r m := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_G_r_series, map_sum, B_card_eq_sum_b_card]
    have hcoeff_sum : ∑ m ∈ Finset.range (r + N), PowerSeries.coeff k (X_m_series R r m) =
        ∑ m ∈ Finset.range (r + N), (b_card r r m k : R) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [coeff_X_m_series, b_card_eq_d_card hr (by omega) le_rfl]
    rw [hcoeff_sum]
    have htrunc : ∑ m ∈ Finset.range (k + 1), b_card r r m k =
        ∑ m ∈ Finset.range (r + N), b_card r r m k := by
      refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ r + N)) fun m _ hm ↦ ?_
      rw [Finset.mem_range] at hm
      exact b_card_eq_zero_of_lt (by omega)
    rw [Nat.cast_sum, ← Nat.cast_sum (Finset.range (r + N)), ← htrunc, Nat.cast_sum, sub_self]
  have hH_dvd : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      invH - qPoch_series R (r - 1 + N) := by
    change (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - qPoch_series R (r - 1 + N)
    rw [inv_H_series_eq_pentagonalSeries, ← neg_sub (qPoch_series R (r - 1 + N))]
    exact dvd_neg.mpr ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ r - 1 + N + 1)).trans
      (X_pow_dvd_qPoch_series_sub_pentagonal R (r - 1 + N)))
  have hprod_eq : G_r_series R r * invH -
        (∑ m ∈ Finset.range (r + N), X_m_series R r m) * qPoch_series R (r - 1 + N) =
      (G_r_series R r - ∑ m ∈ Finset.range (r + N), X_m_series R r m) * invH +
        (∑ m ∈ Finset.range (r + N), X_m_series R r m) *
          (invH - qPoch_series R (r - 1 + N)) := by ring
  rw [hprod_eq]
  exact dvd_add (dvd_mul_of_dvd_left hG_dvd _) (dvd_mul_of_dvd_right hH_dvd _)

/-- **Lemma `\ref{X}`**: for every $r \ge 2$ and commutative topological ring $R$,
$\sum_{\ell \ge 0} q^{r + \ell} (q)_{r + \ell - 1} \sum_{m = 0}^{\ell + r - 1} X_m =
1 - \mathbf{G}_r \mathbf{H}^{-1} + \sum_{m \ge r} X_m (q)_m$ in $R\llbracket X \rrbracket$. -/
theorem hasSum_lemma_X (R : Type*) [CommRing R] [TopologicalSpace R] {r : ℕ} (hr : 2 ≤ r) :
    HasSum
      (fun l : ℕ ↦
        (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
            ∑ m ∈ Finset.range (l + r), X_m_series R r m -
          X_m_series R r (r + l) * qPoch_series R (r + l))
      (1 - G_r_series R r * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  refine hasSum_nat_of_X_pow_dvd_sub _ _ (fun n l hl ↦ ?_) (fun n N hN ↦ ?_)
  · refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ r + l)) _) _
    · refine dvd_mul_of_dvd_left ?_ _
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      rw [coeff_X_m_series, ← b_card_eq_d_card hr (by omega) le_rfl,
        b_card_eq_zero_of_lt (by omega : k < r + l), Nat.cast_zero]
  · have hsum_sub : (∑ l ∈ Finset.range N,
          ((PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
              ∑ m ∈ Finset.range (l + r), X_m_series R r m -
            X_m_series R r (r + l) * qPoch_series R (r + l))) -
          (1 - G_r_series R r * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
        (∑ l ∈ Finset.range N,
            (PowerSeries.X : R⟦X⟧) ^ (r + l) * qPoch_series R (r + l - 1) *
              ∑ m ∈ Finset.range (l + r), X_m_series R r m) -
          ((1 - G_r_series R r * (((isUnit_H_series R).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) +
            ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m) := by
      have hreidx : ∑ l ∈ Finset.range N, X_m_series R r (r + l) * qPoch_series R (r + l) =
          ∑ m ∈ Finset.Ico r (r + N), X_m_series R r m * qPoch_series R m := by
        refine Finset.sum_nbij' (fun l ↦ r + l) (fun m ↦ m - r) ?_ ?_ ?_ ?_ ?_
        · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
        · intro _ _; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; omega
        · intro _ _; rfl
      rw [Finset.sum_sub_distrib, hreidx]; ring
    rw [hsum_sub]
    exact X_pow_dvd_sum_range_X_m_column_sub R hr hN

end Papers.arxiv_2601_12048

