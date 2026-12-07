module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07310.Defs

import Papers.arxiv_2606_07310.GapRamsey

/-!
# Forbidding Geometric Gap Sequences and Arbitrary Finite Patterns

This module formalizes modular shift avoidance at high finite Schnirelmann density for sequences
with geometrically growing or decaying gaps and, via hypergraph-Ramsey gap extraction, for all
sufficiently large finite patterns in `ℕ`:

1. **Periodic block repetition and pattern symmetries**: repeating a set `A ⊆ [0, N)` periodically
   preserves finite Schnirelmann density lower bounds (`finiteSchnirelmannDensity`) and modular
   shift avoidance (`¬ HasModShift`), while padding a periodic repeat with a bounded empty tail
   controls the density loss. Pattern translation and reflection `x ↦ N - 1 - x` combined with
   `exists_shift_le_finiteSchnirelmannDensity` reduce decreasing gaps to increasing gaps.
2. **Forbidding geometric gap sequences (`forbiddingIncreasingGaps`)**: for every `ε > 0` and
   `r ≥ 1`, there exists `M ≥ 2` such that any strictly increasing `(r + 1)`-tuple whose
   consecutive gaps grow or decay geometrically by at least `M` (with edge gap `≥ M`) is avoided
   modulo arbitrarily large `N` by a subset `A ⊆ [0, N)` satisfying
   `((r : ℝ) / (r + 1)) * (1 - ε) ≤ finiteSchnirelmannDensity N A`.
3. **Forbidding finite patterns (`forbiddingFinitePatterns`)**: combining `forbiddingIncreasingGaps`
   with `exists_geom_gaps_subset_with_edge_gap` yields for every `ε > 0` a threshold `K ≥ 1` such
   that every finite set `P : Finset ℕ` of cardinality at least `K` is avoided modulo arbitrarily
   large `N` by a subset `A ⊆ [0, N)` satisfying `1 - ε ≤ finiteSchnirelmannDensity N A`.

## Main declarations

* `Papers.arxiv_2606_07310.forbiddingIncreasingGaps`: modular shift avoidance at density
  `((r : ℝ) / (r + 1)) * (1 - ε)` for patterns with geometrically increasing or decreasing gaps.
* `Papers.arxiv_2606_07310.forbiddingFinitePatterns`: modular shift avoidance at density `1 - ε`
  for every sufficiently large finite pattern `P : Finset ℕ`.

## Source correspondence

Corresponds to `main.tex`:
* Lemma 3.9 (`main.tex:481-483`): `Papers.arxiv_2606_07310.forbiddingIncreasingGaps`.
* Proposition 3.3 (`main.tex:383-385`): `Papers.arxiv_2606_07310.forbiddingFinitePatterns`.
-/

public section

namespace Papers.arxiv_2606_07310

open Set

/-! ### Periodic repetition, tail padding, and pattern symmetries -/

private def periodicRepeat (N m : ℕ) (A : Set ℕ) : Set ℕ :=
  ⋃ i ∈ Finset.range m, (· + i * N) '' (A ∩ Set.Iio N)

private lemma mem_periodicRepeat_iff {N m : ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ periodicRepeat N m A ↔ ∃ i < m, ∃ a ∈ A, a < N ∧ a + i * N = x := by
  simp [periodicRepeat, and_assoc]

private lemma periodicRepeat_subset_Iio (N m : ℕ) (A : Set ℕ) :
    periodicRepeat N m A ⊆ Set.Iio (m * N) := by
  intro x hx
  rw [mem_periodicRepeat_iff] at hx
  obtain ⟨i, hi, a, _, haN, rfl⟩ := hx
  rw [Set.mem_Iio]
  have him : (i + 1) * N ≤ m * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi)
  rw [Nat.add_mul, one_mul] at him
  omega

private lemma periodicRepeat_one (N : ℕ) (A : Set ℕ) :
    periodicRepeat N 1 A = A ∩ Set.Iio N := by
  ext x
  simp [mem_periodicRepeat_iff]

private lemma periodicRepeat_succ (N m : ℕ) (A : Set ℕ) :
    periodicRepeat N (m + 1) A =
      concatSet (m * N) (periodicRepeat N m A) (A ∩ Set.Iio N) := by
  ext x
  rw [mem_periodicRepeat_iff, mem_concatSet_iff]
  constructor
  · rintro ⟨i, hi, a, haA, haN, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | heq
    · refine Or.inl ⟨mem_periodicRepeat_iff.mpr ⟨i, him, a, haA, haN, rfl⟩, ?_⟩
      exact periodicRepeat_subset_Iio N m A
        (mem_periodicRepeat_iff.mpr ⟨i, him, a, haA, haN, rfl⟩)
    · rw [heq]
      refine Or.inr ⟨Nat.le_add_left (m * N) a, ?_⟩
      simpa only [Nat.add_sub_cancel_right] using ⟨haA, haN⟩
  · rintro (⟨hx, _⟩ | ⟨hxle, hxA, hxlt⟩)
    · obtain ⟨i, hi, a, haA, haN, rfl⟩ := mem_periodicRepeat_iff.mp hx
      exact ⟨i, Nat.lt_succ_of_lt hi, a, haA, haN, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m, x - m * N, hxA, hxlt, Nat.sub_add_cancel hxle⟩

private lemma le_finiteSchnirelmannDensity_periodicRepeat {N m : ℕ} (hm : 1 ≤ m) (A : Set ℕ) :
    finiteSchnirelmannDensity N A ≤ finiteSchnirelmannDensity (m * N) (periodicRepeat N m A) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [one_mul, periodicRepeat_one]
    exact (finiteSchnirelmannDensity_congr_inter_Iio
      (by rw [Set.inter_assoc, Set.inter_self])).le
  | succ m hm ih =>
    rw [Nat.add_mul, one_mul, periodicRepeat_succ]
    refine le_finiteSchnirelmannDensity_concatSet ih ?_
    exact (finiteSchnirelmannDensity_congr_inter_Iio
      (by rw [Set.inter_assoc, Set.inter_self])).le

private lemma mul_div_le_finiteSchnirelmannDensity_periodicRepeat {N M' ℓ : ℕ} (hN : 0 < N)
    (hℓ1 : 1 ≤ ℓ) (hM1 : ℓ * N ≤ M') (hM2 : M' ≤ (ℓ + 2) * N) (A : Set ℕ) :
    ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * finiteSchnirelmannDensity N A ≤
      finiteSchnirelmannDensity M' (periodicRepeat N ℓ A) := by
  have hMpos : 0 < M' := lt_of_lt_of_le (Nat.mul_pos hℓ1 hN) hM1
  rw [le_finiteSchnirelmannDensity_iff hMpos]
  intro k hk1 hkM'
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
  set α : ℝ := finiteSchnirelmannDensity N A
  have hα0 : 0 ≤ α := finiteSchnirelmannDensity_nonneg N A
  have hrep : α ≤ finiteSchnirelmannDensity (ℓ * N) (periodicRepeat N ℓ A) :=
    le_finiteSchnirelmannDensity_periodicRepeat hℓ1 A
  rcases le_or_gt k (ℓ * N) with hk_le | hk_gt
  · have hratio : (ℓ : ℝ) / ((ℓ : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * α * (k : ℝ)
        ≤ 1 * α * (k : ℝ) := by gcongr
      _ = α * (k : ℝ) := by rw [one_mul]
      _ ≤ finiteSchnirelmannDensity (ℓ * N) (periodicRepeat N ℓ A) * (k : ℝ) := by gcongr
      _ ≤ (Dynamics.prefixCard (periodicRepeat N ℓ A) k : ℝ) :=
          finiteSchnirelmannDensity_mul_le_prefixCard hk_le (periodicRepeat N ℓ A)
  · have hcard_le :
        Dynamics.prefixCard (periodicRepeat N ℓ A) (ℓ * N) ≤
          Dynamics.prefixCard (periodicRepeat N ℓ A) k := by
      rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def]
      exact Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hk_gt.le))
        ((Set.finite_Iio k).subset Set.inter_subset_right)
    have hlow : α * ((ℓ * N : ℕ) : ℝ) ≤
        (Dynamics.prefixCard (periodicRepeat N ℓ A) (ℓ * N) : ℝ) :=
      (mul_le_mul_of_nonneg_right hrep (Nat.cast_nonneg (ℓ * N))).trans
        (finiteSchnirelmannDensity_mul_le_prefixCard le_rfl (periodicRepeat N ℓ A))
    have hk_bound : (k : ℝ) ≤ ((ℓ : ℝ) + 2) * (N : ℝ) := by
      have h1 : (k : ℝ) ≤ (M' : ℝ) := Nat.cast_le.mpr hkM'
      have h2 : (M' : ℝ) ≤ (((ℓ + 2) * N : ℕ) : ℝ) := Nat.cast_le.mpr hM2
      push_cast at h2
      exact h1.trans h2
    have hcoeff0 : 0 ≤ ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * α := by positivity
    calc ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * α * (k : ℝ)
        ≤ ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * α * (((ℓ : ℝ) + 2) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_bound hcoeff0
      _ = α * (((ℓ * N : ℕ) : ℝ)) := by
          push_cast
          have hℓpos : (ℓ : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hℓpos]
      _ ≤ (Dynamics.prefixCard (periodicRepeat N ℓ A) (ℓ * N) : ℝ) := hlow
      _ ≤ (Dynamics.prefixCard (periodicRepeat N ℓ A) k : ℝ) := Nat.cast_le.mpr hcard_le

private lemma not_hasModShift_periodicRepeat {N m : ℕ} (hN : 0 < N) {P A : Set ℕ}
    (hno : ¬ HasModShift N P A) :
    ¬ HasModShift (m * N) P (periodicRepeat N m A) := by
  intro hmod
  rw [hasModShift_iff] at hmod
  obtain ⟨t, ht, hmem⟩ := hmod
  apply hno
  rw [hasModShift_iff]
  refine ⟨t % N, Nat.mod_lt t hN, fun p hp ↦ ?_⟩
  obtain ⟨i, _, a, haA, haN, haeq⟩ := mem_periodicRepeat_iff.mp (hmem p hp)
  have hmod_eq : (t % N + p) % N = a := by
    calc (t % N + p) % N
        = (t + p) % N := Nat.mod_add_mod t N p
      _ = ((t + p) % (m * N)) % N := (Nat.mod_mod_of_dvd (t + p) (dvd_mul_left N m)).symm
      _ = (a + i * N) % N := by rw [haeq]
      _ = a % N := Nat.add_mul_mod_self_right a i N
      _ = a := Nat.mod_eq_of_lt haN
  rwa [hmod_eq]

private lemma not_hasModShift_add_right {N d : ℕ} (hN : 0 < N) {P A : Set ℕ}
    (hno : ¬ HasModShift N P A) :
    ¬ HasModShift N ((· + d) '' P) A := by
  intro hmod
  rw [hasModShift_iff] at hmod
  obtain ⟨t, _, hmem⟩ := hmod
  apply hno
  rw [hasModShift_iff]
  refine ⟨(t + d) % N, Nat.mod_lt _ hN, fun p hp ↦ ?_⟩
  have hmem' := hmem (p + d) ⟨p, hp, rfl⟩
  have hmod_eq : ((t + d) % N + p) % N = (t + (p + d)) % N := by
    rw [Nat.mod_add_mod, add_assoc, add_comm d p]
  rwa [hmod_eq]

/-! ### Base case and inductive step for increasing gaps -/

private lemma unit_ap_density_and_no_shift {r d : ℕ} (hr : 1 ≤ r) (hd : 0 < d) :
    Set.Iio (r * d) ⊆ Set.Iio ((r + 1) * d) ∧
      (r : ℝ) / ((r : ℝ) + 1) ≤ finiteSchnirelmannDensity ((r + 1) * d) (Set.Iio (r * d)) ∧
      ¬ HasModShift ((r + 1) * d) ((fun t : ℕ ↦ t * d) '' Set.Iic r) (Set.Iio (r * d)) := by
  have hNpos : 0 < (r + 1) * d := Nat.mul_pos (Nat.succ_pos r) hd
  refine ⟨Set.Iio_subset_Iio (Nat.mul_le_mul_right d (Nat.le_succ r)), ?_, ?_⟩
  · rw [le_finiteSchnirelmannDensity_iff hNpos]
    intro k hk1 hkN
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk1)]
    rcases le_or_gt k (r * d) with hk_le | hk_gt
    · have hcard : Dynamics.prefixCard (Set.Iio (r * d)) k = k := by
        rw [Dynamics.prefixCard_def, Set.inter_eq_self_of_subset_right (Set.Iio_subset_Iio hk_le),
          ← Set.univ_inter (Set.Iio k), ← Dynamics.prefixCard_def, Dynamics.prefixCard_univ]
      rw [hcard]
      have hratio : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc ((r : ℝ) / ((r : ℝ) + 1)) * (k : ℝ)
          ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg k)
        _ = (k : ℝ) := one_mul _
    · have hcard : Dynamics.prefixCard (Set.Iio (r * d)) k = r * d := by
        rw [Dynamics.prefixCard_def,
          Set.inter_eq_self_of_subset_left (Set.Iio_subset_Iio hk_gt.le),
          ← Set.univ_inter (Set.Iio (r * d)), ← Dynamics.prefixCard_def,
          Dynamics.prefixCard_univ]
      rw [hcard]
      have hk_real : (k : ℝ) ≤ ((r : ℝ) + 1) * (d : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hkN
        push_cast at h
        exact h
      have hcoeff0 : 0 ≤ (r : ℝ) / ((r : ℝ) + 1) := by positivity
      calc ((r : ℝ) / ((r : ℝ) + 1)) * (k : ℝ)
          ≤ ((r : ℝ) / ((r : ℝ) + 1)) * (((r : ℝ) + 1) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_real hcoeff0
        _ = ((r * d : ℕ) : ℝ) := by
            push_cast
            have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hr1]
  · intro hmod
    rw [hasModShift_iff] at hmod
    obtain ⟨t, ht, hmem⟩ := hmod
    have hq_le : t / d ≤ r := by
      have hlt : t / d < r + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    let m : ℕ := r - t / d
    have hm_mem : m * d ∈ (fun u : ℕ ↦ u * d) '' Set.Iic r := ⟨m, Nat.sub_le r _, rfl⟩
    have htd : t + m * d = r * d + t % d := by
      have hdiv := Nat.div_add_mod t d
      have hsub : t / d + m = r := Nat.add_sub_cancel' hq_le
      calc t + m * d
          = d * (t / d) + t % d + m * d := by rw [hdiv]
        _ = (t / d + m) * d + t % d := by ring
        _ = r * d + t % d := by rw [hsub]
    have hrem : t % d < d := Nat.mod_lt t hd
    have hlt_N : t + m * d < (r + 1) * d := by
      rw [htd, Nat.add_mul, one_mul]
      omega
    have hge_rd : r * d ≤ (t + m * d) % ((r + 1) * d) := by
      rw [Nat.mod_eq_of_lt hlt_N, htd]
      exact Nat.le_add_right (r * d) (t % d)
    have hin : (t + m * d) % ((r + 1) * d) ∈ Set.Iio (r * d) := hmem (m * d) hm_mem
    rw [Set.mem_Iio] at hin
    omega

private lemma telescoping_gap_bound {c : ℕ → ℕ} {M r m : ℕ} (hc0 : c 0 = 0)
    (hmono : StrictMonoOn c (Finset.Iic r)) (hm1 : 1 ≤ m) (hmr : m ≤ r - 1)
    (hgap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (c i - c (i - 1)) ≤ c (i + 1) - c i) :
    M * c m ≤ c (m + 1) - c 1 := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    have h1 := hgap 1 (Finset.mem_Icc.mpr ⟨le_rfl, hmr⟩)
    simpa [hc0] using h1
  | succ m hm ih =>
    have hmr' : m ≤ r - 1 := (Nat.le_succ m).trans hmr
    have ih' := ih hmr'
    have hm_gap := hgap (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmr⟩)
    simp only [Nat.add_sub_cancel] at hm_gap
    have hc1m : c 1 ≤ c (m + 1) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (by omega)
    have hcm12 : c (m + 1) ≤ c (m + 1 + 1) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (Nat.le_succ _)
    have hcm01 : c m ≤ c (m + 1) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (Nat.le_succ _)
    have hmul : M * c (m + 1) = M * c m + M * (c (m + 1) - c m) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hcm01]
    have hsum : M * c (m + 1) ≤ (c (m + 1) - c 1) + (c (m + 1 + 1) - c (m + 1)) := by
      rw [hmul]
      exact Nat.add_le_add ih' hm_gap
    have hfin : M * c (m + 1) ≤ c (m + 1 + 1) - c 1 := by omega
    rwa [show m + 1 + 1 = m + 2 by omega] at hfin

private def stepPatternMod (c : ℕ → ℕ) (r k : ℕ) : ℕ :=
  c (k + 1) + (r - k) * c 1

private def stepPatternSet (c : ℕ → ℕ) (r k : ℕ) : Set ℕ :=
  let j := r - 1 - k
  {x : ℕ | (∃ u ≤ j, u * c 1 = x) ∨ (∃ s ∈ Finset.Icc 1 (k + 1), c s + j * c 1 = x)}

private lemma stepPatternSet_zero (c : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) :
    stepPatternSet c r 0 = (fun t : ℕ ↦ t * c 1) '' Set.Iic r := by
  ext x
  simp only [stepPatternSet, Nat.sub_zero, zero_add, Set.mem_ofPred_eq, Finset.mem_Icc,
    Set.mem_image, Set.mem_Iic]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨s, ⟨hs1, hs2⟩, rfl⟩)
    · exact ⟨u, hu.trans (Nat.sub_le r 1), rfl⟩
    · obtain rfl : s = 1 := by omega
      refine ⟨r, le_rfl, (?_ : c 1 + (r - 1) * c 1 = r * c 1).symm⟩
      calc c 1 + (r - 1) * c 1
          = 1 * c 1 + (r - 1) * c 1 := by rw [one_mul]
        _ = (1 + (r - 1)) * c 1 := (Nat.add_mul 1 (r - 1) (c 1)).symm
        _ = r * c 1 := by rw [Nat.add_sub_cancel' hr]
  · rintro ⟨t, htr, rfl⟩
    rcases eq_or_lt_of_le htr with rfl | hlt
    · refine Or.inr ⟨1, ⟨le_rfl, le_rfl⟩, ?_⟩
      calc c 1 + (t - 1) * c 1
          = 1 * c 1 + (t - 1) * c 1 := by rw [one_mul]
        _ = (1 + (t - 1)) * c 1 := (Nat.add_mul 1 (t - 1) (c 1)).symm
        _ = t * c 1 := by rw [Nat.add_sub_cancel' hr]
    · exact Or.inl ⟨t, Nat.le_pred_of_lt hlt, rfl⟩

private lemma stepPatternMod_quot_ge {c : ℕ → ℕ} {M L r k : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hML : M = L * (r + 1)) (hc0 : c 0 = 0) (hmono : StrictMonoOn c (Finset.Iic r))
    (hgap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (c i - c (i - 1)) ≤ c (i + 1) - c i)
    (hc1 : M ≤ c 1) (hk : k + 1 ≤ r - 1) :
    0 < stepPatternMod c r k ∧
      L ≤ stepPatternMod c r (k + 1) / stepPatternMod c r k := by
  have hc1_pos : 0 < c 1 := by
    have hMpos : 0 < M := by rw [hML]; exact Nat.mul_pos (by omega) (Nat.succ_pos r)
    omega
  have hc1_le : c 1 ≤ c (k + 1) :=
    hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hr))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (by omega)
  have hNprev_pos : 0 < stepPatternMod c r k := by
    dsimp only [stepPatternMod]
    omega
  refine ⟨hNprev_pos, (Nat.le_div_iff_mul_le hNprev_pos).mpr ?_⟩
  have hNprev_le : stepPatternMod c r k ≤ (r + 1) * c (k + 1) := by
    calc stepPatternMod c r k = c (k + 1) + (r - k) * c 1 := rfl
      _ ≤ c (k + 1) + r * c (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le r k) hc1_le) _
      _ = (r + 1) * c (k + 1) := by ring
  have htel : M * c (k + 1) ≤ c (k + 2) - c 1 :=
    telescoping_gap_bound hc0 hmono (by omega) hk hgap
  have hMc_le : M * c (k + 1) ≤ stepPatternMod c r (k + 1) := by
    have hsub : c (k + 2) - c 1 ≤ c (k + 2) := Nat.sub_le _ _
    exact (htel.trans hsub).trans (Nat.le_add_right (c (k + 2)) ((r - (k + 1)) * c 1))
  have hprod : (r + 1) * (L * stepPatternMod c r k) ≤ (r + 1) * stepPatternMod c r (k + 1) := by
    calc (r + 1) * (L * stepPatternMod c r k)
        = M * stepPatternMod c r k := by rw [hML]; ring
      _ ≤ M * ((r + 1) * c (k + 1)) := Nat.mul_le_mul_left M hNprev_le
      _ = (r + 1) * (M * c (k + 1)) := by ring
      _ ≤ (r + 1) * stepPatternMod c r (k + 1) := Nat.mul_le_mul_left (r + 1) hMc_le
  exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos r)

private lemma not_hasModShift_stepPattern_succ {c : ℕ → ℕ} {r k ℓ : ℕ} (hr : 1 ≤ r)
    (hc1_pos : 0 < c 1) (hmono : StrictMonoOn c (Finset.Iic r)) (hk : k + 1 ≤ r - 1)
    (hM1' : (ℓ + 1) * stepPatternMod c r k ≤ stepPatternMod c r (k + 1)) {A_k : Set ℕ}
    (hAk_no : ¬ HasModShift (stepPatternMod c r k) (stepPatternSet c r k) A_k) :
    ¬ HasModShift (stepPatternMod c r (k + 1)) (stepPatternSet c r (k + 1))
        (periodicRepeat (stepPatternMod c r k) ℓ A_k) := by
  set N_prev := stepPatternMod c r k
  set N_next := stepPatternMod c r (k + 1)
  set j_prev := r - 1 - k
  set j_next := r - 1 - (k + 1)
  have hj_succ : j_prev = j_next + 1 := by omega
  have hrk_succ : r - k = j_next + 2 := by omega
  have hrk1_succ : r - (k + 1) = j_next + 1 := by omega
  have hc_k1_pos : 0 < c (k + 1) := by
    have h1 : c 1 ≤ c (k + 1) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hr))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (by omega)
    omega
  have hNprev_pos : 0 < N_prev := by dsimp only [N_prev, stepPatternMod]; omega
  intro hmod
  rw [hasModShift_iff] at hmod
  obtain ⟨t, ht, hmem⟩ := hmod
  set b_max : ℕ := c (k + 2) + j_next * c 1
  set b_prev : ℕ := c (k + 1) + j_next * c 1
  have hbmax_mem : b_max ∈ stepPatternSet c r (k + 1) :=
    Or.inr ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have h0_mem : 0 ∈ stepPatternSet c r (k + 1) := Or.inl ⟨0, Nat.zero_le _, zero_mul _⟩
  have hbmax_eq : b_max + c 1 = N_next := by
    dsimp only [b_max, N_next, stepPatternMod]; rw [hrk1_succ]; ring
  have hNprev_eq : N_prev = b_prev + 2 * c 1 := by
    dsimp only [N_prev, b_prev, stepPatternMod]; rw [hrk_succ]; ring
  have h_sum_le : ℓ * N_prev + N_prev ≤ N_next := by
    calc ℓ * N_prev + N_prev = (ℓ + 1) * N_prev := by ring
      _ ≤ N_next := hM1'
  rcases lt_or_ge (t + b_max) N_next with hcase1 | hge_max
  · have h_in := hmem b_max hbmax_mem
    rw [Nat.mod_eq_of_lt hcase1] at h_in
    have h_lt_rep : t + b_max < ℓ * N_prev := periodicRepeat_subset_Iio N_prev ℓ A_k h_in
    have hc1_lt : c 1 < N_prev := by rw [hNprev_eq]; omega
    omega
  · rcases lt_or_ge (t + b_prev) N_next with hcase2 | hcase3
    · have hc1_le_t : c 1 ≤ t := by omega
      let y : ℕ := t - c 1
      have hy_add : y + c 1 = t := Nat.sub_add_cancel hc1_le_t
      have hy_mem : ∀ q ∈ stepPatternSet c r k, y + q ∈ periodicRepeat N_prev ℓ A_k := by
        intro q hq
        rcases hq with ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩
        · rcases Nat.eq_zero_or_pos u with rfl | hu_pos
          · have hsum : t + b_max = N_next + y := by omega
            have hmod_y : (t + b_max) % N_next = y := by
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simpa only [zero_mul, add_zero, hmod_y] using hmem b_max hbmax_mem
          · have hu1_le : u - 1 ≤ j_next := by omega
            have hu1_mem : (u - 1) * c 1 ∈ stepPatternSet c r (k + 1) :=
              Or.inl ⟨u - 1, hu1_le, rfl⟩
            have hy_eq : y + u * c 1 = t + (u - 1) * c 1 := by
              calc y + u * c 1
                  = y + ((u - 1) + 1) * c 1 := by rw [Nat.sub_add_cancel hu_pos]
                _ = (y + c 1) + (u - 1) * c 1 := by ring
                _ = t + (u - 1) * c 1 := by rw [hy_add]
            have h_lt : t + (u - 1) * c 1 < N_next := by
              have h1 : (u - 1) * c 1 ≤ j_next * c 1 := Nat.mul_le_mul_right (c 1) hu1_le
              omega
            have h_in := hmem ((u - 1) * c 1) hu1_mem
            rwa [Nat.mod_eq_of_lt h_lt, ← hy_eq] at h_in
        · obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
          have hs_mem : c s + j_next * c 1 ∈ stepPatternSet c r (k + 1) :=
            Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsk.trans (Nat.le_succ _)⟩, rfl⟩
          have hy_eq : y + (c s + j_prev * c 1) = t + (c s + j_next * c 1) := by
            rw [hj_succ]
            calc y + (c s + (j_next + 1) * c 1)
                = (y + c 1) + (c s + j_next * c 1) := by ring
              _ = t + (c s + j_next * c 1) := by rw [hy_add]
          have hcs_le : c s ≤ c (k + 1) :=
            hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) hsk
          have h_lt : t + (c s + j_next * c 1) < N_next := by
            have h1 : c s + j_next * c 1 ≤ b_prev := Nat.add_le_add_right hcs_le _
            omega
          have h_in := hmem (c s + j_next * c 1) hs_mem
          rwa [Nat.mod_eq_of_lt h_lt, ← hy_eq] at h_in
      apply hAk_no
      rw [hasModShift_iff]
      refine ⟨y % N_prev, Nat.mod_lt y hNprev_pos, fun q hq ↦ ?_⟩
      obtain ⟨i, _, a, haA, haN, haeq⟩ := mem_periodicRepeat_iff.mp (hy_mem q hq)
      have hmod_eq : (y % N_prev + q) % N_prev = a := by
        calc (y % N_prev + q) % N_prev
            = (y + q) % N_prev := Nat.mod_add_mod y N_prev q
          _ = (a + i * N_prev) % N_prev := by rw [haeq]
          _ = a % N_prev := Nat.add_mul_mod_self_right a i N_prev
          _ = a := Nat.mod_eq_of_lt haN
      rwa [hmod_eq]
    · have ht_in : t ∈ periodicRepeat N_prev ℓ A_k := by
        simpa only [add_zero, Nat.mod_eq_of_lt ht] using hmem 0 h0_mem
      have ht_lt : t < ℓ * N_prev := periodicRepeat_subset_Iio N_prev ℓ A_k ht_in
      have hbprev_lt : b_prev < N_prev := by rw [hNprev_eq]; omega
      omega

private lemma stepPattern_induction {c : ℕ → ℕ} {M L r : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hML : M = L * (r + 1)) (hc0 : c 0 = 0) (hmono : StrictMonoOn c (Finset.Iic r))
    (hgap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (c i - c (i - 1)) ≤ c (i + 1) - c i)
    (hc1 : M ≤ c 1) :
    ∀ k ≤ r - 1, ∃ A_k : Set ℕ, A_k ⊆ Set.Iio (stepPatternMod c r k) ∧
      ((r : ℝ) / ((r : ℝ) + 1)) * (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ k ≤
        finiteSchnirelmannDensity (stepPatternMod c r k) A_k ∧
      ¬ HasModShift (stepPatternMod c r k) (stepPatternSet c r k) A_k := by
  have hc1_pos : 0 < c 1 := by
    have hMpos : 0 < M := by rw [hML]; exact Nat.mul_pos (by omega) (Nat.succ_pos r)
    omega
  intro k hk
  induction k with
  | zero =>
    have hN0 : stepPatternMod c r 0 = (r + 1) * c 1 := by
      dsimp only [stepPatternMod]; rw [Nat.sub_zero]; ring
    obtain ⟨hsub, hdens, hno⟩ := unit_ap_density_and_no_shift hr hc1_pos
    refine ⟨Set.Iio (r * c 1), ?_, ?_, ?_⟩
    · rwa [hN0]
    · simpa only [pow_zero, mul_one, hN0] using hdens
    · rwa [hN0, stepPatternSet_zero c hr]
  | succ k ih =>
    obtain ⟨A_k, _, hAk_dens, hAk_no⟩ := ih ((Nat.le_succ k).trans hk)
    obtain ⟨hNprev_pos, hq_ge⟩ := stepPatternMod_quot_ge hr hL hML hc0 hmono hgap hc1 hk
    set N_prev := stepPatternMod c r k
    set N_next := stepPatternMod c r (k + 1)
    set q : ℕ := N_next / N_prev
    set ℓ : ℕ := q - 1
    have hℓ_ge : L - 1 ≤ ℓ := Nat.sub_le_sub_right hq_ge 1
    have hℓ1 : 1 ≤ ℓ := by omega
    have hq_eq : q = ℓ + 1 := by omega
    have hM1' : (ℓ + 1) * N_prev ≤ N_next := by
      rw [← hq_eq]; exact Nat.div_mul_le_self N_next N_prev
    have hM1 : ℓ * N_prev ≤ N_next :=
      (Nat.mul_le_mul_right N_prev (Nat.le_succ ℓ)).trans hM1'
    have hM2 : N_next ≤ (ℓ + 2) * N_prev := by
      have hlt : N_next < (q + 1) * N_prev := by
        have h := Nat.lt_mul_div_succ N_next hNprev_pos
        rwa [mul_comm] at h
      rw [hq_eq] at hlt
      exact hlt.le
    refine ⟨periodicRepeat N_prev ℓ A_k,
      (periodicRepeat_subset_Iio N_prev ℓ A_k).trans (Set.Iio_subset_Iio hM1), ?_,
      not_hasModShift_stepPattern_succ hr hc1_pos hmono hk hM1' hAk_no⟩
    have hratio : ((L : ℝ) - 1) / ((L : ℝ) + 1) ≤ (ℓ : ℝ) / ((ℓ : ℝ) + 2) := by
      have hLℓ : (L : ℝ) - 1 ≤ (ℓ : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hℓ_ge
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h
        exact h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnonneg : 0 ≤ ((r : ℝ) / ((r : ℝ) + 1)) * (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ k := by
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hbase0 : 0 ≤ ((L : ℝ) - 1) / ((L : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
      exact mul_nonneg (by positivity) (pow_nonneg hbase0 k)
    calc ((r : ℝ) / ((r : ℝ) + 1)) * (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ (k + 1)
        = (((L : ℝ) - 1) / ((L : ℝ) + 1)) *
            (((r : ℝ) / ((r : ℝ) + 1)) * (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ k) := by ring
      _ ≤ ((ℓ : ℝ) / ((ℓ : ℝ) + 2)) * finiteSchnirelmannDensity N_prev A_k :=
          mul_le_mul hratio hAk_dens hnonneg (by positivity)
      _ ≤ finiteSchnirelmannDensity N_next (periodicRepeat N_prev ℓ A_k) :=
          mul_div_le_finiteSchnirelmannDensity_periodicRepeat hNprev_pos hℓ1 hM1 hM2 A_k

/-! ### Step A (increasing gaps) and Step B (decreasing gaps) -/

private lemma stepA_increasing_gaps {ε : ℝ} {r L M : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hML : M = L * (r + 1))
    (hpow : 1 - ε ≤ (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ (r - 1))
    {b : ℕ → ℕ} (hmono : StrictMonoOn b (Finset.Iic r))
    (hgap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (b i - b (i - 1)) ≤ b (i + 1) - b i)
    (hb01 : M ≤ b 1 - b 0) (N₀ : ℕ) :
    ∃ N ≥ N₀, 0 < N ∧ ∃ A : Set ℕ, A ⊆ Set.Iio N ∧
      ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) ≤ finiteSchnirelmannDensity N A ∧
      ¬ HasModShift N (b '' Set.Iic r) A := by
  let c : ℕ → ℕ := fun i ↦ b i - b 0
  have hc0 : c 0 = 0 := Nat.sub_self (b 0)
  have hb0_le : ∀ i ≤ r, b 0 ≤ b i := fun i hi ↦
    hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.zero_le r)))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hi)) (Nat.zero_le i)
  have hc_mono : StrictMonoOn c (Finset.Iic r) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
    have hlt := hmono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hx))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hy)) hxy
    have hx0 := hb0_le x hx
    dsimp only [c]
    omega
  have hc_gap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (c i - c (i - 1)) ≤ c (i + 1) - c i := by
    intro i hi
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    have h1 := hgap i hi
    have hbi1 := hb0_le (i - 1) (by omega)
    have hbi := hb0_le i (by omega)
    have hbi2 := hb0_le (i + 1) (by omega)
    have heq1 : c i - c (i - 1) = b i - b (i - 1) := by dsimp only [c]; omega
    have heq2 : c (i + 1) - c i = b (i + 1) - b i := by dsimp only [c]; omega
    rw [heq1, heq2]
    exact h1
  have hc1 : M ≤ c 1 := hb01
  obtain ⟨A_base, hA_sub, hA_dens, hA_no⟩ :=
    stepPattern_induction hr hL hML hc0 hc_mono hc_gap hc1 (r - 1) le_rfl
  have hj0 : r - 1 - (r - 1) = 0 := Nat.sub_self _
  have hrk : r - 1 + 1 = r := Nat.sub_add_cancel hr
  set N_base : ℕ := stepPatternMod c r (r - 1)
  have hNbase_pos : 0 < N_base := by
    have hMpos : 0 < M := by
      rw [hML]
      exact Nat.mul_pos (by omega) (Nat.succ_pos r)
    have h1 : c 1 ≤ c (r - 1 + 1) :=
      hc_mono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hr))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (by omega)
    dsimp only [N_base, stepPatternMod]
    omega
  have hB_eq : stepPatternSet c r (r - 1) = c '' Set.Iic r := by
    dsimp only [stepPatternSet]
    rw [hj0, hrk]
    ext x
    simp only [Set.mem_ofPred_eq, Nat.le_zero, Finset.mem_Icc, Set.mem_image, Set.mem_Iic,
      zero_mul, add_zero]
    constructor
    · rintro (⟨u, rfl, rfl⟩ | ⟨s, ⟨_, hsr⟩, rfl⟩)
      · exact ⟨0, Nat.zero_le r, by rw [hc0, zero_mul]⟩
      · exact ⟨s, hsr, rfl⟩
    · rintro ⟨s, hsr, rfl⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact Or.inl ⟨0, rfl, by rw [hc0, zero_mul]⟩
      · exact Or.inr ⟨s, ⟨hs_pos, hsr⟩, rfl⟩
  rw [hB_eq] at hA_no
  let m : ℕ := max N₀ 1
  have hm1 : 1 ≤ m := le_max_right N₀ 1
  refine ⟨m * N_base, ?_, Nat.mul_pos hm1 hNbase_pos, periodicRepeat N_base m A_base,
    periodicRepeat_subset_Iio N_base m A_base, ?_, ?_⟩
  · calc N₀ ≤ m := le_max_left N₀ 1
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * N_base := Nat.mul_le_mul_left m hNbase_pos
  · have hbound : ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) ≤
        ((r : ℝ) / ((r : ℝ) + 1)) * (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ (r - 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    exact hbound.trans (hA_dens.trans (le_finiteSchnirelmannDensity_periodicRepeat hm1 A_base))
  · have hb_eq : b '' Set.Iic r = (· + b 0) '' (c '' Set.Iic r) := by
      ext x
      simp only [Set.mem_image, Set.mem_Iic]
      constructor
      · rintro ⟨i, hir, rfl⟩
        exact ⟨c i, ⟨i, hir, rfl⟩, Nat.sub_add_cancel (hb0_le i hir)⟩
      · rintro ⟨_, ⟨i, hir, rfl⟩, rfl⟩
        exact ⟨i, hir, (Nat.sub_add_cancel (hb0_le i hir)).symm⟩
    rw [hb_eq]
    exact not_hasModShift_add_right (Nat.mul_pos hm1 hNbase_pos)
      (not_hasModShift_periodicRepeat hNbase_pos hA_no)

private lemma stepB_decreasing_gaps {ε : ℝ} {r L M : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hML : M = L * (r + 1))
    (hpow : 1 - ε ≤ (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ (r - 1))
    {b : ℕ → ℕ} (hmono : StrictMonoOn b (Finset.Iic r))
    (hgap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (b (i + 1) - b i) ≤ b i - b (i - 1))
    (hbr : M ≤ b r - b (r - 1)) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ A : Set ℕ, A ⊆ Set.Iio N ∧
      ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) ≤ finiteSchnirelmannDensity N A ∧
      ¬ HasModShift N (b '' Set.Iic r) A := by
  let c : ℕ → ℕ := fun i ↦ b r - b (r - i)
  have hbr_le : ∀ i ≤ r, b i ≤ b r := fun i hi ↦
    hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hi))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl)) hi
  have hc_mono : StrictMonoOn c (Finset.Iic r) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
    have hlt := hmono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.sub_le r y)))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.sub_le r x))) (by omega)
    have hbx := hbr_le (r - x) (Nat.sub_le r x)
    dsimp only [c]
    omega
  have hc_gap : ∀ i ∈ Finset.Icc 1 (r - 1), M * (c i - c (i - 1)) ≤ c (i + 1) - c i := by
    intro i hi
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    have hmem : r - i ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := hgap (r - i) hmem
    have hri_add : r - (i - 1) = r - i + 1 := by omega
    have hri_sub : r - (i + 1) = r - i - 1 := by omega
    have hle1 : b (r - i - 1) ≤ b (r - i) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (Nat.sub_le _ _)
    have hle2 : b (r - i) ≤ b (r - i + 1) :=
      hmono.monotoneOn (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) (Nat.le_succ _)
    have hle3 : b (r - i + 1) ≤ b r := hbr_le (r - i + 1) (by omega)
    have heq1 : c i - c (i - 1) = b (r - i + 1) - b (r - i) := by
      dsimp only [c]; rw [hri_add]; omega
    have heq2 : c (i + 1) - c i = b (r - i) - b (r - i - 1) := by
      dsimp only [c]; rw [hri_sub]; omega
    rw [heq1, heq2]
    exact h1
  have hc1 : M ≤ c 1 - c 0 := by
    dsimp only [c]
    rw [Nat.sub_zero, Nat.sub_self, Nat.sub_zero]
    exact hbr
  obtain ⟨N, hN0, hNpos, A_tilde, _, hA_dens, hA_no⟩ :=
    stepA_increasing_gaps hr hL hML hpow hc_mono hc_gap hc1 N₀
  let A_ref : Set ℕ := {x : ℕ | x < N ∧ N - 1 - x ∈ A_tilde}
  have hcard_eq : Dynamics.prefixCard A_ref N = Dynamics.prefixCard A_tilde N := by
    classical
    rw [Dynamics.prefixCard_eq_card_filter, Dynamics.prefixCard_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ N - 1 - x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      refine ⟨N - 1 - y, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by simpa [show N - 1 - (N - 1 - y) = y by omega] using hy.2⟩
  have hprefix_ge : ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) * (N : ℝ) ≤
      (Dynamics.prefixCard A_ref N : ℝ) := by
    rw [hcard_eq]
    exact (mul_le_mul_of_nonneg_right hA_dens (Nat.cast_nonneg N)).trans
      (finiteSchnirelmannDensity_mul_le_prefixCard le_rfl A_tilde)
  obtain ⟨s, _, hs_dens⟩ := exists_shift_le_finiteSchnirelmannDensity hNpos hprefix_ge
  have hno_ref : ¬ HasModShift N (b '' Set.Iic r) A_ref := by
    intro hmod
    rw [hasModShift_iff] at hmod
    obtain ⟨t, _, hmem⟩ := hmod
    apply hA_no
    rw [hasModShift_iff]
    let s₀ : ℕ := N - 1 - (t + b r) % N
    have hmod_r : (t + b r) % N < N := Nat.mod_lt _ hNpos
    refine ⟨s₀, by omega, fun p hp ↦ ?_⟩
    obtain ⟨j, hjr, rfl⟩ := hp
    have hij : r - j ≤ r := Nat.sub_le r j
    have hmem_ij := hmem (b (r - j)) ⟨r - j, hij, rfl⟩
    obtain ⟨hlt_ij, ha_in⟩ := hmem_ij
    have hsub_eq : r - (r - j) = j := Nat.sub_sub_self hjr
    have hadd_b : b (r - j) + c j = b r := by
      have hle : b (r - j) ≤ b r := hbr_le (r - j) hij
      dsimp only [c]
      omega
    have hmod_eq : (s₀ + c j) % N = N - 1 - (t + b (r - j)) % N := by
      have hN_z : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
      have hz_rhs_lt : (N - 1 - (t + b (r - j)) % N : ℕ) < N := by omega
      have hcong : ((s₀ + c j : ℕ) : ℤ) % (N : ℤ) =
          ((N - 1 - (t + b (r - j)) % N : ℕ) : ℤ) % (N : ℤ) := by
        have hs₀_z : (s₀ : ℤ) = (N : ℤ) - 1 - (((t + b r) % N : ℕ) : ℤ) := by
          dsimp only [s₀]
          omega
        have hrhs_z : ((N - 1 - (t + b (r - j)) % N : ℕ) : ℤ) =
            (N : ℤ) - 1 - (((t + b (r - j)) % N : ℕ) : ℤ) := by
          omega
        have hdiff_dvd : (N : ℤ) ∣ (((s₀ + c j : ℕ) : ℤ) -
            ((N - 1 - (t + b (r - j)) % N : ℕ) : ℤ)) := by
          push_cast
          rw [hs₀_z, hrhs_z]
          have h1 : (((t + b r) % N : ℕ) : ℤ) = ((t + b r : ℕ) : ℤ) % (N : ℤ) := by
            push_cast; rfl
          have h2 : (((t + b (r - j)) % N : ℕ) : ℤ) =
              ((t + b (r - j) : ℕ) : ℤ) % (N : ℤ) := by
            push_cast; rfl
          have hbr_z : ((t + b r : ℕ) : ℤ) = ((t + b (r - j) : ℕ) : ℤ) + (c j : ℤ) := by
            exact_mod_cast (by omega : t + b r = t + b (r - j) + c j)
          rw [Int.emod_def ((t + b r : ℕ) : ℤ) (N : ℤ)] at h1
          rw [Int.emod_def ((t + b (r - j) : ℕ) : ℤ) (N : ℤ)] at h2
          refine ⟨(((t + b r : ℕ) : ℤ) / (N : ℤ)) -
              (((t + b (r - j) : ℕ) : ℤ) / (N : ℤ)), ?_⟩
          rw [h1, h2, hbr_z]
          ring
        exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiff_dvd)
      have hlhs : (((s₀ + c j) % N : ℕ) : ℤ) = ((s₀ + c j : ℕ) : ℤ) % (N : ℤ) := by
        push_cast; rfl
      have hrhs : ((N - 1 - (t + b (r - j)) % N : ℕ) : ℤ) =
          ((N - 1 - (t + b (r - j)) % N : ℕ) : ℤ) % (N : ℤ) :=
        (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hz_rhs_lt)).symm
      exact_mod_cast hlhs.trans (hcong.trans hrhs.symm)
    rwa [hmod_eq]
  refine ⟨N, hN0, shiftedModSet N s A_ref, fun _ hx ↦ (mem_shiftedModSet_iff.mp hx).1, hs_dens, ?_⟩
  rwa [hasModShift_shiftedModSet_iff]

/-! ### Main theorems -/

/-- For every `ε > 0` and `r ≥ 1`, there exists `M ≥ 2` such that every strictly increasing
`(r + 1)`-tuple `b 0 < ... < b r` whose gaps either increase geometrically by at least `M` with
`M ≤ b 1 - b 0` or decrease geometrically by at least `M` with `M ≤ b r - b (r - 1)` is avoided
modulo arbitrarily large `N` by a subset `A ⊆ [0, N)` of finite Schnirelmann density at least
`((r : ℝ) / (r + 1)) * (1 - ε)`. -/
theorem forbiddingIncreasingGaps {ε : ℝ} {r : ℕ} (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ b : ℕ → ℕ,
      StrictMonoOn b (Finset.Iic r) →
      (((∀ i ∈ Finset.Icc 1 (r - 1), M * (b i - b (i - 1)) ≤ b (i + 1) - b i) ∧
          M ≤ b 1 - b 0) ∨
        ((∀ i ∈ Finset.Icc 1 (r - 1), M * (b (i + 1) - b i) ≤ b i - b (i - 1)) ∧
          M ≤ b r - b (r - 1))) →
      ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ A : Set ℕ, A ⊆ Set.Iio N ∧
        ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) ≤ finiteSchnirelmannDensity N A ∧
        ¬ HasModShift N (b '' Set.Iic r) A := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨2, le_rfl, fun b _ _ N₀ ↦ ⟨max N₀ 1, le_max_left N₀ 1, ∅, Set.empty_subset _, ?_, ?_⟩⟩
    · have hle0 : ((r : ℝ) / ((r : ℝ) + 1)) * (1 - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hε1)
      exact hle0.trans (finiteSchnirelmannDensity_nonneg _ _)
    · intro hmod
      rw [hasModShift_iff] at hmod
      obtain ⟨t, _, ht⟩ := hmod
      exact Set.notMem_empty _ (ht (b 0) ⟨0, Set.mem_Iic.mpr (Nat.zero_le r), rfl⟩)
  · obtain ⟨L, hL_real⟩ := exists_nat_ge (max 2 (2 * (r : ℝ) / ε))
    have hL2_real : (2 : ℝ) ≤ (L : ℝ) := (le_max_left 2 _).trans hL_real
    have hL2 : 2 ≤ L := by exact_mod_cast hL2_real
    have hL_eps : 2 * (r : ℝ) / ε ≤ (L : ℝ) := (le_max_right 2 _).trans hL_real
    have hpow : 1 - ε ≤ (((L : ℝ) - 1) / ((L : ℝ) + 1)) ^ (r - 1) := by
      have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hbase_eq : ((L : ℝ) - 1) / ((L : ℝ) + 1) = 1 + (-(2 / ((L : ℝ) + 1))) := by
        field_simp
        ring
      have hneg2 : (-2 : ℝ) ≤ -(2 / ((L : ℝ) + 1)) := by
        rw [neg_le_neg_iff]
        have hdiv1 : 2 / ((L : ℝ) + 1) ≤ 1 := (div_le_one hL1_pos).mpr (by linarith)
        linarith
      have hbern := one_add_mul_le_pow hneg2 (r - 1)
      have herr : ((r - 1 : ℕ) : ℝ) * (2 / ((L : ℝ) + 1)) ≤ ε := by
        have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
        have hdiv_le : 2 * (r : ℝ) ≤ ε * ((L : ℝ) + 1) := by
          have h1 : 2 * (r : ℝ) ≤ ε * (L : ℝ) := by
            have h0 := (div_le_iff₀ hε).mp hL_eps
            linarith
          linarith
        calc ((r - 1 : ℕ) : ℝ) * (2 / ((L : ℝ) + 1))
            ≤ (r : ℝ) * (2 / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_right hr1_le (by positivity)
          _ = (2 * (r : ℝ)) / ((L : ℝ) + 1) := by ring
          _ ≤ (ε * ((L : ℝ) + 1)) / ((L : ℝ) + 1) :=
              div_le_div_of_nonneg_right hdiv_le (by positivity)
          _ = ε := mul_div_cancel_right₀ ε hL1_pos.ne'
      rw [hbase_eq]
      linarith
    let M : ℕ := L * (r + 1)
    have hM2 : 2 ≤ M := by
      have h1 : 2 * 2 ≤ L * (r + 1) := Nat.mul_le_mul hL2 (by omega)
      omega
    refine ⟨M, hM2, fun b hb_mono hgap N₀ ↦ ?_⟩
    rcases hgap with ⟨hinc, hb01⟩ | ⟨hdec, hbr⟩
    · obtain ⟨N, hN0, _, A, hAsub, hAdens, hAno⟩ :=
        stepA_increasing_gaps hr hL2 rfl hpow hb_mono hinc hb01 N₀
      exact ⟨N, hN0, A, hAsub, hAdens, hAno⟩
    · exact stepB_decreasing_gaps hr hL2 rfl hpow hb_mono hdec hbr N₀

/-- For every `ε > 0`, there exists `K ≥ 1` such that every finite subset `P : Finset ℕ` with
`K ≤ P.card` is avoided modulo arbitrarily large `N` by a subset `A ⊆ [0, N)` satisfying
`1 - ε ≤ finiteSchnirelmannDensity N A`. -/
theorem forbiddingFinitePatterns {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ P : Finset ℕ, K ≤ P.card →
      ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ A : Set ℕ, A ⊆ Set.Iio N ∧
        1 - ε ≤ finiteSchnirelmannDensity N A ∧ ¬ HasModShift N (P : Set ℕ) A := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨1, le_rfl, fun P hP N₀ ↦ ⟨max N₀ 1, le_max_left N₀ 1, ∅, Set.empty_subset _, ?_, ?_⟩⟩
    · exact (sub_nonpos.mpr hε1).trans (finiteSchnirelmannDensity_nonneg _ _)
    · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le zero_lt_one hP)
      intro hmod
      rw [hasModShift_iff] at hmod
      obtain ⟨t, _, ht⟩ := hmod
      exact Set.notMem_empty _ (ht p₀ (Finset.mem_coe.mpr hp₀))
  · let r : ℕ := max 1 (Nat.ceil (2 / ε))
    have hr1 : 1 ≤ r := le_max_left 1 _
    have hr_eps : 2 / ε ≤ (r : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hq_pos : 0 < (r : ℝ) / ((r : ℝ) + 1) := div_pos hr_pos hr1_pos
    have hq_gt : 1 - ε < (r : ℝ) / ((r : ℝ) + 1) := by
      have h1 : 2 ≤ ε * (r : ℝ) := by
        have h0 := (div_le_iff₀ hε).mp hr_eps
        linarith
      have h2 : 1 < ε * ((r : ℝ) + 1) := by nlinarith
      have hdiv : 1 / ((r : ℝ) + 1) < ε := (div_lt_iff₀ hr1_pos).mpr (by linarith)
      have heq : (r : ℝ) / ((r : ℝ) + 1) = 1 - 1 / ((r : ℝ) + 1) := by
        field_simp [hr1_pos.ne']
        ring
      linarith
    let δ : ℝ := 1 - (1 - ε) / ((r : ℝ) / ((r : ℝ) + 1))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, div_lt_one hq_pos]
      exact hq_gt
    have hprod_eq : ((r : ℝ) / ((r : ℝ) + 1)) * (1 - δ) = 1 - ε := by
      dsimp only [δ]
      rw [sub_sub_cancel, mul_div_cancel₀ _ hq_pos.ne']
    obtain ⟨M, hM2, hforbid⟩ := forbiddingIncreasingGaps hδ_pos hr1
    obtain ⟨K, hK1, hramsey⟩ := exists_geom_gaps_subset_with_edge_gap hM2 hr1
    refine ⟨K, hK1, fun P hPK N₀ ↦ ?_⟩
    obtain ⟨b, hb_mono, hb_mem, hb_gaps⟩ := hramsey P hPK
    obtain ⟨N, hN0, A, hAsub, hAdens, hAno⟩ := hforbid b hb_mono hb_gaps N₀
    refine ⟨N, hN0, A, hAsub, hprod_eq ▸ hAdens, fun hmod ↦ hAno ?_⟩
    rw [hasModShift_iff] at hmod ⊢
    obtain ⟨t, ht, hmem⟩ := hmod
    refine ⟨t, ht, fun p hp ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := hp
    exact hmem (b i) (Finset.mem_coe.mpr (hb_mem i (Finset.mem_Iic.mpr (Set.mem_Iic.mp hi))))

end Papers.arxiv_2606_07310
