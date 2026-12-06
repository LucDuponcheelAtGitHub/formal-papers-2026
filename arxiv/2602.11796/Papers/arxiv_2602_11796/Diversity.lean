module

public import Papers.arxiv_2602_11796.CaseThree
public import Papers.arxiv_2602_11796.CaseOne
public import Papers.arxiv_2602_11796.CaseTwo
public import Papers.arxiv_2602_11796.SpreadApprox
public import Papers.arxiv_2602_11796.ExactSize
public import Papers.arxiv_2602_11796.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Case 3b (`k < t < k + 35`), Main Diversity Theorem, and Counterexamples

Formalizes the remainder of Section 3 and the main theorem of Inozemtsev and Kupavskii
("Frankl's diversity theorem for permutations"):

1. **Case 3b (`k < t < k + 35`)**: `case_three_lt_35`, including the `k = n - 3`, `t = n - 2`
   equality characterization `ℱ' = EFamily n (n - 2)`.
2. **Main theorem and non-vacuity**: `diversity` and
   `diversity_nonvacuous_witness` on `EFamily (2 ^ 1000) 2`.
3. **Literal source counterexamples**: `numDerangements_l134_literal_counterexample`
   (`diversity.tex:134`) and `spreadtheorem_unguarded_counterexample` (Theorem 7
   without `1 < rδ`) (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Case 3b (`k < t < k + 35`) and Remainder Hitting-Set Bound -/

section CaseThreeLt35

private lemma sum_le_two_mul_zero_of_step' {a : ℕ → ℕ} {N : ℕ}
    (hstep : ∀ s, s + 1 < N → 2 * a (s + 1) ≤ a s) :
    ∑ s ∈ Finset.range N, a s ≤ 2 * a 0 := by
  cases N with
  | zero => simp
  | succ K =>
    have hgeom : ∀ M, M ≤ K → ∑ s ∈ Finset.range (M + 1), a s + a M ≤ 2 * a 0 := by
      intro M hM; induction M with
      | zero => simp; omega
      | succ m ihm =>
        rw [Finset.sum_range_succ (n := m + 1)]
        have h1 := ihm (Nat.le_of_succ_le hM)
        have h2 := hstep m (by omega)
        omega
    have hfin := hgeom K le_rfl
    omega

private lemma three_eighty_pow_le_factorial : ∀ m : ℕ, 379 ≤ m → 380 ^ (m - 379) ≤ m.factorial := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact Nat.succ_le_of_lt (Nat.factorial_pos 379)
  | succ m hm ih =>
    rw [show m + 1 - 379 = (m - 379) + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma factorial_le_hundred_pow : ∀ k : ℕ, k ≤ 78 → k.factorial ≤ 100 ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private lemma hitsets_tail_term_le {n i : ℕ} (hn : 2 ^ 1000 ≤ n)
    (hi1 : n - 79 ≤ i) (hi2 : i ≤ n - 1) :
    38 ^ i * (n - 1 - i).factorial ≤ (n - 4).factorial := by
  have hn2000 : 2000 ≤ n :=
    (by norm_num : 2000 ≤ 2 ^ 11).trans (two_pow_ge_of_1000' hn (by decide : 11 ≤ 1000))
  have h380 : 380 ^ (n - 383) ≤ (n - 4).factorial := by
    simpa [show n - 4 - 379 = n - 383 by omega] using
      three_eighty_pow_le_factorial (n - 4) (by omega)
  have hfac : (n - 1 - i).factorial ≤ 100 ^ 78 :=
    (factorial_le_hundred_pow (n - 1 - i) (by omega)).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h38_pow : 38 ^ i ≤ 38 ^ (n - 383) * (100 ^ 191 * 100 ^ 191) := by
    calc 38 ^ i ≤ 38 ^ ((n - 383) + 191 + 191) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 38 ^ (n - 383) * (38 ^ 191 * 38 ^ 191) := by rw [pow_add, pow_add, mul_assoc]
      _ ≤ 38 ^ (n - 383) * (100 ^ 191 * 100 ^ 191) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.pow_le_pow_left (by decide : 38 ≤ 100) 191)
            (Nat.pow_le_pow_left (by decide : 38 ≤ 100) 191))
  have h100 : (100 ^ 191 * 100 ^ 191) * 100 ^ 78 ≤ 10 ^ (n - 383) := by
    have hsplit : n - 383 = 230 + (230 + (230 + (230 + (n - 1303)))) := by omega
    have hpos : 1 ≤ 10 ^ (n - 1303) := Nat.one_le_pow _ _ (by decide)
    have hpow4 : 10 ^ 230 * 10 ^ 230 * (10 ^ 230 * 10 ^ 230) ≤ 10 ^ (n - 383) := by
      rw [hsplit, pow_add, pow_add, pow_add, pow_add]
      calc 10 ^ 230 * 10 ^ 230 * (10 ^ 230 * 10 ^ 230)
          = 10 ^ 230 * (10 ^ 230 * (10 ^ 230 * (10 ^ 230 * 1))) := by ring
        _ ≤ 10 ^ 230 * (10 ^ 230 * (10 ^ 230 * (10 ^ 230 * 10 ^ (n - 1303)))) := by gcongr
    calc (100 ^ 191 * 100 ^ 191) * 100 ^ 78
        = (100 ^ 191 * 100 ^ 39) * (100 ^ 191 * 100 ^ 39) := by
          rw [show (78 : ℕ) = 39 + 39 by decide, pow_add]; ring
      _ = 100 ^ 230 * 100 ^ 230 := by rw [← pow_add]
      _ = (10 * 10) ^ 230 * (10 * 10) ^ 230 := by rw [show (100 : ℕ) = 10 * 10 by decide]
      _ = 10 ^ 230 * 10 ^ 230 * (10 ^ 230 * 10 ^ 230) := by rw [mul_pow]
      _ ≤ 10 ^ (n - 383) := hpow4
  calc 38 ^ i * (n - 1 - i).factorial
      ≤ (38 ^ (n - 383) * (100 ^ 191 * 100 ^ 191)) * 100 ^ 78 := Nat.mul_le_mul h38_pow hfac
    _ = 38 ^ (n - 383) * ((100 ^ 191 * 100 ^ 191) * 100 ^ 78) := by rw [mul_assoc]
    _ ≤ 38 ^ (n - 383) * 10 ^ (n - 383) := Nat.mul_le_mul_left _ h100
    _ = 380 ^ (n - 383) := by rw [← mul_pow]; norm_num
    _ ≤ (n - 4).factorial := h380

private lemma hitsets_sum_le {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    ∑ i ∈ Finset.Icc 2 (n - 1), 38 ^ i * (n - 1 - i).factorial ≤
      2889 * (n - 3).factorial := by
  have hn2000 : 2000 ≤ n :=
    (by norm_num : 2000 ≤ 2 ^ 11).trans (two_pow_ge_of_1000' hn (by decide : 11 ≤ 1000))
  have hsplit : Finset.Icc 2 (n - 1) ⊆
      Finset.Icc 2 (n - 80) ∪ Finset.Icc (n - 79) (n - 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢
    omega
  have hsub1 : ∑ i ∈ Finset.Icc 2 (n - 80), 38 ^ i * (n - 1 - i).factorial ≤
      2888 * (n - 3).factorial := by
    have hIcc : Finset.Icc 2 (n - 80) = (Finset.range (n - 81)).image (· + 2) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h2, h80⟩ ↦ ⟨i - 2, by omega, by omega⟩, fun ⟨r, hr, hri⟩ ↦ ⟨by omega, by omega⟩⟩
    let b : ℕ → ℕ := fun r ↦ 38 ^ (r + 2) * (n - 1 - (r + 2)).factorial
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hstep : ∀ s, s + 1 < n - 81 → 2 * b (s + 1) ≤ b s := fun s hs ↦ by
      dsimp [b]
      have hfac : (n - 1 - (s + 2)).factorial =
          (n - 1 - (s + 2)) * (n - 1 - (s + 1 + 2)).factorial := by
        rw [show n - 1 - (s + 2) = (n - 1 - (s + 1 + 2)) + 1 by omega, Nat.factorial_succ]
      have hmul : 2 * 38 ≤ n - 1 - (s + 2) := by omega
      calc 2 * (38 ^ (s + 1 + 2) * (n - 1 - (s + 1 + 2)).factorial)
          = (2 * 38) * (38 ^ (s + 2) * (n - 1 - (s + 1 + 2)).factorial) := by
              rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]; ring
        _ ≤ (n - 1 - (s + 2)) * (38 ^ (s + 2) * (n - 1 - (s + 1 + 2)).factorial) :=
              Nat.mul_le_mul_right _ hmul
        _ = 38 ^ (s + 2) * (n - 1 - (s + 2)).factorial := by rw [hfac]; ring
    have hsum := sum_le_two_mul_zero_of_step' hstep
    have h2888 : 2 * b 0 = 2888 * (n - 3).factorial := by
      dsimp [b]; rw [show n - 1 - 2 = n - 3 by omega]; ring
    exact hsum.trans_eq h2888
  have hsub2 : ∑ i ∈ Finset.Icc (n - 79) (n - 1), 38 ^ i * (n - 1 - i).factorial ≤
      (n - 3).factorial := by
    have hfac : (n - 3).factorial = (n - 3) * (n - 4).factorial := by
      rw [show n - 3 = (n - 4) + 1 by omega, Nat.factorial_succ]
    calc ∑ i ∈ Finset.Icc (n - 79) (n - 1), 38 ^ i * (n - 1 - i).factorial
        ≤ ∑ _i ∈ Finset.Icc (n - 79) (n - 1), (n - 4).factorial :=
          Finset.sum_le_sum fun i hi ↦
            hitsets_tail_term_le hn (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      _ = #(Finset.Icc (n - 79) (n - 1)) * (n - 4).factorial := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n - 3) * (n - 4).factorial := by
          rw [Nat.card_Icc]; exact Nat.mul_le_mul_right _ (by omega)
      _ = (n - 3).factorial := hfac.symm
  calc ∑ i ∈ Finset.Icc 2 (n - 1), 38 ^ i * (n - 1 - i).factorial
      ≤ ∑ i ∈ Finset.Icc 2 (n - 80) ∪ Finset.Icc (n - 79) (n - 1),
          38 ^ i * (n - 1 - i).factorial :=
        Finset.sum_le_sum_of_subset hsplit
    _ = (∑ i ∈ Finset.Icc 2 (n - 80), 38 ^ i * (n - 1 - i).factorial) +
          ∑ i ∈ Finset.Icc (n - 79) (n - 1), 38 ^ i * (n - 1 - i).factorial :=
        Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega)
    _ ≤ 2888 * (n - 3).factorial + (n - 3).factorial := Nat.add_le_add hsub1 hsub2
    _ = 2889 * (n - 3).factorial := by ring

private lemma isPartialPerm_map_shiftPairUp' {m n : ℕ} (hmn : m + 1 ≤ n)
    {A : Finset (Fin m × Fin m)} (hA : IsPartialPerm m A) :
    IsPartialPerm n (A.map (shiftPairUp hmn)) := by
  rw [isPartialPerm_iff] at hA ⊢
  simp only [Finset.mem_map, shiftPairUp_apply]
  refine ⟨?_, ?_⟩
  · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ h1
    have h1' : a.1 = b.1 := Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    have h2' := hA.1 a ha b hb h1'
    exact Fin.ext (by dsimp; rw [h2'])
  · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ h2
    have h2' : a.2 = b.2 := Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
    have h1' := hA.2 a ha b hb h2'
    exact Fin.ext (by dsimp; rw [h1'])

private lemma case_three_lt_35_R_extra_card_le {n k t : ℕ} (hn : 2 ^ 1000 ≤ n)
    (ht : 2 ≤ t) (htn : t ≤ n) (htk34 : t - k ≤ 34) (hk : k ≤ t)
    {𝒮₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1)))}
    {𝒮₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1)))}
    (h𝒮₂_ne : 𝒮₂.Nonempty)
    (h𝒮₂_sz : ∀ B ∈ 𝒮₂, #B ≤ Nat.ceil (1.1 * ((t : ℝ) - k)))
    (hinter : ∀ A₁ ∈ 𝒮₁, ∀ A₂ ∈ 𝒮₂,
      ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))))
    {ℱ_rest R₁ : Finset (Equiv.Perm (Fin n))}
    (hΔ_0 : ∀ σ ∈ ℱ_rest, σ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hΔ_cov : ∀ σ ∈ ℱ_rest \ R₁, ∃ A₁ ∈ 𝒮₁, A₁ ⊆ graphToMatchDown (by omega) σ) :
    let S₀ : Finset (Fin (t - 1) × Fin (t - 1)) := Finset.univ.filter fun p ↦ ∀ B ∈ 𝒮₂, p ∈ B;
    let S₀_full := S₀.map (shiftPairUp (m := t - 1) (n := n) (by omega));
    let R_extra := (ℱ_rest \ R₁).filter fun σ ↦ Disjoint (restGraph n σ) S₀_full;
    #R_extra ≤ 2889 * (n - 3).factorial := by
  classical
  intro S₀ S₀_full R_extra
  have hn0 : 0 < n := by omega
  let z : Fin n := ⟨0, hn0⟩
  by_cases hS₀_mem : S₀ ∈ 𝒮₂
  · have hEmpty : R_extra = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hσr, hdisj⟩ := Finset.mem_filter.mp hσ
      obtain ⟨A₁, hA₁, hA₁sub⟩ := hΔ_cov σ hσr
      obtain ⟨q, hqA₁, hqS₀⟩ := Finset.not_disjoint_iff.mp (hinter A₁ hA₁ S₀ hS₀_mem)
      obtain ⟨u, huS₀, rfl⟩ := Finset.mem_map.mp hqS₀
      have hq_mem : shiftPairUp (m := n - 1) (n := n) (by omega)
          (embedTopLeft (by omega : t - 1 ≤ n - 1) u) ∈ restGraph n σ :=
        graphToMatchDown_map_shiftPairUp hn0 σ ▸ Finset.mem_map_of_mem _ (hA₁sub hqA₁)
      have hq_eq : shiftPairUp (m := n - 1) (n := n) (by omega)
          (embedTopLeft (by omega : t - 1 ≤ n - 1) u) =
          shiftPairUp (m := t - 1) (n := n) (by omega) u := by
        ext <;> simp [shiftPairUp_apply, embedTopLeft_apply]
      exact Finset.disjoint_left.mp hdisj (hq_eq ▸ hq_mem) (Finset.mem_map_of_mem _ huS₀)
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  · let box₀ : Finset (Fin (t - 1) × Fin (t - 1)) := Finset.univ.filter (· ∉ S₀)
    let 𝒮₂_red : Finset (Finset (Fin (t - 1) × Fin (t - 1))) := 𝒮₂.image fun B ↦ B \ S₀
    have h𝒮₂_red_ne : 𝒮₂_red.Nonempty := h𝒮₂_ne.image _
    have h𝒮₂_red_bd : ∀ R ∈ 𝒮₂_red, #R ≤ 38 := by
      intro R hR
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
      have hceil : Nat.ceil (1.1 * ((t : ℝ) - k)) ≤ 38 := by
        rw [Nat.ceil_le]
        have htc : (t : ℝ) - k = ((t - k : ℕ) : ℝ) := (Nat.cast_sub hk).symm
        have h34 : ((t - k : ℕ) : ℝ) ≤ 34 := by exact_mod_cast htk34
        linarith
      exact (Finset.card_le_card Finset.sdiff_subset).trans ((h𝒮₂_sz B hB).trans hceil)
    have hno_one_hit : ∀ p ∈ box₀, ∃ R ∈ 𝒮₂_red, p ∉ R := by
      intro p hp
      have hpS₀ : p ∉ S₀ := (Finset.mem_filter.mp hp).2
      have hnot : ¬ ∀ B ∈ 𝒮₂, p ∈ B := fun h ↦ hpS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnot
      obtain ⟨B, hB, hpB⟩ := hnot
      exact ⟨B \ S₀, Finset.mem_image_of_mem _ hB, fun h ↦ hpB (Finset.mem_sdiff.mp h).1⟩
    let minHit : ℕ → Finset (Finset (Fin (t - 1) × Fin (t - 1))) := fun i ↦
      {H ∈ box₀.powersetCard i | IsPartialPerm (t - 1) H ∧
        (∀ R ∈ 𝒮₂_red, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒮₂_red, Disjoint (H.erase x) R}
    have hR_cov : R_extra ⊆ (Finset.Icc 2 (t - 1)).biUnion fun i ↦ (minHit i).biUnion fun H ↦
        permWith n (insert (z, z) (H.map (shiftPairUp (m := t - 1) (n := n) (by omega)))) := by
      intro σ hσ
      obtain ⟨hσr, hdisj_S₀⟩ := Finset.mem_filter.mp hσ
      have hσ0 : σ z = z := hΔ_0 σ (Finset.mem_sdiff.mp hσr).1
      obtain ⟨A₁, hA₁, hA₁sub⟩ := hΔ_cov σ hσr
      let emb := embedTopLeft (by omega : t - 1 ≤ n - 1)
      let H₀ : Finset (Fin (t - 1) × Fin (t - 1)) :=
        box₀.filter fun q ↦ emb q ∈ graphToMatchDown hn0 σ
      have hH₀_pp : IsPartialPerm (t - 1) H₀ := by
        have hgmd_pp : IsPartialPerm (n - 1) (graphToMatchDown hn0 σ) := by
          have hr := isPartialPerm_iff.mp (isPartialPerm_restGraph n σ)
          rw [isPartialPerm_iff]
          simp only [mem_graphToMatchDown]
          refine ⟨fun p hp q hq h1 ↦ ?_, fun p hp q hq h2 ↦ ?_⟩
          · have h1' : (shiftPairUp (m := n - 1) (n := n) (by omega) p).1 =
                (shiftPairUp (m := n - 1) (n := n) (by omega) q).1 := by
              simp [shiftPairUp_apply, h1]
            have he := congrArg Fin.val (hr.1 _ hp _ hq h1')
            simp only [shiftPairUp_apply] at he; exact Fin.ext (by omega)
          · have h2' : (shiftPairUp (m := n - 1) (n := n) (by omega) p).2 =
                (shiftPairUp (m := n - 1) (n := n) (by omega) q).2 := by
              simp [shiftPairUp_apply, h2]
            have he := congrArg Fin.val (hr.2 _ hp _ hq h2')
            simp only [shiftPairUp_apply] at he; exact Fin.ext (by omega)
        rw [isPartialPerm_iff] at hgmd_pp ⊢
        refine ⟨fun p hp q hq h1 ↦ ?_, fun p hp q hq h2 ↦ ?_⟩
        · have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have he := hgmd_pp.1 _ hp' _ hq' (Fin.ext (by simpa [emb] using congrArg Fin.val h1))
          exact Fin.ext (by simpa [emb] using congrArg Fin.val he)
        · have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have he := hgmd_pp.2 _ hp' _ hq' (Fin.ext (by simpa [emb] using congrArg Fin.val h2))
          exact Fin.ext (by simpa [emb] using congrArg Fin.val he)
      have hH₀_hit : ∀ R ∈ 𝒮₂_red, ¬ Disjoint H₀ R := by
        intro R hR hdisj
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
        obtain ⟨x, hxA₁, hxB⟩ := Finset.not_disjoint_iff.mp (hinter A₁ hA₁ B hB)
        obtain ⟨q, hqB, rfl⟩ := Finset.mem_map.mp hxB
        have hq_gmd : emb q ∈ graphToMatchDown hn0 σ := hA₁sub hxA₁
        have hqnS₀ : q ∉ S₀ := fun hqS₀ ↦ by
          have hmem_rest : shiftPairUp (m := n - 1) (n := n) (by omega) (emb q) ∈
              restGraph n σ :=
            graphToMatchDown_map_shiftPairUp hn0 σ ▸ Finset.mem_map_of_mem _ hq_gmd
          have hq_eq : shiftPairUp (m := n - 1) (n := n) (by omega) (emb q) =
              shiftPairUp (m := t - 1) (n := n) (by omega) q := by
            ext <;> simp [shiftPairUp_apply, emb, embedTopLeft_apply]
          exact Finset.disjoint_left.mp hdisj_S₀ (hq_eq ▸ hmem_rest)
            (Finset.mem_map_of_mem _ hqS₀)
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqnS₀⟩, hq_gmd⟩)
          (Finset.mem_sdiff.mpr ⟨hqB, hqnS₀⟩)
      let cands := H₀.powerset.filter fun H ↦ ∀ R ∈ 𝒮₂_red, ¬ Disjoint H R
      have hcands_ne : cands.Nonempty :=
        ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hH₀_hit⟩⟩
      obtain ⟨H, hHc, hH_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
      have hHm := Finset.mem_filter.mp hHc
      have hH_sub : H ⊆ H₀ := Finset.mem_powerset.mp hHm.1
      have hH_box : H ⊆ box₀ := hH_sub.trans (Finset.filter_subset _ _)
      have hH_pp : IsPartialPerm (t - 1) H := isPartialPerm_subset hH_sub hH₀_pp
      have hH_min' : ∀ x ∈ H, ∃ R ∈ 𝒮₂_red, Disjoint (H.erase x) R := fun x hx ↦ by
        by_contra hnone; push Not at hnone
        have hle := hH_min (H.erase x) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x H).trans hH_sub), hnone⟩)
        rw [Finset.card_erase_of_mem hx] at hle
        have hpos : 0 < #H := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hH_ge2 : 2 ≤ #H := by
        by_contra hlt; push Not at hlt
        interval_cases hcard : #H
        · rw [Finset.card_eq_zero] at hcard; subst hcard
          obtain ⟨R, hR⟩ := h𝒮₂_red_ne
          exact hHm.2 R hR (Finset.disjoint_empty_left _)
        · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
          obtain ⟨R, hR, hpR⟩ := hno_one_hit p (hH_box (Finset.mem_singleton_self p))
          exact hHm.2 R hR (Finset.disjoint_singleton_left.mpr hpR)
      have hH_le : #H ≤ t - 1 := by
        rw [← hH_pp.card_image_fst]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (t - 1))
      refine Finset.mem_biUnion.mpr ⟨#H, Finset.mem_Icc.mpr ⟨hH_ge2, hH_le⟩,
        Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨hH_box, rfl⟩, hH_pp, hHm.2, hH_min'⟩, mem_permWith_iff_forall.mpr ?_⟩⟩
      rintro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpH
      · exact hσ0
      · obtain ⟨q, hqH, rfl⟩ := Finset.mem_map.mp hpH
        have hq_gmd : emb q ∈ graphToMatchDown hn0 σ := (Finset.mem_filter.mp (hH_sub hqH)).2
        have hq_rest : shiftPairUp (m := n - 1) (n := n) (by omega) (emb q) ∈ restGraph n σ :=
          graphToMatchDown_map_shiftPairUp hn0 σ ▸ Finset.mem_map_of_mem _ hq_gmd
        have hq_eq : shiftPairUp (m := n - 1) (n := n) (by omega) (emb q) =
            shiftPairUp (m := t - 1) (n := n) (by omega) q := by
          ext <;> simp [shiftPairUp_apply, emb, embedTopLeft_apply]
        exact (mem_restGraph.mp (hq_eq ▸ hq_rest)).1
    have hperm_card : ∀ i, 2 ≤ i → i ≤ t - 1 → ∀ H ∈ minHit i,
        #(permWith n (insert (z, z) (H.map (shiftPairUp (m := t - 1) (n := n) (by omega))))) =
          (n - 1 - i).factorial := by
      intro i _ _ H hH
      have hHm := Finset.mem_filter.mp hH
      have hH_card := (Finset.mem_powersetCard.mp hHm.1).2
      have hH_pp := hHm.2.1
      let H_full := H.map (shiftPairUp (m := t - 1) (n := n) (by omega))
      have hH_full_pp : IsPartialPerm n H_full :=
        isPartialPerm_map_shiftPairUp' (by omega) hH_pp
      have hzH : (z, z) ∉ H_full := fun h ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
        have hv := congrArg (fun p : Fin n × Fin n ↦ p.1.val) ha
        simp [z, shiftPairUp_apply] at hv
      have hins_pp : IsPartialPerm n (insert (z, z) H_full) := by
        rw [isPartialPerm_iff] at hH_full_pp ⊢
        simp only [Finset.mem_insert]
        refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) heq
        · rfl
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hq
          have hv := congrArg Fin.val heq; simp [z, shiftPairUp_apply] at hv
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
          have hv := congrArg Fin.val heq; simp [z, shiftPairUp_apply] at hv
        · exact hH_full_pp.1 p hp q hq heq
        · rfl
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hq
          have hv := congrArg Fin.val heq; simp [z, shiftPairUp_apply] at hv
        · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
          have hv := congrArg Fin.val heq; simp [z, shiftPairUp_apply] at hv
        · exact hH_full_pp.2 p hp q hq heq
      rw [card_permWith_eq_factorial hins_pp, Finset.card_insert_of_notMem hzH, Finset.card_map,
        hH_card, show n - (i + 1) = n - 1 - i by omega]
    have hmin_card : ∀ i, #(minHit i) ≤ 38 ^ i := fun i ↦ by
      let target : Finset (Finset (Fin (t - 1) × Fin (t - 1))) :=
        ((𝒮₂_red.biUnion id).powersetCard i).filter fun H ↦
          (∀ R ∈ 𝒮₂_red, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒮₂_red, Disjoint (H.erase x) R
      have hsub : minHit i ⊆ target := by
        intro H hH
        have hH1 := Finset.mem_filter.mp hH
        have hH2 := Finset.mem_powersetCard.mp hH1.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hH2.2⟩, hH1.2.2⟩
        by_contra hxU
        have hx_not : ∀ R ∈ 𝒮₂_red, x ∉ R := fun R hR hxR ↦
          hxU (Finset.mem_biUnion.mpr ⟨R, hR, hxR⟩)
        obtain ⟨R₀, hR₀G, hdisj⟩ := hH1.2.2.2 x hx
        exact (hH1.2.2.1 R₀ hR₀G) (Finset.disjoint_left.mpr fun y hy hyR ↦
          if hyx : y = x then hx_not R₀ hR₀G (hyx ▸ hyR)
          else Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hyx, hy⟩) hyR)
      have hle_t : #target ≤ 38 ^ i := by
        convert card_minimal_hitting_sets_le h𝒮₂_red_bd i
      exact (Finset.card_le_card hsub).trans hle_t
    calc #R_extra
        ≤ ∑ i ∈ Finset.Icc 2 (t - 1), ∑ H ∈ minHit i,
            #(permWith n (insert (z, z) (H.map (shiftPairUp (m := t - 1) (n := n) (by omega))))) :=
          (Finset.card_le_card hR_cov).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      _ ≤ ∑ i ∈ Finset.Icc 2 (t - 1), 38 ^ i * (n - 1 - i).factorial := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him := Finset.mem_Icc.mp hi
          calc ∑ H ∈ minHit i, _
              ≤ ∑ _H ∈ minHit i, (n - 1 - i).factorial :=
                Finset.sum_le_sum fun H hH ↦ (hperm_card i him.1 him.2 H hH).le
            _ = #(minHit i) * (n - 1 - i).factorial := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 38 ^ i * (n - 1 - i).factorial := Nat.mul_le_mul_right _ (hmin_card i)
      _ ≤ ∑ i ∈ Finset.Icc 2 (n - 1), 38 ^ i * (n - 1 - i).factorial :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      _ ≤ 2889 * (n - 3).factorial := hitsets_sum_le hn

private lemma not_mem_ℱ'_γ_of_disjoint_perm {n : ℕ} (hn : 4 ≤ n)
    {ℱ' ℱ'_γ : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hℱ'_γ_sub : ℱ'_γ ⊆ ℱ')
    (hℱ'_γ_ne : ∀ σ ∈ ℱ'_γ, σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hℱ'_γ_diag : ∀ σ ∈ ℱ'_γ, diagInterval n (n - 2) n ⊆ restGraph n σ)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ ℱ') (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hπ1 : π ⟨n - 2, by omega⟩ ≠ ⟨n - 2, by omega⟩)
    (hπ2 : π ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    #ℱ'_γ + numDerangements (n - 2) ≤ (n - 2).factorial := by
  let z : Fin n := ⟨0, by omega⟩
  let B := diagInterval n (n - 2) n
  let F := (BooleanFunction.permGraph n π).filter fun p ↦ p.1.val < n - 2 ∧ p.2.val < n - 2
  have hB_pp : IsPartialPerm n B := isPartialPerm_diagInterval n (n - 2) n
  have hF_pp : IsPartialPerm n F :=
    isPartialPerm_subset (Finset.filter_subset _ _) (isPartialPerm_permGraph n π)
  have hzF : (z, z) ∈ F := Finset.mem_filter.mpr ⟨BooleanFunction.mem_permGraph_iff.mpr hπ0,
    by simp [z]; omega, by simp [z]; omega⟩
  have hsub : permWithAvoid n B F ⊆ permWith n B \ permWith n (insert (z, z) B) := fun σ hσ ↦ by
    have hm := mem_permWithAvoid_iff_forall.mp hσ
    refine Finset.mem_sdiff.mpr ⟨mem_permWith_iff_forall.mpr hm.1, fun hz ↦ ?_⟩
    exact hm.2 (z, z) hzF (mem_permWith_iff_forall.mp hz (z, z) (Finset.mem_insert_self _ _))
  have hγ_sub_B : ℱ'_γ ⊆ permWith n B \ permWith n (insert (z, z) B) := fun σ hσ ↦ by
    refine Finset.mem_sdiff.mpr ⟨mem_permWith_iff_forall.mpr fun p hp ↦
      (mem_restGraph.mp (hℱ'_γ_diag σ hσ hp)).1, fun hz ↦ hℱ'_γ_ne σ hσ
        (mem_permWith_iff_forall.mp hz (z, z) (Finset.mem_insert_self _ _))⟩
  have hdisj : Disjoint ℱ'_γ (permWithAvoid n B F) := by
    rw [Finset.disjoint_left]
    intro σ hσγ hσA
    have hσ_mem : σ ∈ ℱ' := hℱ'_γ_sub hσγ
    obtain ⟨i, hi⟩ := Equiv.Perm.intersecting_iff.mp
      ((Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) σ hσ_mem π hπ)
    have hm := mem_permWithAvoid_iff_forall.mp hσA
    have hi_lt : i.val < n - 2 := by
      by_contra hge
      push Not at hge
      have hfix : σ i = i := hm.1 (i, i) (mem_diagInterval.mpr ⟨rfl, hge, i.isLt⟩)
      have hπi : π i = i := hi.symm.trans hfix
      have hn2 : n - 2 < n := by omega
      have hn1 : n - 1 < n := by omega
      have hi_lt_n : i.val < n := i.isLt
      have hcases : i = ⟨n - 2, hn2⟩ ∨ i = ⟨n - 1, hn1⟩ := by
        by_cases hi1 : i.val = n - 2
        · exact Or.inl (Fin.ext hi1)
        · exact Or.inr (Fin.ext (by dsimp; omega))
      rcases hcases with h1 | h2
      · exact hπ1 (h1 ▸ hπi)
      · exact hπ2 (h2 ▸ hπi)
    have hπi_lt : (π i).val < n - 2 := by
      by_contra hge
      push Not at hge
      have hfix : σ (π i) = π i := hm.1 (π i, π i) (mem_diagInterval.mpr ⟨rfl, hge, (π i).isLt⟩)
      have hi_eq : i = π i := σ.injective (hi.trans hfix.symm)
      have : i.val < n - 2 := hi_lt
      omega
    exact hm.2 (i, π i) (Finset.mem_filter.mpr ⟨BooleanFunction.mem_permGraph_iff.mpr rfl,
      hi_lt, hπi_lt⟩) hi
  have hd1 : Disjoint (B.image Prod.fst) (F.image Prod.fst) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hx2
    have h1 := (mem_diagInterval.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hq).2.1
    have hv := congrArg Fin.val hqx; omega
  have hd2 : Disjoint (B.image Prod.snd) (F.image Prod.snd) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hy2
    have hp' := mem_diagInterval.mp hp
    have h2 := (Finset.mem_filter.mp hq).2.2
    have h12 := congrArg Fin.val hp'.1
    have hv := congrArg Fin.val hqy; omega
  have hB_card : #B = 2 := by rw [card_diagInterval (by omega) le_rfl]; omega
  have hF_le : #F ≤ n - 2 := by
    have him_sub : F.image Prod.fst ⊆ Finset.univ.filter fun i : Fin n ↦ i.val < n - 2 := by
      intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have hc_le : #(Finset.univ.filter fun i : Fin n ↦ i.val < n - 2) ≤ n - 2 := by
      calc #(Finset.univ.filter fun i : Fin n ↦ i.val < n - 2)
          ≤ #(Finset.range (n - 2)) := Finset.card_le_card_of_injOn (fun i ↦ i.val)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
        _ = n - 2 := Finset.card_range _
    rw [← hF_pp.card_image_fst]
    exact (Finset.card_le_card him_sub).trans hc_le
  have hcard := card_permWithAvoid_eq_sum_derangements hB_pp hF_pp hd1 hd2
  rw [hB_card] at hcard
  have h0 : 0 ∈ Finset.range (n - 2 - #F + 1) := Finset.mem_range.mpr (by omega)
  have hge : numDerangements (n - 2) ≤ #(permWithAvoid n B F) := by
    rw [hcard]
    calc numDerangements (n - 2)
        = (n - 2 - #F).choose 0 * numDerangements (n - 2 - 0) := by simp
      _ ≤ ∑ s ∈ Finset.range (n - 2 - #F + 1),
            (n - 2 - #F).choose s * numDerangements (n - 2 - s) :=
          Finset.single_le_sum (f := fun s ↦ (n - 2 - #F).choose s * numDerangements (n - 2 - s))
            (fun _ _ ↦ Nat.zero_le _) h0
  have hz_nB : (z, z) ∉ B := fun h ↦ by
    have := (mem_diagInterval.mp h).2.1; change n - 2 ≤ (0 : ℕ) at this; omega
  have hins_pp : IsPartialPerm n (insert (z, z) B) := by
    rw [isPartialPerm_iff]; simp only [Finset.mem_insert]
    refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) heq
    · rfl
    · have := (mem_diagInterval.mp hq).2.1
      have hv : (0 : ℕ) = q.1.val := congrArg Fin.val heq; omega
    · have := (mem_diagInterval.mp hp).2.1
      have hv : p.1.val = 0 := congrArg Fin.val heq; omega
    · exact (isPartialPerm_iff.mp hB_pp).1 p hp q hq heq
    · rfl
    · have hqm := mem_diagInterval.mp hq
      have hv : (0 : ℕ) = q.2.val := congrArg Fin.val heq
      have h12 := congrArg Fin.val hqm.1; have hqt := hqm.2.1; omega
    · have hpm := mem_diagInterval.mp hp
      have hv : p.2.val = 0 := congrArg Fin.val heq
      have h12 := congrArg Fin.val hpm.1; have hpt := hpm.2.1; omega
    · exact (isPartialPerm_iff.mp hB_pp).2 p hp q hq heq
  have hpack : #ℱ'_γ + #(permWithAvoid n B F) ≤ (n - 2).factorial - (n - 3).factorial := by
    have hu := Finset.card_le_card (Finset.union_subset hγ_sub_B hsub)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset (permWith_anti (Finset.subset_insert _ _)),
      card_permWith_eq_factorial hB_pp, card_permWith_eq_factorial hins_pp,
      Finset.card_insert_of_notMem hz_nB, hB_card,
      show n - (2 + 1) = n - 3 by omega] at hu
    exact hu
  exact (Nat.add_le_add_left hge _).trans (hpack.trans (Nat.sub_le _ _))

/-- Case 3b (`k < t < k + 35`, `n ≤ 10000 * k^2`, `2 ^ 1000 ≤ n`): either `#ℱ' < #(EFamily n k)`
or `(k = n - 3 ∧ ℱ' = EFamily n (n - 2))`. -/
theorem case_three_lt_35 {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2)
    (hk2 : 2 ≤ k) (hk_le : k ≤ n - 3) (hkt : k < t) (ht35 : t < k + 35) (htn : t ≤ n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hℱ'_max : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.IsIntersectingSet (insert σ (ℱ' : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ')
    (hdeg : permDegree ℱ' (⟨0, by omega⟩, ⟨0, by omega⟩) = permMaxDegree ℱ')
    (hγ_ge : k.factorial - (k - 1).factorial ≤
      #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n t n ⊆ restGraph n σ)
    (havoid : ∀ p : Fin n × Fin n, p.1.val ≠ 0 → p.2.val ≠ 0 → p ∉ diagInterval n t n →
      ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2) :
    #ℱ' < #(EFamily n k) ∨ (k = n - 3 ∧ ℱ' = EFamily n (n - 2)) := by
  classical
  have hk100 : 100 ≤ k := by
    by_contra hlt; have hk99 : k ≤ 99 := by omega
    have hsmall : 10000 * k ^ 2 < 2 ^ 30 :=
      (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hk99 2)).trans_lt (by norm_num)
    exact absurd ((two_pow_ge_of_1000' hn (by decide : 30 ≤ 1000)).trans hkn_sq)
      (not_le_of_gt hsmall)
  have htk : t ≤ 4 * k := by omega
  have hn0 : 0 < n := by omega
  have hn2000 : 2000 ≤ n :=
    (by norm_num : 2000 ≤ 2 ^ 11).trans (two_pow_ge_of_1000' hn (by decide : 11 ≤ 1000))
  have hn2e : 2 ^ 20 ≤ n := two_pow_ge_of_1000' hn (by decide : 20 ≤ 1000)
  have hn1M : 1000000 ≤ n - 2 := by
    have : 1048576 ≤ n := (by norm_num : 1048576 ≤ 2 ^ 20).trans hn2e
    omega
  let z : Fin n := ⟨0, hn0⟩
  let ℱ'_Δ := ℱ'.filter (fun σ ↦ σ z = z)
  let ℱ'_γ := ℱ'.filter (fun σ ↦ σ z ≠ z)
  let ℱ_rest := ℱ'_Δ.filter (fun σ ↦ ∀ i : Fin n, t ≤ i.val → σ i ≠ i)
  have hcard_split : #ℱ' = #ℱ'_Δ + #ℱ'_γ := by
    have h := Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun σ ↦ σ z = z)
    simp only [← ne_eq] at h; exact h.symm
  have hγ_eq_div : #ℱ'_γ = permDiversity ℱ' := by
    have hdeg_eq : permDegree ℱ' (z, z) = #ℱ'_Δ := by rw [permDegree_def, permStar_def]
    have hdiv_add := permDiversity_add_permMaxDegree ℱ'
    have hdeg' : permDegree ℱ' (z, z) = permMaxDegree ℱ' := by simpa [z] using hdeg
    omega
  have hγ_wx : #ℱ'_γ ≤ (n - 2).factorial - (n - 3).factorial :=
    hγ_eq_div ▸ wang_xiao_diversity_le (two_pow_ge_of_1000' hn (by decide)) hℱ'_int
  obtain ⟨𝒮₁, 𝒮₂, R₁, ℱ_γ_rem, h𝒮₂_ne, hR₁_card, hγ_rem_card, _, hγ_rem_sub, h𝒮₂_prop, hγ_cov,
      hΔ_cov, hinter⟩ :=
    spreadApprox_case3_setup hn hkn_sq hk2 hk_le hkt htk htn hℱ'_int hγ_ge hdiag
  let S₀ : Finset (Fin (t - 1) × Fin (t - 1)) := Finset.univ.filter fun p ↦ ∀ B ∈ 𝒮₂, p ∈ B
  let S₀_full := S₀.map (shiftPairUp (m := t - 1) (n := n) (by omega))
  let R_extra := (ℱ_rest \ R₁).filter fun σ ↦ Disjoint (restGraph n σ) S₀_full
  have hS₀_prop : IsPartialPerm (t - 1) S₀ ∧ #S₀ ≤ t - 2 := by
    obtain ⟨B₀, hB₀⟩ := h𝒮₂_ne
    have hS₀_sub : S₀ ⊆ B₀ := fun p hp ↦ (Finset.mem_filter.mp hp).2 B₀ hB₀
    obtain ⟨_, hB₀_pp, hB₀_le⟩ := h𝒮₂_prop B₀ hB₀
    exact ⟨isPartialPerm_subset hS₀_sub hB₀_pp, (Finset.card_le_card hS₀_sub).trans hB₀_le⟩
  have hS₀_pp := hS₀_prop.1
  have hS₀_le := hS₀_prop.2
  have hR_extra_card : #R_extra ≤ 2889 * (n - 3).factorial :=
    case_three_lt_35_R_extra_card_le hn (by omega : 2 ≤ t) htn (by omega) hkt.le h𝒮₂_ne
      (fun B hB ↦ (h𝒮₂_prop B hB).1) hinter
      (fun σ hσ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2)
      hΔ_cov
  have hγ_core_ub : #(ℱ'_γ \ ℱ_γ_rem) ≤ (t - #S₀).factorial - (t - #S₀ - 1).factorial := by
    have hS₀_pp_full : IsPartialPerm n S₀_full :=
      isPartialPerm_map_shiftPairUp' (by omega) hS₀_pp
    have hUd := shiftPairUp_disjoint_diagInterval (by omega : 1 ≤ t) htn S₀
    have hUnion_pp : IsPartialPerm n (S₀_full ∪ diagInterval n t n) :=
      isPartialPerm_union_of_disjoint_proj hS₀_pp_full (isPartialPerm_diagInterval n t n)
        hUd.1 hUd.2
    have hDz := shiftPairUp_disjoint_singleton_zero (n := n) (by omega : 1 ≤ t) htn S₀_full
      (Finset.map_subset_map.mpr (Finset.subset_univ S₀))
    have hz_n : (z, z) ∉ S₀_full ∪ diagInterval n t n := fun h ↦
      Finset.disjoint_left.mp hDz.1 (by simp [z]) (Finset.mem_image_of_mem _ h)
    have hins_pp : IsPartialPerm n (insert (z, z) (S₀_full ∪ diagInterval n t n)) := by
      rw [isPartialPerm_iff] at hUnion_pp ⊢
      simp only [Finset.mem_insert]
      refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) heq
      · rfl
      · exact absurd (Finset.mem_image.mpr ⟨q, hq, heq.symm⟩)
          (Finset.disjoint_left.mp hDz.1 (by simp [z]))
      · exact absurd (Finset.mem_image.mpr ⟨p, hp, heq⟩)
          (Finset.disjoint_left.mp hDz.1 (by simp [z]))
      · exact hUnion_pp.1 p hp q hq heq
      · rfl
      · exact absurd (Finset.mem_image.mpr ⟨q, hq, heq.symm⟩)
          (Finset.disjoint_left.mp hDz.2 (by simp [z]))
      · exact absurd (Finset.mem_image.mpr ⟨p, hp, heq⟩)
          (Finset.disjoint_left.mp hDz.2 (by simp [z]))
      · exact hUnion_pp.2 p hp q hq heq
    have hDisj_sets : Disjoint S₀_full (diagInterval n t n) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        Finset.disjoint_left.mp hUd.1 (Finset.mem_image_of_mem _ hp1)
          (Finset.mem_image_of_mem _ hp2)
    have hU_card : #(S₀_full ∪ diagInterval n t n) = #S₀ + (n - t) := by
      rw [Finset.card_union_of_disjoint hDisj_sets, Finset.card_map, card_diagInterval htn le_rfl]
    have hsub_core : ℱ'_γ \ ℱ_γ_rem ⊆
        permWith n (S₀_full ∪ diagInterval n t n) \
          permWith n (insert (z, z) (S₀_full ∪ diagInterval n t n)) := by
      intro σ hσ
      have hσγ := (Finset.mem_sdiff.mp hσ).1
      obtain ⟨B, hB, hBsub⟩ := hγ_cov σ hσ
      have hS₀B : S₀ ⊆ B := fun p hp ↦ (Finset.mem_filter.mp hp).2 B hB
      have hS₀_full_sub : S₀_full ⊆ restGraph n σ := fun p hp ↦ by
        obtain ⟨q, hqS₀, rfl⟩ := Finset.mem_map.mp hp
        have hq_mem := graphToPartialDown_map_shiftPairUp (by omega : 1 ≤ t) htn (hdiag σ hσγ) ▸
          Finset.mem_map_of_mem _ (hBsub (hS₀B hqS₀))
        exact (Finset.mem_sdiff.mp hq_mem).1
      refine Finset.mem_sdiff.mpr ⟨mem_permWith_iff_forall.mpr fun p hp ↦ ?_, fun hz ↦ ?_⟩
      · rcases Finset.mem_union.mp hp with hpS | hpd
        · exact (mem_restGraph.mp (hS₀_full_sub hpS)).1
        · exact (mem_restGraph.mp (hdiag σ hσγ hpd)).1
      · exact (Finset.mem_filter.mp hσγ).2
          (mem_permWith_iff_forall.mp hz (z, z) (Finset.mem_insert_self _ _))
    have hcard := Finset.card_le_card hsub_core
    rw [Finset.card_sdiff_of_subset (permWith_anti (Finset.subset_insert _ _)),
      card_permWith_eq_factorial hUnion_pp, card_permWith_eq_factorial hins_pp,
      Finset.card_insert_of_notMem hz_n, hU_card,
      show n - (#S₀ + (n - t)) = t - #S₀ by omega,
      show n - (#S₀ + (n - t) + 1) = t - #S₀ - 1 by omega] at hcard
    exact hcard
  have hk_le_tl : k ≤ t - #S₀ := by
    by_contra hlt
    have hlt' : t - #S₀ ≤ k - 1 := by omega
    have hub : #(ℱ'_γ \ ℱ_γ_rem) ≤ (k - 1).factorial :=
      hγ_core_ub.trans ((Nat.sub_le _ _).trans (Nat.factorial_le hlt'))
    have hk_fact : k.factorial = k * (k - 1).factorial := by
      cases k with | zero => omega | succ m => exact Nat.factorial_succ m
    have hk_gt : 3 * (k - 1).factorial < k.factorial := by
      rw [hk_fact]
      exact Nat.mul_lt_mul_of_pos_right (by omega : 3 < k) (Nat.factorial_pos (k - 1))
    have hsub_γ : ℱ_γ_rem ⊆ ℱ'_γ := hγ_rem_sub
    have hge_split : k.factorial - (k - 1).factorial ≤ #(ℱ'_γ \ ℱ_γ_rem) + #ℱ_γ_rem := by
      rw [Finset.card_sdiff_add_card_eq_card hsub_γ]
      exact hγ_ge
    omega
  have hR_cov : ∀ σ ∈ ℱ'_Δ, σ ∈ R₁ ∨ σ ∈ R_extra ∨
      (σ ∈ permWith n {(z, z)} ∧ σ ∉ permWithAvoid n {(z, z)} (S₀_full ∪ diagInterval n t n)) := by
    intro σ hσ
    have hσ0 : σ z = z := (Finset.mem_filter.mp hσ).2
    have hσW : σ ∈ permWith n {(z, z)} :=
      mem_permWith_iff_forall.mpr fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ hσ0
    by_cases hfix : ∀ i : Fin n, t ≤ i.val → σ i ≠ i
    · have hσ_rest : σ ∈ ℱ_rest := Finset.mem_filter.mpr ⟨hσ, hfix⟩
      by_cases hR1 : σ ∈ R₁
      · exact Or.inl hR1
      · by_cases hdisj : Disjoint (restGraph n σ) S₀_full
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hσ_rest, hR1⟩, hdisj⟩))
        · right; right; refine ⟨hσW, fun ha ↦ ?_⟩
          obtain ⟨p, hp_rest, hp_S₀⟩ := Finset.not_disjoint_iff.mp hdisj
          exact (mem_permWithAvoid_iff_forall.mp ha).2 p (Finset.mem_union_left _ hp_S₀)
            (mem_restGraph.mp hp_rest).1
    · push Not at hfix
      obtain ⟨i, hit, hii⟩ := hfix
      right; right; refine ⟨hσW, fun ha ↦ ?_⟩
      exact (mem_permWithAvoid_iff_forall.mp ha).2 (i, i)
        (Finset.mem_union_right _ (mem_diagInterval.mpr ⟨rfl, hit, i.isLt⟩)) hii
  have hdd := doubleder_lower_on_shifted_core hn (by omega : 2 ≤ t) htn hℱ'_int havoid hS₀_pp
    hR_cov hk2 (by omega : k ≤ n)
  have hS₀_avoid : #(permWithAvoid n {(z, z)} (S₀_full ∪ diagInterval n t n)) =
      avoidDiagCount n (t - #S₀) := by
    rw [avoidDiagCount_def]
    exact card_permWithAvoid_union_shift (by omega : 2 ≤ t) htn hS₀_pp hS₀_le
  have hk_avoid : #(permWithAvoid n {(z, z)} (diagInterval n k n)) = avoidDiagCount n k :=
    (avoidDiagCount_eq_card_permWithAvoid (by omega : 1 ≤ k) (by omega : k ≤ n)).symm
  have hgain : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) ≤
      ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 := by
    have hfac : ((n - 2).factorial : ℝ) = ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
      rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hid : ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 =
        ((n - 2).factorial : ℝ) * ((1 - 2 / ((n - 2 : ℕ) : ℝ)) / (Real.exp 1) ^ 2) := by
      rw [hfac]; field_simp
    rw [hid, mul_comm (0.1353 : ℝ)]
    exact mul_le_mul_of_nonneg_left (one_sub_two_div_exp_sq_ge hn) (by positivity)
  have hR₁_R : (#R₁ : ℝ) ≤ ((n - 11).factorial : ℝ) := by exact_mod_cast hR₁_card
  have hR_ex_R : (#R_extra : ℝ) ≤ 2889 * ((n - 3).factorial : ℝ) := by exact_mod_cast hR_extra_card
  have h11_le_3 : ((n - 11).factorial : ℝ) ≤ ((n - 3).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hF2_fac : (1000000 : ℝ) * ((n - 3).factorial : ℝ) ≤ ((n - 2).factorial : ℝ) := by
    have hnat : 1000000 * (n - 3).factorial ≤ (n - 2).factorial := by
      have hfac : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
        rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
      rw [hfac]; exact Nat.mul_le_mul_right _ hn1M
    exact_mod_cast hnat
  have hF3_pos : (0 : ℝ) < ((n - 3).factorial : ℝ) := by positivity
  by_cases hsmall : 100 * #(ℱ'_γ \ ℱ_γ_rem) < (n - 2).factorial
  · left
    have hcore_low : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) - 1 ≤
        (avoidDiagCount n (t - #S₀) : ℝ) - (avoidDiagCount n k : ℝ) +
          (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by
      by_cases hS0_zero : #S₀ = 0
      · have hsub := avoidDiagCount_sub_ge (n := n) (a := k) (b := t - #S₀)
          (by omega) (by omega)
        have hstep_ge : (1 : ℝ) ≤ ((t - #S₀ - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ t - #S₀ - k)
        have hdiv_ge : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) ≤
            ((n - 2).factorial : ℝ) / Real.exp 1 := by
          have hF2_nn : (0 : ℝ) ≤ ((n - 2).factorial : ℝ) := by positivity
          rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9]
        have hF2_ge3 : (3 : ℝ) ≤ ((n - 2).factorial : ℝ) := by
          exact_mod_cast (by omega : 3 ≤ n - 2).trans (Nat.self_le_factorial _)
        have hprod : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) - 1 ≤
            ((t - #S₀ - k : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1 - 1) := by
          have : (1 : ℝ) ≤ ((n - 2).factorial : ℝ) / Real.exp 1 := by
            rw [le_div_iff₀ (Real.exp_pos 1)]; linarith only [hF2_ge3, Real.exp_one_lt_d9]
          nlinarith only [hstep_ge, hdiv_ge, this]
        rw [hS0_zero] at hsub hprod ⊢
        simp only [Nat.cast_zero, zero_mul, add_zero] at hprod ⊢
        linarith only [hsub, hprod]
      · have hS0_pos : (1 : ℝ) ≤ (#S₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ #S₀)
        have hmono := avoidDiagCount_mono (n := n) (by omega : 1 ≤ k) hk_le_tl
        have hmono_R : (avoidDiagCount n k : ℝ) ≤ (avoidDiagCount n (t - #S₀) : ℝ) := by
          exact_mod_cast hmono
        have hF2_nn : (0 : ℝ) ≤ ((n - 2).factorial : ℝ) := by positivity
        nlinarith only [hS0_pos, hmono_R, hF2_nn]
    have hγ_sub_R : (#ℱ'_γ : ℝ) < 0.01 * ((n - 2).factorial : ℝ) + ((n - 3).factorial : ℝ) := by
      have hsub_γ : ℱ_γ_rem ⊆ ℱ'_γ := hγ_rem_sub
      have hsplit_γ : #ℱ'_γ = #(ℱ'_γ \ ℱ_γ_rem) + #ℱ_γ_rem := by
        have := Finset.card_sdiff_add_card_eq_card hsub_γ; omega
      have hrem_le3 : #ℱ_γ_rem ≤ (n - 3).factorial :=
        hγ_rem_card.trans (Nat.factorial_le (by omega))
      have hsm_R : (100 : ℝ) * (#(ℱ'_γ \ ℱ_γ_rem) : ℝ) < ((n - 2).factorial : ℝ) := by
        exact_mod_cast hsmall
      have hrem_R : (#ℱ_γ_rem : ℝ) ≤ ((n - 3).factorial : ℝ) := by exact_mod_cast hrem_le3
      have hsp_R : (#ℱ'_γ : ℝ) = (#(ℱ'_γ \ ℱ_γ_rem) : ℝ) + (#ℱ_γ_rem : ℝ) := by
        exact_mod_cast hsplit_γ
      linarith only [hsm_R, hrem_R, hsp_R]
    have hS₀_mul : (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) ≤
        (#S₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg _)
    change (#(hittingPermFamily n (HFamily n k)) : ℝ) - (#ℱ'_Δ : ℝ) ≥
      (#(permWithAvoid n {(z, z)} (S₀_full ∪ diagInterval n t n)) : ℝ) -
        (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) +
        (#S₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) - (#R₁ : ℝ) - (#R_extra : ℝ) at hdd
    rw [hS₀_avoid, hk_avoid] at hdd
    have hF3_ge1 : (1 : ℝ) ≤ ((n - 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - 3)
    have hlt_Nk : (#ℱ' : ℝ) < (#(hittingPermFamily n (HFamily n k)) : ℝ) := by
      have hcard_R : (#ℱ' : ℝ) = (#ℱ'_Δ : ℝ) + (#ℱ'_γ : ℝ) := by exact_mod_cast hcard_split
      linarith only [hdd, hS₀_mul, hcore_low, hγ_sub_R, hR₁_R, hR_ex_R, h11_le_3,
        hF2_fac, hF3_ge1, hcard_R]
    have hlt_nat : #ℱ' < #(hittingPermFamily n (HFamily n k)) := Nat.cast_lt.mp hlt_Nk
    rw [card_eFamily]; omega
  · push Not at hsmall
    have htl_ge : n - 2 ≤ t - #S₀ := by
      by_contra hlt
      have htl3 : t - #S₀ ≤ n - 3 := by omega
      have hub := hγ_core_ub.trans ((Nat.sub_le _ _).trans (Nat.factorial_le htl3))
      have hfac : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
        rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
      have h1000 : 1000 ≤ n := by omega
      have hlt_fac : 100 * (n - 3).factorial < (n - 2).factorial := by
        rw [hfac]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
      omega
    have hΔ_bound : (#ℱ'_Δ : ℝ) ≤ ((n - 1).factorial : ℝ) - (avoidDiagCount n (t - #S₀) : ℝ) -
        (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) + 2890 * ((n - 3).factorial : ℝ) := by
      have hS₀_mul : (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) ≤
          (#S₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
            2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg _)
      have heq_Nk := avoidDiagCount_eq_sub_hittingPermFamily (n := n) (m := k) hk2 (by omega)
      change (#(hittingPermFamily n (HFamily n k)) : ℝ) - (#ℱ'_Δ : ℝ) ≥
        (#(permWithAvoid n {(z, z)} (S₀_full ∪ diagInterval n t n)) : ℝ) -
          (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) +
          (#S₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
            2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) - (#R₁ : ℝ) - (#R_extra : ℝ) at hdd
      rw [hS₀_avoid, hk_avoid] at hdd
      linarith only [hdd, hS₀_mul, hR₁_R, hR_ex_R, h11_le_3, heq_Nk]
    have hE_le : #(EFamily n (n - 3)) ≤ #(EFamily n k) :=
      card_eFamily_n_sub_three_le (by omega) hk2 hk_le
    have hE_n3 : #(EFamily n (n - 3)) = 3 * (n - 2).factorial - 2 * (n - 3).factorial :=
      card_eFamily_n_sub_three (by omega)
    have hE_n3_R : (#(EFamily n k) : ℝ) ≥
        3 * ((n - 2).factorial : ℝ) - 2 * ((n - 3).factorial : ℝ) := by
      have h2le3 : 2 * (n - 3).factorial ≤ 3 * (n - 2).factorial := by
        have := Nat.factorial_le (show n - 3 ≤ n - 2 by omega); omega
      have h1 : 3 * (n - 2).factorial - 2 * (n - 3).factorial ≤ #(EFamily n k) :=
        hE_n3 ▸ hE_le
      have h2 : 3 * (n - 2).factorial ≤ #(EFamily n k) + 2 * (n - 3).factorial := by omega
      have h3 : (3 : ℝ) * ((n - 2).factorial : ℝ) ≤
          (#(EFamily n k) : ℝ) + 2 * ((n - 3).factorial : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    by_cases hnot_last : 1 ≤ #S₀ ∨ n - 1 ≤ t
    · left
      have hΔ_286 : (#ℱ'_Δ : ℝ) ≤ (2 - 0.1353) * ((n - 2).factorial : ℝ) +
          2890 * ((n - 3).factorial : ℝ) := by
        have hcases : t - #S₀ = n ∨ t - #S₀ = n - 1 ∨ (t - #S₀ = n - 2 ∧ 1 ≤ #S₀) := by omega
        rcases hcases with h_n | h_n1 | ⟨h_n2, hS_ge1⟩
        · have hself : (avoidDiagCount n n : ℝ) = ((n - 1).factorial : ℝ) := by
            exact_mod_cast avoidDiagCount_self hn0
          rw [h_n, hself] at hΔ_bound
          have hnn : (0 : ℝ) ≤ (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by positivity
          linarith only [hΔ_bound, hnn]
        · have hpred := sub_avoidDiagCount_pred (n := n) (by omega)
          rw [h_n1] at hΔ_bound
          have hnn : (0 : ℝ) ≤ (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by positivity
          linarith only [hΔ_bound, hpred, hnn]
        · have hsub2 := sub_avoidDiagCount_sub_two (n := n) (by omega)
          rw [h_n2] at hΔ_bound
          have hS1 : (1 : ℝ) ≤ (#S₀ : ℝ) := by exact_mod_cast hS_ge1
          have hmul : 0.1353 * ((n - 2).factorial : ℝ) ≤
              (#S₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by
            have : (0 : ℝ) ≤ ((n - 2).factorial : ℝ) := by positivity
            nlinarith only [hS1, this]
          linarith only [hΔ_bound, hsub2, hmul]
      have hγ_R : (#ℱ'_γ : ℝ) ≤ ((n - 2).factorial : ℝ) := by
        exact_mod_cast hγ_wx.trans (Nat.sub_le _ _)
      have hlt_R : (#ℱ' : ℝ) < (#(EFamily n k) : ℝ) := by
        have hcard_R : (#ℱ' : ℝ) = (#ℱ'_Δ : ℝ) + (#ℱ'_γ : ℝ) := by exact_mod_cast hcard_split
        linarith only [hcard_R, hΔ_286, hγ_R, hE_n3_R, hF2_fac, hF3_pos]
      exact Nat.cast_lt.mp hlt_R
    · have hS0_zero : #S₀ = 0 := by omega
      have ht_eq : t = n - 2 := by omega
      have hsub2 := sub_avoidDiagCount_sub_two (n := n) (by omega)
      have hΔ_n2 : (#ℱ'_Δ : ℝ) ≤ 2 * ((n - 2).factorial : ℝ) + 2889 * ((n - 3).factorial : ℝ) := by
        rw [hS0_zero, Nat.sub_zero, ht_eq] at hΔ_bound
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hΔ_bound
        linarith only [hΔ_bound, hsub2]
      by_cases hγ99 : 100 * #ℱ'_γ < 99 * (n - 2).factorial
      · left
        have hγ99_R : (#ℱ'_γ : ℝ) < 0.99 * ((n - 2).factorial : ℝ) := by
          have : (100 : ℝ) * (#ℱ'_γ : ℝ) < 99 * ((n - 2).factorial : ℝ) := by exact_mod_cast hγ99
          linarith only [this]
        have hlt_R : (#ℱ' : ℝ) < (#(EFamily n k) : ℝ) := by
          have hcard_R : (#ℱ' : ℝ) = (#ℱ'_Δ : ℝ) + (#ℱ'_γ : ℝ) := by exact_mod_cast hcard_split
          linarith only [hcard_R, hΔ_n2, hγ99_R, hE_n3_R, hF2_fac, hF3_pos]
        exact Nat.cast_lt.mp hlt_R
      · push Not at hγ99
        have hΔ_fix : ∀ π ∈ ℱ'_Δ,
            π ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∨
              π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
          intro π hπ
          by_contra hnot; push Not at hnot
          obtain ⟨hπ1, hπ2⟩ := hnot
          have hπm := Finset.mem_filter.mp hπ
          have hpack_nat := not_mem_ℱ'_γ_of_disjoint_perm (by omega) hℱ'_int
            (Finset.filter_subset _ _) (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
            (fun σ hσ ↦ ht_eq ▸ hdiag σ (Finset.mem_filter.mpr (Finset.mem_filter.mp hσ)))
            hπm.1 hπm.2 hπ1 hπ2
          have hpack_R : (#ℱ'_γ : ℝ) + (numDerangements (n - 2) : ℝ) ≤
              ((n - 2).factorial : ℝ) := by exact_mod_cast hpack_nat
          have hd_ge := numDerangements_sub_two_ge (n := n)
          have hγ99_R : 0.99 * ((n - 2).factorial : ℝ) ≤ (#ℱ'_γ : ℝ) := by
            have : (99 : ℝ) * ((n - 2).factorial : ℝ) ≤ 100 * (#ℱ'_γ : ℝ) := by exact_mod_cast hγ99
            linarith only [this]
          have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have hF2_ge10 : (10 : ℝ) ≤ ((n - 2).factorial : ℝ) := by
            exact_mod_cast (by omega : 10 ≤ n - 2).trans (Nat.self_le_factorial _)
          have hdiv_ge : ((n - 2).factorial : ℝ) / 3 ≤ ((n - 2).factorial : ℝ) / Real.exp 1 :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos 1) hexp_lt.le
          linarith only [hpack_R, hd_ge, hγ99_R, hF2_ge10, hdiv_ge]
        have hℱ'_sub_E : ℱ' ⊆ EFamily n (n - 2) := by
          intro σ hσ
          by_cases hσ0 : σ z = z
          · apply mem_eFamily.mpr; right
            have : NeZero n := ⟨by omega⟩
            refine (mem_hittingPermFamily_hFamily_iff (n := n) (k := n - 2) (by omega)
              (by omega)).mpr ⟨by simpa [z] using hσ0, ?_⟩
            rcases hΔ_fix σ (Finset.mem_filter.mpr ⟨hσ, hσ0⟩) with h1 | h2
            · exact ⟨⟨n - 2, by omega⟩, le_rfl, h1⟩
            · exact ⟨⟨n - 1, by omega⟩, by change n - 2 ≤ n - 1; omega, h2⟩
          · apply mem_eFamily.mpr; left
            refine (mem_hFamily_of_pos hn0).mpr ⟨hσ0, fun i hi ↦ ?_⟩
            have hd : (i, i) ∈ diagInterval n t n :=
              mem_diagInterval.mpr ⟨rfl, show t ≤ i.val by omega, i.isLt⟩
            exact (mem_restGraph.mp (hdiag σ (Finset.mem_filter.mpr ⟨hσ, hσ0⟩) hd)).1
        have hℱ'_eq : ℱ' = EFamily n (n - 2) := by
          refine Finset.Subset.antisymm hℱ'_sub_E fun τ hτ ↦ hℱ'_max τ ?_
          have hE_int := isIntersectingSet_eFamily (n := n) (k := n - 2) (by omega)
          rw [Equiv.Perm.isIntersectingSet_iff] at hE_int ⊢
          intro a ha b hb
          have ha' : a ∈ (EFamily n (n - 2) : Set (Equiv.Perm (Fin n))) :=
            (Set.mem_insert_iff.mp ha).elim (fun h ↦ h ▸ Finset.mem_coe.mpr hτ)
              (fun h ↦ Finset.mem_coe.mpr (hℱ'_sub_E h))
          have hb' : b ∈ (EFamily n (n - 2) : Set (Equiv.Perm (Fin n))) :=
            (Set.mem_insert_iff.mp hb).elim (fun h ↦ h ▸ Finset.mem_coe.mpr hτ)
              (fun h ↦ Finset.mem_coe.mpr (hℱ'_sub_E h))
          exact hE_int a ha' b hb'
        by_cases hk_lt_n3 : k ≤ n - 4
        · left
          rw [hℱ'_eq, ← card_eFamily_n_sub_three_eq_n_sub_two (by omega)]
          exact card_eFamily_n_sub_three_lt (by omega) hk2 hk_lt_n3
        · right
          exact ⟨by omega, hℱ'_eq⟩

end CaseThreeLt35

/-! ### 2. Main Diversity Theorem and Non-Vacuity Witness -/

section MainTheorem

/-- **Frankl's diversity theorem for permutations** (Theorem 2, `diversity.tex:147-150`):
for `2 ^ 1000 ≤ n`, `2 ≤ k ≤ n - 3`, and an intersecting family `ℱ ⊆ Equiv.Perm (Fin n)` with
`permDiversity ℱ ≥ k! - (k - 1)!`, we have
`#ℱ ≤ #(EFamily n k) = (n - 1)! - ∑ i < k, (k - 1).choose i * d_{n-1-i} + k! - (k - 1)!`.
Equality holds for `k ≤ n - 4` only when `ℱ` is isomorphic to `EFamily n k`, and for `k = n - 3`
only when `ℱ` is isomorphic to `EFamily n (n - 3)` or `EFamily n (n - 2)`. -/
theorem diversity {n k : ℕ} (hn : 2 ^ 1000 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 3)
    {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ_int : Equiv.Perm.IsIntersectingSet (ℱ : Set (Equiv.Perm (Fin n))))
    (hℱ_div : k.factorial - (k - 1).factorial ≤ permDiversity ℱ) :
    #ℱ ≤ #(EFamily n k) ∧
      #(EFamily n k) = (n - 1).factorial -
        ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) +
        k.factorial - (k - 1).factorial ∧
      (k ≤ n - 4 → #ℱ = #(EFamily n k) → PermFamilyIsomorphic ℱ (EFamily n k)) ∧
      (k = n - 3 → #ℱ = #(EFamily n k) →
        PermFamilyIsomorphic ℱ (EFamily n (n - 3)) ∨
          PermFamilyIsomorphic ℱ (EFamily n (n - 2))) := by
  have hn0 : 0 < n := (by norm_num : 0 < 2 ^ 1).trans_le (two_pow_ge_of_1000' hn (by decide))
  have hn10000 : 10000 ≤ n :=
    (by norm_num : 10000 ≤ 2 ^ 14).trans (two_pow_ge_of_1000' hn (by decide))
  have hexact : #(EFamily n k) = (n - 1).factorial -
      ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) +
      k.factorial - (k - 1).factorial :=
    card_eFamily_eq hk (by omega)
  obtain ⟨ℱ', t, hkt, htn, hℱ_le, hℱ_iso, hℱ'_int, hℱ'_max, hdeg, hγ_ge, hdiag, havoid⟩ :=
    exists_normalized_maximal_family hk hkn hℱ_int hℱ_div
  have hmain : #ℱ' < #(EFamily n k) ∨ ℱ' = EFamily n k ∨
      (k = n - 3 ∧ ℱ' = EFamily n (n - 2)) := by
    by_cases htk_eq : t = k
    · right; left; subst htk_eq
      exact eq_eFamily_of_t_eq_k (by omega) hk (by omega) hℱ'_int hℱ'_max hγ_ge hdiag
    · by_cases h4k : 4 * k ≤ t
      · left
        have hn110 : 2 ^ 110 ≤ n := two_pow_ge_of_1000' hn (by decide)
        exact case_one_card_lt hn110 hk h4k htn hℱ'_int hdeg hγ_ge hdiag havoid
      · by_cases h1600 : 1600 * k ^ 2 ≤ n
        · left
          have havoid_box : ∀ p : Fin n × Fin n, 1 ≤ p.1.val → p.1.val < t →
              1 ≤ p.2.val → p.2.val < t →
              ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2 := by
            intro p hp1 hpt hp2 _
            refine havoid p (by omega) (by omega) (fun hd ↦ ?_)
            have := (mem_diagInterval.mp hd).2.1; omega
          exact case_two_card_lt hn10000 hk (by omega) (by omega) h1600 hℱ'_int hdiag havoid_box
        · have hlt1600 : n < 1600 * k ^ 2 := Nat.lt_of_not_ge h1600
          have hkn_sq : n ≤ 10000 * k ^ 2 := by nlinarith only [hlt1600]
          by_cases h35 : k + 35 ≤ t
          · left
            exact case_three_ge_35 hn hkn_sq hk hkn h35 (by omega) htn hℱ'_int hdeg hγ_ge hdiag
              havoid
          · rcases case_three_lt_35 hn hkn_sq hk hkn (by omega) (by omega) htn hℱ'_int hℱ'_max
                hdeg hγ_ge hdiag havoid with hlt | hpair
            · exact Or.inl hlt
            · exact Or.inr (Or.inr hpair)
  rcases hmain with hlt | heq_k | ⟨rfl, heq_n2⟩
  · refine ⟨hℱ_le.trans hlt.le, hexact, ?_, ?_⟩
    · intro _ hcard; omega
    · intro _ hcard; omega
  · refine ⟨hℱ_le.trans_eq (congrArg Finset.card heq_k), hexact, ?_, ?_⟩
    · intro _ hcard
      exact heq_k ▸ hℱ_iso (hcard.trans (congrArg Finset.card heq_k).symm)
    · intro hk_n3 hcard
      left; rw [← hk_n3, ← heq_k]
      exact hℱ_iso (hcard.trans (congrArg Finset.card heq_k).symm)
  · have heq_cards : #(EFamily n (n - 2)) = #(EFamily n (n - 3)) :=
      (card_eFamily_n_sub_three_eq_n_sub_two (by omega)).symm
    refine ⟨hℱ_le.trans_eq (by rw [heq_n2, heq_cards]), hexact, ?_, ?_⟩
    · intro hle _; omega
    · intro _ hcard
      right; rw [← heq_n2]
      exact hℱ_iso (hcard.trans (by rw [heq_n2, heq_cards]))

/-- Joint non-vacuity witness for `diversity` on `EFamily (2 ^ 1000) 2`. -/
theorem diversity_nonvacuous_witness :
    let n := 2 ^ 1000;
    let k := 2;
    let ℱ := EFamily n k;
    2 ^ 1000 ≤ n ∧ 2 ≤ k ∧ k ≤ n - 3 ∧
      Equiv.Perm.IsIntersectingSet (ℱ : Set (Equiv.Perm (Fin n))) ∧
      k.factorial - (k - 1).factorial ≤ permDiversity ℱ ∧
      #ℱ = #(EFamily n k) := by
  intro n k ℱ
  have hn4 : 4 ≤ n := (by norm_num : 4 ≤ 2 ^ 2).trans (two_pow_ge_of_1000' le_rfl (by decide))
  refine ⟨le_rfl, le_rfl, by omega, isIntersectingSet_eFamily (by omega), ?_, rfl⟩
  rw [permDiversity_eFamily hn4 le_rfl (by omega)]

end MainTheorem

/-! ### 3. Literal Source Counterexamples (`diversity.tex:134` and Theorem 7) -/

section LiteralCounterexamples

/-- Literal counterexample at `n = 3` refuting the derangement sum sign/index formula
`|D_n| = n! ∑_{i=1}^n (-1)^{i+1} / i!` in `diversity.tex:134`. -/
theorem numDerangements_l134_literal_counterexample :
    (numDerangements 3 : ℚ) ≠
      ((3 : ℕ).factorial : ℚ) * ∑ i ∈ Finset.Icc 1 3, (-1 : ℚ) ^ (i + 1) / (i.factorial : ℚ) := by
  have hd3 : numDerangements 3 = 2 := by decide
  rw [hd3]
  norm_num [Finset.sum_Icc_succ_top, Nat.factorial]

/-- Counterexample showing that the unguarded Spread Lemma in `diversity.tex:433-438` (missing
`1 < r * δ`) fails at `n = 1, k = 1, r = 1, m = 1, δ = 1 / 2` for `ℱ = {{0}}`. -/
theorem spreadtheorem_unguarded_counterexample :
    let ℱ : Finset (Finset (Fin 1)) := {{0}};
    let r : ℝ := 1;
    let m : ℕ := 1;
    let δ : ℝ := 1 / 2;
    1 ≤ 1 ∧ 1 ≤ m ∧ 0 < δ ∧ (m : ℝ) * δ ≤ 1 ∧
      ℱ.IsRSpread r ∧ (∀ F ∈ ℱ, #F ≤ 1) ∧
      BooleanFunction.pBiasedMeasure ((m : ℝ) * δ) {W : Finset (Fin 1) | ∃ F ∈ ℱ, F ⊆ W} <
        1 - (2 / Real.logb 2 (r * δ)) ^ m * (1 : ℝ) := by
  intro ℱ r m δ
  refine ⟨le_rfl, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Finset.isRSpread_iff]
    refine ⟨by norm_num, ⟨{0}, Finset.mem_singleton_self _⟩, fun S ↦ ?_⟩
    rw [inv_one, one_pow, one_mul]
    exact_mod_cast Finset.card_le_card (Finset.starAt_subset ℱ S)
  · intro F hF; rw [Finset.mem_singleton.mp hF, Finset.card_singleton]
  · have hmeas : BooleanFunction.pBiasedMeasure ((m : ℝ) * δ)
        {W : Finset (Fin 1) | ∃ F ∈ ℱ, F ⊆ W} = 1 / 2 := by
      have hmδ : (m : ℝ) * δ = 1 / 2 := by dsimp [m, δ]; norm_num
      rw [hmδ, BooleanFunction.pBiasedMeasure_half]
      have hfilt : (Finset.univ.filter fun W : Finset (Fin 1) ↦
          W ∈ {W : Finset (Fin 1) | ∃ F ∈ ℱ, F ⊆ W}) = {{0}} := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ℱ,
          Finset.mem_singleton, exists_eq_left]
        exact ⟨fun hsub ↦ Finset.Subset.antisymm (Finset.subset_univ W |>.trans (by decide)) hsub,
          fun h ↦ h ▸ Finset.Subset.rfl⟩
      rw [hfilt, Finset.card_singleton, Fintype.card_fin]
      norm_num
    have hlog : Real.logb 2 (r * δ) = -1 := by
      rw [show r * δ = (2 : ℝ)⁻¹ by dsimp [r, δ]; norm_num,
        Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    rw [hmeas, hlog]
    dsimp [m]
    norm_num

end LiteralCounterexamples

end Papers.arxiv_2602_11796
