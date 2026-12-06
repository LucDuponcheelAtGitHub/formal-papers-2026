module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyao Pan, "A note on the horizontal class transposition group", arXiv:2604.12553,
https://arxiv.org/abs/2604.12553. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_12553.MultipleTransitivity

/-!
# Main Theorem: $CT_{(n)} \cong S_N$ for $n > 3$ (`arXiv:2604.12553`)

This module completes the formalization of `arXiv:2604.12553` by proving Theorem 1.2
(`\label{pan1-1}`), resolving Conjecture 1.1 (`\label{pan1-2}`, Bardakov–Iskra / Kourovka Notebook
Problem 21.8), together with the $n = 4$ base case under standard Lean axioms, the $n = 3$
sharpness witness, and remaining errata witnesses:

1. **Additional errata witnesses**: `ctPrefixPk_fixing_empty_ne_pkTwoStab` (`\Delta = \emptyset`
   failure of Section 3 bullet 2) and `pan2_7_proof_witness_counterexample` ($n = 4, p = 5, k = 1$
   failures of the literal proof witnesses in `\label{pan2-7}`).
2. **Permutation signs and inductive step**: `sign_syncSwap`, `sign_omegaN`, `sign_omegaPk`,
   `exists_odd_mem_ctPrefixN_sup_ctPrefixPk`, `ctPrefixN_sup_ctPrefixPk_eq_top`, and
   `cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd`.
3. **Base case $n = 4$ (standard Lean axioms)**:
   `cumulHorizClassTranspositionGroup_four_eq_horiz_twelve` and
   `cumulHorizClassTranspositionGroup_four_mulEquiv_perm`.
4. **Main theorem and sharpness**: `cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`,
   `cumulHorizClassTranspositionGroupMulEquivPerm`, `theorem_pan1_1`, `theorem_pan1_1_of_isLcm`,
   `theorem_pan1_1_witness_five`, and the $n = 3$ sharpness results
   `cumulHorizClassTranspositionGroup_three_ne_horiz_six` and
   `not_nonempty_cumulHorizClassTranspositionGroup_three_mulEquiv_perm_six`.

## Main declarations

- `Papers.arxiv_2604_12553.ctPrefixPk_fixing_empty_ne_pkTwoStab`,
  `Papers.arxiv_2604_12553.pan2_7_proof_witness_counterexample`.
- `Papers.arxiv_2604_12553.sign_syncSwap`, `Papers.arxiv_2604_12553.sign_omegaN`,
  `Papers.arxiv_2604_12553.sign_omegaPk`,
  `Papers.arxiv_2604_12553.exists_odd_mem_ctPrefixN_sup_ctPrefixPk`,
  `Papers.arxiv_2604_12553.ctPrefixN_sup_ctPrefixPk_eq_top`,
  `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd`.
- `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroup_four_eq_horiz_twelve`,
  `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroup_four_mulEquiv_perm`.
- `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`,
  `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroupMulEquivPerm`,
  `Papers.arxiv_2604_12553.theorem_pan1_1`,
  `Papers.arxiv_2604_12553.theorem_pan1_1_of_isLcm`,
  `Papers.arxiv_2604_12553.theorem_pan1_1_witness_five`,
  `Papers.arxiv_2604_12553.cumulHorizClassTranspositionGroup_three_ne_horiz_six`,
  `Papers.arxiv_2604_12553.not_nonempty_cumulHorizClassTranspositionGroup_three_mulEquiv_perm_six`.

## Source correspondence

- `CT-5.tex`:
  - Section 1 (`\label{pan1-2}`, `\label{pan1-1}`): `theorem_pan1_1`, `theorem_pan1_1_of_isLcm`,
    `cumulHorizClassTranspositionGroupMulEquivPerm`,
    `cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`.
  - Section 2 (`n = 4` base case and induction):
    `cumulHorizClassTranspositionGroup_four_eq_horiz_twelve`,
    `cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd`.

## Formalization notes

- For $\Delta = \emptyset$, the point stabilizer of $\Delta$ in $CT^{[M]}_{p^k}$ is all of
  $CT^{[M]}_{p^k}$ rather than $(CT^{[M]}_{p^k})_2$
  (`ctPrefixPk_fixing_empty_ne_pkTwoStab`).
- In the proof of `\label{pan2-7}`, the literal candidates $1 + j p^k$ (for non-single-log
  bridges) and $j p^k$ (for right single-log bridges) can belong to $\Delta_N + i N$ when $n = 4,
  p = 5, k = 1$ (`pan2_7_proof_witness_counterexample`).
- See also `MultipleTransitivity.lean` for the literal counterexamples to `\label{pan2-7}` and
  `\label{pan2-8}` (`pan2_7_literal_counterexample`, `pan2_8_literal_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2604_12553

open Equiv Equiv.Perm

/-! ### 1. Additional errata witnesses (`Δ = ∅` and `pan2-7` proof witnesses) -/

/-- Counterexample for the empty-set point stabilizer (`Δ = ∅`, `n = 4, p = 5, k = 1`):
`ctPrefixPk 4 5 1 ... ⊓ fixingSubgroup _ ∅` is strictly larger than `pkTwoStab 4 5 1 ...`,
because `omegaPk 4 5 1 ... 0 2` moves `2` to `0`. -/
theorem ctPrefixPk_fixing_empty_ne_pkTwoStab :
    let hdvd : 5 ^ (1 - 1) ∣ lcmUpTo 4 := by rw [lcmUpTo_four]; decide
    let hM : 0 < lcmUpTo 4 / 5 ^ (1 - 1) := by rw [lcmUpTo_four]; omega
    let h2 : 2 < lcmUpTo 4 * 5 := by rw [lcmUpTo_four]; omega
    ctPrefixPk 4 5 1 le_rfl hdvd hM ⊓
        fixingSubgroup (Perm (Fin (lcmUpTo 4 * 5))) (∅ : Set (Fin (lcmUpTo 4 * 5))) ≠
      pkTwoStab 4 5 1 le_rfl hdvd hM h2 := by
  intro hdvd hM h2 heq
  let g : Perm (Fin (lcmUpTo 4 * 5)) := omegaPk 4 5 1 le_rfl hdvd 0 2
  have hg_lhs :
      g ∈ ctPrefixPk 4 5 1 le_rfl hdvd hM ⊓
        fixingSubgroup (Perm (Fin (lcmUpTo 4 * 5))) (∅ : Set (Fin (lcmUpTo 4 * 5))) := by
    refine Subgroup.mem_inf.mpr ⟨omegaPk_mem_ctPrefixPk le_rfl hdvd hM 0 2, ?_⟩
    rw [fixingSubgroup_empty]
    exact Subgroup.mem_top g
  rw [heq, mem_pkTwoStab_iff] at hg_lhs
  have hval := congrArg Fin.val hg_lhs.2
  have hlt_j : (⟨0, hM⟩ : Fin (lcmUpTo 4 / 5 ^ (1 - 1))).1 * 5 ^ 1 + (2 : Fin (5 ^ 1)).1 <
      lcmUpTo 4 * 5 := by
    change 0 * 5 ^ 1 + (2 : Fin (5 ^ 1)).1 < lcmUpTo 4 * 5
    rw [lcmUpTo_four]; omega
  have h2eq : (⟨2, h2⟩ : Fin (lcmUpTo 4 * 5)) =
      ⟨(⟨0, hM⟩ : Fin (lcmUpTo 4 / 5 ^ (1 - 1))).1 * 5 ^ 1 + (2 : Fin (5 ^ 1)).1, hlt_j⟩ :=
    Fin.ext (by simp)
  have hswap := omegaPk_apply_right 4 5 1 le_rfl hdvd (0 : Fin (5 ^ 1)) (2 : Fin (5 ^ 1))
    ⟨0, hM⟩ hlt_j
  have hswap_val := congrArg Fin.val hswap
  rw [h2eq] at hval
  have hg2 : ((0 : Fin (5 ^ 1)) : ℕ) = 2 := by
    have h1 := hswap_val.symm.trans hval
    simp at h1
  exact absurd hg2 (by decide)

/-- Witness failures for the literal candidate points in the proof of `\label{pan2-7}` (`n = 4,
p = 5, k = 1, lcmUpTo 4 = 12`):
(a) with `Δ = {22} ⊆ evenShiftSet 4 5 1`, `IsBridge 4 5 1 3 9` is neither left nor right
single-log, yet `1 + 9 * 5 = 46 ∉ nBlockMinusDelta 4 5 Δ 3` (`46 ≡ 22 (mod 12)`);
(b) with `Δ = {32} ⊆ evenShiftSet 4 5 1`, `IsRightSingleLogBridge 4 5 1 1 4` holds, yet
`4 * 5 = 20 ∉ nBlockMinusDelta 4 5 Δ 1` (`20 ≡ 32 (mod 12)`). -/
theorem pan2_7_proof_witness_counterexample :
    (let Δ : Set (Fin (lcmUpTo 4 * 5)) := {⟨22, by rw [lcmUpTo_four]; omega⟩}
     Δ ⊆ evenShiftSet 4 5 1 ∧
       (∀ x ∈ Δ, ∀ r : Fin (lcmUpTo 4 * 5),
         IsRightSingleBridgePier 4 5 1 r → x.1 % lcmUpTo 4 ≠ r.1 % lcmUpTo 4) ∧
       IsBridge 4 5 1 3 9 ∧
       ¬ IsLeftSingleLogBridge 4 5 1 3 9 ∧
       ¬ IsRightSingleLogBridge 4 5 1 3 9 ∧
       (⟨1 + 9 * 5, by rw [lcmUpTo_four]; omega⟩ : Fin (lcmUpTo 4 * 5)) ∉
         nBlockMinusDelta 4 5 Δ 3) ∧
    (let Δ : Set (Fin (lcmUpTo 4 * 5)) := {⟨32, by rw [lcmUpTo_four]; omega⟩}
     Δ ⊆ evenShiftSet 4 5 1 ∧
       (∀ x ∈ Δ, ∀ r : Fin (lcmUpTo 4 * 5),
         IsRightSingleBridgePier 4 5 1 r → x.1 % lcmUpTo 4 ≠ r.1 % lcmUpTo 4) ∧
       IsRightSingleLogBridge 4 5 1 1 4 ∧
       (⟨4 * 5, by rw [lcmUpTo_four]; omega⟩ : Fin (lcmUpTo 4 * 5)) ∉
         nBlockMinusDelta 4 5 Δ 1) := by
  have hN4 : lcmUpTo 4 = 12 := lcmUpTo_four
  have hnp : (4 : ℕ) + 1 = 5 ^ 1 := by norm_num
  refine ⟨?_, ?_⟩
  · intro Δ
    have hb : IsBridge 4 5 1 3 9 :=
      (isBridge_iff_boundary 4 5 1 3 9).mpr
        ⟨by omega, by rw [hN4]; norm_num, by rw [hN4]; norm_num, by rw [hN4]; norm_num⟩
    refine ⟨?_, ?_, hb, ?_, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨4, ⟨by rw [hN4]; norm_num, ⟨2, by norm_num⟩⟩, by norm_num⟩
    · intro x hx r hr hmod
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [isRightSingleBridgePier_mod_lcmUpTo_eq_zero (by omega) hnp hr] at hmod
      change 22 % lcmUpTo 4 = 0 at hmod
      rw [hN4] at hmod
      omega
    · intro hl
      have hcard := (isLeftSingleLogBridge_iff_boundary (by omega) hnp).mp hl
      rw [hN4] at hcard
      omega
    · intro hr
      have hcard := (isRightSingleLogBridge_iff_boundary (by omega) hnp).mp hr
      rw [hN4] at hcard
      omega
    · intro hmem
      have hmod := (mem_nBlockMinusDelta_iff.mp hmem).2 ⟨22, by rw [hN4]; omega⟩ rfl
      apply hmod
      change (1 + 9 * 5) % lcmUpTo 4 = 22 % lcmUpTo 4
      rw [hN4]
  · intro Δ
    have hr : IsRightSingleLogBridge 4 5 1 1 4 :=
      (isRightSingleLogBridge_iff_boundary (by omega) hnp).mpr
        ⟨by omega, by rw [hN4]; norm_num, by rw [hN4]; norm_num⟩
    refine ⟨?_, ?_, hr, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨6, ⟨by rw [hN4]; norm_num, ⟨3, by norm_num⟩⟩, by norm_num⟩
    · intro x hx r hrp hmod
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [isRightSingleBridgePier_mod_lcmUpTo_eq_zero (by omega) hnp hrp] at hmod
      change 32 % lcmUpTo 4 = 0 at hmod
      rw [hN4] at hmod
      omega
    · intro hmem
      have hmod := (mem_nBlockMinusDelta_iff.mp hmem).2 ⟨32, by rw [hN4]; omega⟩ rfl
      apply hmod
      change (4 * 5) % lcmUpTo 4 = 32 % lcmUpTo 4
      rw [hN4]

/-! ### 2. Permutation signs and inductive step (`ctPrefixN ⊔ ctPrefixPk = ⊤`) -/

/-- The sign of `syncSwap n k r₁ r₂` for `r₁ ≠ r₂` is `(-1 : ℤˣ) ^ k`. -/
theorem sign_syncSwap {n k : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Equiv.Perm.sign (syncSwap n k r₁ r₂) = (-1 : ℤˣ) ^ k := by
  have hlt : ∀ (i : Fin k) (r : Fin n), i.1 * n + r.1 < k * n := fun i r ↦ by
    have hi : i.1 < k := i.isLt
    have hr : r.1 < n := r.isLt
    calc i.1 * n + r.1 < i.1 * n + n := Nat.add_lt_add_left hr _
      _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
      _ ≤ k * n := Nat.mul_le_mul_right n hi
  let f : Fin k → Perm (Fin (k * n)) := fun i ↦
    Equiv.swap (⟨i.1 * n + r₁.1, hlt i r₁⟩ : Fin (k * n))
      (⟨i.1 * n + r₂.1, hlt i r₂⟩ : Fin (k * n))
  rw [syncSwap_eq_finset_prod]
  refine (Finset.map_noncommProd Finset.univ f (syncSwap_pairwise_commute n k r₁ r₂)
    Equiv.Perm.sign).trans ?_
  refine (Finset.noncommProd_eq_pow_card Finset.univ (fun i ↦ Equiv.Perm.sign (f i)) _ (-1 : ℤˣ)
    fun i _ ↦ ?_).trans ?_
  · apply Equiv.Perm.sign_swap
    intro heq
    apply hne
    apply Fin.ext
    have hval := congrArg Fin.val heq
    change i.1 * n + r₁.1 = i.1 * n + r₂.1 at hval
    omega
  · simp only [Finset.card_univ, Fintype.card_fin]

/-- The sign of `omegaN n p s₁ s₂` for `s₁ ≠ s₂` is `(-1 : ℤˣ) ^ p`. -/
theorem sign_omegaN {n p : ℕ} {s₁ s₂ : Fin (lcmUpTo n)} (hne : s₁ ≠ s₂) :
    Equiv.Perm.sign (omegaN n p s₁ s₂) = (-1 : ℤˣ) ^ p := by
  change Equiv.Perm.sign ((finCongr _).permCongr (syncSwap (lcmUpTo n) p s₁ s₂)) = _
  rw [Equiv.Perm.sign_permCongr, sign_syncSwap hne]

/-- The sign of `omegaPk n p k hk hdvd r₁ r₂` for `r₁ ≠ r₂` is
`(-1 : ℤˣ) ^ (lcmUpTo n / p ^ (k - 1))`. -/
theorem sign_omegaPk {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    {r₁ r₂ : Fin (p ^ k)} (hne : r₁ ≠ r₂) :
    Equiv.Perm.sign (omegaPk n p k hk hdvd r₁ r₂) = (-1 : ℤˣ) ^ (lcmUpTo n / p ^ (k - 1)) := by
  change Equiv.Perm.sign
    ((finCongr _).permCongr (syncSwap (p ^ k) (lcmUpTo n / p ^ (k - 1)) r₁ r₂)) = _
  rw [Equiv.Perm.sign_permCongr, sign_syncSwap hne]

/-- Whenever `3 < n`, `p.Prime`, `1 ≤ k`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`, the join
`ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk ...` contains an odd permutation (`sign = -1`). -/
theorem exists_odd_mem_ctPrefixN_sup_ctPrefixPk {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    ∃ g ∈ ctPrefixN n p hp.pos ⊔
        ctPrefixPk n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
          (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp)),
      Equiv.Perm.sign g = -1 := by
  have hdvd := pow_pred_dvd_lcmUpTo hp hk hnp
  have hM := pos_div_pow_pred hdvd
  have hcop : Nat.Coprime p (lcmUpTo n / p ^ (k - 1)) := coprime_prime_M hp hk hnp hndvd
  rcases Nat.even_or_odd p with hev | hodd_p
  · have hodd_M : Odd (lcmUpTo n / p ^ (k - 1)) := by
      by_contra hne
      have hev_M : Even (lcmUpTo n / p ^ (k - 1)) := Nat.not_odd_iff_even.mp hne
      have h2p : 2 ∣ p := even_iff_two_dvd.mp hev
      have h2M : 2 ∣ lcmUpTo n / p ^ (k - 1) := even_iff_two_dvd.mp hev_M
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2p h2M
      omega
    have hpk4 : 4 < p ^ k := four_lt_pow hn hnp
    let r₀ : Fin (p ^ k) := ⟨0, by omega⟩
    let r₁ : Fin (p ^ k) := ⟨1, by omega⟩
    have hrne : r₀ ≠ r₁ := fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [r₀, r₁] at hval
      omega
    refine ⟨omegaPk n p k hk hdvd r₀ r₁,
      (le_sup_right : ctPrefixPk n p k hk hdvd hM ≤ _) (omegaPk_mem_ctPrefixPk hk hdvd hM r₀ r₁),
      ?_⟩
    rw [sign_omegaPk hk hdvd hrne]
    exact Odd.neg_one_pow hodd_M
  · have hN12 : 12 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (twelve_dvd_lcmUpTo hn)
    let s₀ : Fin (lcmUpTo n) := ⟨0, by omega⟩
    let s₁ : Fin (lcmUpTo n) := ⟨1, by omega⟩
    have hsne : s₀ ≠ s₁ := fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [s₀, s₁] at hval
      omega
    refine ⟨omegaN n p s₀ s₁,
      (le_sup_left : ctPrefixN n p hp.pos ≤ _) (omegaN_mem_ctPrefixN hp.pos s₀ s₁), ?_⟩
    rw [sign_omegaN hsne]
    exact Odd.neg_one_pow hodd_p

/-- Whenever `3 < n`, `p.Prime`, `1 ≤ k`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`, the join
`ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk ...` equals the full symmetric group on
`Fin (lcmUpTo n * p)`. -/
theorem ctPrefixN_sup_ctPrefixPk_eq_top {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    ctPrefixN n p hp.pos ⊔
      ctPrefixPk n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
        (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp)) = ⊤ := by
  have hN12 : 12 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (twelve_dvd_lcmUpTo hn)
  have hp2 : 2 ≤ p := hp.two_le
  have hcard : 6 ≤ Fintype.card (Fin (lcmUpTo n * p)) := by
    rw [Fintype.card_fin]
    have hmul := Nat.mul_le_mul hN12 hp2
    omega
  have h6 := lemma_pan2_9 hn hp hk hnp hndvd
  rcases Equiv.Perm.eq_alternatingGroup_or_top_of_isMultiplyPretransitive_six hcard h6 with
    hAlt | hTop
  · exfalso
    obtain ⟨g, hg, hsg⟩ := exists_odd_mem_ctPrefixN_sup_ctPrefixPk hn hp hk hnp hndvd
    rw [hAlt, Equiv.Perm.mem_alternatingGroup] at hg
    rw [hg] at hsg
    exact absurd hsg (by decide)
  · exact hTop

private theorem block_image_prefix_le_of_mul {m r l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hml : m = l * r) {K : Subgroup (Perm ℤ)} (hKr : horizontalClassTranspositionGroup r ≤ K) :
    (prefixRestrictGroup r l hl).map (finCongr hml.symm).permCongrHom.toMonoidHom ≤
      (K.comap (horizontalClassTranspositionGroup m).subtype).map
        (horizClassTranspositionGroupMulEquivPerm m).toMonoidHom := by
  rw [Subgroup.map_le_iff_le_comap]
  rintro σ ⟨g, rfl⟩
  have hgm : g.1 ∈ horizontalClassTranspositionGroup m :=
    horizontalClassTranspositionGroup_le_of_dvd hm ⟨l, by rw [hml, mul_comm]⟩ g.2
  refine ⟨⟨g.1, hgm⟩, hKr g.2, ?_⟩
  change horizClassTranspositionGroupMulEquivPerm m ⟨g.1, hgm⟩ =
    (finCongr hml.symm).permCongrHom (prefixRestrictHom r l hl g)
  exact blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom hm hl hml g

/-- Inductive step when `(n + 1) ∤ lcmUpTo n`: if `CT_{(n)} = CT_{lcmUpTo n}`, then
`CT_{(n + 1)} = CT_{lcmUpTo (n + 1)}`. -/
theorem cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd {n : ℕ} (hn : 3 < n)
    (hIH : cumulHorizClassTranspositionGroup n =
      horizontalClassTranspositionGroup (lcmUpTo n))
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    cumulHorizClassTranspositionGroup (n + 1) =
      horizontalClassTranspositionGroup (lcmUpTo (n + 1)) := by
  obtain ⟨p, k, hp, hk, hnp, hlcm⟩ := lemma_pan2_22 (by omega) hndvd
  have hdvd := pow_pred_dvd_lcmUpTo hp hk hnp
  have hM := pos_div_pow_pred hdvd
  let m : ℕ := lcmUpTo n * p
  have hm_pos : 0 < m := Nat.mul_pos (lcmUpTo_pos n) hp.pos
  have hle : cumulHorizClassTranspositionGroup (n + 1) ≤ horizontalClassTranspositionGroup m := by
    change cumulHorizClassTranspositionGroup (n + 1) ≤
      horizontalClassTranspositionGroup (lcmUpTo n * p)
    rw [← hlcm]
    exact cumulHorizClassTranspositionGroup_le_horizontal_finset_lcm (n + 1)
  have hK_N : horizontalClassTranspositionGroup (lcmUpTo n) ≤
      cumulHorizClassTranspositionGroup (n + 1) := by
    rw [← hIH]
    exact cumulHorizClassTranspositionGroup_mono (Nat.le_succ n)
  have hK_pk : horizontalClassTranspositionGroup (p ^ k) ≤
      cumulHorizClassTranspositionGroup (n + 1) := by
    rw [← hnp]
    exact horizontalClassTranspositionGroup_le_cumul le_rfl
  let φ := horizClassTranspositionGroupMulEquivPerm m
  let H : Subgroup (Perm (Fin m)) :=
    ((cumulHorizClassTranspositionGroup (n + 1)).comap
      (horizontalClassTranspositionGroup m).subtype).map φ.toMonoidHom
  have hN_le : ctPrefixN n p hp.pos ≤ H := by
    rw [ctPrefixN_def]
    exact block_image_prefix_le_of_mul hm_pos hp.pos (mul_comm p (lcmUpTo n)).symm hK_N
  have hpk_le : ctPrefixPk n p k hk hdvd hM ≤ H := by
    rw [ctPrefixPk_def]
    exact block_image_prefix_le_of_mul hm_pos hM (lcmUpTo_mul_prime_eq hp hk hnp).symm hK_pk
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← ctPrefixN_sup_ctPrefixPk_eq_top hn hp hk hnp hndvd]
    exact sup_le hN_le hpk_le
  rw [hlcm]
  apply le_antisymm hle
  intro x hx
  have hxH : φ ⟨x, hx⟩ ∈ H := by rw [hH_top]; exact Subgroup.mem_top _
  rcases hxH with ⟨y, hy, hyx⟩
  have hxy : x = y.1 := congrArg Subtype.val (φ.injective hyx.symm)
  rw [hxy]
  exact hy

/-! ### 3. Base case $n = 4$ (`CT_{(4)} = CT_{12}`) -/

private lemma perm_eq_top_of_adj_swap_mem {m : ℕ} {H : Subgroup (Perm (Fin m))}
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, hi⟩ ∈ H) :
    H = ⊤ := by
  have hconj : ∀ {x y z : Fin m}, x ≠ y → x ≠ z → y ≠ z →
      Equiv.swap y z * Equiv.swap x y * Equiv.swap y z = Equiv.swap x z := by
    intro x y z hxy hxz hyz
    ext t
    by_cases h1 : t = x <;> by_cases h2 : t = y <;> by_cases h3 : t = z <;>
      simp [Equiv.swap_apply_def, h1, h2, h3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
  have hlt : ∀ d a b : ℕ, (ha : a < m) → (hb : b < m) → a < b → b - a = d + 1 →
      Equiv.swap (⟨a, ha⟩ : Fin m) ⟨b, hb⟩ ∈ H := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hab hd
      have hba : b = a + 1 := by omega
      subst hba
      exact hadj a hb
    | succ d ih =>
      intro a b ha hb hab hd
      have hmid : a + d + 1 < m := by omega
      have h1 : Equiv.swap (⟨a, ha⟩ : Fin m) ⟨a + d + 1, hmid⟩ ∈ H :=
        ih a (a + d + 1) ha hmid (by omega) (by omega)
      have h2 : Equiv.swap (⟨a + d + 1, hmid⟩ : Fin m) ⟨b, hb⟩ ∈ H := by
        have hba : b = (a + d + 1) + 1 := by omega
        subst hba
        exact hadj (a + d + 1) hb
      have hne1 : (⟨a, ha⟩ : Fin m) ≠ ⟨a + d + 1, hmid⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      have hne2 : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      have hne3 : (⟨a + d + 1, hmid⟩ : Fin m) ≠ ⟨b, hb⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      rw [← hconj hne1 hne2 hne3]
      exact H.mul_mem (H.mul_mem h2 h1) h2
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨x, y, hne, rfl⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hxy | hyx
  · exact hlt (y.1 - x.1 - 1) x.1 y.1 x.isLt y.isLt hxy (by omega)
  · rw [Equiv.swap_comm]
    exact hlt (x.1 - y.1 - 1) y.1 x.1 y.isLt x.isLt hyx (by omega)

/-- Unconditional base case (`n = 4`, proved under standard Lean axioms):
`CT_{(4)} = CT_{12}`. -/
theorem cumulHorizClassTranspositionGroup_four_eq_horiz_twelve :
    cumulHorizClassTranspositionGroup 4 = horizontalClassTranspositionGroup 12 := by
  have hle : cumulHorizClassTranspositionGroup 4 ≤ horizontalClassTranspositionGroup 12 := by
    rw [← lcmUpTo_four]
    exact cumulHorizClassTranspositionGroup_le_horizontal_finset_lcm 4
  let φ := horizClassTranspositionGroupMulEquivPerm 12
  let H : Subgroup (Perm (Fin 12)) :=
    ((cumulHorizClassTranspositionGroup 4).comap
      (horizontalClassTranspositionGroup 12).subtype).map φ.toMonoidHom
  have h3_le : ∀ a b : Fin 3, syncSwap 3 4 a b ∈ H := fun a b ↦ by
    have hmem : syncSwap 3 4 a b ∈ prefixRestrictGroup 3 4 (by omega) := by
      rw [prefixRestrictGroup_eq_closure_syncSwap]
      exact Subgroup.subset_closure ⟨(a, b), rfl⟩
    have hsub := block_image_prefix_le_of_mul (m := 12) (r := 3) (l := 4)
      (by omega) (by omega) rfl
      (horizontalClassTranspositionGroup_le_cumul (m := 3) (n := 4) (by omega))
    exact hsub ⟨syncSwap 3 4 a b, hmem, by
      change Equiv.permCongr (finCongr rfl) (syncSwap 3 4 a b) = syncSwap 3 4 a b
      rw [finCongr_refl]
      exact congrArg (fun σ ↦ σ) (Equiv.ext fun x ↦ rfl)⟩
  have h4_le : ∀ c d : Fin 4, syncSwap 4 3 c d ∈ H := fun c d ↦ by
    have hmem : syncSwap 4 3 c d ∈ prefixRestrictGroup 4 3 (by omega) := by
      rw [prefixRestrictGroup_eq_closure_syncSwap]
      exact Subgroup.subset_closure ⟨(c, d), rfl⟩
    have hsub := block_image_prefix_le_of_mul (m := 12) (r := 4) (l := 3)
      (by omega) (by omega) rfl
      (horizontalClassTranspositionGroup_le_cumul (m := 4) (n := 4) (by omega))
    exact hsub ⟨syncSwap 4 3 c d, hmem, by
      change Equiv.permCongr (finCongr rfl) (syncSwap 4 3 c d) = syncSwap 4 3 c d
      rw [finCongr_refl]
      exact Equiv.ext fun x ↦ rfl⟩
  let sw01 : Perm (Fin 12) := (syncSwap 3 4 0 1 * syncSwap 4 3 2 3) ^ 3
  let sw12 : Perm (Fin 12) := syncSwap 4 3 0 2 * sw01 * syncSwap 4 3 0 2
  let sw23 : Perm (Fin 12) := syncSwap 4 3 1 3 * sw12 * syncSwap 4 3 1 3
  let sw34 : Perm (Fin 12) := (syncSwap 3 4 0 1 * syncSwap 4 3 1 2) ^ 3
  let sw45 : Perm (Fin 12) := (syncSwap 3 4 1 2 * syncSwap 4 3 2 3) ^ 3
  let sw56 : Perm (Fin 12) := syncSwap 4 3 0 2 * sw45 * syncSwap 4 3 0 2
  let sw67 : Perm (Fin 12) := (syncSwap 3 4 0 1 * syncSwap 4 3 0 1) ^ 3
  let sw78 : Perm (Fin 12) := (syncSwap 3 4 1 2 * syncSwap 4 3 1 2) ^ 3
  let sw89 : Perm (Fin 12) := syncSwap 4 3 0 1 * sw01 * sw45
  let sw1011 : Perm (Fin 12) := (syncSwap 3 4 1 2 * syncSwap 4 3 0 1) ^ 3
  let sw910 : Perm (Fin 12) := syncSwap 3 4 0 2 * sw1011 * syncSwap 3 4 0 2
  have hsw01 : sw01 ∈ H := H.pow_mem (H.mul_mem (h3_le 0 1) (h4_le 2 3)) 3
  have hsw12 : sw12 ∈ H := H.mul_mem (H.mul_mem (h4_le 0 2) hsw01) (h4_le 0 2)
  have hsw23 : sw23 ∈ H := H.mul_mem (H.mul_mem (h4_le 1 3) hsw12) (h4_le 1 3)
  have hsw34 : sw34 ∈ H := H.pow_mem (H.mul_mem (h3_le 0 1) (h4_le 1 2)) 3
  have hsw45 : sw45 ∈ H := H.pow_mem (H.mul_mem (h3_le 1 2) (h4_le 2 3)) 3
  have hsw56 : sw56 ∈ H := H.mul_mem (H.mul_mem (h4_le 0 2) hsw45) (h4_le 0 2)
  have hsw67 : sw67 ∈ H := H.pow_mem (H.mul_mem (h3_le 0 1) (h4_le 0 1)) 3
  have hsw78 : sw78 ∈ H := H.pow_mem (H.mul_mem (h3_le 1 2) (h4_le 1 2)) 3
  have hsw89 : sw89 ∈ H := H.mul_mem (H.mul_mem (h4_le 0 1) hsw01) hsw45
  have hsw1011 : sw1011 ∈ H := H.pow_mem (H.mul_mem (h3_le 1 2) (h4_le 0 1)) 3
  have hsw910 : sw910 ∈ H := H.mul_mem (H.mul_mem (h3_le 0 2) hsw1011) (h3_le 0 2)
  have e01 : sw01 = Equiv.swap (0 : Fin 12) 1 := by ext x; revert x; decide
  have e12 : sw12 = Equiv.swap (1 : Fin 12) 2 := by ext x; revert x; decide
  have e23 : sw23 = Equiv.swap (2 : Fin 12) 3 := by ext x; revert x; decide
  have e34 : sw34 = Equiv.swap (3 : Fin 12) 4 := by ext x; revert x; decide
  have e45 : sw45 = Equiv.swap (4 : Fin 12) 5 := by ext x; revert x; decide
  have e56 : sw56 = Equiv.swap (5 : Fin 12) 6 := by ext x; revert x; decide
  have e67 : sw67 = Equiv.swap (6 : Fin 12) 7 := by ext x; revert x; decide
  have e78 : sw78 = Equiv.swap (7 : Fin 12) 8 := by ext x; revert x; decide
  have e89 : sw89 = Equiv.swap (8 : Fin 12) 9 := by ext x; revert x; decide
  have e910 : sw910 = Equiv.swap (9 : Fin 12) 10 := by ext x; revert x; decide
  have e1011 : sw1011 = Equiv.swap (10 : Fin 12) 11 := by ext x; revert x; decide
  have hH_top : H = ⊤ := perm_eq_top_of_adj_swap_mem fun i hi ↦ by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact e01 ▸ hsw01
    · exact e12 ▸ hsw12
    · exact e23 ▸ hsw23
    · exact e34 ▸ hsw34
    · exact e45 ▸ hsw45
    · exact e56 ▸ hsw56
    · exact e67 ▸ hsw67
    · exact e78 ▸ hsw78
    · exact e89 ▸ hsw89
    · exact e910 ▸ hsw910
    · exact e1011 ▸ hsw1011
    · omega
  apply le_antisymm hle
  intro x hx
  have hxH : φ ⟨x, hx⟩ ∈ H := by rw [hH_top]; exact Subgroup.mem_top _
  rcases hxH with ⟨y, hy, hyx⟩
  have hxy : x = y.1 := congrArg Subtype.val (φ.injective hyx.symm)
  rw [hxy]
  exact hy

/-- Unconditional base-case isomorphism (`n = 4`, standard Lean axioms):
`CT_{(4)} ≃* Perm (Fin 12)`. -/
noncomputable def cumulHorizClassTranspositionGroupFourMulEquivPerm :
    cumulHorizClassTranspositionGroup 4 ≃* Perm (Fin 12) :=
  (MulEquiv.subgroupCongr cumulHorizClassTranspositionGroup_four_eq_horiz_twelve).trans
    (horizClassTranspositionGroupMulEquivPerm 12)

/-- Existential form of the unconditional `n = 4` base case (`CT_{(4)} ≃* S_{12}`). -/
theorem cumulHorizClassTranspositionGroup_four_mulEquiv_perm :
    Nonempty (cumulHorizClassTranspositionGroup 4 ≃* Perm (Fin 12)) :=
  ⟨cumulHorizClassTranspositionGroupFourMulEquivPerm⟩

/-! ### 4. Main theorem (`\label{pan1-1}`, `\label{pan1-2}`), witness, and sharpness -/

/-- For every `n > 3`, the cumulative horizontal class transposition group `CT_{(n)}` equals
`CT_N` where `N = lcmUpTo n = lcm(2, 3, ..., n)`. -/
theorem cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo {n : ℕ} (hn : 3 < n) :
    cumulHorizClassTranspositionGroup n = horizontalClassTranspositionGroup (lcmUpTo n) := by
  have h4 : 4 ≤ n := hn
  induction n, h4 using Nat.le_induction with
  | base =>
    rw [lcmUpTo_four]
    exact cumulHorizClassTranspositionGroup_four_eq_horiz_twelve
  | succ m hm ih =>
    have hm3 : 3 < m := hm
    have ihm := ih hm3
    by_cases hdvd : m + 1 ∣ lcmUpTo m
    · rw [lcmUpTo_succ_of_dvd hdvd]
      refine le_antisymm ?_ ?_
      · rw [← lcmUpTo_succ_of_dvd hdvd]
        exact cumulHorizClassTranspositionGroup_le_horizontal_finset_lcm (m + 1)
      · exact ihm ▸ cumulHorizClassTranspositionGroup_mono (Nat.le_succ m)
    · exact cumulHorizClassTranspositionGroup_succ_eq_of_not_dvd hm3 ihm hdvd

/-- Canonical group isomorphism `CT_{(n)} ≃* Perm (Fin (lcmUpTo n))` for every `n > 3`. -/
noncomputable def cumulHorizClassTranspositionGroupMulEquivPerm {n : ℕ} (hn : 3 < n) :
    cumulHorizClassTranspositionGroup n ≃* Perm (Fin (lcmUpTo n)) :=
  (MulEquiv.subgroupCongr (cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo hn)).trans
    (horizClassTranspositionGroupMulEquivPerm (lcmUpTo n))

/-- **Main Theorem** (`\label{pan1-1}`, resolving Conjecture `\label{pan1-2}` / Bardakov–Iskra):
for every `n > 3` and `N = (Finset.Icc 2 n).lcm id`, `CT_{(n)}` is isomorphic to `S_N`. -/
theorem theorem_pan1_1 {n N : ℕ} (hn : 3 < n) (hN : N = (Finset.Icc 2 n).lcm id) :
    Nonempty (cumulHorizClassTranspositionGroup n ≃* Perm (Fin N)) := by
  subst hN
  exact ⟨cumulHorizClassTranspositionGroupMulEquivPerm hn⟩

/-- Universal-LCM characterization form of the cumulative horizontal isomorphism theorem: for any
`n > 3` and any natural number `N` satisfying the least-common-multiple universal property for
`{2, ..., n}`, `CT_{(n)} ≃* Perm (Fin N)`. -/
theorem theorem_pan1_1_of_isLcm {n N : ℕ} (hn : 3 < n)
    (hN_dvd : ∀ m ∈ Set.Icc 2 n, m ∣ N)
    (hN_min : ∀ M : ℕ, (∀ m ∈ Set.Icc 2 n, m ∣ M) → N ∣ M) :
    Nonempty (cumulHorizClassTranspositionGroup n ≃* Perm (Fin N)) := by
  have hEq : N = lcmUpTo n := Nat.dvd_antisymm
    (hN_min (lcmUpTo n) fun m hm ↦ dvd_lcmUpTo (by have := hm.1; omega) hm.2)
    (Finset.lcm_dvd fun m hm ↦ hN_dvd m (Finset.mem_Icc.mp hm))
  subst hEq
  exact ⟨cumulHorizClassTranspositionGroupMulEquivPerm hn⟩

/-- Concrete intended-domain witness (`n = 5`, `N = 60`): exercises the `¬ (n + 1) ∣ lcmUpTo n`
branch and `SixTransitive` step of `theorem_pan1_1`, showing `CT_{(5)} = CT_{60} ≃* S_{60}`. -/
theorem theorem_pan1_1_witness_five :
    lcmUpTo 5 = 60 ∧
      cumulHorizClassTranspositionGroup 5 = horizontalClassTranspositionGroup 60 ∧
      Nonempty (cumulHorizClassTranspositionGroup 5 ≃* Perm (Fin 60)) := by
  have h5 : lcmUpTo 5 = 60 := by decide
  refine ⟨h5, ?_, ?_⟩
  · simpa only [h5] using cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo (n := 5) (by omega)
  · exact theorem_pan1_1 (n := 5) (N := 60) (by omega) (by decide)

private def fiveMatching (k : Fin 5) : Perm (Fin 6) :=
  match k.1 with
  | 0 => ⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩
  | 1 => ⟨![2, 4, 0, 5, 1, 3], ![2, 4, 0, 5, 1, 3], by decide, by decide⟩
  | 2 => ⟨![3, 2, 1, 0, 5, 4], ![3, 2, 1, 0, 5, 4], by decide, by decide⟩
  | 3 => ⟨![4, 5, 3, 2, 0, 1], ![4, 5, 3, 2, 0, 1], by decide, by decide⟩
  | _ => ⟨![5, 3, 4, 1, 2, 0], ![5, 3, 4, 1, 2, 0], by decide, by decide⟩

private lemma fiveMatching_inj : Function.Injective fiveMatching := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

private def stabFiveMatchings : Subgroup (Perm (Fin 6)) where
  carrier := {σ : Perm (Fin 6) | ∀ k : Fin 5, ∃ k' : Fin 5, σ * fiveMatching k * σ⁻¹ =
    fiveMatching k'}
  mul_mem' {σ τ} hσ hτ k := by
    obtain ⟨k₁, hk₁⟩ := hτ k
    obtain ⟨k₂, hk₂⟩ := hσ k₁
    refine ⟨k₂, ?_⟩
    calc (σ * τ) * fiveMatching k * (σ * τ)⁻¹
        = σ * (τ * fiveMatching k * τ⁻¹) * σ⁻¹ := by group
      _ = σ * fiveMatching k₁ * σ⁻¹ := by rw [hk₁]
      _ = fiveMatching k₂ := hk₂
  one_mem' k := ⟨k, by simp⟩
  inv_mem' {σ} hσ k := by
    classical
    let f : Fin 5 → Fin 5 := fun i ↦ Classical.choose (hσ i)
    have hf_spec : ∀ i : Fin 5, σ * fiveMatching i * σ⁻¹ = fiveMatching (f i) :=
      fun i ↦ Classical.choose_spec (hσ i)
    have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have h1 := hf_spec i₁
      have h2 := hf_spec i₂
      rw [heq, ← h2] at h1
      have hmul : σ⁻¹ * (σ * fiveMatching i₁ * σ⁻¹) * σ =
          σ⁻¹ * (σ * fiveMatching i₂ * σ⁻¹) * σ := by rw [h1]
      have hid : fiveMatching i₁ = fiveMatching i₂ := by
        simpa [mul_assoc] using hmul
      exact fiveMatching_inj hid
    obtain ⟨k', hk'⟩ := Finite.injective_iff_surjective.mp hinj k
    refine ⟨k', ?_⟩
    have hspec := hf_spec k'
    rw [hk'] at hspec
    calc σ⁻¹ * fiveMatching k * σ
        = σ⁻¹ * (σ * fiveMatching k' * σ⁻¹) * σ := by rw [← hspec]
      _ = fiveMatching k' := by group

private lemma centralizer_fiveMatching_eq_one (σ : Perm (Fin 6))
    (hcent : ∀ k : Fin 5, σ * fiveMatching k * σ⁻¹ = fiveMatching k) : σ = 1 := by
  have hcomm : ∀ k : Fin 5, ∀ x : Fin 6, σ (fiveMatching k x) = fiveMatching k (σ x) :=
    fun k x ↦ by
      have h := congrArg (fun τ : Perm (Fin 6) ↦ τ (σ x)) (hcent k)
      change (σ * fiveMatching k * σ⁻¹) (σ x) = fiveMatching k (σ x) at h
      simpa only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] using h
  have h00 : σ 0 = 0 := by
    have c0 := hcomm 0; have c1 := hcomm 1; have c2 := hcomm 2
    have c3 := hcomm 3; have c4 := hcomm 4
    have hval0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3 ∨ σ 0 = 4 ∨ σ 0 = 5 := by omega
    rcases hval0 with h | h | h | h | h | h
    · exact h
    · exfalso
      have s1 : σ 1 = 0 := by simpa [fiveMatching, h] using c0 0
      have s4 : σ 4 = 5 := by simpa [fiveMatching, h] using c3 0
      have bad : σ 4 = 2 := by simpa [fiveMatching, s1] using c1 1
      rw [s4] at bad; exact absurd bad (by decide)
    · exfalso
      have s2 : σ 2 = 0 := by simpa [fiveMatching, h] using c1 0
      have s5 : σ 5 = 4 := by simpa [fiveMatching, h] using c4 0
      have bad : σ 5 = 1 := by simpa [fiveMatching, s2] using c0 2
      rw [s5] at bad; exact absurd bad (by decide)
    · exfalso
      have s2 : σ 2 = 5 := by simpa [fiveMatching, h] using c1 0
      have s5 : σ 5 = 1 := by simpa [fiveMatching, h] using c4 0
      have bad : σ 5 = 2 := by simpa [fiveMatching, s2] using c0 2
      rw [s5] at bad; exact absurd bad (by decide)
    · exfalso
      have s2 : σ 2 = 1 := by simpa [fiveMatching, h] using c1 0
      have s5 : σ 5 = 2 := by simpa [fiveMatching, h] using c4 0
      have bad : σ 5 = 0 := by simpa [fiveMatching, s2] using c0 2
      rw [s5] at bad; exact absurd bad (by decide)
    · exfalso
      have s2 : σ 2 = 3 := by simpa [fiveMatching, h] using c1 0
      have s5 : σ 5 = 0 := by simpa [fiveMatching, h] using c4 0
      have bad : σ 5 = 4 := by simpa [fiveMatching, s2] using c0 2
      rw [s5] at bad; exact absurd bad (by decide)
  ext x
  fin_cases x
  · exact congrArg Fin.val h00
  · exact congrArg Fin.val (by simpa [fiveMatching, h00] using hcomm 0 0)
  · exact congrArg Fin.val (by simpa [fiveMatching, h00] using hcomm 1 0)
  · exact congrArg Fin.val (by simpa [fiveMatching, h00] using hcomm 2 0)
  · exact congrArg Fin.val (by simpa [fiveMatching, h00] using hcomm 3 0)
  · exact congrArg Fin.val (by simpa [fiveMatching, h00] using hcomm 4 0)

private lemma syncSwap_two_three_stab (a b : Fin 2) (j : Fin 5) :
    ∃ j' : Fin 5, syncSwap 2 3 a b * fiveMatching j * (syncSwap 2 3 a b)⁻¹ = fiveMatching j' := by
  revert a b j; decide

private lemma syncSwap_three_two_stab (a b : Fin 3) (j : Fin 5) :
    ∃ j' : Fin 5, syncSwap 3 2 a b * fiveMatching j * (syncSwap 3 2 a b)⁻¹ = fiveMatching j' := by
  revert a b j; decide

private lemma cumul_three_image_le_stabFiveMatchings :
    ((cumulHorizClassTranspositionGroup 3).comap
      (horizontalClassTranspositionGroup 6).subtype).map
      (horizClassTranspositionGroupMulEquivPerm 6).toMonoidHom ≤ stabFiveMatchings := by
  let φ := horizClassTranspositionGroupMulEquivPerm 6
  rw [Subgroup.map_le_iff_le_comap]
  have hsub2 : horizontalClassTranspositionGroup 2 ≤
      (stabFiveMatchings.comap φ.toMonoidHom).map
        (horizontalClassTranspositionGroup 6).subtype := by
    rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
    rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
    have h6 : horizClassTransposition 2 r₁ r₂ ∈ horizontalClassTranspositionGroup 6 :=
      horizontalClassTranspositionGroup_le_of_dvd (by omega) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)
    refine ⟨⟨_, h6⟩, ?_, rfl⟩
    change φ ⟨_, h6⟩ ∈ stabFiveMatchings
    have hφ : φ ⟨_, h6⟩ = syncSwap 2 3 r₁ r₂ := by
      have htri := blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom (m := 6) (n := 2)
        (l := 3) (by omega) (by omega) rfl
        ⟨_, horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩
      have hcoe : φ ⟨_, h6⟩ = blockRestrictHom 6 0 ⟨_, h6⟩ := rfl
      rw [hcoe, htri, prefixRestrictHom_horizClassTransposition_eq_syncSwap, finCongr_refl]
      exact Equiv.ext fun _ ↦ rfl
    rw [hφ]
    exact syncSwap_two_three_stab r₁ r₂
  have hsub3 : horizontalClassTranspositionGroup 3 ≤
      (stabFiveMatchings.comap φ.toMonoidHom).map
        (horizontalClassTranspositionGroup 6).subtype := by
    rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
    rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
    have h6 : horizClassTransposition 3 r₁ r₂ ∈ horizontalClassTranspositionGroup 6 :=
      horizontalClassTranspositionGroup_le_of_dvd (by omega) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)
    refine ⟨⟨_, h6⟩, ?_, rfl⟩
    change φ ⟨_, h6⟩ ∈ stabFiveMatchings
    have hφ : φ ⟨_, h6⟩ = syncSwap 3 2 r₁ r₂ := by
      have htri := blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom (m := 6) (n := 3)
        (l := 2) (by omega) (by omega) rfl
        ⟨_, horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩
      have hcoe : φ ⟨_, h6⟩ = blockRestrictHom 6 0 ⟨_, h6⟩ := rfl
      rw [hcoe, htri, prefixRestrictHom_horizClassTransposition_eq_syncSwap, finCongr_refl]
      exact Equiv.ext fun _ ↦ rfl
    rw [hφ]
    exact syncSwap_three_two_stab r₁ r₂
  have hcumul : cumulHorizClassTranspositionGroup 3 ≤
      (stabFiveMatchings.comap φ.toMonoidHom).map
        (horizontalClassTranspositionGroup 6).subtype := by
    rw [cumulHorizClassTranspositionGroup_def]
    refine iSup₂_le fun m hm ↦ ?_
    have hm2 : 2 ≤ m := hm.1
    have hm3 : m ≤ 3 := hm.2
    rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
    · exact hsub2
    · exact hsub3
  rintro ⟨x, hx⟩ hmem
  rw [Subgroup.mem_comap] at hmem ⊢
  change x ∈ cumulHorizClassTranspositionGroup 3 at hmem
  rcases hcumul hmem with ⟨y, hy, hyx⟩
  have hxy : (⟨x, hx⟩ : horizontalClassTranspositionGroup 6) = y := Subtype.ext hyx.symm
  rwa [hxy]

/-- Sharpness witness for `3 < n` in `cumulHorizClassTranspositionGroup_eq_horiz_lcmUpTo`:
at `n = 3` (`lcmUpTo 3 = 6`), `CT_{(3)} ≠ CT_6` because `CT_{(3)}` preserves a $5$-matching
system on `Fin 6` while `(0 1) ∈ S_6` does not. -/
theorem cumulHorizClassTranspositionGroup_three_ne_horiz_six :
    cumulHorizClassTranspositionGroup 3 ≠ horizontalClassTranspositionGroup 6 := by
  intro heq
  let φ := horizClassTranspositionGroupMulEquivPerm 6
  have hmem : Equiv.swap (0 : Fin 6) 1 ∈
      ((cumulHorizClassTranspositionGroup 3).comap
        (horizontalClassTranspositionGroup 6).subtype).map φ.toMonoidHom := by
    refine ⟨φ.symm (Equiv.swap 0 1), ?_, φ.apply_symm_apply _⟩
    change (φ.symm (Equiv.swap 0 1)).1 ∈ cumulHorizClassTranspositionGroup 3
    rw [heq]
    exact (φ.symm (Equiv.swap 0 1)).2
  have hstab := cumul_three_image_le_stabFiveMatchings hmem (1 : Fin 5)
  have hnot : ¬ ∃ k' : Fin 5, Equiv.swap (0 : Fin 6) 1 * fiveMatching 1 *
      (Equiv.swap (0 : Fin 6) 1)⁻¹ = fiveMatching k' := by decide
  exact hnot hstab

/-- Strong sharpness witness for `3 < n` in `theorem_pan1_1`: at `n = 3` (`lcmUpTo 3 = 6`),
`CT_{(3)}` is not even abstractly isomorphic to `S_6` (`|CT_{(3)}| ≤ 120 < 720 = |S_6|`). -/
theorem not_nonempty_cumulHorizClassTranspositionGroup_three_mulEquiv_perm_six :
    ¬ Nonempty (cumulHorizClassTranspositionGroup 3 ≃* Perm (Fin 6)) := by
  classical
  rintro ⟨e⟩
  let φ := horizClassTranspositionGroupMulEquivPerm 6
  have hle6 : cumulHorizClassTranspositionGroup 3 ≤ horizontalClassTranspositionGroup 6 := by
    rw [← show lcmUpTo 3 = 6 by decide, lcmUpTo_def]
    exact cumulHorizClassTranspositionGroup_le_horizontal_finset_lcm 3
  let incl : cumulHorizClassTranspositionGroup 3 →* Perm (Fin 6) :=
    φ.toMonoidHom.comp (Subgroup.inclusion hle6)
  have hincl_inj : Function.Injective incl :=
    φ.injective.comp (Subgroup.inclusion_injective hle6)
  have hstab : ∀ g : cumulHorizClassTranspositionGroup 3, incl g ∈ stabFiveMatchings := fun g ↦
    cumul_three_image_le_stabFiveMatchings ⟨⟨g.1, hle6 g.2⟩, g.2, rfl⟩
  let actFin5 : stabFiveMatchings →* Perm (Fin 5) :=
    { toFun := fun σ ↦
        { toFun := fun k ↦ Classical.choose (σ.2 k)
          invFun := fun k ↦ Classical.choose (σ⁻¹.2 k)
          left_inv := fun k ↦ by
            have h1 := Classical.choose_spec (σ.2 k)
            have h2 := Classical.choose_spec (σ⁻¹.2 (Classical.choose (σ.2 k)))
            have hid : fiveMatching (Classical.choose (σ⁻¹.2 (Classical.choose (σ.2 k)))) =
                fiveMatching k := by
              rw [← h2, ← h1]
              change (σ.1)⁻¹ * (σ.1 * fiveMatching k * (σ.1)⁻¹) * ((σ.1)⁻¹)⁻¹ = fiveMatching k
              group
            exact fiveMatching_inj hid
          right_inv := fun k ↦ by
            have h1 := Classical.choose_spec (σ⁻¹.2 k)
            have h2 := Classical.choose_spec (σ.2 (Classical.choose (σ⁻¹.2 k)))
            have hid : fiveMatching (Classical.choose (σ.2 (Classical.choose (σ⁻¹.2 k)))) =
                fiveMatching k := by
              rw [← h2, ← h1]
              change σ.1 * ((σ.1)⁻¹ * fiveMatching k * ((σ.1)⁻¹)⁻¹) * (σ.1)⁻¹ = fiveMatching k
              group
            exact fiveMatching_inj hid }
      map_one' := by
        refine Equiv.ext fun k ↦ ?_
        have h := Classical.choose_spec ((1 : stabFiveMatchings).2 k)
        change 1 * fiveMatching k * 1⁻¹ =
          fiveMatching (Classical.choose ((1 : stabFiveMatchings).2 k)) at h
        simp only [one_mul, inv_one, mul_one] at h
        exact (fiveMatching_inj h).symm
      map_mul' := fun σ τ ↦ by
        refine Equiv.ext fun k ↦ ?_
        have hσ := Classical.choose_spec (σ.2 (Classical.choose (τ.2 k)))
        have hτ := Classical.choose_spec (τ.2 k)
        have hστ := Classical.choose_spec ((σ * τ).2 k)
        have hid : fiveMatching (Classical.choose ((σ * τ).2 k)) =
            fiveMatching (Classical.choose (σ.2 (Classical.choose (τ.2 k)))) := by
          rw [← hστ, ← hσ, ← hτ]
          change (σ.1 * τ.1) * fiveMatching k * (σ.1 * τ.1)⁻¹ =
            σ.1 * (τ.1 * fiveMatching k * (τ.1)⁻¹) * (σ.1)⁻¹
          group
        exact fiveMatching_inj hid }
  have hact_inj : Function.Injective actFin5 := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨σ, hσ⟩ hker
    rw [MonoidHom.mem_ker] at hker
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply centralizer_fiveMatching_eq_one
    intro k
    have hk : Classical.choose (hσ k) = k :=
      congrArg (fun p : Perm (Fin 5) ↦ p k) hker
    have hspec := Classical.choose_spec (hσ k)
    rwa [hk] at hspec
  let embed5 : cumulHorizClassTranspositionGroup 3 → Perm (Fin 5) :=
    fun g ↦ actFin5 ⟨incl g, hstab g⟩
  have hembed_inj : Function.Injective embed5 := fun g₁ g₂ h ↦
    hincl_inj (Subtype.ext_iff.mp (hact_inj h))
  have hcard : Nat.card (Perm (Fin 6)) ≤ Nat.card (Perm (Fin 5)) := by
    calc Nat.card (Perm (Fin 6))
        = Nat.card (cumulHorizClassTranspositionGroup 3) := Nat.card_congr e.toEquiv.symm
      _ ≤ Nat.card (Perm (Fin 5)) := Nat.card_le_card_of_injective embed5 hembed_inj
  have h720 : Nat.card (Perm (Fin 6)) = 720 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have h120 : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  omega

end Papers.arxiv_2604_12553
