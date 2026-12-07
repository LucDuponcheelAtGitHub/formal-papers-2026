module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyao Pan, "A note on the horizontal class transposition group", arXiv:2604.12553v1,
https://arxiv.org/abs/2604.12553v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_12553.Bridges

import Mathlib.Tactic.Linarith

/-!
# Multiple Transitivity and Six-Transitivity (`arXiv:2604.12553v1`)

This module formalizes Section 3 of `arXiv:2604.12553v1`, proving that
`ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk hdvd hM` acts `6`-transitively on
`Fin (lcmUpTo n * p)` whenever `3 < n`, `p.Prime`, `1 ≤ k`, `n + 1 = p ^ k`, and
`¬ (n + 1) ∣ lcmUpTo n` (strictly under standard Lean axioms):

1. **Stabilizer subsets, subgroups, and invariant sets**: `pkBlockMinusTwo`, `pkTwoStab`,
   `evenIndexSet`, `evenShiftSet`, `deltaModN`, `nBlockMinusDelta`, and `complSubMulAction`.
2. **Generators and structural properties**: `pkTwoStab_eq_closure_omegaPk`,
   `pkTwoStab_block_transitive`, `ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab`,
   `evenShiftSet_not_leftSingleBridgePier`, `evenShiftSet_not_rightSingleBridgePier`,
   `evenShiftSet_mod_lcmUpTo_inj`, `ctPrefixN_fixing_eq_closure_omegaN`, and
   `ctPrefixN_fixing_delta_block_transitive`.
3. **Pier uniqueness and modular exclusion**: `prop_pan2_77_left`, `prop_pan2_77_mod`,
   `prop_pan2_77_right`, and `evenShiftSet_unique_mod_rightSingleBridgePier`.
4. **Sharpness counterexamples (`n = 12, p = 13, k = 1`)**: `pan2_7_literal_counterexample` and
   `pan2_8_literal_counterexample`.
5. **Repaired bridge theorem, complement transitivity, and `6`-transitivity**: `prop_pan2_7`,
   `lemma_pan2_8`, `six_le_ncard_evenShiftSet`, `exists_good_evenShiftSet_emb`,
   `isMultiplyPretransitive_succ_of_fixingSubgroup`, and `lemma_pan2_9`.

## Main declarations

- `Papers.arxiv_2604_12553.two_lt_lcmUpTo_mul_of_lt`,
  `Papers.arxiv_2604_12553.two_lt_lcmUpTo_mul`, `Papers.arxiv_2604_12553.pkBlockMinusTwo`,
  `Papers.arxiv_2604_12553.pkBlockMinusTwo_def`,
  `Papers.arxiv_2604_12553.mem_pkBlockMinusTwo_iff`,
  `Papers.arxiv_2604_12553.mem_pkBlockMinusTwo_iff_mod`,
  `Papers.arxiv_2604_12553.pkTwoStab`, `Papers.arxiv_2604_12553.pkTwoStab_def`,
  `Papers.arxiv_2604_12553.mem_pkTwoStab_iff`,
  `Papers.arxiv_2604_12553.pkTwoStab_le_ctPrefixPk`,
  `Papers.arxiv_2604_12553.omegaPk_mem_pkTwoStab`.
- `Papers.arxiv_2604_12553.evenIndexSet`, `Papers.arxiv_2604_12553.evenIndexSet_def`,
  `Papers.arxiv_2604_12553.mem_evenIndexSet_iff`, `Papers.arxiv_2604_12553.evenShiftSet`,
  `Papers.arxiv_2604_12553.evenShiftSet_def`, `Papers.arxiv_2604_12553.mem_evenShiftSet_iff`,
  `Papers.arxiv_2604_12553.even_of_mem_evenShiftSet`,
  `Papers.arxiv_2604_12553.mod_pow_of_mem_evenShiftSet`,
  `Papers.arxiv_2604_12553.two_mem_evenShiftSet`, `Papers.arxiv_2604_12553.deltaModN`,
  `Papers.arxiv_2604_12553.deltaModN_def`, `Papers.arxiv_2604_12553.mem_deltaModN_iff`,
  `Papers.arxiv_2604_12553.nBlockMinusDelta`, `Papers.arxiv_2604_12553.nBlockMinusDelta_def`,
  `Papers.arxiv_2604_12553.mem_nBlockMinusDelta_iff`,
  `Papers.arxiv_2604_12553.mem_nBlockMinusDelta_iff_notMem_deltaModN`,
  `Papers.arxiv_2604_12553.notMem_of_mem_nBlockMinusDelta`,
  `Papers.arxiv_2604_12553.complSubMulAction`.
- `Papers.arxiv_2604_12553.pkTwoStab_eq_closure_omegaPk`,
  `Papers.arxiv_2604_12553.pkTwoStab_mem_pkBlockMinusTwo_iff`,
  `Papers.arxiv_2604_12553.pkTwoStab_block_transitive`,
  `Papers.arxiv_2604_12553.pkTwoStab_le_fixingSubgroup`,
  `Papers.arxiv_2604_12553.ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab`,
  `Papers.arxiv_2604_12553.evenShiftSet_not_leftSingleBridgePier`,
  `Papers.arxiv_2604_12553.evenShiftSet_not_rightSingleBridgePier`,
  `Papers.arxiv_2604_12553.evenShiftSet_mod_lcmUpTo_inj`,
  `Papers.arxiv_2604_12553.ctPrefixN_fixing_iff_mod`,
  `Papers.arxiv_2604_12553.ctPrefixN_fixing_eq_closure_omegaN`,
  `Papers.arxiv_2604_12553.ctPrefixN_fixing_mem_nBlockMinusDelta_iff`,
  `Papers.arxiv_2604_12553.ctPrefixN_fixing_delta_block_transitive`.
- `Papers.arxiv_2604_12553.isRightSingleBridgePier_mod_lcmUpTo_eq_zero`,
  `Papers.arxiv_2604_12553.prop_pan2_77_left`, `Papers.arxiv_2604_12553.prop_pan2_77_mod`,
  `Papers.arxiv_2604_12553.prop_pan2_77_right`,
  `Papers.arxiv_2604_12553.evenShiftSet_unique_mod_rightSingleBridgePier`,
  `Papers.arxiv_2604_12553.pan2_7_literal_counterexample`,
  `Papers.arxiv_2604_12553.pan2_8_literal_counterexample`.
- `Papers.arxiv_2604_12553.prop_pan2_7`, `Papers.arxiv_2604_12553.lemma_pan2_8_le_fixing`,
  `Papers.arxiv_2604_12553.lemma_pan2_8`, `Papers.arxiv_2604_12553.lemma_pan2_8_orbit`,
  `Papers.arxiv_2604_12553.six_le_ncard_evenShiftSet`,
  `Papers.arxiv_2604_12553.exists_good_evenShiftSet_emb`,
  `Papers.arxiv_2604_12553.isMultiplyPretransitive_succ_of_fixingSubgroup`,
  `Papers.arxiv_2604_12553.lemma_pan2_9`.

## Source correspondence

- `CT-5.tex`:
  - Section 3 bullets: `pkTwoStab_eq_closure_omegaPk`, `pkTwoStab_block_transitive`,
    `ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab`, `evenShiftSet_not_leftSingleBridgePier`,
    `evenShiftSet_not_rightSingleBridgePier`, `evenShiftSet_mod_lcmUpTo_inj`,
    `ctPrefixN_fixing_eq_closure_omegaN`, `ctPrefixN_fixing_delta_block_transitive`.
  - Proposition 3.1: `prop_pan2_77_left`, `prop_pan2_77_right`, `prop_pan2_77_mod`.
  - Proposition 3.2: `prop_pan2_7` (with sharpness witness `pan2_7_literal_counterexample`).
  - Lemma 3.3: `lemma_pan2_8` (with sharpness witness `pan2_8_literal_counterexample`).
  - Lemma 3.4: `lemma_pan2_9`.

## Formalization notes

- In `CT-5.tex` (Section 3, second bullet), the identity
  `(CT^{[M]}_{p^k})_\Delta = (CT^{[M]}_{p^k})_2` requires `Δ` to be nonempty; for `Δ = ∅`,
  the point stabilizer is all of `ctPrefixPk`.
- In Proposition 3.1, Proposition 3.2, and Lemma 3.3, excluding only nonnegative shifts
  `2 + b p^k + c N` (`c ∈ {0, ..., p - 1}`) omits negative shifts `c < 0`, i.e., congruence
  modulo `N`. At `n = 12, p = 13, k = 1, N = 27720` and `Δ = {194040}`, `194040 ∈ evenShiftSet`
  lies above the unique right single bridge pier `83160`, so no nonnegative shift hits `83160`,
  yet `194040 ≡ 83160 (mod 27720)` removes `83160` and disconnects the complement
  (`pan2_7_literal_counterexample`, `pan2_8_literal_counterexample`). Requiring
  `x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n` for every right single bridge pier `r` restores both results.
- In the proof of Proposition 3.2, the non-single-log choices `1 + j p^k` and `p^k - 2 + j p^k`
  depend on the parity of `j` (e.g. `n = 4, p = 5, k = 1, Δ = {22}, i = 3, j = 9` has
  `1 + 9 * 5 = 46 ≡ 22 (mod 12)`). Choosing the odd point in `{j p^k, j p^k + 1}` on the left
  and `(i + 1) N + 1` (or `(i + 1) N + 3` for a left single-log bridge) on the right avoids any
  parity assumption on `j`.
-/

public section

namespace Papers.arxiv_2604_12553

open Equiv Equiv.Perm

/-! ### 1. Stabilizer subsets, subgroups, and invariant sets -/

/-- Under `1 ≤ k`, `p ^ (k - 1) ∣ lcmUpTo n`, `0 < lcmUpTo n / p ^ (k - 1)`, and `2 < p ^ k`,
we have `2 < lcmUpTo n * p`. -/
theorem two_lt_lcmUpTo_mul_of_lt {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (hpk : 2 < p ^ k) : 2 < lcmUpTo n * p := by
  rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]
  have h1 : p ^ k ≤ (lcmUpTo n / p ^ (k - 1)) * p ^ k := Nat.le_mul_of_pos_left _ hM
  omega

/-- Under `3 < n`, `p.Prime`, `1 ≤ k`, and `n + 1 = p ^ k`, we have `2 < lcmUpTo n * p`. -/
theorem two_lt_lcmUpTo_mul {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) : 2 < lcmUpTo n * p :=
  two_lt_lcmUpTo_mul_of_lt hk (pow_pred_dvd_lcmUpTo hp hk hnp)
    (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp)) (by have := four_lt_pow hn hnp; omega)

/-- The punctured `p ^ k`-block `(R^j_{p^k})_2 = pkBlock n p k j \ {j * p ^ k + 2}`. -/
@[expose] def pkBlockMinusTwo (n p k j : ℕ) : Set (Fin (lcmUpTo n * p)) :=
  {x ∈ pkBlock n p k j | x.1 ≠ j * p ^ k + 2}

/-- Definitional unfolding of `pkBlockMinusTwo`. -/
theorem pkBlockMinusTwo_def (n p k j : ℕ) :
    pkBlockMinusTwo n p k j =
      {x : Fin (lcmUpTo n * p) | x ∈ pkBlock n p k j ∧ x.1 ≠ j * p ^ k + 2} := rfl

@[simp, grind =]
theorem mem_pkBlockMinusTwo_iff {n p k j : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ pkBlockMinusTwo n p k j ↔ x ∈ pkBlock n p k j ∧ x.1 ≠ j * p ^ k + 2 := Iff.rfl

/-- Modular characterization of `pkBlockMinusTwo`: `x ∈ pkBlockMinusTwo n p k j` iff
`x ∈ pkBlock n p k j` and `x.1 % p ^ k ≠ 2`. -/
theorem mem_pkBlockMinusTwo_iff_mod {n p k j : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ pkBlockMinusTwo n p k j ↔ x ∈ pkBlock n p k j ∧ x.1 % p ^ k ≠ 2 := by
  rw [mem_pkBlockMinusTwo_iff]
  constructor <;> rintro ⟨hx, hne⟩ <;> refine ⟨hx, ?_⟩
  · have hdecom : j * p ^ k + x.1 % p ^ k = x.1 := by
      rw [← mem_pkBlock_iff_div.mp hx]; exact Nat.div_add_mod' x.1 (p ^ k)
    intro hmod; exact hne (by rw [← hdecom, hmod])
  · have hpk0 : 0 < p ^ k := pow_pos (Nat.pos_of_mul_pos_left x.pos) k
    have hdecom : j * p ^ k + x.1 % p ^ k = x.1 := by
      rw [← mem_pkBlock_iff_div.mp hx]; exact Nat.div_add_mod' x.1 (p ^ k)
    by_cases hpk2 : 2 < p ^ k
    · intro heq; apply hne; omega
    · have hmod_lt : x.1 % p ^ k < p ^ k := Nat.mod_lt x.1 hpk0
      omega

/-- The stabilizer `(CT^{[M]}_{p^k})_2` of `2` inside `ctPrefixPk n p k hk hdvd hM`. -/
@[expose] def pkTwoStab (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (h2 : 2 < lcmUpTo n * p) :
    Subgroup (Perm (Fin (lcmUpTo n * p))) :=
  ctPrefixPk n p k hk hdvd hM ⊓
    MulAction.stabilizer (Perm (Fin (lcmUpTo n * p))) (⟨2, h2⟩ : Fin (lcmUpTo n * p))

/-- Definitional unfolding of `pkTwoStab`. -/
theorem pkTwoStab_def (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (h2 : 2 < lcmUpTo n * p) :
    pkTwoStab n p k hk hdvd hM h2 =
      ctPrefixPk n p k hk hdvd hM ⊓
        MulAction.stabilizer (Perm (Fin (lcmUpTo n * p))) (⟨2, h2⟩ : Fin (lcmUpTo n * p)) := rfl

@[simp, grind =]
theorem mem_pkTwoStab_iff {n p k : ℕ} {hk : 1 ≤ k} {hdvd : p ^ (k - 1) ∣ lcmUpTo n}
    {hM : 0 < lcmUpTo n / p ^ (k - 1)} {h2 : 2 < lcmUpTo n * p}
    {g : Perm (Fin (lcmUpTo n * p))} :
    g ∈ pkTwoStab n p k hk hdvd hM h2 ↔
      g ∈ ctPrefixPk n p k hk hdvd hM ∧ g ⟨2, h2⟩ = ⟨2, h2⟩ := by
  rw [pkTwoStab_def, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def]

/-- `pkTwoStab` is a subgroup of `ctPrefixPk`. -/
theorem pkTwoStab_le_ctPrefixPk (n p k : ℕ) (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (h2 : 2 < lcmUpTo n * p) :
    pkTwoStab n p k hk hdvd hM h2 ≤ ctPrefixPk n p k hk hdvd hM := inf_le_left

/-- Every synchronous swap `omegaPk n p k hk hdvd r₁ r₂` with `r₁.1 ≠ 2` and `r₂.1 ≠ 2`
belongs to `pkTwoStab` whenever `2 < p ^ k`. -/
theorem omegaPk_mem_pkTwoStab {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (hpk : 2 < p ^ k) (h2 : 2 < lcmUpTo n * p)
    {r₁ r₂ : Fin (p ^ k)} (hr₁ : r₁.1 ≠ 2) (hr₂ : r₂.1 ≠ 2) :
    omegaPk n p k hk hdvd r₁ r₂ ∈ pkTwoStab n p k hk hdvd hM h2 := by
  refine mem_pkTwoStab_iff.mpr ⟨omegaPk_mem_ctPrefixPk hk hdvd hM r₁ r₂, ?_⟩
  have hmod : (⟨2, h2⟩ : Fin (lcmUpTo n * p)).1 % p ^ k = 2 := Nat.mod_eq_of_lt hpk
  exact omegaPk_apply_of_mod_ne (by simpa [hmod] using hr₁.symm)
    (by simpa [hmod] using hr₂.symm)

/-- The set `M_E = {a < lcmUpTo n / p ^ (k - 1) | Even a}` of even block indices. -/
@[expose] def evenIndexSet (n p k : ℕ) : Set ℕ := {a : ℕ | a < lcmUpTo n / p ^ (k - 1) ∧ Even a}

/-- Definitional unfolding of `evenIndexSet`. -/
theorem evenIndexSet_def (n p k : ℕ) :
    evenIndexSet n p k = {a : ℕ | a < lcmUpTo n / p ^ (k - 1) ∧ Even a} := rfl

@[simp, grind =]
theorem mem_evenIndexSet_iff {n p k a : ℕ} :
    a ∈ evenIndexSet n p k ↔ a < lcmUpTo n / p ^ (k - 1) ∧ Even a := Iff.rfl

/-- The even shift set `ℰ = {2 + a * p ^ k | a ∈ evenIndexSet n p k}` inside
`Fin (lcmUpTo n * p)`. -/
@[expose] def evenShiftSet (n p k : ℕ) : Set (Fin (lcmUpTo n * p)) :=
  {x | ∃ a ∈ evenIndexSet n p k, x.1 = 2 + a * p ^ k}

/-- Definitional unfolding of `evenShiftSet`. -/
theorem evenShiftSet_def (n p k : ℕ) :
    evenShiftSet n p k =
      {x : Fin (lcmUpTo n * p) | ∃ a ∈ evenIndexSet n p k, x.1 = 2 + a * p ^ k} := rfl

@[simp, grind =]
theorem mem_evenShiftSet_iff {n p k : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ evenShiftSet n p k ↔ ∃ a ∈ evenIndexSet n p k, x.1 = 2 + a * p ^ k := Iff.rfl

/-- Every element of `evenShiftSet n p k` has an even underlying natural number. -/
theorem even_of_mem_evenShiftSet {n p k : ℕ} {x : Fin (lcmUpTo n * p)}
    (hx : x ∈ evenShiftSet n p k) : Even x.1 := by
  obtain ⟨_, ha, hxeq⟩ := mem_evenShiftSet_iff.mp hx
  rw [hxeq]; exact Even.add even_two (ha.2.mul_right _)

/-- Under `2 < p ^ k`, every element `x ∈ evenShiftSet n p k` satisfies `x.1 % p ^ k = 2`. -/
theorem mod_pow_of_mem_evenShiftSet {n p k : ℕ} (hpk : 2 < p ^ k) {x : Fin (lcmUpTo n * p)}
    (hx : x ∈ evenShiftSet n p k) : x.1 % p ^ k = 2 := by
  obtain ⟨_, _, hxeq⟩ := mem_evenShiftSet_iff.mp hx
  rw [hxeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpk]

/-- Whenever `0 < lcmUpTo n / p ^ (k - 1)` and `2 < lcmUpTo n * p`, the point `⟨2, h2⟩` belongs
to `evenShiftSet n p k`. -/
theorem two_mem_evenShiftSet {n p k : ℕ} (hM : 0 < lcmUpTo n / p ^ (k - 1))
    (h2 : 2 < lcmUpTo n * p) : (⟨2, h2⟩ : Fin (lcmUpTo n * p)) ∈ evenShiftSet n p k :=
  ⟨0, ⟨hM, Even.zero⟩, by simp⟩

/-- The residue projection `Δ_N = {s : Fin (lcmUpTo n) | ∃ a ∈ Δ, s.1 = a.1 % lcmUpTo n}`. -/
@[expose] def deltaModN (n p : ℕ) (Δ : Set (Fin (lcmUpTo n * p))) : Set (Fin (lcmUpTo n)) :=
  {s | ∃ a ∈ Δ, s.1 = a.1 % lcmUpTo n}

/-- Definitional unfolding of `deltaModN`. -/
theorem deltaModN_def (n p : ℕ) (Δ : Set (Fin (lcmUpTo n * p))) :
    deltaModN n p Δ = {s : Fin (lcmUpTo n) | ∃ a ∈ Δ, s.1 = a.1 % lcmUpTo n} := rfl

@[simp, grind =]
theorem mem_deltaModN_iff {n p : ℕ} {Δ : Set (Fin (lcmUpTo n * p))} {s : Fin (lcmUpTo n)} :
    s ∈ deltaModN n p Δ ↔ ∃ a ∈ Δ, s.1 = a.1 % lcmUpTo n := Iff.rfl

/-- The punctured `lcmUpTo n`-block `(R^j_N)_{Δ_N}` removing residues modulo `lcmUpTo n`
belonging to `Δ`. -/
@[expose] def nBlockMinusDelta (n p : ℕ) (Δ : Set (Fin (lcmUpTo n * p))) (j : ℕ) :
    Set (Fin (lcmUpTo n * p)) :=
  {x ∈ nBlock n p j | ∀ a ∈ Δ, x.1 % lcmUpTo n ≠ a.1 % lcmUpTo n}

/-- Definitional unfolding of `nBlockMinusDelta`. -/
theorem nBlockMinusDelta_def (n p : ℕ) (Δ : Set (Fin (lcmUpTo n * p))) (j : ℕ) :
    nBlockMinusDelta n p Δ j =
      {x : Fin (lcmUpTo n * p) |
        x ∈ nBlock n p j ∧ ∀ a ∈ Δ, x.1 % lcmUpTo n ≠ a.1 % lcmUpTo n} := rfl

@[simp, grind =]
theorem mem_nBlockMinusDelta_iff {n p : ℕ} {Δ : Set (Fin (lcmUpTo n * p))} {j : ℕ}
    {x : Fin (lcmUpTo n * p)} :
    x ∈ nBlockMinusDelta n p Δ j ↔
      x ∈ nBlock n p j ∧ ∀ a ∈ Δ, x.1 % lcmUpTo n ≠ a.1 % lcmUpTo n := Iff.rfl

/-- `deltaModN`-membership characterization of `nBlockMinusDelta`. -/
theorem mem_nBlockMinusDelta_iff_notMem_deltaModN {n p : ℕ} {Δ : Set (Fin (lcmUpTo n * p))}
    {j : ℕ} {x : Fin (lcmUpTo n * p)} :
    x ∈ nBlockMinusDelta n p Δ j ↔
      x ∈ nBlock n p j ∧
        (⟨x.1 % lcmUpTo n, Nat.mod_lt x.1 (lcmUpTo_pos n)⟩ : Fin (lcmUpTo n)) ∉
          deltaModN n p Δ := by
  simp only [mem_nBlockMinusDelta_iff, mem_deltaModN_iff, not_exists, not_and]

/-- Every element of `nBlockMinusDelta n p Δ j` lies outside `Δ`. -/
theorem notMem_of_mem_nBlockMinusDelta {n p : ℕ} {Δ : Set (Fin (lcmUpTo n * p))} {j : ℕ}
    {x : Fin (lcmUpTo n * p)} (hx : x ∈ nBlockMinusDelta n p Δ j) : x ∉ Δ :=
  fun hxΔ ↦ (mem_nBlockMinusDelta_iff.mp hx).2 x hxΔ rfl

/-- The `SubMulAction` on `Δᶜ = {x | x ∉ Δ}` for any subgroup `H ≤ fixingSubgroup (Perm α) Δ`. -/
@[expose] def complSubMulAction {α : Type*} {H : Subgroup (Perm α)} {Δ : Set α}
    (hfix : H ≤ fixingSubgroup (Perm α) Δ) : SubMulAction H α where
  carrier := {x : α | x ∉ Δ}
  smul_mem' g x hx hgx := by
    have hinv := (fixingSubgroup (Perm α) Δ).inv_mem (hfix g.2)
    have hfix_gx : (g⁻¹ : Perm α) (g.1 x) = g.1 x := (mem_fixingSubgroup_iff _).mp hinv (g.1 x) hgx
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hfix_gx
    exact hx (hfix_gx ▸ hgx)

@[simp, grind =]
theorem mem_complSubMulAction_iff {α : Type*} {H : Subgroup (Perm α)} {Δ : Set α}
    {hfix : H ≤ fixingSubgroup (Perm α) Δ} {x : α} :
    x ∈ complSubMulAction hfix ↔ x ∉ Δ := Iff.rfl

/-! ### 2. Generators, stabilizers, and synchronous block actions -/

private lemma fixingSubgroup_perm_eq_closure_swap {α : Type*} [Finite α] [DecidableEq α]
    (S : Set α) :
    fixingSubgroup (Perm α) S =
      Subgroup.closure {σ : Perm α | ∃ a b : α, a ∉ S ∧ b ∉ S ∧ σ = Equiv.swap a b} := by
  classical
  apply le_antisymm
  · intro g hg
    have hg' : ∀ y ∈ S, g y = y := (mem_fixingSubgroup_iff (Perm α)).mp hg
    have hinv' : ∀ y ∈ S, g⁻¹ y = y :=
      (mem_fixingSubgroup_iff (Perm α)).mp ((fixingSubgroup _ S).inv_mem hg)
    have hp : ∀ x : α, g x ∉ S ↔ x ∉ S := fun x ↦ ⟨fun hgx hx ↦ hgx (by rw [hg' x hx]; exact hx),
      fun hx hgx ↦ hx (by
        have h := hinv' (g x) hgx
        change g⁻¹ (g x) = g x at h
        rw [Perm.inv_def, Equiv.symm_apply_apply] at h
        exact h ▸ hgx)⟩
    have hsub : g.subtypePerm hp ∈ Subgroup.closure {τ : Perm {x : α // x ∉ S} | τ.IsSwap} := by
      rw [Perm.closure_isSwap]; trivial
    have hmem : ∀ τ ∈ Subgroup.closure {τ : Perm {x : α // x ∉ S} | τ.IsSwap},
        Perm.ofSubtype τ ∈
          Subgroup.closure {σ : Perm α | ∃ a b : α, a ∉ S ∧ b ∉ S ∧ σ = Equiv.swap a b} := by
      intro τ hτ
      induction hτ using Subgroup.closure_induction with
      | mem _ hσ =>
        rcases hσ with ⟨a, b, _, rfl⟩
        refine Subgroup.subset_closure ⟨a.1, b.1, a.2, b.2, ?_⟩
        ext x
        by_cases hx : x ∉ S
        · rw [Perm.ofSubtype_apply_of_mem (Equiv.swap a b) hx, Equiv.swap_apply_def]
          split_ifs with h1 h2
          · have hxa : x = a.1 := Subtype.ext_iff.mp h1; subst hxa; rw [Equiv.swap_apply_left]
          · have hxb : x = b.1 := Subtype.ext_iff.mp h2; subst hxb; rw [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (Subtype.ext h))
              (fun h ↦ h2 (Subtype.ext h))]
        · rw [Perm.ofSubtype_apply_of_not_mem (Equiv.swap a b) hx,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (by rw [h]; exact a.2))
              (fun h ↦ hx (by rw [h]; exact b.2))]
      | one => rw [map_one]; exact (Subgroup.closure _).one_mem
      | mul _ _ _ _ iha ihb => rw [map_mul]; exact (Subgroup.closure _).mul_mem iha ihb
      | inv _ _ iha => rw [map_inv]; exact (Subgroup.closure _).inv_mem iha
    rw [← Perm.ofSubtype_subtypePerm hp (fun x hne hx ↦ hne (hg' x hx))]
    convert hmem (g.subtypePerm hp) hsub
  · rw [Subgroup.closure_le]
    rintro σ ⟨a, b, ha, hb, rfl⟩
    change Equiv.swap a b ∈ fixingSubgroup (Perm α) S
    rw [mem_fixingSubgroup_iff]
    exact fun x hx ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hx)) (fun h ↦ hb (h ▸ hx))

private def restrictBlockHom {N m : ℕ} (hm : m ≤ N) (H : Subgroup (Perm (Fin N)))
    (hpres : ∀ g ∈ H, ∀ r : Fin m, (g ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1 < m) :
    ↥H →* Perm (Fin m) where
  toFun g :=
    { toFun := fun r ↦ ⟨(g.1 ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1, hpres g.1 g.2 r⟩
      invFun := fun r ↦ ⟨(g⁻¹.1 ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1, hpres g⁻¹.1 g⁻¹.2 r⟩
      left_inv := fun r ↦ Fin.ext (by simp [Perm.inv_def])
      right_inv := fun r ↦ Fin.ext (by simp [Perm.inv_def]) }
  map_one' := by ext r; rfl
  map_mul' g₁ g₂ := by
    ext r
    have heq : (⟨(g₂.1 ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1,
        lt_of_lt_of_le (hpres g₂.1 g₂.2 r) hm⟩ : Fin N) =
        g₂.1 ⟨r.1, lt_of_lt_of_le r.isLt hm⟩ := Fin.ext rfl
    change (g₁.1 ⟨(g₂.1 ⟨r.1, _⟩).1, _⟩).1 = ((g₁ * g₂).1 ⟨r.1, _⟩).1
    rw [heq]; rfl

private lemma restrictBlockHom_injective {N m : ℕ} {hm : m ≤ N} {H : Subgroup (Perm (Fin N))}
    {hpres : ∀ g ∈ H, ∀ r : Fin m, (g ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1 < m}
    (hsync : ∀ g ∈ H, (∀ r : Fin m, (g ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1 = r.1) → g = 1) :
    Function.Injective (restrictBlockHom hm H hpres) := by
  intro g₁ g₂ h
  have h1 : restrictBlockHom hm H hpres (g₁ * g₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (Subtype.ext (hsync (g₁ * g₂⁻¹).1 (g₁ * g₂⁻¹).2 fun r ↦ by
    simpa [restrictBlockHom] using congrArg (fun σ : Perm (Fin m) ↦ (σ r).1) h1))

private lemma mem_closure_of_restrictBlockHom {N m : ℕ} {hm : m ≤ N} {H : Subgroup (Perm (Fin N))}
    {hpres : ∀ g ∈ H, ∀ r : Fin m, (g ⟨r.1, lt_of_lt_of_le r.isLt hm⟩).1 < m}
    (hinj : Function.Injective (restrictBlockHom hm H hpres))
    {S : Set (Fin m)} {K : Subgroup (Perm (Fin N))}
    (hswap : ∀ a b : Fin m, a ∉ S → b ∉ S →
      ∃ g : ↥H, g.1 ∈ K ∧ restrictBlockHom hm H hpres g = Equiv.swap a b)
    {g : Perm (Fin N)} (hgH : g ∈ H)
    (hgS : restrictBlockHom hm H hpres ⟨g, hgH⟩ ∈ fixingSubgroup (Perm (Fin m)) S) : g ∈ K := by
  classical
  let π := restrictBlockHom hm H hpres
  let K' : Subgroup H := Subgroup.comap H.subtype K
  rw [fixingSubgroup_perm_eq_closure_swap] at hgS
  have hsub : Subgroup.closure {σ : Perm (Fin m) |
      ∃ a b : Fin m, a ∉ S ∧ b ∉ S ∧ σ = Equiv.swap a b} ≤ K'.map π := by
    rw [Subgroup.closure_le]
    rintro σ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨g', hg'K, hg'eq⟩ := hswap a b ha hb
    exact ⟨g', hg'K, hg'eq⟩
  obtain ⟨g', hg'K, hg'eq⟩ := hsub hgS
  rwa [← hinj hg'eq.symm] at hg'K

private lemma le_lcmUpTo_mul_of_dvd {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) : p ^ k ≤ lcmUpTo n * p := by
  rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]; exact Nat.le_mul_of_pos_left _ hM

private lemma ctPrefixPk_pres {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) :
    ∀ g ∈ ctPrefixPk n p k hk hdvd hM, ∀ r : Fin (p ^ k),
      (g ⟨r.1, lt_of_lt_of_le r.isLt (le_lcmUpTo_mul_of_dvd hk hdvd hM)⟩).1 < p ^ k :=
  fun _ hg r ↦ (ctPrefixPk_sync_apply hg ⟨0, hM⟩ r).2

private lemma ctPrefixPk_sync_inj {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) :
    ∀ g ∈ ctPrefixPk n p k hk hdvd hM,
      (∀ r : Fin (p ^ k),
        (g ⟨r.1, lt_of_lt_of_le r.isLt (le_lcmUpTo_mul_of_dvd hk hdvd hM)⟩).1 = r.1) →
      g = 1 := by
  intro g hg hfix
  ext x
  have hpk0 : 0 < p ^ k := pow_pos (Nat.pos_of_mul_pos_left x.pos) k
  let j : Fin (lcmUpTo n / p ^ (k - 1)) := ⟨x.1 / p ^ k, (mem_pkBlock_div hk hdvd x).1⟩
  let r : Fin (p ^ k) := ⟨x.1 % p ^ k, Nat.mod_lt x.1 hpk0⟩
  have hx_eq : x = ⟨j.1 * p ^ k + r.1, by
      have := j.isLt; have := r.isLt; rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]; nlinarith⟩ :=
    Fin.ext (Nat.div_add_mod' x.1 (p ^ k)).symm
  conv_lhs => rw [hx_eq]
  rw [(ctPrefixPk_sync_apply hg j r).1, hfix r]
  exact Nat.div_add_mod' x.1 (p ^ k)

private lemma restrictPkHom_omegaPk {n p k : ℕ} (hk : 1 ≤ k) (hdvd : p ^ (k - 1) ∣ lcmUpTo n)
    (hM : 0 < lcmUpTo n / p ^ (k - 1)) (r₁ r₂ : Fin (p ^ k)) :
    restrictBlockHom (le_lcmUpTo_mul_of_dvd hk hdvd hM) (ctPrefixPk n p k hk hdvd hM)
        (ctPrefixPk_pres hk hdvd hM)
        ⟨omegaPk n p k hk hdvd r₁ r₂, omegaPk_mem_ctPrefixPk hk hdvd hM r₁ r₂⟩ =
      Equiv.swap r₁ r₂ := by
  ext r
  have hle := le_lcmUpTo_mul_of_dvd hk hdvd hM
  change (omegaPk n p k hk hdvd r₁ r₂ ⟨r.1, lt_of_lt_of_le r.isLt hle⟩).1 = (Equiv.swap r₁ r₂ r).1
  by_cases h₁ : r = r₁
  · subst h₁; simpa [Equiv.swap_apply_left] using congrArg Fin.val
      (omegaPk_apply_left n p k hk hdvd r r₂ ⟨0, hM⟩ (by simpa using lt_of_lt_of_le r.isLt hle))
  · by_cases h₂ : r = r₂
    · subst h₂; simpa [Equiv.swap_apply_right] using congrArg Fin.val
        (omegaPk_apply_right n p k hk hdvd r₁ r ⟨0, hM⟩ (by simpa using lt_of_lt_of_le r.isLt hle))
    · have hm : ∀ t : Fin (p ^ k), r ≠ t →
          (⟨r.1, lt_of_lt_of_le r.isLt hle⟩ : Fin (lcmUpTo n * p)).1 % p ^ k ≠ t.1 :=
        fun t ht h ↦ ht (Fin.ext (by rwa [Nat.mod_eq_of_lt r.isLt] at h))
      rw [omegaPk_apply_of_mod_ne (hm r₁ h₁) (hm r₂ h₂), Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- `pkTwoStab` is generated by all synchronous swaps `omegaPk n p k hk hdvd r₁ r₂` with
`r₁.1 ≠ 2` and `r₂.1 ≠ 2` whenever `2 < p ^ k`. -/
theorem pkTwoStab_eq_closure_omegaPk (n p k : ℕ) (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1))
    (hpk : 2 < p ^ k) :
    pkTwoStab n p k hk hdvd hM (two_lt_lcmUpTo_mul_of_lt hk hdvd hM hpk) =
      Subgroup.closure {g : Perm (Fin (lcmUpTo n * p)) |
        ∃ r₁ r₂ : Fin (p ^ k), r₁.1 ≠ 2 ∧ r₂.1 ≠ 2 ∧ g = omegaPk n p k hk hdvd r₁ r₂} := by
  have h2 := two_lt_lcmUpTo_mul_of_lt hk hdvd hM hpk
  apply le_antisymm
  · intro g hg
    obtain ⟨hgct, hg2⟩ := mem_pkTwoStab_iff.mp hg
    refine mem_closure_of_restrictBlockHom
      (restrictBlockHom_injective (ctPrefixPk_sync_inj hk hdvd hM))
      (S := ({⟨2, hpk⟩} : Set (Fin (p ^ k))))
      (K := Subgroup.closure {g : Perm (Fin (lcmUpTo n * p)) |
        ∃ r₁ r₂ : Fin (p ^ k), r₁.1 ≠ 2 ∧ r₂.1 ≠ 2 ∧ g = omegaPk n p k hk hdvd r₁ r₂})
      (fun a b ha hb ↦
        ⟨⟨omegaPk n p k hk hdvd a b, omegaPk_mem_ctPrefixPk hk hdvd hM a b⟩,
          Subgroup.subset_closure ⟨a, b, fun h ↦ ha (Fin.ext h), fun h ↦ hb (Fin.ext h), rfl⟩,
          restrictPkHom_omegaPk hk hdvd hM a b⟩)
      hgct ?_
    rw [mem_fixingSubgroup_iff]; rintro r rfl
    apply Fin.ext; dsimp only [restrictBlockHom]; exact congrArg Fin.val hg2
  · rw [Subgroup.closure_le]
    rintro _ ⟨r₁, r₂, hr₁, hr₂, rfl⟩
    exact omegaPk_mem_pkTwoStab hk hdvd hM hpk h2 hr₁ hr₂

/-- Every element of `pkTwoStab` stabilizes each punctured `p ^ k`-block `pkBlockMinusTwo`. -/
theorem pkTwoStab_mem_pkBlockMinusTwo_iff {n p k : ℕ} {hk : 1 ≤ k}
    {hdvd : p ^ (k - 1) ∣ lcmUpTo n} {hM : 0 < lcmUpTo n / p ^ (k - 1)}
    {h2 : 2 < lcmUpTo n * p} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ pkTwoStab n p k hk hdvd hM h2) (j : ℕ) (x : Fin (lcmUpTo n * p)) :
    g x ∈ pkBlockMinusTwo n p k j ↔ x ∈ pkBlockMinusTwo n p k j := by
  suffices hfwd : ∀ (h : Perm (Fin (lcmUpTo n * p))),
      h ∈ pkTwoStab n p k hk hdvd hM h2 →
      ∀ y ∈ pkBlockMinusTwo n p k j, h y ∈ pkBlockMinusTwo n p k j from
    ⟨fun hgx ↦ by simpa using hfwd g⁻¹ ((pkTwoStab n p k hk hdvd hM h2).inv_mem hg) (g x) hgx,
      hfwd g hg x⟩
  intro h hh y hy
  obtain ⟨hhct, hh2⟩ := mem_pkTwoStab_iff.mp hh
  obtain ⟨hyblk, hyne⟩ := mem_pkBlockMinusTwo_iff.mp hy
  refine mem_pkBlockMinusTwo_iff.mpr ⟨(ctPrefixPk_mem_pkBlock_iff hhct j y).mpr hyblk, ?_⟩
  by_cases hpk : 2 < p ^ k
  · have hjM : j < lcmUpTo n / p ^ (k - 1) :=
      mem_pkBlock_iff_div.mp hyblk ▸ (mem_pkBlock_div hk hdvd y).1
    have hjlt : j * p ^ k + 2 < lcmUpTo n * p := by
      have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
      have : (j + 1) * p ^ k ≤ (lcmUpTo n / p ^ (k - 1)) * p ^ k := Nat.mul_le_mul_right _ hjM
      rw [Nat.succ_mul] at this; omega
    have hsync := (ctPrefixPk_sync_apply hhct ⟨j, hjM⟩ ⟨2, hpk⟩).1
    have h2eq : (⟨2, lt_of_lt_of_le hpk (le_lcmUpTo_mul_of_dvd hk hdvd hM)⟩ :
        Fin (lcmUpTo n * p)) = ⟨2, h2⟩ := Fin.ext rfl
    intro heq; apply hyne
    have heq1 : h y = ⟨j * p ^ k + 2, hjlt⟩ := Fin.ext heq
    have heq2 : h ⟨j * p ^ k + 2, hjlt⟩ = ⟨j * p ^ k + 2, hjlt⟩ :=
      Fin.ext (by rw [hsync, h2eq, hh2])
    exact congrArg Fin.val (h.injective (heq1.trans heq2.symm))
  · have hlt := (mem_pkBlock_iff.mp ((ctPrefixPk_mem_pkBlock_iff hhct j y).mpr hyblk)).2
    have : (j + 1) * p ^ k ≤ j * p ^ k + 2 := by rw [Nat.succ_mul]; omega
    omega

/-- Under `2 < p ^ k`, `pkTwoStab` acts transitively on each punctured block `pkBlockMinusTwo`. -/
theorem pkTwoStab_block_transitive {n p k j : ℕ} (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1)) (hpk : 2 < p ^ k)
    (h2 : 2 < lcmUpTo n * p) {x y : Fin (lcmUpTo n * p)}
    (hx : x ∈ pkBlockMinusTwo n p k j) (hy : y ∈ pkBlockMinusTwo n p k j) :
    ∃ g ∈ pkTwoStab n p k hk hdvd hM h2, g x = y := by
  obtain ⟨hxpk, hxmod⟩ := mem_pkBlockMinusTwo_iff_mod.mp hx
  obtain ⟨hypk, hymod⟩ := mem_pkBlockMinusTwo_iff_mod.mp hy
  have hpk0 : 0 < p ^ k := pow_pos (Nat.pos_of_mul_pos_left x.pos) k
  have hxdiv : x.1 / p ^ k = j := mem_pkBlock_iff_div.mp hxpk
  have hydiv : y.1 / p ^ k = j := mem_pkBlock_iff_div.mp hypk
  have hjM : j < lcmUpTo n / p ^ (k - 1) := hxdiv ▸ (mem_pkBlock_div hk hdvd x).1
  let r₁ : Fin (p ^ k) := ⟨x.1 % p ^ k, Nat.mod_lt x.1 hpk0⟩
  let r₂ : Fin (p ^ k) := ⟨y.1 % p ^ k, Nat.mod_lt y.1 hpk0⟩
  refine ⟨omegaPk n p k hk hdvd r₁ r₂, omegaPk_mem_pkTwoStab hk hdvd hM hpk h2 hxmod hymod, ?_⟩
  have hEq := lcmUpTo_mul_prime_eq_of_dvd hk hdvd
  have hx_eq : x = ⟨j * p ^ k + r₁.1, by have := r₁.isLt; rw [← hEq]; nlinarith⟩ :=
    Fin.ext (by
      change x.1 = j * p ^ k + x.1 % p ^ k; rw [← hxdiv]; exact (Nat.div_add_mod' _ _).symm)
  have hy_eq : y = ⟨j * p ^ k + r₂.1, by have := r₂.isLt; rw [← hEq]; nlinarith⟩ :=
    Fin.ext (by
      change y.1 = j * p ^ k + y.1 % p ^ k; rw [← hydiv]; exact (Nat.div_add_mod' _ _).symm)
  conv_lhs => rw [hx_eq]
  exact (omegaPk_apply_left n p k hk hdvd r₁ r₂ ⟨j, hjM⟩ _).trans
    (Fin.ext (congrArg Fin.val hy_eq.symm))

/-- Under `2 < p ^ k`, `pkTwoStab` fixes every element of `evenShiftSet n p k` and hence fixes
any subset `Δ ⊆ evenShiftSet n p k` pointwise. -/
theorem pkTwoStab_le_fixingSubgroup {n p k : ℕ} (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1)) (hpk : 2 < p ^ k)
    (h2 : 2 < lcmUpTo n * p) {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k) :
    pkTwoStab n p k hk hdvd hM h2 ≤ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ := by
  intro g hg
  obtain ⟨hgct, hg2⟩ := mem_pkTwoStab_iff.mp hg
  rw [mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨a, ha, hxeq⟩ := mem_evenShiftSet_iff.mp (hΔ hx)
  have hsync := (ctPrefixPk_sync_apply hgct ⟨a, ha.1⟩ ⟨2, hpk⟩).1
  have h2eq : (⟨2, lt_of_lt_of_le hpk (le_lcmUpTo_mul_of_dvd hk hdvd hM)⟩ :
      Fin (lcmUpTo n * p)) = ⟨2, h2⟩ := Fin.ext rfl
  have hx_eq : x = ⟨a * p ^ k + 2, by
      have := ha.1; rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]; nlinarith⟩ :=
    Fin.ext (hxeq.trans (Nat.add_comm 2 (a * p ^ k)))
  apply Fin.ext; change (g x).1 = x.1; rw [hx_eq, hsync, h2eq, hg2]

/-- For any **nonempty** subset `Δ ⊆ evenShiftSet n p k` (assuming `2 < p ^ k`), the point
stabilizer of `Δ` inside `ctPrefixPk` equals `pkTwoStab`. -/
theorem ctPrefixPk_fixing_evenShiftSet_eq_pkTwoStab {n p k : ℕ} (hk : 1 ≤ k)
    (hdvd : p ^ (k - 1) ∣ lcmUpTo n) (hM : 0 < lcmUpTo n / p ^ (k - 1)) (hpk : 2 < p ^ k)
    (h2 : 2 < lcmUpTo n * p) {Δ : Set (Fin (lcmUpTo n * p))} (hΔne : Δ.Nonempty)
    (hΔ : Δ ⊆ evenShiftSet n p k) :
    ctPrefixPk n p k hk hdvd hM ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ =
      pkTwoStab n p k hk hdvd hM h2 := by
  apply le_antisymm
  · intro g hg
    rw [Subgroup.mem_inf, mem_fixingSubgroup_iff] at hg
    refine mem_pkTwoStab_iff.mpr ⟨hg.1, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hΔne
    obtain ⟨a, ha, hxeq⟩ := mem_evenShiftSet_iff.mp (hΔ hx₀)
    have hlt : a * p ^ k + 2 < lcmUpTo n * p := by
      have := ha.1; rw [← lcmUpTo_mul_prime_eq_of_dvd hk hdvd]; nlinarith
    have hx_eq : x₀ = ⟨a * p ^ k + 2, hlt⟩ := Fin.ext (hxeq.trans (Nat.add_comm 2 (a * p ^ k)))
    have hsync := (ctPrefixPk_sync_apply hg.1 ⟨a, ha.1⟩ ⟨2, hpk⟩).1
    dsimp only at hsync
    have h2eq : (⟨2, lt_of_lt_of_le hpk (le_lcmUpTo_mul_of_dvd hk hdvd hM)⟩ :
        Fin (lcmUpTo n * p)) = ⟨2, h2⟩ := Fin.ext rfl
    have hgx₀ : (g ⟨a * p ^ k + 2, hlt⟩).1 = a * p ^ k + 2 := by
      have h1 := congrArg Fin.val (hg.2 x₀ hx₀); change (g x₀).1 = x₀.1 at h1; rwa [hx_eq] at h1
    have hsync' : (g ⟨a * p ^ k + 2, hlt⟩).1 = a * p ^ k + (g ⟨2, h2⟩).1 := by
      simpa only [h2eq] using hsync
    exact Fin.ext (by change (g ⟨2, h2⟩).1 = 2; linarith [hgx₀, hsync'])
  · exact le_inf (pkTwoStab_le_ctPrefixPk n p k hk hdvd hM h2)
      (pkTwoStab_le_fixingSubgroup hk hdvd hM hpk h2 hΔ)

/-- No point of `evenShiftSet n p k` is a left single bridge pier when `3 < n` and
`n + 1 = p ^ k`. -/
theorem evenShiftSet_not_leftSingleBridgePier {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    {x : Fin (lcmUpTo n * p)} (hx : x ∈ evenShiftSet n p k) :
    ¬ IsLeftSingleBridgePier n p k x := by
  intro hpier
  obtain ⟨i, _, _, _, _, hxi⟩ := (isLeftSingleBridgePier_iff hn hnp x).mp hpier
  obtain ⟨m, hm⟩ := (even_lcmUpTo_of_three_lt hn).mul_left (i + 1)
  have hpos : 0 < (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) (lcmUpTo_pos n)
  exact (Nat.not_odd_iff_even.mpr (even_of_mem_evenShiftSet hx)) ⟨m - 1, by omega⟩

/-- No point of `evenShiftSet n p k` is a right single bridge pier when `3 < n` and
`n + 1 = p ^ k`. -/
theorem evenShiftSet_not_rightSingleBridgePier {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    {x : Fin (lcmUpTo n * p)} (hx : x ∈ evenShiftSet n p k) :
    ¬ IsRightSingleBridgePier n p k x := by
  intro hpier
  obtain ⟨_, j, _, _, hxj, _⟩ := (isRightSingleBridgePier_iff hn hnp x).mp hpier
  have hpk4 : 4 < p ^ k := four_lt_pow hn hnp
  have hmod_x : x.1 % p ^ k = 2 := mod_pow_of_mem_evenShiftSet (by omega) hx
  have hdecom : x.1 = (p ^ k - 1) + j * p ^ k := by rw [hxj, Nat.succ_mul]; omega
  rw [hdecom, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod_x
  omega

/-- Distinct points of `evenShiftSet n p k` are incongruent modulo `lcmUpTo n`. -/
theorem evenShiftSet_mod_lcmUpTo_inj {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    Set.InjOn (fun x : Fin (lcmUpTo n * p) ↦ x.1 % lcmUpTo n) (evenShiftSet n p k) := by
  intro x hx y hy hmod
  obtain ⟨a, ha, hxeq⟩ := mem_evenShiftSet_iff.mp hx
  obtain ⟨b, hb, hyeq⟩ := mem_evenShiftSet_iff.mp hy
  have hdvd_diff : ∀ {u v : ℕ}, u ≤ v → u < lcmUpTo n / p ^ (k - 1) →
      v < lcmUpTo n / p ^ (k - 1) → (2 + u * p ^ k) % lcmUpTo n = (2 + v * p ^ k) % lcmUpTo n →
      u = v := fun {u v} huv hu hv hmeq ↦ by
    have hle : 2 + u * p ^ k ≤ 2 + v * p ^ k := Nat.add_le_add_left (Nat.mul_le_mul_right _ huv) 2
    have hdvd : lcmUpTo n ∣ (v - u) * p ^ k := by
      have heq : 2 + v * p ^ k - (2 + u * p ^ k) = (v - u) * p ^ k := by
        rw [Nat.sub_mul]; have hmul := Nat.mul_le_mul_right (p ^ k) huv; omega
      exact heq ▸ (Nat.modEq_iff_dvd' hle).mp hmeq
    have hN := (lcmUpTo_eq_div_mul_pow_pred hp hk hnp).symm
    have hpow : p ^ k = p ^ (k - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hdvd' : (lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) ∣ ((v - u) * p) * p ^ (k - 1) := by
      convert hdvd using 1
      · exact hN.symm
      · rw [hpow]; ring
    have hdvd_sub := (coprime_prime_M hp hk hnp hndvd).symm.dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdvd')
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) hdvd_sub
    omega
  rcases le_total a b with hab | hba
  · exact Fin.ext (by rw [hxeq, hyeq, hdvd_diff hab ha.1 hb.1 (by rw [← hxeq, ← hyeq]; exact hmod)])
  · exact Fin.ext (by rw [hxeq, hyeq, hdvd_diff hba hb.1 ha.1
      (by rw [← hxeq, ← hyeq]; exact hmod.symm)])

private lemma ctPrefixN_pres {n p : ℕ} (hp : 0 < p) :
    ∀ g ∈ ctPrefixN n p hp, ∀ s : Fin (lcmUpTo n),
      (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 < lcmUpTo n :=
  fun _ hg s ↦ (ctPrefixN_sync_apply hg ⟨0, hp⟩ s).2

private lemma ctPrefixN_sync_inj {n p : ℕ} (hp : 0 < p) :
    ∀ g ∈ ctPrefixN n p hp,
      (∀ s : Fin (lcmUpTo n),
        (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 = s.1) →
      g = 1 := by
  intro g hg hfix
  ext x
  let i : Fin p := ⟨x.1 / lcmUpTo n, (mem_nBlock_div x).1⟩
  let s : Fin (lcmUpTo n) := ⟨x.1 % lcmUpTo n, Nat.mod_lt x.1 (lcmUpTo_pos n)⟩
  have hx_eq : x = ⟨i.1 * lcmUpTo n + s.1, by have := i.isLt; have := s.isLt; nlinarith⟩ :=
    Fin.ext (Nat.div_add_mod' x.1 (lcmUpTo n)).symm
  conv_lhs => rw [hx_eq]
  rw [(ctPrefixN_sync_apply hg i s).1, hfix s]
  exact Nat.div_add_mod' x.1 (lcmUpTo n)

private lemma restrictNHom_omegaN {n p : ℕ} (hp : 0 < p) (s₁ s₂ : Fin (lcmUpTo n)) :
    restrictBlockHom (Nat.le_mul_of_pos_right (lcmUpTo n) hp) (ctPrefixN n p hp)
        (ctPrefixN_pres hp) ⟨omegaN n p s₁ s₂, omegaN_mem_ctPrefixN hp s₁ s₂⟩ =
      Equiv.swap s₁ s₂ := by
  ext s
  have hle := Nat.le_mul_of_pos_right (lcmUpTo n) hp
  change (omegaN n p s₁ s₂ ⟨s.1, lt_of_lt_of_le s.isLt hle⟩).1 = (Equiv.swap s₁ s₂ s).1
  by_cases h₁ : s = s₁
  · subst h₁; simpa [Equiv.swap_apply_left] using congrArg Fin.val
      (omegaN_apply_left n p s s₂ ⟨0, hp⟩ (by simpa using lt_of_lt_of_le s.isLt hle))
  · by_cases h₂ : s = s₂
    · subst h₂; simpa [Equiv.swap_apply_right] using congrArg Fin.val
        (omegaN_apply_right n p s₁ s ⟨0, hp⟩ (by simpa using lt_of_lt_of_le s.isLt hle))
    · have hm : ∀ t : Fin (lcmUpTo n), s ≠ t →
          (⟨s.1, lt_of_lt_of_le s.isLt hle⟩ : Fin (lcmUpTo n * p)).1 % lcmUpTo n ≠ t.1 :=
        fun t ht h ↦ ht (Fin.ext (by rwa [Nat.mod_eq_of_lt s.isLt] at h))
      rw [omegaN_apply_of_mod_ne (hm s₁ h₁) (hm s₂ h₂), Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- An element `g ∈ ctPrefixN n p hp` fixes `Δ` pointwise if and only if it fixes every element
of `deltaModN n p Δ` inside the initial `lcmUpTo n`-block. -/
theorem ctPrefixN_fixing_iff_mod {n p : ℕ} (hp : 0 < p) (Δ : Set (Fin (lcmUpTo n * p)))
    (g : Perm (Fin (lcmUpTo n * p))) :
    g ∈ ctPrefixN n p hp ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ ↔
      g ∈ ctPrefixN n p hp ∧
        ∀ s ∈ deltaModN n p Δ,
          (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 = s.1 := by
  rw [Subgroup.mem_inf, mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨hg, hfix⟩
    refine ⟨hg, fun s hs ↦ ?_⟩
    obtain ⟨a, ha, hseq⟩ := mem_deltaModN_iff.mp hs
    have hi := (mem_nBlock_div a).1
    have hlt : (a.1 / lcmUpTo n) * lcmUpTo n + s.1 < lcmUpTo n * p := by have := s.isLt; nlinarith
    have ha_eq : a = ⟨(a.1 / lcmUpTo n) * lcmUpTo n + s.1, hlt⟩ := Fin.ext (by
      change a.1 = (a.1 / lcmUpTo n) * lcmUpTo n + s.1
      rw [hseq]; exact (Nat.div_add_mod' a.1 (lcmUpTo n)).symm)
    have hsync : (g ⟨(a.1 / lcmUpTo n) * lcmUpTo n + s.1, hlt⟩).1 =
        (a.1 / lcmUpTo n) * lcmUpTo n +
          (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 :=
      (ctPrefixN_sync_apply hg ⟨a.1 / lcmUpTo n, hi⟩ s).1
    have hga : (g ⟨(a.1 / lcmUpTo n) * lcmUpTo n + s.1, hlt⟩).1 =
        (a.1 / lcmUpTo n) * lcmUpTo n + s.1 := by
      have h1 := congrArg Fin.val (hfix a ha); change (g a).1 = a.1 at h1; rwa [ha_eq] at h1
    omega
  · rintro ⟨hg, hmod⟩
    refine ⟨hg, fun a ha ↦ ?_⟩
    let s : Fin (lcmUpTo n) := ⟨a.1 % lcmUpTo n, Nat.mod_lt a.1 (lcmUpTo_pos n)⟩
    have hi := (mem_nBlock_div a).1
    have hlt : (a.1 / lcmUpTo n) * lcmUpTo n + s.1 < lcmUpTo n * p := by have := s.isLt; nlinarith
    have ha_eq : a = ⟨(a.1 / lcmUpTo n) * lcmUpTo n + s.1, hlt⟩ :=
      Fin.ext (Nat.div_add_mod' a.1 (lcmUpTo n)).symm
    have hsync : (g ⟨(a.1 / lcmUpTo n) * lcmUpTo n + s.1, hlt⟩).1 =
        (a.1 / lcmUpTo n) * lcmUpTo n +
          (g ⟨s.1, lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_right _ hp)⟩).1 :=
      (ctPrefixN_sync_apply hg ⟨a.1 / lcmUpTo n, hi⟩ s).1
    change g a = a; apply Fin.ext; conv_lhs => rw [ha_eq]
    rw [hsync, hmod s ⟨a, ha, rfl⟩]; exact Nat.div_add_mod' a.1 (lcmUpTo n)

/-- `ctPrefixN n p hp ⊓ fixingSubgroup _ Δ` is generated by all synchronous swaps
`omegaN n p s₁ s₂` with `s₁, s₂ ∉ deltaModN n p Δ`. -/
theorem ctPrefixN_fixing_eq_closure_omegaN (n p : ℕ) (hp : 0 < p)
    (Δ : Set (Fin (lcmUpTo n * p))) :
    ctPrefixN n p hp ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ =
      Subgroup.closure {g : Perm (Fin (lcmUpTo n * p)) |
        ∃ s₁ s₂ : Fin (lcmUpTo n),
          s₁ ∉ deltaModN n p Δ ∧ s₂ ∉ deltaModN n p Δ ∧ g = omegaN n p s₁ s₂} := by
  apply le_antisymm
  · intro g hg
    obtain ⟨hgct, hmod⟩ := (ctPrefixN_fixing_iff_mod hp Δ g).mp hg
    refine mem_closure_of_restrictBlockHom
      (restrictBlockHom_injective (ctPrefixN_sync_inj hp))
      (K := Subgroup.closure {g : Perm (Fin (lcmUpTo n * p)) |
        ∃ s₁ s₂ : Fin (lcmUpTo n),
          s₁ ∉ deltaModN n p Δ ∧ s₂ ∉ deltaModN n p Δ ∧ g = omegaN n p s₁ s₂})
      (fun a b ha hb ↦
        ⟨⟨omegaN n p a b, omegaN_mem_ctPrefixN hp a b⟩,
          Subgroup.subset_closure ⟨a, b, ha, hb, rfl⟩, restrictNHom_omegaN hp a b⟩)
      hgct ?_
    rw [mem_fixingSubgroup_iff]; exact fun s hs ↦ Fin.ext (hmod s hs)
  · rw [Subgroup.closure_le]
    rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    refine (ctPrefixN_fixing_iff_mod hp Δ _).mpr ⟨omegaN_mem_ctPrefixN hp s₁ s₂, fun s hs ↦ ?_⟩
    have hle := Nat.le_mul_of_pos_right (lcmUpTo n) hp
    have hne : ∀ t : Fin (lcmUpTo n), t ∉ deltaModN n p Δ →
        (⟨s.1, lt_of_lt_of_le s.isLt hle⟩ : Fin (lcmUpTo n * p)).1 % lcmUpTo n ≠ t.1 := by
      intro t ht h; rw [Nat.mod_eq_of_lt s.isLt] at h; exact ht (Fin.ext h ▸ hs)
    rw [omegaN_apply_of_mod_ne (hne s₁ hs₁) (hne s₂ hs₂)]

/-- Every element of `ctPrefixN n p hp ⊓ fixingSubgroup _ Δ` stabilizes each punctured block
`nBlockMinusDelta n p Δ j`. -/
theorem ctPrefixN_fixing_mem_nBlockMinusDelta_iff {n p : ℕ} {hp : 0 < p}
    {Δ : Set (Fin (lcmUpTo n * p))} {g : Perm (Fin (lcmUpTo n * p))}
    (hg : g ∈ ctPrefixN n p hp ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ)
    (j : ℕ) (x : Fin (lcmUpTo n * p)) :
    g x ∈ nBlockMinusDelta n p Δ j ↔ x ∈ nBlockMinusDelta n p Δ j := by
  suffices hfwd : ∀ (h : Perm (Fin (lcmUpTo n * p))),
      h ∈ ctPrefixN n p hp ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ →
      ∀ y ∈ nBlockMinusDelta n p Δ j, h y ∈ nBlockMinusDelta n p Δ j from
    ⟨fun hgx ↦ by
        have h1 := hfwd g⁻¹ ((ctPrefixN n p hp ⊓ fixingSubgroup _ Δ).inv_mem hg) (g x) hgx
        simpa [Perm.inv_def] using h1, hfwd g hg x⟩
  intro h hh y hy
  obtain ⟨hhct, hmod⟩ := (ctPrefixN_fixing_iff_mod hp Δ h).mp hh
  obtain ⟨hyblk, hymod⟩ := mem_nBlockMinusDelta_iff.mp hy
  refine mem_nBlockMinusDelta_iff.mpr ⟨(ctPrefixN_mem_nBlock_iff hhct j y).mpr hyblk, ?_⟩
  intro a ha heq
  have hle := Nat.le_mul_of_pos_right (lcmUpTo n) hp
  let s : Fin (lcmUpTo n) := ⟨a.1 % lcmUpTo n, Nat.mod_lt a.1 (lcmUpTo_pos n)⟩
  let sy : Fin (lcmUpTo n) := ⟨y.1 % lcmUpTo n, Nat.mod_lt y.1 (lcmUpTo_pos n)⟩
  have hhs : (h ⟨s.1, lt_of_lt_of_le s.isLt hle⟩).1 = s.1 := hmod s ⟨a, ha, rfl⟩
  have hy_eq : y = ⟨(y.1 / lcmUpTo n) * lcmUpTo n + sy.1, by
      have := (mem_nBlock_div y).1; have := sy.isLt; nlinarith⟩ :=
    Fin.ext (Nat.div_add_mod' y.1 (lcmUpTo n)).symm
  have hsync := ctPrefixN_sync_apply hhct ⟨y.1 / lcmUpTo n, (mem_nBlock_div y).1⟩ sy
  have hhy_val : (h y).1 = (y.1 / lcmUpTo n) * lcmUpTo n +
      (h ⟨sy.1, lt_of_lt_of_le sy.isLt hle⟩).1 := by conv_lhs => rw [hy_eq]; exact hsync.1
  have hmod_hy : (h y).1 % lcmUpTo n = (h ⟨sy.1, lt_of_lt_of_le sy.isLt hle⟩).1 := by
    rw [hhy_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsync.2]
  have hval : (h ⟨sy.1, lt_of_lt_of_le sy.isLt hle⟩).1 =
      (h ⟨s.1, lt_of_lt_of_le s.isLt hle⟩).1 := by
    rw [← hmod_hy, heq, hhs]
  exact hymod a ha (congrArg Fin.val (h.injective (Fin.ext hval)))

/-- `ctPrefixN n p hp ⊓ fixingSubgroup _ Δ` acts transitively on each punctured block
`nBlockMinusDelta n p Δ j`. -/
theorem ctPrefixN_fixing_delta_block_transitive {n p j : ℕ} (hp : 0 < p)
    (Δ : Set (Fin (lcmUpTo n * p))) {x y : Fin (lcmUpTo n * p)}
    (hx : x ∈ nBlockMinusDelta n p Δ j) (hy : y ∈ nBlockMinusDelta n p Δ j) :
    ∃ g ∈ ctPrefixN n p hp ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ, g x = y := by
  obtain ⟨hxblk, hxmod⟩ := mem_nBlockMinusDelta_iff.mp hx
  obtain ⟨hyblk, hymod⟩ := mem_nBlockMinusDelta_iff.mp hy
  have hxdiv : x.1 / lcmUpTo n = j := mem_nBlock_iff_div.mp hxblk
  have hydiv : y.1 / lcmUpTo n = j := mem_nBlock_iff_div.mp hyblk
  have hjp : j < p := hxdiv ▸ (mem_nBlock_div x).1
  let s₁ : Fin (lcmUpTo n) := ⟨x.1 % lcmUpTo n, Nat.mod_lt x.1 (lcmUpTo_pos n)⟩
  let s₂ : Fin (lcmUpTo n) := ⟨y.1 % lcmUpTo n, Nat.mod_lt y.1 (lcmUpTo_pos n)⟩
  refine ⟨omegaN n p s₁ s₂, Subgroup.mem_inf.mpr ⟨omegaN_mem_ctPrefixN hp s₁ s₂, ?_⟩, ?_⟩
  · rw [mem_fixingSubgroup_iff]
    exact fun a ha ↦ omegaN_apply_of_mod_ne (Ne.symm (hxmod a ha)) (Ne.symm (hymod a ha))
  · have hx_eq : x = ⟨j * lcmUpTo n + s₁.1, by have := s₁.isLt; nlinarith⟩ :=
      Fin.ext (by
        change x.1 = j * lcmUpTo n + x.1 % lcmUpTo n; rw [← hxdiv]
        exact (Nat.div_add_mod' _ _).symm)
    have hy_eq : y = ⟨j * lcmUpTo n + s₂.1, by have := s₂.isLt; nlinarith⟩ :=
      Fin.ext (by
        change y.1 = j * lcmUpTo n + y.1 % lcmUpTo n; rw [← hydiv]
        exact (Nat.div_add_mod' _ _).symm)
    conv_lhs => rw [hx_eq]
    exact (omegaN_apply_left n p s₁ s₂ ⟨j, hjp⟩ _).trans (Fin.ext (congrArg Fin.val hy_eq.symm))

/-! ### 3. Pier uniqueness and modular exclusion (Proposition 3.1) -/

/-- Every right single bridge pier is a multiple of `lcmUpTo n` (has residue `0` modulo
`lcmUpTo n`). -/
theorem isRightSingleBridgePier_mod_lcmUpTo_eq_zero {n p k : ℕ} (hn : 3 < n)
    (hnp : n + 1 = p ^ k) {r : Fin (lcmUpTo n * p)} (hr : IsRightSingleBridgePier n p k r) :
    r.1 % lcmUpTo n = 0 := by
  obtain ⟨i, _, _, _, _, hri⟩ := (isRightSingleBridgePier_iff hn hnp r).mp hr
  rw [hri]; exact Nat.mul_mod_left (i + 1) (lcmUpTo n)

/-- No `a ∈ evenIndexSet n p k` and `b : ℕ` with `2 + a * p ^ k + b * lcmUpTo n < lcmUpTo n * p`
make `2 + a * p ^ k + b * lcmUpTo n` a left single bridge pier. -/
theorem prop_pan2_77_left {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    {a b : ℕ} (ha : a ∈ evenIndexSet n p k)
    (hlt : 2 + a * p ^ k + b * lcmUpTo n < lcmUpTo n * p) :
    ¬ IsLeftSingleBridgePier n p k ⟨2 + a * p ^ k + b * lcmUpTo n, hlt⟩ := by
  intro hpier
  obtain ⟨i, _, _, _, _, hEq⟩ := (isLeftSingleBridgePier_iff hn hnp _).mp hpier
  obtain ⟨ma, hma⟩ := ha.2.mul_right (p ^ k)
  obtain ⟨mb, hmb⟩ := (even_lcmUpTo_of_three_lt hn).mul_left b
  obtain ⟨mi, hmi⟩ := (even_lcmUpTo_of_three_lt hn).mul_left (i + 1)
  have hpos : 0 < (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) (lcmUpTo_pos n)
  change 2 + a * p ^ k + b * lcmUpTo n = (i + 1) * lcmUpTo n - 1 at hEq
  omega

/-- Modular uniqueness: at most one `b ∈ evenIndexSet n p k` satisfies `lcmUpTo n ∣ 2 + b * p ^ k`
whenever `p` is prime, `1 ≤ k`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`. -/
theorem prop_pan2_77_mod {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) {b₁ b₂ : ℕ}
    (hb₁ : b₁ ∈ evenIndexSet n p k) (hb₂ : b₂ ∈ evenIndexSet n p k)
    (hd₁ : lcmUpTo n ∣ 2 + b₁ * p ^ k) (hd₂ : lcmUpTo n ∣ 2 + b₂ * p ^ k) :
    b₁ = b₂ := by
  by_cases hpk2 : p ^ k ≤ 2
  · have hp2 : p = 2 := by
      have := (Nat.le_self_pow (by omega) p).trans hpk2; have := hp.two_le; omega
    subst hp2
    have hk1 : k = 1 := by
      by_contra hne
      have := (by decide : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ k))
      omega
    subst hk1
    have h1 := hb₁.1; have h2 := hb₂.1; rw [show n = 1 by omega, lcmUpTo_one] at h1 h2; omega
  · have hEq := lcmUpTo_mul_prime_eq hp hk hnp
    let x₁ : Fin (lcmUpTo n * p) := ⟨2 + b₁ * p ^ k, by have := hb₁.1; rw [← hEq]; nlinarith⟩
    let x₂ : Fin (lcmUpTo n * p) := ⟨2 + b₂ * p ^ k, by have := hb₂.1; rw [← hEq]; nlinarith⟩
    have hval : 2 + b₁ * p ^ k = 2 + b₂ * p ^ k := congrArg Fin.val
      (evenShiftSet_mod_lcmUpTo_inj hp hk hnp hndvd (x₁ := x₁) (x₂ := x₂)
        ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
        ((Nat.mod_eq_zero_of_dvd hd₁).trans (Nat.mod_eq_zero_of_dvd hd₂).symm))
    have hpk0 : 0 < p ^ k := pow_pos hp.pos k
    nlinarith

/-- At most one `b ∈ evenIndexSet n p k` has some `c < p` making `2 + b * p ^ k + c * lcmUpTo n`
a right single bridge pier. -/
theorem prop_pan2_77_right {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ evenIndexSet n p k) (hb₂ : b₂ ∈ evenIndexSet n p k)
    (hr₁ : ∃ c₁ < p, ∃ h₁ : 2 + b₁ * p ^ k + c₁ * lcmUpTo n < lcmUpTo n * p,
      IsRightSingleBridgePier n p k ⟨2 + b₁ * p ^ k + c₁ * lcmUpTo n, h₁⟩)
    (hr₂ : ∃ c₂ < p, ∃ h₂ : 2 + b₂ * p ^ k + c₂ * lcmUpTo n < lcmUpTo n * p,
      IsRightSingleBridgePier n p k ⟨2 + b₂ * p ^ k + c₂ * lcmUpTo n, h₂⟩) :
    b₁ = b₂ := by
  obtain ⟨c₁, _, _, hpier₁⟩ := hr₁
  obtain ⟨c₂, _, _, hpier₂⟩ := hr₂
  exact prop_pan2_77_mod hp hk hnp hndvd hb₁ hb₂
    ((Nat.dvd_add_left (dvd_mul_left (lcmUpTo n) c₁)).mp
      (Nat.dvd_of_mod_eq_zero (isRightSingleBridgePier_mod_lcmUpTo_eq_zero hn hnp hpier₁)))
    ((Nat.dvd_add_left (dvd_mul_left (lcmUpTo n) c₂)).mp
      (Nat.dvd_of_mod_eq_zero (isRightSingleBridgePier_mod_lcmUpTo_eq_zero hn hnp hpier₂)))

/-- At most one point of `evenShiftSet n p k` is congruent modulo `lcmUpTo n` to a right single
bridge pier. -/
theorem evenShiftSet_unique_mod_rightSingleBridgePier {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {x y r₁ r₂ : Fin (lcmUpTo n * p)} (hx : x ∈ evenShiftSet n p k) (hy : y ∈ evenShiftSet n p k)
    (hr₁ : IsRightSingleBridgePier n p k r₁) (hr₂ : IsRightSingleBridgePier n p k r₂)
    (hmodx : x.1 % lcmUpTo n = r₁.1 % lcmUpTo n)
    (hmody : y.1 % lcmUpTo n = r₂.1 % lcmUpTo n) :
    x = y :=
  evenShiftSet_mod_lcmUpTo_inj hp hk hnp hndvd hx hy
    (hmodx.trans ((isRightSingleBridgePier_mod_lcmUpTo_eq_zero hn hnp hr₁).trans
      ((isRightSingleBridgePier_mod_lcmUpTo_eq_zero hn hnp hr₂).symm.trans hmody.symm)))

/-! ### 4. Counterexamples (`n = 12, p = 13, k = 1`) -/

private lemma lcmUpTo_twelve : lcmUpTo 12 = 27720 := by decide

/-- Literal counterexample (`n = 12, p = 13, k = 1, N = 27720, Δ = {194040}`): `Δ` is a subset
of `evenShiftSet 12 13 1` and no nonnegative shift `x.1 + c * lcmUpTo 12` (`c < 13`) is a right
single bridge pier, yet no `pkBlockMinusTwo 12 13 1 j` meets both `nBlockMinusDelta 12 13 Δ 2`
and `nBlockMinusDelta 12 13 Δ 3`. -/
theorem pan2_7_literal_counterexample :
    let Δ : Set (Fin (lcmUpTo 12 * 13)) := {⟨194040, by rw [lcmUpTo_twelve]; omega⟩}
    Δ ⊆ evenShiftSet 12 13 1 ∧
      (∀ x ∈ Δ, ∀ c < 13, ∀ hlt : x.1 + c * lcmUpTo 12 < lcmUpTo 12 * 13,
        ¬ IsRightSingleBridgePier 12 13 1 ⟨x.1 + c * lcmUpTo 12, hlt⟩) ∧
      ¬ ∃ j < lcmUpTo 12 / 13 ^ (1 - 1),
        (pkBlockMinusTwo 12 13 1 j ∩ nBlockMinusDelta 12 13 Δ 2).Nonempty ∧
        (pkBlockMinusTwo 12 13 1 j ∩ nBlockMinusDelta 12 13 Δ 3).Nonempty := by
  intro Δ
  have hN12 : lcmUpTo 12 = 27720 := lcmUpTo_twelve
  have hp13 : Nat.Prime 13 := by decide
  have hndvd : ¬ (12 + 1) ∣ lcmUpTo 12 := by rw [hN12]; decide
  have hnp : (12 : ℕ) + 1 = 13 ^ 1 := by norm_num
  have hr_pier : IsRightSingleBridgePier 12 13 1 ⟨83160, by omega⟩ :=
    (isRightSingleBridgePier_iff (by omega) hnp _).mpr
      ⟨2, 6396, by omega, by rw [hN12]; norm_num, by norm_num,
        by change 83160 = 3 * lcmUpTo 12; rw [hN12]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨14926, ⟨by rw [hN12]; norm_num, ⟨7463, by norm_num⟩⟩, by norm_num⟩
  · intro x hx c _ hlt hpier; rw [Set.mem_singleton_iff] at hx; subst hx
    have hval := congrArg Fin.val (at_most_one_isRightSingleBridgePier (by omega) hp13 le_rfl hnp
      hndvd hpier hr_pier)
    dsimp only at hval; omega
  · rintro ⟨j, _, ⟨x, hxpk, hxn2⟩, ⟨y, hypk, hyn3⟩⟩
    have hxblk := mem_pkBlock_iff.mp (mem_pkBlockMinusTwo_iff.mp hxpk).1
    have hxn := mem_nBlock_iff.mp (mem_nBlockMinusDelta_iff.mp hxn2).1
    have hyblk := mem_pkBlock_iff.mp (mem_pkBlockMinusTwo_iff.mp hypk).1
    obtain ⟨hyn, hymod⟩ := mem_nBlockMinusDelta_iff.mp hyn3
    rw [mem_nBlock_iff] at hyn; rw [pow_one] at hxblk hyblk
    have hy_eq : y.1 = 83160 := by omega
    exact hymod ⟨194040, by omega⟩ rfl (by
      change y.1 % lcmUpTo 12 = 194040 % lcmUpTo 12; rw [hy_eq, hN12])

private lemma pan2_8_counterexample_invariant :
    let Δ : Set (Fin (lcmUpTo 12 * 13)) := {⟨194040, by rw [lcmUpTo_twelve]; omega⟩}
    let HΔ : Subgroup (Perm (Fin (lcmUpTo 12 * 13))) :=
      (ctPrefixN 12 13 (by omega) ⊓ fixingSubgroup _ Δ) ⊔
        pkTwoStab 12 13 1 le_rfl (by rw [lcmUpTo_twelve]; decide)
          (by rw [lcmUpTo_twelve]; omega) (by rw [lcmUpTo_twelve]; omega)
    ∀ h ∈ HΔ, ∀ z : Fin (lcmUpTo 12 * 13), z.1 ≤ 83160 ↔ (h z).1 ≤ 83160 := by
  intro Δ HΔ
  have hN12 : lcmUpTo 12 = 27720 := lcmUpTo_twelve
  have hdvd : 13 ^ (1 - 1) ∣ lcmUpTo 12 := by rw [hN12]; decide
  have hM : 0 < lcmUpTo 12 / 13 ^ (1 - 1) := by rw [hN12]; omega
  have h2 : 2 < lcmUpTo 12 * 13 := by omega
  let S : Subgroup (Perm (Fin (lcmUpTo 12 * 13))) :=
    { carrier := {g | ∀ z : Fin (lcmUpTo 12 * 13), (g z).1 ≤ 83160 ↔ z.1 ≤ 83160}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun {a b} ha hb z ↦ (ha (b z)).trans (hb z)
      inv_mem' := fun {a} ha z ↦ (ha (a⁻¹ z)).symm.trans (by simp) }
  have hle : HΔ ≤ S := by
    refine sup_le ?_ ?_
    · intro g hg
      suffices hfwd : ∀ (g' : Perm (Fin (lcmUpTo 12 * 13))),
          g' ∈ ctPrefixN 12 13 (by omega) ⊓ fixingSubgroup _ Δ →
          ∀ w : Fin (lcmUpTo 12 * 13), w.1 ≤ 83160 → (g' w).1 ≤ 83160 from
        fun z ↦ ⟨fun hgz ↦ by simpa using hfwd g⁻¹ ((ctPrefixN 12 13 (by omega) ⊓
          fixingSubgroup _ Δ).inv_mem hg) (g z) hgz, fun hz ↦ hfwd g hg z hz⟩
      intro g' hg' w hw
      obtain ⟨hg'ct, hmod⟩ := (ctPrefixN_fixing_iff_mod (by omega) Δ g').mp hg'
      have hdiv : (g' w).1 / 27720 = w.1 / 27720 := by
        simpa only [hN12] using ctPrefixN_div_eq hg'ct w
      rcases Nat.lt_trichotomy (w.1 / 27720) 3 with hlt | heq | hgt
      · omega
      · have hw0 : w.1 = 83160 := by omega
        have h0_mem : (⟨0, lcmUpTo_pos 12⟩ : Fin (lcmUpTo 12)) ∈ deltaModN 12 13 Δ :=
          ⟨⟨194040, by omega⟩, rfl, by change 0 = 194040 % lcmUpTo 12; rw [hN12]⟩
        have h0_fix := hmod ⟨0, lcmUpTo_pos 12⟩ h0_mem
        have hsync := (ctPrefixN_sync_apply hg'ct ⟨3, by norm_num⟩ ⟨0, lcmUpTo_pos 12⟩).1
        have hw_eq : w = ⟨3 * lcmUpTo 12 + 0, by omega⟩ :=
          Fin.ext (hw0.trans (by rw [hN12] : 83160 = 3 * lcmUpTo 12 + 0))
        have h0_lt : 0 < lcmUpTo 12 * 13 := by omega
        have h0_eq : (⟨0, lt_of_lt_of_le (lcmUpTo_pos 12)
            (Nat.le_mul_of_pos_right _ (by omega))⟩ : Fin (lcmUpTo 12 * 13)) =
            ⟨(⟨0, lcmUpTo_pos 12⟩ : Fin (lcmUpTo 12)).1, _⟩ := rfl
        have hval : (g' w).1 = 3 * lcmUpTo 12 + (g' ⟨0, h0_lt⟩).1 := by
          conv_lhs => rw [hw_eq]
          exact hsync
        rw [h0_eq, h0_fix] at hval
        change (g' w).1 = 3 * lcmUpTo 12 + 0 at hval
        have hval' : (g' w).1 = 83160 := hval.trans (by rw [hN12])
        omega
      · omega
    · intro g hg z
      have hdiv := ctPrefixPk_div_eq (pkTwoStab_le_ctPrefixPk 12 13 1 le_rfl hdvd hM h2 hg) z
      rw [pow_one] at hdiv; omega
  exact fun h hh z ↦ (hle hh z).symm

/-- Literal counterexample (`n = 12, p = 13, k = 1, N = 27720, Δ = {194040}`): the group
`(ctPrefixN 12 13 _ ⊓ fixingSubgroup _ Δ) ⊔ pkTwoStab 12 13 1 ...` preserves `Δᶜ` and leaves
`{z | z.1 ≤ 83160}` invariant, so it fails to act pretransitively on `Δᶜ`. -/
theorem pan2_8_literal_counterexample :
    let Δ : Set (Fin (lcmUpTo 12 * 13)) := {⟨194040, by rw [lcmUpTo_twelve]; omega⟩}
    let HΔ : Subgroup (Perm (Fin (lcmUpTo 12 * 13))) :=
      (ctPrefixN 12 13 (by omega) ⊓ fixingSubgroup _ Δ) ⊔
        pkTwoStab 12 13 1 le_rfl (by rw [lcmUpTo_twelve]; decide)
          (by rw [lcmUpTo_twelve]; omega) (by rw [lcmUpTo_twelve]; omega)
    ∃ hfix : HΔ ≤ fixingSubgroup (Perm (Fin (lcmUpTo 12 * 13))) Δ,
      (∀ h ∈ HΔ, ∀ z : Fin (lcmUpTo 12 * 13), z.1 ≤ 83160 ↔ (h z).1 ≤ 83160) ∧
      ¬ MulAction.IsPretransitive HΔ (complSubMulAction hfix) := by
  intro Δ HΔ
  have hN12 : lcmUpTo 12 = 27720 := lcmUpTo_twelve
  have hdvd : 13 ^ (1 - 1) ∣ lcmUpTo 12 := by rw [hN12]; decide
  have hM : 0 < lcmUpTo 12 / 13 ^ (1 - 1) := by rw [hN12]; omega
  have hfix : HΔ ≤ fixingSubgroup (Perm (Fin (lcmUpTo 12 * 13))) Δ :=
    sup_le inf_le_right (pkTwoStab_le_fixingSubgroup le_rfl hdvd hM (by norm_num) (by omega)
      (pan2_7_literal_counterexample).1)
  refine ⟨hfix, pan2_8_counterexample_invariant, fun htrans ↦ ?_⟩
  let x₀ : complSubMulAction hfix := ⟨⟨0, by omega⟩, by
    intro hx; have := congrArg Fin.val (Set.mem_singleton_iff.mp hx); norm_num at this⟩
  let y₀ : complSubMulAction hfix := ⟨⟨100000, by omega⟩, by
    intro hy; have := congrArg Fin.val (Set.mem_singleton_iff.mp hy); norm_num at this⟩
  obtain ⟨⟨h, hh⟩, hxy⟩ := htrans.exists_smul_eq x₀ y₀
  have hy1 := (pan2_8_counterexample_invariant h hh x₀.1).mp (by norm_num [x₀])
  have hy0 : (h x₀.1).1 = 100000 := congrArg (fun z : complSubMulAction hfix ↦ z.1.1) hxy
  omega

/-! ### 5. Repaired bridge theorem (Proposition 3.2) and complement transitivity (Lemma 3.3) -/

private lemma even_of_mod_mem_delta {n p k : ℕ} (hn : 3 < n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    {y : Fin (lcmUpTo n * p)} (hy : ∃ a ∈ Δ, y.1 % lcmUpTo n = a.1 % lcmUpTo n) :
    Even y.1 := by
  obtain ⟨a, ha, hmod⟩ := hy
  obtain ⟨m, hm⟩ := even_lcmUpTo_of_three_lt hn
  have hmod2 : ∀ z : ℕ, z % 2 = (z % lcmUpTo n) % 2 := fun z ↦ by
    have h0 := (Nat.div_add_mod' z (lcmUpTo n)).symm
    have hmul : (z / lcmUpTo n) * lcmUpTo n = 2 * ((z / lcmUpTo n) * m) := by
      conv_lhs => enter [2]; rw [hm]
      ring
    have hdecom : z = 2 * ((z / lcmUpTo n) * m) + z % lcmUpTo n := by linarith
    conv_lhs => rw [hdecom, Nat.add_comm, Nat.mul_comm 2 _, Nat.add_mul_mod_self_right]
  rw [Nat.even_iff, hmod2 y.1, hmod, ← hmod2 a.1, ← Nat.even_iff]
  exact even_of_mem_evenShiftSet (hΔ ha)

private lemma mk_mem_pkBlockMinusTwo {n p k j : ℕ} (v : ℕ) (hv : v < lcmUpTo n * p)
    (hlo : j * p ^ k ≤ v) (hhi : v < (j + 1) * p ^ k) (hne : v ≠ j * p ^ k + 2) :
    (⟨v, hv⟩ : Fin (lcmUpTo n * p)) ∈ pkBlockMinusTwo n p k j :=
  mem_pkBlockMinusTwo_iff.mpr ⟨mem_pkBlock_iff.mpr ⟨hlo, hhi⟩, hne⟩

private lemma mk_mem_nBlock {n p i : ℕ} (v : ℕ) (hv : v < lcmUpTo n * p)
    (hlo : i * lcmUpTo n ≤ v) (hhi : v < (i + 1) * lcmUpTo n) :
    (⟨v, hv⟩ : Fin (lcmUpTo n * p)) ∈ nBlock n p i :=
  mem_nBlock_iff.mpr ⟨hlo, hhi⟩

private lemma mk_mem_nBlockMinusDelta_of_odd {n p k i : ℕ} (hn : 3 < n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    (v : ℕ) (hv : v < lcmUpTo n * p) (hlo : i * lcmUpTo n ≤ v) (hhi : v < (i + 1) * lcmUpTo n)
    (hodd : Odd v) :
    (⟨v, hv⟩ : Fin (lcmUpTo n * p)) ∈ nBlockMinusDelta n p Δ i :=
  mem_nBlockMinusDelta_iff.mpr ⟨mk_mem_nBlock v hv hlo hhi, fun a ha hmod ↦
    (Nat.not_odd_iff_even.mpr (even_of_mod_mem_delta hn hΔ ⟨a, ha, hmod⟩)) hodd⟩

/-- Repaired bridge-intersection existence under modular right-pier avoidance: if
`Δ ⊆ evenShiftSet n p k` and no element of `Δ` is congruent modulo `lcmUpTo n` to a right single
bridge pier, then for every `i + 1 < p` there is a punctured block `pkBlockMinusTwo n p k j`
intersecting both `nBlockMinusDelta n p Δ i` and `nBlockMinusDelta n p Δ (i + 1)`. -/
theorem prop_pan2_7 {n p k i : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    (hΔpier : ∀ x ∈ Δ, ∀ r : Fin (lcmUpTo n * p),
      IsRightSingleBridgePier n p k r → x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n)
    (hi : i + 1 < p) :
    ∃ j < lcmUpTo n / p ^ (k - 1),
      (pkBlockMinusTwo n p k j ∩ nBlockMinusDelta n p Δ i).Nonempty ∧
      (pkBlockMinusTwo n p k j ∩ nBlockMinusDelta n p Δ (i + 1)).Nonempty := by
  obtain ⟨j, hb⟩ := exists_isBridge hp hk hnp hndvd hi
  obtain ⟨hi_lo, hj_lo, hj_hi, hi_hi⟩ := pkBlock_inter_nBlock_of_isBridge hn hnp hb
  have hjM : j < lcmUpTo n / p ^ (k - 1) := ((isBridge_iff_boundary n p k i j).mp hb).2.1
  have hpk5 : 5 ≤ p ^ k := four_lt_pow hn hnp
  have hsuccj : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j (p ^ k)
  have hsucci1 : (i + 1) * lcmUpTo n = i * lcmUpTo n + lcmUpTo n := Nat.succ_mul i _
  have hsucci2 : (i + 2) * lcmUpTo n = (i + 1) * lcmUpTo n + lcmUpTo n := Nat.succ_mul (i + 1) _
  have hi12 : i + 1 + 1 = i + 2 := rfl
  have hle_i2 : (i + 2) * lcmUpTo n ≤ lcmUpTo n * p := by
    rw [mul_comm (lcmUpTo n) p]; exact Nat.mul_le_mul_right _ hi
  have hlt_np : (j + 1) * p ^ k ≤ lcmUpTo n * p := by
    rw [← lcmUpTo_mul_prime_eq hp hk hnp]; exact Nat.mul_le_mul_right _ hjM
  have hev_iN : Even ((i + 1) * lcmUpTo n) := (even_lcmUpTo_of_three_lt hn).mul_left (i + 1)
  have hleft : (pkBlockMinusTwo n p k j ∩ nBlockMinusDelta n p Δ i).Nonempty := by
    by_cases hL1 : (i + 1) * lcmUpTo n - j * p ^ k = 1
    · obtain ⟨m, hm⟩ := hev_iN
      have hpos : 0 < (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) (lcmUpTo_pos n)
      exact ⟨⟨j * p ^ k, by omega⟩,
        mk_mem_pkBlockMinusTwo (j * p ^ k) _ le_rfl (by omega) (by omega),
        mk_mem_nBlockMinusDelta_of_odd hn hΔ (j * p ^ k) _ (by omega) (by omega)
          ⟨m - 1, by omega⟩⟩
    · rcases Nat.even_or_odd (j * p ^ k) with hev | hodd
      · exact ⟨⟨j * p ^ k + 1, by omega⟩,
          mk_mem_pkBlockMinusTwo (j * p ^ k + 1) _ (by omega) (by omega) (by omega),
          mk_mem_nBlockMinusDelta_of_odd hn hΔ (j * p ^ k + 1) _ (by omega) (by omega)
            (hev.add_odd odd_one)⟩
      · exact ⟨⟨j * p ^ k, by omega⟩,
          mk_mem_pkBlockMinusTwo (j * p ^ k) _ le_rfl (by omega) (by omega),
          mk_mem_nBlockMinusDelta_of_odd hn hΔ (j * p ^ k) _ (by omega) (by omega) hodd⟩
  have hright : (pkBlockMinusTwo n p k j ∩ nBlockMinusDelta n p Δ (i + 1)).Nonempty := by
    by_cases hR1 : (j + 1) * p ^ k - (i + 1) * lcmUpTo n = 1
    · have hr_pier : IsRightSingleBridgePier n p k ⟨(i + 1) * lcmUpTo n, by omega⟩ :=
        (isRightSingleBridgePier_iff hn hnp _).mpr
          ⟨i, j, hi, hjM, by change (i + 1) * lcmUpTo n = _; omega, rfl⟩
      exact ⟨⟨(i + 1) * lcmUpTo n, by omega⟩,
        mk_mem_pkBlockMinusTwo ((i + 1) * lcmUpTo n) _ (by omega) (by omega) (by omega),
        mem_nBlockMinusDelta_iff.mpr
          ⟨mk_mem_nBlock ((i + 1) * lcmUpTo n) _ le_rfl (by rw [hi12]; omega),
            fun a ha ↦ (hΔpier a ha _ hr_pier).symm⟩⟩
    · by_cases hL1 : (i + 1) * lcmUpTo n - j * p ^ k = 1
      · obtain ⟨m, hm⟩ := hev_iN
        exact ⟨⟨(i + 1) * lcmUpTo n + 3, by omega⟩,
          mk_mem_pkBlockMinusTwo ((i + 1) * lcmUpTo n + 3) _ (by omega) (by omega) (by omega),
          mk_mem_nBlockMinusDelta_of_odd hn hΔ ((i + 1) * lcmUpTo n + 3) _ (by omega)
            (by rw [hi12]; omega) ⟨m + 1, by omega⟩⟩
      · exact ⟨⟨(i + 1) * lcmUpTo n + 1, by omega⟩,
          mk_mem_pkBlockMinusTwo ((i + 1) * lcmUpTo n + 1) _ (by omega) (by omega) (by omega),
          mk_mem_nBlockMinusDelta_of_odd hn hΔ ((i + 1) * lcmUpTo n + 1) _ (by omega)
            (by rw [hi12]; omega) (hev_iN.add_odd odd_one)⟩
  exact ⟨j, hjM, hleft, hright⟩

/-- Whenever `Δ ⊆ evenShiftSet n p k`, the subgroup
`(ctPrefixN n p hp.pos ⊓ fixingSubgroup _ Δ) ⊔ pkTwoStab ...` fixes `Δ` pointwise. -/
theorem lemma_pan2_8_le_fixing {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k) :
    (ctPrefixN n p hp.pos ⊓ fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ) ⊔
      pkTwoStab n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
        (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp))
        (two_lt_lcmUpTo_mul hn hp hk hnp) ≤
      fixingSubgroup (Perm (Fin (lcmUpTo n * p))) Δ :=
  sup_le inf_le_right
    (pkTwoStab_le_fixingSubgroup hk (pow_pred_dvd_lcmUpTo hp hk hnp)
      (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp))
      (by have := four_lt_pow hn hnp; omega) (two_lt_lcmUpTo_mul hn hp hk hnp) hΔ)

private lemma not_mod_pow_two_of_notMem_of_mod_eq {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    {x : Fin (lcmUpTo n * p)} (hxΔ : x ∉ Δ)
    (hmodN : ∃ a ∈ Δ, x.1 % lcmUpTo n = a.1 % lcmUpTo n) : x.1 % p ^ k ≠ 2 := by
  intro hmod2
  obtain ⟨a, ha, haN⟩ := hmodN
  have hpk2 : 2 < p ^ k := by have := four_lt_pow hn hnp; omega
  have hmoda2 : a.1 % p ^ k = 2 := mod_pow_of_mem_evenShiftSet hpk2 (hΔ ha)
  have hne : x.1 ≠ a.1 := fun heq ↦ hxΔ (Fin.ext heq ▸ ha)
  have hqne : x.1 / lcmUpTo n ≠ a.1 / lcmUpTo n := fun hq ↦ hne (by
    rw [← Nat.div_add_mod' x.1 (lcmUpTo n), ← Nat.div_add_mod' a.1 (lcmUpTo n), hq, haN])
  have hpow : p ^ k = p ^ (k - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hN_eq := (lcmUpTo_eq_div_mul_pow_pred hp hk hnp).symm
  have hstep : ∀ {u v : Fin (lcmUpTo n * p)}, u.1 / lcmUpTo n < v.1 / lcmUpTo n →
      u.1 % lcmUpTo n = v.1 % lcmUpTo n → u.1 % p ^ k = 2 → v.1 % p ^ k = 2 → False :=
    fun {u v} hlt _ hu2 hv2 ↦ by
      have h1 := Nat.div_add_mod' u.1 (lcmUpTo n)
      have h2' := Nat.div_add_mod' v.1 (lcmUpTo n)
      have hule : u.1 ≤ v.1 := by nlinarith [Nat.mul_le_mul_right (lcmUpTo n) hlt.le]
      have hsubN : v.1 - u.1 = (v.1 / lcmUpTo n - u.1 / lcmUpTo n) * lcmUpTo n := by
        rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (lcmUpTo n) hlt.le; omega
      have hmul_eq : (v.1 / lcmUpTo n - u.1 / lcmUpTo n) * lcmUpTo n =
          ((v.1 / lcmUpTo n - u.1 / lcmUpTo n) * (lcmUpTo n / p ^ (k - 1))) * p ^ (k - 1) := by
        conv_lhs => enter [2]; rw [hN_eq]
        ring
      have hdvd' : p * p ^ (k - 1) ∣
          ((v.1 / lcmUpTo n - u.1 / lcmUpTo n) * (lcmUpTo n / p ^ (k - 1))) * p ^ (k - 1) := by
        convert (Nat.modEq_iff_dvd' hule).mp (hu2.trans hv2.symm) using 1
        · rw [hpow]; ring
        · rw [hsubN, hmul_eq]
      have hpq : p ∣ v.1 / lcmUpTo n - u.1 / lcmUpTo n :=
        (coprime_prime_M hp hk hnp hndvd).dvd_of_dvd_mul_right
          ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdvd')
      have hvq : v.1 / lcmUpTo n < p := (mem_nBlock_div v).1
      have hsub_le : v.1 / lcmUpTo n - u.1 / lcmUpTo n ≤ v.1 / lcmUpTo n := Nat.sub_le _ _
      have hle_p := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hpq
      omega
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · exact hstep hlt haN hmod2 hmoda2
  · exact hstep hgt haN.symm hmoda2 hmod2

/-- Orbit transitivity form on the complement of `Δ`: under `Δ ⊆ evenShiftSet n p k` and modular
right-pier avoidance, `HΔ` moves any point of `Δᶜ` to any other point of `Δᶜ`. -/
theorem lemma_pan2_8_orbit {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    (hΔpier : ∀ x ∈ Δ, ∀ r : Fin (lcmUpTo n * p),
      IsRightSingleBridgePier n p k r → x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n) :
    let HΔ : Subgroup (Perm (Fin (lcmUpTo n * p))) :=
      (ctPrefixN n p hp.pos ⊓ fixingSubgroup _ Δ) ⊔
        pkTwoStab n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
          (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp))
          (two_lt_lcmUpTo_mul hn hp hk hnp)
    ∀ x ∉ Δ, ∀ y ∉ Δ, ∃ h ∈ HΔ, h x = y := by
  intro HΔ
  have hdvd := pow_pred_dvd_lcmUpTo hp hk hnp
  have hM := pos_div_pow_pred hdvd
  have hpk := four_lt_pow hn hnp
  have hpk2 : 2 < p ^ k := by omega
  have h2 := two_lt_lcmUpTo_mul hn hp hk hnp
  let S : Set (Fin (lcmUpTo n * p)) :=
    {x | x.1 % p ^ k ≠ 2 ∧ ∀ a ∈ Δ, x.1 % lcmUpTo n ≠ a.1 % lcmUpTo n}
  have hS_trans : ∀ u ∈ S, ∀ v ∈ S, ∃ h ∈ HΔ, h u = v := by
    refine isPretransitive_of_block_bridges (k := k) HΔ S ?_ ?_ ?_
    · intro i _ u hu v hv
      obtain ⟨g, hg, hgu⟩ := ctPrefixN_fixing_delta_block_transitive hp.pos Δ
        (mem_nBlockMinusDelta_iff.mpr ⟨hu.1, hu.2.2⟩)
        (mem_nBlockMinusDelta_iff.mpr ⟨hv.1, hv.2.2⟩)
      exact ⟨g, (le_sup_left : _ ≤ HΔ) hg, hgu⟩
    · intro j _ u hu v hv
      obtain ⟨g, hg, hgu⟩ := pkTwoStab_block_transitive hk hdvd hM hpk2 h2
        (mem_pkBlockMinusTwo_iff_mod.mpr ⟨hu.1, hu.2.1⟩)
        (mem_pkBlockMinusTwo_iff_mod.mpr ⟨hv.1, hv.2.1⟩)
      exact ⟨g, (le_sup_right : _ ≤ HΔ) hg, hgu⟩
    · intro i hi
      obtain ⟨j, hjM, ⟨a, hapkm, hanm⟩, ⟨b, hbpkm, hbnm⟩⟩ :=
        prop_pan2_7 hn hp hk hnp hndvd hΔ hΔpier hi
      obtain ⟨hapk, hapkm2⟩ := mem_pkBlockMinusTwo_iff_mod.mp hapkm
      obtain ⟨han, hanmN⟩ := mem_nBlockMinusDelta_iff.mp hanm
      obtain ⟨hbpk, hbpkm2⟩ := mem_pkBlockMinusTwo_iff_mod.mp hbpkm
      obtain ⟨hbn, hbnmN⟩ := mem_nBlockMinusDelta_iff.mp hbnm
      exact ⟨j, hjM, ⟨a, ⟨hapk, han⟩, hapkm2, hanmN⟩, ⟨b, ⟨hbpk, hbn⟩, hbpkm2, hbnmN⟩⟩
  have htoS : ∀ x : Fin (lcmUpTo n * p), x ∉ Δ → ∃ h ∈ HΔ, h x ∈ S := by
    intro x hxΔ
    by_cases hxmod : x.1 % p ^ k ≠ 2
    · let j := x.1 / p ^ k
      have hjM : j < lcmUpTo n / p ^ (k - 1) := (mem_pkBlock_div hk hdvd x).1
      have hsuccj : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
      have hjlt : (j + 1) * p ^ k ≤ lcmUpTo n * p := by
        rw [← lcmUpTo_mul_prime_eq hp hk hnp]; exact Nat.mul_le_mul_right _ hjM
      let off : ℕ := if Even (j * p ^ k) then 1 else 0
      have hoff : off ≤ 1 := by dsimp only [off]; split_ifs <;> omega
      let z : Fin (lcmUpTo n * p) := ⟨j * p ^ k + off, by omega⟩
      have hz_odd : Odd z.1 := by
        dsimp only [z, off]
        rcases Nat.even_or_odd (j * p ^ k) with hev | hodd
        · simp only [hev, ↓reduceIte]; exact hev.add_odd odd_one
        · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, add_zero]; exact hodd
      have hz_pk : z ∈ pkBlockMinusTwo n p k j :=
        mk_mem_pkBlockMinusTwo (j * p ^ k + off) _ (by omega) (by omega) (by omega)
      obtain ⟨g, hg, hgx⟩ := pkTwoStab_block_transitive hk hdvd hM hpk2 h2
        (mem_pkBlockMinusTwo_iff_mod.mpr ⟨(mem_pkBlock_div hk hdvd x).2, hxmod⟩) hz_pk
      exact ⟨g, (le_sup_right : _ ≤ HΔ) hg, hgx ▸ ⟨(mem_pkBlockMinusTwo_iff_mod.mp hz_pk).2,
        fun a ha hmodN ↦ (Nat.not_odd_iff_even.mpr
          (even_of_mod_mem_delta hn hΔ ⟨a, ha, hmodN⟩)) hz_odd⟩⟩
    · have hxmod2 : x.1 % p ^ k = 2 := not_not.mp hxmod
      have hxN : x ∈ nBlockMinusDelta n p Δ (x.1 / lcmUpTo n) :=
        mem_nBlockMinusDelta_iff.mpr ⟨(mem_nBlock_div x).2, fun a ha hmodN ↦
          not_mod_pow_two_of_notMem_of_mod_eq hn hp hk hnp hndvd hΔ hxΔ ⟨a, ha, hmodN⟩ hxmod2⟩
      let i := x.1 / lcmUpTo n
      have hip : i < p := (mem_nBlock_div x).1
      have hN12 : 12 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (twelve_dvd_lcmUpTo hn)
      have hsucci : (i + 1) * lcmUpTo n = i * lcmUpTo n + lcmUpTo n := Nat.succ_mul i _
      have hlti : (i + 1) * lcmUpTo n ≤ lcmUpTo n * p := by
        rw [mul_comm (lcmUpTo n) p]; exact Nat.mul_le_mul_right _ hip
      have hev_iN : Even (i * lcmUpTo n) := (even_lcmUpTo_of_three_lt hn).mul_left i
      let z₀ : Fin (lcmUpTo n * p) := ⟨i * lcmUpTo n + 1, by omega⟩
      let z₁ : Fin (lcmUpTo n * p) := ⟨i * lcmUpTo n + 3, by omega⟩
      have hz₀_mem : z₀ ∈ nBlockMinusDelta n p Δ i :=
        mk_mem_nBlockMinusDelta_of_odd hn hΔ (i * lcmUpTo n + 1) _ (by omega) (by omega)
          (hev_iN.add_odd odd_one)
      have hz₁_mem : z₁ ∈ nBlockMinusDelta n p Δ i :=
        mk_mem_nBlockMinusDelta_of_odd hn hΔ (i * lcmUpTo n + 3) _ (by omega) (by omega)
          (hev_iN.add_odd (by decide : Odd 3))
      by_cases hz₀_pk : z₀.1 % p ^ k ≠ 2
      · obtain ⟨g, hg, hgx⟩ := ctPrefixN_fixing_delta_block_transitive hp.pos Δ hxN hz₀_mem
        exact ⟨g, (le_sup_left : _ ≤ HΔ) hg,
          hgx ▸ ⟨hz₀_pk, (mem_nBlockMinusDelta_iff.mp hz₀_mem).2⟩⟩
      · have hz₀2 : z₀.1 % p ^ k = 2 := not_not.mp hz₀_pk
        have hz₁_pk : z₁.1 % p ^ k ≠ 2 := by
          intro hz₁2
          have hdvd_pk : p ^ k ∣ z₁.1 - z₀.1 :=
            (Nat.modEq_iff_dvd' (by change i * lcmUpTo n + 1 ≤ i * lcmUpTo n + 3; omega)).mp
              (hz₀2.trans hz₁2.symm)
          have hsub2 : z₁.1 - z₀.1 = 2 := by
            change (i * lcmUpTo n + 3) - (i * lcmUpTo n + 1) = 2; omega
          rw [hsub2] at hdvd_pk
          have := Nat.le_of_dvd (by decide) hdvd_pk
          omega
        obtain ⟨g, hg, hgx⟩ := ctPrefixN_fixing_delta_block_transitive hp.pos Δ hxN hz₁_mem
        exact ⟨g, (le_sup_left : _ ≤ HΔ) hg,
          hgx ▸ ⟨hz₁_pk, (mem_nBlockMinusDelta_iff.mp hz₁_mem).2⟩⟩
  intro x hxΔ y hyΔ
  obtain ⟨h₁, hh₁, h₁x⟩ := htoS x hxΔ
  obtain ⟨h₂, hh₂, h₂y⟩ := htoS y hyΔ
  obtain ⟨h₃, hh₃, h₃eq⟩ := hS_trans (h₁ x) h₁x (h₂ y) h₂y
  refine ⟨h₂⁻¹ * h₃ * h₁, HΔ.mul_mem (HΔ.mul_mem (HΔ.inv_mem hh₂) hh₃) hh₁, ?_⟩
  simp only [Perm.mul_apply, h₃eq, Perm.inv_def, Equiv.symm_apply_apply]

/-- Complement pretransitivity under modular right-pier avoidance: when `Δ ⊆ evenShiftSet n p k`
and no point of `Δ` is congruent modulo `lcmUpTo n` to a right single bridge pier, `HΔ` acts
pretransitively on `complSubMulAction (lemma_pan2_8_le_fixing ...)`. -/
theorem lemma_pan2_8 {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {Δ : Set (Fin (lcmUpTo n * p))} (hΔ : Δ ⊆ evenShiftSet n p k)
    (hΔpier : ∀ x ∈ Δ, ∀ r : Fin (lcmUpTo n * p),
      IsRightSingleBridgePier n p k r → x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n) :
    MulAction.IsPretransitive
      ↥((ctPrefixN n p hp.pos ⊓ fixingSubgroup _ Δ) ⊔
        pkTwoStab n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
          (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp))
          (two_lt_lcmUpTo_mul hn hp hk hnp))
      (complSubMulAction (lemma_pan2_8_le_fixing hn hp hk hnp hΔ)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, hh, hxy⟩ := lemma_pan2_8_orbit hn hp hk hnp hndvd hΔ hΔpier x.1 x.2 y.1 y.2
  exact ⟨⟨h, hh⟩, Subtype.ext hxy⟩

/-! ### 6. Six-transitivity (Lemma 3.4) -/

private def evenShiftSixEmb {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) : Fin 6 ↪ Fin (lcmUpTo n * p) :=
  ⟨fun t ↦ ⟨2 + (2 * t.1) * p ^ k, by
    have hM12 := twelve_le_M hn hp hk hnp
    have hpk5 := four_lt_pow hn hnp
    have hmul : (2 * t.1 + 1) * p ^ k ≤ (lcmUpTo n / p ^ (k - 1)) * p ^ k :=
      Nat.mul_le_mul_right _ ((by omega : 2 * t.1 + 1 ≤ 12).trans hM12)
    rw [lcmUpTo_mul_prime_eq hp hk hnp, Nat.succ_mul] at hmul; omega⟩,
  fun t₁ t₂ h ↦ Fin.ext (by
    have hval := congrArg Fin.val h
    change 2 + 2 * t₁.1 * p ^ k = 2 + 2 * t₂.1 * p ^ k at hval
    have hpk0 : 0 < p ^ k := pow_pos hp.pos k
    nlinarith)⟩

private lemma evenShiftSixEmb_mem {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (t : Fin 6) :
    evenShiftSixEmb hn hp hk hnp t ∈ evenShiftSet n p k :=
  ⟨2 * t.1, ⟨by have := twelve_le_M hn hp hk hnp; omega, even_two_mul t.1⟩, rfl⟩

/-- Under `3 < n`, `p.Prime`, `1 ≤ k`, and `n + 1 = p ^ k`, the even shift set
`evenShiftSet n p k` has cardinality at least `6`. -/
theorem six_le_ncard_evenShiftSet {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) : 6 ≤ Set.ncard (evenShiftSet n p k) := by
  let f := evenShiftSixEmb hn hp hk hnp
  have hsub : Set.range f ⊆ evenShiftSet n p k := by
    rintro _ ⟨t, rfl⟩; exact evenShiftSixEmb_mem hn hp hk hnp t
  calc 6 = Nat.card (Fin 6) := (Nat.card_fin 6).symm
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective f.injective).symm
    _ ≤ (evenShiftSet n p k).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Under `3 < n`, `p.Prime`, `1 ≤ k`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`, there exists
a `5`-element embedding `s : Fin 5 ↪ Fin (lcmUpTo n * p)` into `evenShiftSet n p k` with
`s 0 = ⟨2, ...⟩` such that no point of `Set.range s` is congruent modulo `lcmUpTo n` to a right
single bridge pier. -/
theorem exists_good_evenShiftSet_emb {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    ∃ s : Fin 5 ↪ Fin (lcmUpTo n * p),
      s 0 = ⟨2, two_lt_lcmUpTo_mul hn hp hk hnp⟩ ∧
      Set.range s ⊆ evenShiftSet n p k ∧
      ∀ x ∈ Set.range s, ∀ r : Fin (lcmUpTo n * p),
        IsRightSingleBridgePier n p k r → x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n := by
  classical
  let f := evenShiftSixEmb hn hp hk hnp
  have hf0_ne : (f 0).1 % lcmUpTo n ≠ 0 := by
    have hN12 : 12 ≤ lcmUpTo n := Nat.le_of_dvd (lcmUpTo_pos n) (twelve_dvd_lcmUpTo hn)
    change (2 + 2 * 0 * p ^ k) % lcmUpTo n ≠ 0
    rw [mul_zero, zero_mul, add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  have huniq : ∀ t₁ t₂ : Fin 6, (f t₁).1 % lcmUpTo n = 0 → (f t₂).1 % lcmUpTo n = 0 →
      t₁ = t₂ := fun t₁ t₂ h₁ h₂ ↦ f.injective (evenShiftSet_mod_lcmUpTo_inj hp hk hnp hndvd
    (evenShiftSixEmb_mem hn hp hk hnp t₁) (evenShiftSixEmb_mem hn hp hk hnp t₂)
    (h₁.trans h₂.symm))
  let bad : Fin 6 := if h : ∃ t : Fin 6, (f t).1 % lcmUpTo n = 0 then h.choose else 5
  have hbad_ne0 : bad ≠ 0 := by
    dsimp only [bad]; split_ifs with h
    · intro h0; exact hf0_ne (h0 ▸ h.choose_spec)
    · decide
  have hgood : ∀ m : Fin 5, (f (Fin.succAboveEmb bad m)).1 % lcmUpTo n ≠ 0 := by
    intro m hm; rw [Fin.succAboveEmb_apply] at hm
    by_cases h : ∃ t : Fin 6, (f t).1 % lcmUpTo n = 0
    · have hbad : bad = h.choose := by simp [bad, h]
      have hne : Fin.succAbove h.choose m ≠ h.choose := by simp [Fin.succAbove_ne]
      exact hne (huniq _ h.choose (by simp only [hbad] at hm; exact hm) h.choose_spec)
    · exact h ⟨bad.succAbove m, hm⟩
  refine ⟨(Fin.succAboveEmb bad).trans f, ?_, ?_, ?_⟩
  · apply Fin.ext
    have h0 : Fin.succAboveEmb bad 0 = 0 := by
      rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt _ _ (by
        simpa [Fin.castSucc_zero] using Fin.pos_iff_ne_zero.mpr hbad_ne0)]
      rfl
    change (f (Fin.succAboveEmb bad 0)).1 = 2
    rw [h0]; change 2 + 2 * (0 : Fin 6).1 * p ^ k = 2; simp
  · rintro _ ⟨m, rfl⟩; exact evenShiftSixEmb_mem hn hp hk hnp (Fin.succAboveEmb bad m)
  · rintro _ ⟨m, rfl⟩ r hr heq
    rw [isRightSingleBridgePier_mod_lcmUpTo_eq_zero hn hnp hr] at heq; exact hgood m heq

/-- General multiple-transitivity induction step: if `G` acts `t`-pretransitively on `α`,
`s : Fin t ↪ α`, and `fixingSubgroup G (Set.range s)` acts pretransitively on
`SubMulAction.ofFixingSubgroup G (Set.range s)`, then `G` acts `(t + 1)`-pretransitively on `α`.
-/
theorem isMultiplyPretransitive_succ_of_fixingSubgroup {G α : Type*} [Group G] [MulAction G α]
    {t : ℕ} (s : Fin t ↪ α) (ht : MulAction.IsMultiplyPretransitive G α t)
    (hfix : MulAction.IsPretransitive (fixingSubgroup G (Set.range s))
      (SubMulAction.ofFixingSubgroup G (Set.range s))) :
    MulAction.IsMultiplyPretransitive G α (t + 1) := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  let x₀ : Fin t ↪ α := (Fin.castSuccEmb (n := t)).trans x
  let y₀ : Fin t ↪ α := (Fin.castSuccEmb (n := t)).trans y
  obtain ⟨gx, hgx⟩ := ht.exists_smul_eq x₀ s
  obtain ⟨gy, hgy⟩ := ht.exists_smul_eq y₀ s
  have ha : gx • x (Fin.last t) ∈ SubMulAction.ofFixingSubgroup G (Set.range s) := by
    rintro ⟨i, hi⟩
    have hsm : gx • x i.castSucc = gx • x (Fin.last t) := by change (gx • x₀) i = _; rw [hgx, hi]
    exact Fin.castSucc_ne_last i (x.injective ((MulAction.injective gx) hsm))
  have hb : gy • y (Fin.last t) ∈ SubMulAction.ofFixingSubgroup G (Set.range s) := by
    rintro ⟨i, hi⟩
    have hsm : gy • y i.castSucc = gy • y (Fin.last t) := by change (gy • y₀) i = _; rw [hgy, hi]
    exact Fin.castSucc_ne_last i (y.injective ((MulAction.injective gy) hsm))
  obtain ⟨⟨h, hh⟩, hhab⟩ := hfix.exists_smul_eq ⟨gx • x (Fin.last t), ha⟩ ⟨gy • y (Fin.last t), hb⟩
  refine ⟨gy⁻¹ * h * gx, Function.Embedding.ext fun i ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have hxj : gx • x j.castSucc = s j := DFunLike.congr_fun hgx j
    have hyj : gy • y j.castSucc = s j := DFunLike.congr_fun hgy j
    have hhs : h • s j = s j := (mem_fixingSubgroup_iff G).mp hh (s j) ⟨j, rfl⟩
    rw [smul_apply, mul_smul, mul_smul, hxj, hhs, ← hyj, inv_smul_smul]
  · have hh_val : h • (gx • x (Fin.last t)) = gy • y (Fin.last t) := congrArg Subtype.val hhab
    simp only [smul_apply, mul_smul, hh_val, inv_smul_smul]

/-- Under `3 < n`, `p.Prime`, `1 ≤ k`, `n + 1 = p ^ k`, and `¬ (n + 1) ∣ lcmUpTo n`, the join
`ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk ...` acts `6`-pretransitively on `Fin (lcmUpTo n * p)`.
-/
theorem lemma_pan2_9 {n p k : ℕ} (hn : 3 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    MulAction.IsMultiplyPretransitive
      ↥(ctPrefixN n p hp.pos ⊔
        ctPrefixPk n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
          (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp)))
      (Fin (lcmUpTo n * p)) 6 := by
  let hdvd := pow_pred_dvd_lcmUpTo hp hk hnp
  let hM := pos_div_pow_pred hdvd
  let G : Subgroup (Perm (Fin (lcmUpTo n * p))) :=
    ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk hdvd hM
  obtain ⟨s, _, hs_mem, hs_pier⟩ := exists_good_evenShiftSet_emb hn hp hk hnp hndvd
  have hstep : ∀ t : ℕ, (ht : t ≤ 5) → MulAction.IsMultiplyPretransitive G (Fin (lcmUpTo n * p)) t →
      MulAction.IsMultiplyPretransitive G (Fin (lcmUpTo n * p)) (t + 1) := by
    intro t ht hm
    let s_t : Fin t ↪ Fin (lcmUpTo n * p) := (Fin.castLEEmb ht).trans s
    have hst_mem : Set.range s_t ⊆ evenShiftSet n p k := by
      rintro x ⟨i, rfl⟩; exact hs_mem ⟨Fin.castLE ht i, rfl⟩
    have hst_pier : ∀ x ∈ Set.range s_t, ∀ r : Fin (lcmUpTo n * p),
        IsRightSingleBridgePier n p k r → x.1 % lcmUpTo n ≠ r.1 % lcmUpTo n := by
      rintro x ⟨i, rfl⟩ r hr; exact hs_pier (s (Fin.castLE ht i)) ⟨Fin.castLE ht i, rfl⟩ r hr
    refine isMultiplyPretransitive_succ_of_fixingSubgroup s_t hm ⟨fun x y ↦ ?_⟩
    obtain ⟨h, hh, hxy⟩ := lemma_pan2_8_orbit hn hp hk hnp hndvd hst_mem hst_pier x.1 x.2 y.1 y.2
    have hG_le :
        (ctPrefixN n p hp.pos ⊓ fixingSubgroup _ (Set.range s_t)) ⊔
          pkTwoStab n p k hk hdvd hM (two_lt_lcmUpTo_mul hn hp hk hnp) ≤ G :=
      sup_le (inf_le_left.trans le_sup_left)
        ((pkTwoStab_le_ctPrefixPk n p k hk hdvd hM _).trans le_sup_right)
    have hhG : h ∈ G := hG_le hh
    have hhfix : (⟨h, hhG⟩ : G) ∈ fixingSubgroup G (Set.range s_t) := by
      rw [mem_fixingSubgroup_iff]
      exact fun z hz ↦ (mem_fixingSubgroup_iff (Perm (Fin (lcmUpTo n * p)))).mp
        (lemma_pan2_8_le_fixing hn hp hk hnp hst_mem hh) z hz
    exact ⟨⟨⟨h, hhG⟩, hhfix⟩, Subtype.ext hxy⟩
  have h1 : MulAction.IsMultiplyPretransitive G (Fin (lcmUpTo n * p)) 1 :=
    MulAction.is_one_pretransitive_iff.mpr (lemma_pan2_6 hp hk hnp hndvd)
  exact hstep 5 le_rfl (hstep 4 (by omega) (hstep 3 (by omega) (hstep 2 (by omega)
    (hstep 1 (by omega) h1))))

end Papers.arxiv_2604_12553
