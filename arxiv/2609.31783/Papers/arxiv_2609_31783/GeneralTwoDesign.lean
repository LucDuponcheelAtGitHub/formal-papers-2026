module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Alesandroni, Christopher Chin, and Noah Ripke, "Characterizing Steiner systems via
Betti numbers of monomial ideals", arXiv:2609.31783v1 (arXiv:2609.31783v1),
https://arxiv.org/abs/2609.31783v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_31783.STS
public import PaperLib.Combinatorics.Configuration.PrimePowerConjecture

/-!
# Characterization of General Steiner 2-Designs and the Algebraic Prime Power Conjecture

Complete formalization of Section 3 (*Characterization of `S(2, k, n)`*) of Guillermo Alesandroni,
Christopher Chin, and Noah Ripke, *Characterizing Steiner systems via Betti numbers of monomial
ideals* (`arXiv:2609.31783`), together with the algebraic reformulations of the Prime Power
Conjecture in the Abstract and Section 3 and formal counterexamples to the unguarded `q < 2`
boundary cases.

Given a finite block family `B : Finset (Finset (Fin n))` (and more generally on a finite type `V`
where appropriate), we establish:
1. The strict quadratic binomial inequality `(r - k + 2) * k.choose 2 > r.choose 2` for `4 ≤ k` and
   `k + 2 ≤ r ≤ (k - 1) ^ 2` (`Papers.arxiv_2609_31783.lemmaA`,
   `Papers.arxiv_2609_31783.lemmaA_mul`).
2. The extremal block-count bound `#B ≤ n * (n - 1) / (k * (k - 1)) = n - k + 1` at the threshold
   `n = (k - 1) ^ 2` (`3 ≤ k`) for `(k - 1)`-cover-free `k`-uniform families via private-point
   descent to `k + 1` points (`Papers.arxiv_2609_31783.lemmaB_fintype`,
   `Papers.arxiv_2609_31783.lemmaB_sub_fintype`, `Papers.arxiv_2609_31783.lemmaB`,
   `Papers.arxiv_2609_31783.lemmaB_rat`).
3. The general extremal bound `k * (k - 1) * #B ≤ n * (n - 1)` for `(k - 1) ^ 2 ≤ n` (`3 ≤ k`) and
   Steiner `2`-design equality rigidity when `(k - 1) ^ 2 < n`
   (`Papers.arxiv_2609_31783.theoremC_fintype`, `Papers.arxiv_2609_31783.theoremC`,
   `Papers.arxiv_2609_31783.theoremC_div`, `Papers.arxiv_2609_31783.theoremC_rat`).
4. The bidirectional characterization of `S(2, k, n)` for `3 ≤ k` and `(k - 1) ^ 2 < n` solely in
   terms of the total Betti numbers `b₁` and `b_{k-1}` of `blockIdeal K B`
   (`Papers.arxiv_2609_31783.theoremD`, `Papers.arxiv_2609_31783.theoremD_mul`,
   `Papers.arxiv_2609_31783.theoremD_rat`), accompanied by the projective plane `PG(2, 3)`
   (`S(2, 4, 13)`) witness (`Papers.arxiv_2609_31783.witness_pg23_theoremD`).
5. Degree-`d` uniform squarefree monomial ideals
   (`Papers.arxiv_2609_31783.IsUniformSquarefreeMonomialIdeal`) and their minimal-generator
   characterization
   (`Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_minimalMonomialFinset`,
   `Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_degree`), the two-Betti and
   all-degrees Algebraic Prime Power Conjecture predicates
   (`Papers.arxiv_2609_31783.AlgebraicPrimePowerStatement`,
   `Papers.arxiv_2609_31783.AlgebraicPrimePowerAbstractStatement`), and their equivalences over any
   field `K` with `Configuration.PrimePowerConjecture`
   (`Papers.arxiv_2609_31783.algebraicPrimePowerStatement_iff_primePowerConjecture`,
   `Papers.arxiv_2609_31783.algebraicPrimePowerAbstractStatement_iff_primePowerConjecture`).
6. Explicit counterexamples at `q = 1` and `q = 0` demonstrating why the hypothesis `2 ≤ q` is
   required in the Algebraic Prime Power Conjecture and in the projective-plane equivalence of
   `S(2, q + 1, q ^ 2 + q + 1)`
   (`Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_one`,
   `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_zero`,
   `Papers.arxiv_2609_31783.not_algebraicPrimePower_without_two_le`,
   `Papers.arxiv_2609_31783.not_algebraicPrimePowerAbstract_without_two_le`,
   `Papers.arxiv_2609_31783.counterexample_line99_steiner_projective_q_one`).

## Main declarations

* `Papers.arxiv_2609_31783.lemmaA_mul`, `Papers.arxiv_2609_31783.lemmaA`: strict quadratic binomial
  inequality on `[k + 2, (k - 1) ^ 2]` for `4 ≤ k`.
* `Papers.arxiv_2609_31783.lemmaB_sub_fintype`, `Papers.arxiv_2609_31783.lemmaB_fintype`,
  `Papers.arxiv_2609_31783.lemmaB`, `Papers.arxiv_2609_31783.lemmaB_rat`: extremal block-count
  bound at `n = (k - 1) ^ 2` for `3 ≤ k`.
* `Papers.arxiv_2609_31783.theoremC_fintype`, `Papers.arxiv_2609_31783.theoremC`,
  `Papers.arxiv_2609_31783.theoremC_div`, `Papers.arxiv_2609_31783.theoremC_rat`: extremal bound
  for `(k - 1) ^ 2 ≤ n` and `S(2, k, n)` equality characterization for `(k - 1) ^ 2 < n`.
* `Papers.arxiv_2609_31783.theoremD`, `Papers.arxiv_2609_31783.theoremD_mul`,
  `Papers.arxiv_2609_31783.theoremD_rat`, `Papers.arxiv_2609_31783.witness_pg23_theoremD`:
  bidirectional total Betti characterization of `S(2, k, n)` via `b₁` and `b_{k-1}` for `3 ≤ k`
  and `(k - 1) ^ 2 < n`, plus `PG(2, 3)` witness.
* `Papers.arxiv_2609_31783.IsUniformSquarefreeMonomialIdeal`,
  `Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_exists_set`,
  `Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_minimalMonomialFinset`,
  `Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_degree`: uniform degree-`d`
  squarefree monomial ideals and minimal monomial basis characterizations.
* `Papers.arxiv_2609_31783.AlgebraicPrimePowerStatement`,
  `Papers.arxiv_2609_31783.AlgebraicPrimePowerAbstractStatement`,
  `Papers.arxiv_2609_31783.algebraicPrimePowerStatement_iff_primePowerConjecture`,
  `Papers.arxiv_2609_31783.algebraicPrimePowerAbstractStatement_iff_primePowerConjecture`,
  `Papers.arxiv_2609_31783.algebraicPrimePowerStatement_iff_abstract`,
  `Papers.arxiv_2609_31783.primePowerConjecture_implies_isPrimePow_of_betti`,
  `Papers.arxiv_2609_31783.exists_uniformSquarefreeMonomialIdeal_betti_of_isPrimePow`: algebraic
  Betti reformulations of `Configuration.PrimePowerConjecture` for `2 ≤ q` and prime-power
  realizations.
* `Papers.arxiv_2609_31783.primePowerConjecture_iff_exists_steinerSystem`,
  `Papers.arxiv_2609_31783.counterexample_line99_steiner_projective_q_one`,
  `Papers.arxiv_2609_31783.not_forall_exists_steinerSystem_imp_isPrimePow`,
  `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_one`,
  `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_zero`,
  `Papers.arxiv_2609_31783.not_algebraicPrimePower_without_two_le`,
  `Papers.arxiv_2609_31783.not_algebraicPrimePowerAbstract_without_two_le`: `2 ≤ q` Steiner
  equivalence and formal `q = 1` and `q = 0` boundary counterexamples.

## Source correspondence

* `main.tex`:
  - Abstract, all-degrees Betti reformulation of the Prime Power Conjecture (lines 85–86):
    `Papers.arxiv_2609_31783.AlgebraicPrimePowerAbstractStatement`,
    `Papers.arxiv_2609_31783.algebraicPrimePowerAbstractStatement_iff_primePowerConjecture`,
    `Papers.arxiv_2609_31783.not_algebraicPrimePowerAbstract_without_two_le`.
  - Section 1, projective plane / `S(2, q + 1, q ^ 2 + q + 1)` formulation of the Prime Power
    Conjecture (line 99): `Papers.arxiv_2609_31783.primePowerConjecture_iff_exists_steinerSystem`,
    `Papers.arxiv_2609_31783.counterexample_line99_steiner_projective_q_one`,
    `Papers.arxiv_2609_31783.not_forall_exists_steinerSystem_imp_isPrimePow`.
  - Section 3, `\label{Lemma A}` (lines 261–272): `Papers.arxiv_2609_31783.lemmaA_mul`,
    `Papers.arxiv_2609_31783.lemmaA`.
  - Section 3, `\label{Lemma B}` (lines 274–292): `Papers.arxiv_2609_31783.lemmaB_sub_fintype`,
    `Papers.arxiv_2609_31783.lemmaB_fintype`, `Papers.arxiv_2609_31783.lemmaB`,
    `Papers.arxiv_2609_31783.lemmaB_rat`.
  - Section 3, `\label{Theorem C}` (lines 294–313): `Papers.arxiv_2609_31783.theoremC_fintype`,
    `Papers.arxiv_2609_31783.theoremC`, `Papers.arxiv_2609_31783.theoremC_div`,
    `Papers.arxiv_2609_31783.theoremC_rat`.
  - Section 3, `\label{Th D}` (lines 320–332): `Papers.arxiv_2609_31783.theoremD`,
    `Papers.arxiv_2609_31783.theoremD_mul`, `Papers.arxiv_2609_31783.theoremD_rat`,
    `Papers.arxiv_2609_31783.witness_pg23_theoremD`.
  - Section 3, Algebraic Prime Power Conjecture (lines 335–347):
    `Papers.arxiv_2609_31783.IsUniformSquarefreeMonomialIdeal`,
    `Papers.arxiv_2609_31783.isUniformSquarefreeMonomialIdeal_iff_minimalMonomialFinset`,
    `Papers.arxiv_2609_31783.AlgebraicPrimePowerStatement`,
    `Papers.arxiv_2609_31783.algebraicPrimePowerStatement_iff_primePowerConjecture`,
    `Papers.arxiv_2609_31783.primePowerConjecture_implies_isPrimePow_of_betti`,
    `Papers.arxiv_2609_31783.exists_uniformSquarefreeMonomialIdeal_betti_of_isPrimePow`,
    `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_one`,
    `Papers.arxiv_2609_31783.counterexample_algebraicPrimePower_q_zero`,
    `Papers.arxiv_2609_31783.not_algebraicPrimePower_without_two_le`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31783

/-! ### 1. Quadratic binomial inequality -/

section LemmaA

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [show 2 * q * (2 * q - 1) = 2 * (q * (2 * q - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · simp only [Nat.add_sub_cancel]
    rw [show (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

/-- Ordered-pair form of `SteinerBetti.lemmaA`: for `4 ≤ k` and `k + 2 ≤ r ≤ (k - 1) ^ 2`,
`r * (r - 1) < (r - k + 2) * (k * (k - 1))`. -/
theorem lemmaA_mul {k r : ℕ} (hk : 4 ≤ k) (hrlo : k + 2 ≤ r) (hrhi : r ≤ (k - 1) ^ 2) :
    r * (r - 1) < (r - k + 2) * (k * (k - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrlo
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hrhi
  have hk1 : 4 + d - 1 = 3 + d := by omega
  have hr1 : 4 + d + 2 + a - 1 = 5 + d + a := by omega
  have hrk : 4 + d + 2 + a - (4 + d) + 2 = 4 + a := by omega
  rw [hk1] at hb ⊢
  rw [hr1, hrk]
  have hmul : (2 + a) * (3 + d) ^ 2 = (2 + a) * (4 + d + 2 + a + b) :=
    congrArg ((2 + a) * ·) hb
  have hring1 : (4 + a) * ((4 + d) * (3 + d)) + (2 + a) * (4 + d + 2 + a) =
      (4 + d + 2 + a) * (5 + d + a) + (3 + d) * (4 + d) + (2 + a) * (3 + d) ^ 2 := by ring
  have hring2 : (2 + a) * (4 + d + 2 + a + b) =
      (2 + a) * (4 + d + 2 + a) + (2 + a) * b := by ring
  have hpos : 0 < (3 + d) * (4 + d) := by positivity
  omega

/-- For `4 ≤ k` and `k + 2 ≤ r ≤ (k - 1) ^ 2`, `(r - k + 2) * k.choose 2 > r.choose 2`. -/
theorem lemmaA {k r : ℕ} (hk : 4 ≤ k) (hrlo : k + 2 ≤ r) (hrhi : r ≤ (k - 1) ^ 2) :
    (r - k + 2) * k.choose 2 > r.choose 2 := by
  have hmul := lemmaA_mul hk hrlo hrhi
  have h2 : 2 * r.choose 2 < 2 * ((r - k + 2) * k.choose 2) := by
    calc
      2 * r.choose 2 = r * (r - 1) := two_mul_choose_two r
      _ < (r - k + 2) * (k * (k - 1)) := hmul
      _ = (r - k + 2) * (2 * k.choose 2) := by rw [two_mul_choose_two k]
      _ = 2 * ((r - k + 2) * k.choose 2) := by ring
  omega

end LemmaA

/-! ### 2. Threshold block-count bound at `n = (k - 1) ^ 2` -/

section LemmaB

private lemma nat_mul_pred_cast_rat (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
  rcases m with _ | c <;> simp

private lemma sq_pred_identities {k n : ℕ} (hk : 3 ≤ k) (hn : n = (k - 1) ^ 2) :
    n - k + 1 = (k - 1) * (k - 2) ∧ n * (n - 1) = k * (k - 1) * (n - k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk1 : 3 + d - 1 = 2 + d := by omega
  have hk2 : 3 + d - 2 = 1 + d := by omega
  rw [hk1] at hn ⊢
  rw [hk2]
  subst hn
  have hsq : (2 + d) ^ 2 = 4 + 4 * d + d ^ 2 := by ring
  have hsub1 : (2 + d) ^ 2 - (3 + d) + 1 = 2 + 3 * d + d ^ 2 := by omega
  have hsub2 : (2 + d) ^ 2 - 1 = 3 + 4 * d + d ^ 2 := by omega
  rw [hsub1, hsub2]
  exact ⟨by ring, by ring⟩

private lemma card_le_two_of_card_eq_succ {V : Type*} [Fintype V] {k : ℕ}
    {B : Finset (Finset V)} (hk : 3 ≤ k) (hcardV : Fintype.card V = k + 1)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    #B ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by omega : 0 < #B)
  have herase : 1 < #(B.erase m₁) := by
    rw [Finset.card_erase_of_mem hm₁]
    omega
  obtain ⟨m₂, hm₂_er, m₃, hm₃_er, hm₂₃⟩ := Finset.one_lt_card.mp herase
  obtain ⟨hm₂₁, hm₂⟩ := Finset.mem_erase.mp hm₂_er
  obtain ⟨hm₃₁, hm₃⟩ := Finset.mem_erase.mp hm₃_er
  have hnot_sub : ¬ m₁ ⊆ m₂ := fun hsub ↦
    hm₂₁.symm (Finset.eq_of_subset_of_card_le hsub (by rw [hunif m₁ hm₁, hunif m₂ hm₂]))
  obtain ⟨z, hzm₁, hzm₂⟩ := Finset.not_subset.mp hnot_sub
  have hins_sub : insert z m₂ ⊆ m₁ ∪ m₂ :=
    Finset.insert_subset (Finset.mem_union_left m₂ hzm₁) Finset.subset_union_right
  have hunion_ge : k + 1 ≤ #(m₁ ∪ m₂) := by
    have hle := Finset.card_le_card hins_sub
    rwa [Finset.card_insert_of_notMem hzm₂, hunif m₂ hm₂] at hle
  have hunion_le : #(m₁ ∪ m₂) ≤ k + 1 := by
    simpa [hcardV] using Finset.card_le_univ (m₁ ∪ m₂)
  have hunion_univ : m₁ ∪ m₂ = Finset.univ :=
    Finset.eq_univ_of_card (m₁ ∪ m₂) (by omega)
  let C : Finset (Finset V) := {m₁, m₂}
  have hCsub : C ⊆ B.erase m₃ := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc₂
    · exact Finset.mem_erase.mpr ⟨hm₃₁.symm, hm₁⟩
    · rw [Finset.mem_singleton.mp hc₂]
      exact Finset.mem_erase.mpr ⟨hm₂₃, hm₂⟩
  have hCcard : #C ≤ k - 1 := by
    have hle2 : #C ≤ 2 := (Finset.card_insert_le m₁ {m₂}).trans (by simp)
    omega
  have hbiUnion : C.biUnion id = Finset.univ := by
    simpa [C] using hunion_univ
  have hcov : m₃ ⊆ C.biUnion id := hbiUnion ▸ Finset.subset_univ m₃
  exact (Finset.isCoverFree_iff.mp hcf).2 m₃ hm₃ C hCsub hCcard hcov

private lemma card_le_add_two_of_four_le {k m : ℕ} (hk : 4 ≤ k)
    (hm : k + 1 + m ≤ (k - 1) ^ 2) {V : Type*} [Fintype V]
    {B : Finset (Finset V)} (hcardV : Fintype.card V = k + 1 + m)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    #B ≤ m + 2 := by
  classical
  induction m generalizing V with
  | zero =>
    exact card_le_two_of_card_eq_succ (by omega) (by simpa using hcardV) hunif hcf
  | succ d ih =>
    by_contra hgt
    have hB_ge : (k + 1 + (d + 1)) - k + 2 ≤ #B := by omega
    by_cases hpair : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1
    · have hle := card_mul_le_of_card_inter_le_one hcardV hunif hpair
      have hlt := lemmaA_mul hk (by omega : k + 2 ≤ k + 1 + (d + 1)) hm
      have hmul_ge : ((k + 1 + (d + 1)) - k + 2) * (k * (k - 1)) ≤ #B * (k * (k - 1)) :=
        Nat.mul_le_mul_right (k * (k - 1)) hB_ge
      omega
    · push Not at hpair
      obtain ⟨m₁, hm₁, m₂, hm₂, hne, hinter⟩ := hpair
      obtain ⟨b₀, hb₀, x, hxb₀, hxpriv⟩ :=
        exists_block_isPrivatePoint_of_two_le_card_inter hcf hunif hm₁ hm₂ hne hinter
      obtain ⟨B', hcardB', hunifB', hcfB', hcardV'⟩ :=
        erase_privatePoint_reduce hunif hb₀ hxb₀ hxpriv
      have hle' := ih (by omega) (by omega) hunifB' (hcfB' hcf)
      omega

/-- On an `n`-element type `V` with `3 ≤ k` and `n = (k - 1) ^ 2`, every `(k - 1)`-cover-free
`k`-uniform family `B` satisfies `#B ≤ n - k + 1`. -/
theorem lemmaB_sub_fintype {V : Type*} [Fintype V] {n k : ℕ}
    {B : Finset (Finset V)} (hk : 3 ≤ k) (hn_card : Fintype.card V = n)
    (hn : n = (k - 1) ^ 2) (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    #B ≤ n - k + 1 := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk4
  · subst hn
    have hle := (lemma9_fintype hn_card hunif hcf).1
    omega
  · have hk_le_sq : k + 1 ≤ n := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
      have hk1 : 4 + d - 1 = 3 + d := by omega
      rw [hk1] at hn
      have hsq : (3 + d) ^ 2 = 9 + 6 * d + d ^ 2 := by ring
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_le_sq
    have hle := card_le_add_two_of_four_le hk4 (by omega) hn_card hunif hcf
    omega

/-- On an `n`-element type `V` with `3 ≤ k` and `n = (k - 1) ^ 2`, every `(k - 1)`-cover-free
`k`-uniform family `B` satisfies `k * (k - 1) * #B ≤ n * (n - 1)`. -/
theorem lemmaB_fintype {V : Type*} [Fintype V] {n k : ℕ}
    {B : Finset (Finset V)} (hk : 3 ≤ k) (hn_card : Fintype.card V = n)
    (hn : n = (k - 1) ^ 2) (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    k * (k - 1) * #B ≤ n * (n - 1) := by
  have hsub := lemmaB_sub_fintype hk hn_card hn hunif hcf
  have hmul := (sq_pred_identities hk hn).2
  rw [hmul]
  exact Nat.mul_le_mul_left (k * (k - 1)) hsub

/-- For any `(k - 1)`-cover-free `k`-uniform family `B` on `Fin n` with `3 ≤ k` and
`n = (k - 1) ^ 2`, `k * (k - 1)` divides `n * (n - 1)` and `#B` is bounded above by
`n * (n - 1) / (k * (k - 1)) = n - k + 1` (equivalently `k * (k - 1) * #B ≤ n * (n - 1)`). -/
theorem lemmaB {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 3 ≤ k) (hn : n = (k - 1) ^ 2)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    k * (k - 1) ∣ n * (n - 1) ∧
      #B ≤ n * (n - 1) / (k * (k - 1)) ∧
      #B ≤ n - k + 1 ∧
      k * (k - 1) * #B ≤ n * (n - 1) := by
  have hsub := lemmaB_sub_fintype hk (Fintype.card_fin n) hn hunif hcf
  have hmul_B := lemmaB_fintype hk (Fintype.card_fin n) hn hunif hcf
  have hmul := (sq_pred_identities hk hn).2
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hdiv_eq : n * (n - 1) / (k * (k - 1)) = n - k + 1 := by
    rw [hmul, Nat.mul_div_cancel_left _ hpos]
  exact ⟨⟨n - k + 1, hmul⟩, hdiv_eq ▸ hsub, hsub, hmul_B⟩

/-- Rational-division form of `SteinerBetti.lemmaB`: for `3 ≤ k` and `n = (k - 1) ^ 2`, any
`(k - 1)`-cover-free `k`-uniform family `B` on `Fin n` satisfies
`(#B : ℚ) ≤ (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ)`. -/
theorem lemmaB_rat {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 3 ≤ k) (hn : n = (k - 1) ^ 2)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    (#B : ℚ) ≤ (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ) := by
  have hle := (lemmaB hk hn hunif hcf).2.2.2
  have hpos_nat : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_rat : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := by
    rw [← nat_mul_pred_cast_rat k]
    exact Nat.cast_pos.mpr hpos_nat
  rw [le_div_iff₀ hpos_rat, ← nat_mul_pred_cast_rat n, ← nat_mul_pred_cast_rat k]
  have hcast : ((k * (k - 1) * #B : ℕ) : ℚ) ≤ ((n * (n - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hle
  linarith [show ((k * (k - 1) * #B : ℕ) : ℚ) = (#B : ℚ) * ((k * (k - 1) : ℕ) : ℚ) by
    push_cast; ring]

end LemmaB

/-! ### 3. General cover-free bound and Steiner `2`-design equality rigidity -/

section TheoremC

/-- On an `n`-element type `V` with `3 ≤ k` and `(k - 1) ^ 2 ≤ n`, every `(k - 1)`-cover-free
`k`-uniform family `B` satisfies `k * (k - 1) * #B ≤ n * (n - 1)`, and when `(k - 1) ^ 2 < n`
equality `k * (k - 1) * #B = n * (n - 1)` implies that distinct blocks share at most `1` point. -/
theorem theoremC_fintype {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {B : Finset (Finset V)} (hk : 3 ≤ k) (hn_card : Fintype.card V = n)
    (hn : (k - 1) ^ 2 ≤ n) (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    k * (k - 1) * #B ≤ n * (n - 1) ∧
      ((k - 1) ^ 2 < n → k * (k - 1) * #B = n * (n - 1) →
        ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m generalizing V with
  | zero =>
    exact ⟨lemmaB_fintype hk hn_card (by omega) hunif hcf, fun hlt ↦ absurd hlt (by omega)⟩
  | succ d ih =>
    by_cases hpair : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → #(m₁ ∩ m₂) ≤ 1
    · have hle := card_mul_le_of_card_inter_le_one hn_card hunif hpair
      rw [mul_comm] at hle
      exact ⟨hle, fun _ _ ↦ hpair⟩
    · push Not at hpair
      obtain ⟨m₁, hm₁, m₂, hm₂, hne, hinter⟩ := hpair
      obtain ⟨b₀, hb₀, x, hxb₀, hxpriv⟩ :=
        exists_block_isPrivatePoint_of_two_le_card_inter hcf hunif hm₁ hm₂ hne hinter
      obtain ⟨B', hcardB', hunifB', hcfB', hcardV'⟩ :=
        erase_privatePoint_reduce hunif hb₀ hxb₀ hxpriv
      have hcardV'_eq : Fintype.card {y : V // y ≠ x} = (k - 1) ^ 2 + d := by omega
      have hih := (ih hunifB' (hcfB' hcf) hcardV'_eq (by omega)).1
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hc1 : 3 + c - 1 = 2 + c := by omega
      rw [hc1] at hih ⊢
      set n' := (2 + c) ^ 2 + d
      have hn'4 : 4 ≤ n' := by
        have hsq : (2 + c) ^ 2 = 4 + 4 * c + c ^ 2 := by ring
        omega
      have hstep : n' * (n' - 1) + (3 + c) * (2 + c) + (2 + 3 * c + c ^ 2 + 2 * d) =
          (n' + 1) * (n' + 1 - 1) := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n' by omega)
        have hn'_sub : n' - 1 = u := by omega
        have hn'1_sub : n' + 1 - 1 = n' := by omega
        rw [hn'_sub, hn'1_sub]
        have hu_eq : n' = 1 + u := hu
        nlinarith [show n' = (2 + c) ^ 2 + d by rfl]
      have hmul_B : (3 + c) * (2 + c) * #B =
          (3 + c) * (2 + c) * #B' + (3 + c) * (2 + c) := by
        rw [← hcardB']
        ring
      have hstrict : (3 + c) * (2 + c) * #B <
          ((2 + c) ^ 2 + (d + 1)) * ((2 + c) ^ 2 + (d + 1) - 1) := by
        have hn_eq : (2 + c) ^ 2 + (d + 1) = n' + 1 := by omega
        rw [hn_eq]
        omega
      exact ⟨by omega, fun _ heq ↦ absurd heq hstrict.ne⟩

/-- For `3 ≤ k` and `(k - 1) ^ 2 ≤ n`, any `(k - 1)`-cover-free `k`-uniform family `B` on `Fin n`
satisfies `k * (k - 1) * #B ≤ n * (n - 1)`, and if `(k - 1) ^ 2 < n` and
`k * (k - 1) * #B = n * (n - 1)`, then `B` is a Steiner system `S(2, k, n)`. -/
theorem theoremC {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 3 ≤ k) (hn : (k - 1) ^ 2 ≤ n)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    k * (k - 1) * #B ≤ n * (n - 1) ∧
      ((k - 1) ^ 2 < n → k * (k - 1) * #B = n * (n - 1) → IsSteinerSystem 2 k B) := by
  obtain ⟨hle, hpair⟩ := theoremC_fintype hk (Fintype.card_fin n) hn hunif hcf
  refine ⟨hle, fun hn_gt heq ↦ ?_⟩
  exact isSteinerSystem_two_of_card_inter_le_one hunif (by rw [mul_comm]; exact heq)
    (hpair hn_gt heq)

/-- Natural-division formulation of `SteinerBetti.theoremC`, guarding exactness of the equality
hypothesis with `k * (k - 1) ∣ n * (n - 1)`. -/
theorem theoremC_div {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 3 ≤ k) (hn : (k - 1) ^ 2 ≤ n)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    #B ≤ n * (n - 1) / (k * (k - 1)) ∧
      ((k - 1) ^ 2 < n → k * (k - 1) ∣ n * (n - 1) →
        #B = n * (n - 1) / (k * (k - 1)) → IsSteinerSystem 2 k B) := by
  obtain ⟨hle, hS⟩ := theoremC hk hn hunif hcf
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨(Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm]), fun hn_gt hdiv hcard ↦ ?_⟩
  apply hS hn_gt
  rw [hcard, Nat.mul_div_cancel' hdiv]

/-- Rational-division formulation of `SteinerBetti.theoremC`:
`(#B : ℚ) ≤ (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ)`, with equality when `(k - 1) ^ 2 < n` implying
`IsSteinerSystem 2 k B`. -/
theorem theoremC_rat {n k : ℕ} {B : Finset (Finset (Fin n))} (hk : 3 ≤ k) (hn : (k - 1) ^ 2 ≤ n)
    (hunif : ∀ b ∈ B, #b = k) (hcf : B.IsCoverFree (k - 1)) :
    (#B : ℚ) ≤ (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ) ∧
      ((k - 1) ^ 2 < n → (#B : ℚ) = (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ) →
        IsSteinerSystem 2 k B) := by
  obtain ⟨hle, hS⟩ := theoremC hk hn hunif hcf
  have hpos_nat : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_rat : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := by
    rw [← nat_mul_pred_cast_rat k]
    exact Nat.cast_pos.mpr hpos_nat
  refine ⟨?_, fun hn_gt hrat ↦ hS hn_gt ?_⟩
  · rw [le_div_iff₀ hpos_rat, ← nat_mul_pred_cast_rat n, ← nat_mul_pred_cast_rat k]
    have hcast : ((k * (k - 1) * #B : ℕ) : ℚ) ≤ ((n * (n - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hle
    linarith [show ((k * (k - 1) * #B : ℕ) : ℚ) = (#B : ℚ) * ((k * (k - 1) : ℕ) : ℚ) by
      push_cast; ring]
  · apply Nat.cast_injective (R := ℚ)
    rw [nat_mul_pred_cast_rat n]
    have hmul_q : (#B : ℚ) * ((k : ℚ) * ((k : ℚ) - 1)) = (n : ℚ) * ((n : ℚ) - 1) :=
      (div_eq_iff hpos_rat.ne').mp hrat.symm |>.symm
    calc
      ((k * (k - 1) * #B : ℕ) : ℚ) = (#B : ℚ) * ((k * (k - 1) : ℕ) : ℚ) := by push_cast; ring
      _ = (#B : ℚ) * ((k : ℚ) * ((k : ℚ) - 1)) := by rw [nat_mul_pred_cast_rat k]
      _ = (n : ℚ) * ((n : ℚ) - 1) := hmul_q

end TheoremC

/-! ### 4. Total Betti number characterization of general `S(2, k, n)` -/

section TheoremD

/-- For `3 ≤ k`, `(k - 1) ^ 2 < n`, and any `k`-uniform family `B` on `Fin n`, `B` is a Steiner
system `S(2, k, n)` if and only if `k * (k - 1) ∣ n * (n - 1)`,
`b₁(S_n / M_B) = n * (n - 1) / (k * (k - 1))`, and
`b_{k-1}(S_n / M_B) = (n * (n - 1) / (k * (k - 1))).choose (k - 1)`. -/
theorem theoremD {n k : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (hn : (k - 1) ^ 2 < n) (hunif : ∀ b ∈ B, #b = k) :
    IsSteinerSystem 2 k B ↔
      k * (k - 1) ∣ n * (n - 1) ∧
        bettiNumber K (blockIdeal K B) 1 = n * (n - 1) / (k * (k - 1)) ∧
        bettiNumber K (blockIdeal K B) (k - 1) =
          (n * (n - 1) / (k * (k - 1))).choose (k - 1) := by
  constructor
  · intro hB
    obtain ⟨hdiv, hbetti⟩ := theorem7 K (by omega : 2 ≤ k) hB
    refine ⟨hdiv, ?_, hbetti (k - 1) le_rfl⟩
    simpa [Nat.choose_one_right] using hbetti 1 (by omega)
  · rintro ⟨hdiv, hb1, hbk⟩
    have hcard_eq : #B = n * (n - 1) / (k * (k - 1)) := by
      rw [← bettiNumber_blockIdeal_one K (by omega : 1 ≤ k) hunif, hb1]
    have hmul : k * (k - 1) * #B = n * (n - 1) := by
      rw [hcard_eq, Nat.mul_div_cancel' hdiv]
    have hcard_ge : (k - 1) + 1 ≤ #B := by
      have hlt_mul : k * (k - 1) * (k - 1) < k * (k - 1) * #B := by
        rw [hmul]
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hc1 : 3 + c - 1 = 2 + c := by omega
        rw [hc1] at hn ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show (2 + c) ^ 2 + 1 ≤ n by omega)
        have hsub : (2 + c) ^ 2 + 1 + d - 1 = (2 + c) ^ 2 + d := by omega
        rw [hsub]
        nlinarith [sq_nonneg c]
      have hlt_B : k - 1 < #B := Nat.lt_of_mul_lt_mul_left hlt_mul
      omega
    have hcf : B.IsCoverFree (k - 1) := by
      rw [lemma5_blockIdeal_of_le (K := K) hunif hcard_ge, hcard_eq]
      exact hbk
    exact (theoremC hk (by omega) hunif hcf).2 hn hmul

/-- Division-free formulation of `SteinerBetti.theoremD`: for `3 ≤ k`, `(k - 1) ^ 2 < n`, and
`k`-uniform `B`, `B` is an `S(2, k, n)` if and only if
`k * (k - 1) * b₁(S_n / M_B) = n * (n - 1)` and `b_{k-1}(S_n / M_B) = b₁.choose (k - 1)`. -/
theorem theoremD_mul {n k : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (hn : (k - 1) ^ 2 < n) (hunif : ∀ b ∈ B, #b = k) :
    IsSteinerSystem 2 k B ↔
      k * (k - 1) * bettiNumber K (blockIdeal K B) 1 = n * (n - 1) ∧
        bettiNumber K (blockIdeal K B) (k - 1) =
          (bettiNumber K (blockIdeal K B) 1).choose (k - 1) := by
  rw [theoremD K hk hn hunif]
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨hdiv, hb1, hbk⟩
    exact ⟨by rw [hb1, Nat.mul_div_cancel' hdiv], by rw [hb1, hbk]⟩
  · rintro ⟨hmul, hbk⟩
    have hdiv : k * (k - 1) ∣ n * (n - 1) := ⟨bettiNumber K (blockIdeal K B) 1, hmul.symm⟩
    have hb1 : bettiNumber K (blockIdeal K B) 1 = n * (n - 1) / (k * (k - 1)) := by
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    exact ⟨hdiv, hb1, by rwa [← hb1]⟩

/-- Rational-division formulation of `SteinerBetti.theoremD`: for `3 ≤ k`, `(k - 1) ^ 2 < n`, and
`k`-uniform `B`, `B` is an `S(2, k, n)` if and only if
`(b₁(S_n / M_B) : ℚ) = (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ)` and
`b_{k-1}(S_n / M_B) = b₁.choose (k - 1)`. -/
theorem theoremD_rat {n k : ℕ} (K : Type*) [Field K] {B : Finset (Finset (Fin n))}
    (hk : 3 ≤ k) (hn : (k - 1) ^ 2 < n) (hunif : ∀ b ∈ B, #b = k) :
    IsSteinerSystem 2 k B ↔
      (bettiNumber K (blockIdeal K B) 1 : ℚ) =
        (n * (n - 1) : ℚ) / (k * (k - 1) : ℚ) ∧
        bettiNumber K (blockIdeal K B) (k - 1) =
          (bettiNumber K (blockIdeal K B) 1).choose (k - 1) := by
  rw [theoremD_mul K hk hn hunif]
  refine and_congr_left fun _ ↦ ?_
  set b₁ := bettiNumber K (blockIdeal K B) 1
  have hpos_nat : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_rat : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := by
    rw [← nat_mul_pred_cast_rat k]
    exact Nat.cast_pos.mpr hpos_nat
  constructor
  · intro hmul
    rw [eq_div_iff hpos_rat.ne', ← nat_mul_pred_cast_rat n, ← nat_mul_pred_cast_rat k]
    calc
      (b₁ : ℚ) * ((k * (k - 1) : ℕ) : ℚ) = ((k * (k - 1) * b₁ : ℕ) : ℚ) := by push_cast; ring
      _ = ((n * (n - 1) : ℕ) : ℚ) := by rw [hmul]
  · intro hrat
    apply Nat.cast_injective (R := ℚ)
    rw [nat_mul_pred_cast_rat n]
    have hmul_q : (b₁ : ℚ) * ((k : ℚ) * ((k : ℚ) - 1)) = (n : ℚ) * ((n : ℚ) - 1) :=
      (div_eq_iff hpos_rat.ne').mp hrat.symm |>.symm
    calc
      ((k * (k - 1) * b₁ : ℕ) : ℚ) = (b₁ : ℚ) * ((k * (k - 1) : ℕ) : ℚ) := by push_cast; ring
      _ = (b₁ : ℚ) * ((k : ℚ) * ((k : ℚ) - 1)) := by rw [nat_mul_pred_cast_rat k]
      _ = (n : ℚ) * ((n : ℚ) - 1) := hmul_q

/-- Concrete `PG(2, 3)` (`q = 3`, `k = 4`, `n = 13 > 9`) witness for `SteinerBetti.theoremD`:
over any field `K`, there exists a Steiner system `S(2, 4, 13)` on `Fin 13` whose block ideal has
total Betti numbers `b₁ = 13` and `b₃ = 286 = 13.choose 3`. -/
theorem witness_pg23_theoremD (K : Type*) [Field K] :
    ∃ B : Finset (Finset (Fin 13)),
      IsSteinerSystem 2 4 B ∧
        bettiNumber K (blockIdeal K B) 1 = 13 ∧
        bettiNumber K (blockIdeal K B) 3 = 286 := by
  obtain ⟨⟨B, hdes⟩, _, _⟩ := Configuration.exists_isTDesign_three_and_isPrimePow
  have hS : IsSteinerSystem 2 4 B := (isSteinerSystem_def 2 4 B).mpr hdes
  have hunif : ∀ b ∈ B, #b = 4 := fun b hb ↦ hS.card_block hb
  obtain ⟨_, hb1, hb3⟩ := (theoremD K (by decide : 3 ≤ 4) (by decide : (4 - 1) ^ 2 < 13) hunif).mp
    hS
  exact ⟨B, hS, by rw [hb1], by rw [hb3]; decide⟩

end TheoremD

/-! ### 5. Uniform squarefree monomial ideals and the Algebraic Prime Power Conjecture -/

section AlgebraicPrimePower

/-- An ideal `M` of `MvPolynomial (Fin n) K` is a *uniform squarefree monomial ideal of degree `d`*
if `M = blockIdeal K B` for some `d`-uniform family `B : Finset (Finset (Fin n))` (that is, `M` is
generated by squarefree monomials of uniform degree `d`). -/
def IsUniformSquarefreeMonomialIdeal {n : ℕ} (K : Type*) [CommSemiring K] (d : ℕ)
    (M : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ B : Finset (Finset (Fin n)), (∀ b ∈ B, #b = d) ∧ M = blockIdeal K B

/-- Definitional unfolding of `SteinerBetti.IsUniformSquarefreeMonomialIdeal`. -/
theorem isUniformSquarefreeMonomialIdeal_def {n : ℕ} (K : Type*) [CommSemiring K] (d : ℕ)
    (M : Ideal (MvPolynomial (Fin n) K)) :
    IsUniformSquarefreeMonomialIdeal K d M ↔
      ∃ B : Finset (Finset (Fin n)), (∀ b ∈ B, #b = d) ∧ M = blockIdeal K B := Iff.rfl

/-- Equivalence between `SteinerBetti.IsUniformSquarefreeMonomialIdeal` and generation by an
arbitrary set `S : Set (Finset (Fin n))` of `d`-subsets via `MvPolynomial.squarefreeMonomial`. -/
theorem isUniformSquarefreeMonomialIdeal_iff_exists_set {n d : ℕ} {K : Type*} [CommSemiring K]
    {M : Ideal (MvPolynomial (Fin n) K)} :
    IsUniformSquarefreeMonomialIdeal K d M ↔
      ∃ S : Set (Finset (Fin n)),
        (∀ b ∈ S, #b = d) ∧ M = Ideal.span (MvPolynomial.squarefreeMonomial K '' S) := by
  rw [isUniformSquarefreeMonomialIdeal_def]
  constructor
  · rintro ⟨B, hunif, rfl⟩
    exact ⟨(B : Set (Finset (Fin n))), fun b hb ↦ hunif b hb, blockIdeal_def K B⟩
  · rintro ⟨S, hunif, hM⟩
    refine ⟨S.toFinite.toFinset, fun b hb ↦ hunif b (S.toFinite.mem_toFinset.mp hb), ?_⟩
    rw [blockIdeal_def, S.toFinite.coe_toFinset, hM]

private lemma sum_support_finset_sum_single_one {n : ℕ} (b : Finset (Fin n)) :
    ∑ i ∈ (b.sum fun v ↦ Finsupp.single v (1 : ℕ)).support,
      (b.sum fun v ↦ Finsupp.single v (1 : ℕ)) i = #b := by
  rw [MvPolynomial.support_finset_sum_single_one]
  have hval : ∀ i ∈ b, (b.sum fun v ↦ Finsupp.single v (1 : ℕ)) i = 1 := fun i hi ↦ by
    rw [Finset.sum_apply', Finset.sum_eq_single i]
    · simp
    · intro v _ hvi
      exact Finsupp.single_eq_of_ne hvi.symm
    · exact fun hnot ↦ False.elim (hnot hi)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_one]

/-- Over a nontrivial commutative semiring `K`, `M` is a uniform squarefree monomial ideal of
degree `d` if and only if `M` is a squarefree monomial ideal and every minimal monomial exponent
`α ∈ minimalMonomialFinset M` has support cardinality `#α.support = d`. -/
theorem isUniformSquarefreeMonomialIdeal_iff_minimalMonomialFinset {n d : ℕ}
    {K : Type*} [CommSemiring K] [Nontrivial K]
    {M : Ideal (MvPolynomial (Fin n) K)} :
    IsUniformSquarefreeMonomialIdeal K d M ↔
      MvPolynomial.IsSquarefreeMonomialIdeal M ∧
        ∀ α ∈ MvPolynomial.minimalMonomialFinset M, #α.support = d := by
  rw [isUniformSquarefreeMonomialIdeal_def]
  constructor
  · rintro ⟨B, hunif, rfl⟩
    have hanti : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))) := fun b₁ hb₁ b₂ hb₂ hne hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hunif b₁ hb₁, hunif b₂ hb₂]))
    refine ⟨isSquarefreeMonomialIdeal_blockIdeal K B, fun α hα ↦ ?_⟩
    rw [blockIdeal_def, MvPolynomial.minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B
      hanti, Finset.mem_image] at hα
    obtain ⟨b, hbB, rfl⟩ := hα
    rw [MvPolynomial.support_finset_sum_single_one, hunif b hbB]
  · rintro ⟨hsqf, hdeg⟩
    obtain ⟨s, hs⟩ := MvPolynomial.isSquarefreeMonomialIdeal_iff.mp hsqf
    have hspan : M = Ideal.span ((fun β : Fin n →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) ''
        ((fun b : Finset (Fin n) ↦ b.sum fun v ↦ Finsupp.single v 1) '' s)) := by
      rw [hs, Set.image_image]
      congr 1
      ext p
      simp only [Set.mem_image]
      exact exists_congr fun b ↦ and_congr_right fun _ ↦
        by rw [MvPolynomial.squarefreeMonomial_eq_monomial]
    have hind : ∀ α ∈ MvPolynomial.minimalMonomialFinset M,
        α = α.support.sum fun v ↦ Finsupp.single v 1 := fun α hα ↦ by
      obtain ⟨b, _, rfl⟩ := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
        hspan (MvPolynomial.mem_minimalMonomialFinset_iff.mp hα)
      rw [MvPolynomial.support_finset_sum_single_one]
    let B : Finset (Finset (Fin n)) := (MvPolynomial.minimalMonomialFinset M).image Finsupp.support
    refine ⟨B, ?_, ?_⟩
    · intro b hb
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hb
      exact hdeg α hα
    · conv_lhs => rw [hsqf.isMonomialIdeal.eq_span_minimalMonomialFinset]
      rw [blockIdeal_def]
      congr 1
      ext p
      simp only [Set.mem_image, Finset.mem_coe, B, Finset.mem_image]
      refine ⟨fun ⟨α, hα, hp⟩ ↦ ⟨α.support, ⟨α, hα, rfl⟩, ?_⟩, ?_⟩
      · rw [MvPolynomial.squarefreeMonomial_eq_monomial, ← hind α hα, hp]
      · rintro ⟨b, ⟨α, hα, hb⟩, hp⟩
        refine ⟨α, hα, ?_⟩
        subst hb
        rw [MvPolynomial.squarefreeMonomial_eq_monomial, ← hind α hα] at hp
        exact hp

/-- Over a nontrivial commutative semiring `K`, `M` is a uniform squarefree monomial ideal of
degree `d` if and only if `M` is a squarefree monomial ideal and every minimal monomial exponent
`α ∈ minimalMonomialFinset M` has total degree `∑ i ∈ α.support, α i = d`. -/
theorem isUniformSquarefreeMonomialIdeal_iff_degree {n d : ℕ}
    {K : Type*} [CommSemiring K] [Nontrivial K]
    {M : Ideal (MvPolynomial (Fin n) K)} :
    IsUniformSquarefreeMonomialIdeal K d M ↔
      MvPolynomial.IsSquarefreeMonomialIdeal M ∧
        ∀ α ∈ MvPolynomial.minimalMonomialFinset M, ∑ i ∈ α.support, α i = d := by
  rw [isUniformSquarefreeMonomialIdeal_iff_minimalMonomialFinset]
  refine and_congr_right fun hsqf ↦ forall₂_congr fun α hα ↦ ?_
  obtain ⟨s, hs⟩ := MvPolynomial.isSquarefreeMonomialIdeal_iff.mp hsqf
  have hspan : M = Ideal.span ((fun β : Fin n →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) ''
      ((fun b : Finset (Fin n) ↦ b.sum fun v ↦ Finsupp.single v 1) '' s)) := by
    rw [hs, Set.image_image]
    congr 1
    ext p
    simp only [Set.mem_image]
    exact exists_congr fun b ↦ and_congr_right fun _ ↦
      by rw [MvPolynomial.squarefreeMonomial_eq_monomial]
  obtain ⟨b, _, rfl⟩ := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
    hspan (MvPolynomial.mem_minimalMonomialFinset_iff.mp hα)
  dsimp only
  have hsum := sum_support_finset_sum_single_one b
  rw [MvPolynomial.support_finset_sum_single_one b] at hsum ⊢
  rw [hsum]

/-- Two-Betti **Algebraic Prime Power Conjecture** over a field `K` (guarded by `2 ≤ q`): if `2 ≤ q`
and a monomial ideal `M` of `MvPolynomial (Fin (q ^ 2 + q + 1)) K` generated by squarefree monomials
of degree `q + 1` has `b₁(S / M) = q ^ 2 + q + 1` and `b_q(S / M) = (q ^ 2 + q + 1).choose q`, then
`q` is a prime power (`IsPrimePow q`). -/
def AlgebraicPrimePowerStatement (K : Type*) [Field K] : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
      IsUniformSquarefreeMonomialIdeal K (q + 1) M →
      bettiNumber K M 1 = q ^ 2 + q + 1 →
      bettiNumber K M q = (q ^ 2 + q + 1).choose q →
      IsPrimePow q

/-- Definitional unfolding of `SteinerBetti.AlgebraicPrimePowerStatement`. -/
theorem algebraicPrimePowerStatement_def (K : Type*) [Field K] :
    AlgebraicPrimePowerStatement K ↔
      ∀ q : ℕ, 2 ≤ q →
        ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
          IsUniformSquarefreeMonomialIdeal K (q + 1) M →
          bettiNumber K M 1 = q ^ 2 + q + 1 →
          bettiNumber K M q = (q ^ 2 + q + 1).choose q →
          IsPrimePow q := Iff.rfl

/-- All-degrees **Algebraic Prime Power Conjecture** over a field `K` (guarded by `2 ≤ q`): if
`2 ≤ q` and a monomial ideal `M` of `MvPolynomial (Fin (q ^ 2 + q + 1)) K` generated by
squarefree monomials of degree `q + 1` satisfies `b_s(S / M) = (q ^ 2 + q + 1).choose s` for all
`s ≤ q`, then `q` is a prime power (`IsPrimePow q`). -/
def AlgebraicPrimePowerAbstractStatement (K : Type*) [Field K] : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
      IsUniformSquarefreeMonomialIdeal K (q + 1) M →
      (∀ s ≤ q, bettiNumber K M s = (q ^ 2 + q + 1).choose s) →
      IsPrimePow q

/-- Definitional unfolding of `SteinerBetti.AlgebraicPrimePowerAbstractStatement`. -/
theorem algebraicPrimePowerAbstractStatement_def (K : Type*) [Field K] :
    AlgebraicPrimePowerAbstractStatement K ↔
      ∀ q : ℕ, 2 ≤ q →
        ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
          IsUniformSquarefreeMonomialIdeal K (q + 1) M →
          (∀ s ≤ q, bettiNumber K M s = (q ^ 2 + q + 1).choose s) →
          IsPrimePow q := Iff.rfl

private lemma plane_order_mul_identities (q : ℕ) :
    (q + 1) * (q + 1 - 1) * (q ^ 2 + q + 1) =
      (q ^ 2 + q + 1) * (q ^ 2 + q + 1 - 1) := by
  simp only [Nat.add_sub_cancel]
  ring

/-- Over every field `K`, `SteinerBetti.AlgebraicPrimePowerStatement K` is equivalent to the
canonical combinatorial `Configuration.PrimePowerConjecture`. -/
theorem algebraicPrimePowerStatement_iff_primePowerConjecture (K : Type*) [Field K] :
    AlgebraicPrimePowerStatement K ↔ Configuration.PrimePowerConjecture := by
  rw [algebraicPrimePowerStatement_def, Configuration.primePowerConjecture_iff_isTDesign]
  constructor
  · intro hAlg q hq ⟨B, hdes⟩
    have hS : IsSteinerSystem 2 (q + 1) B := (isSteinerSystem_def 2 (q + 1) B).mpr hdes
    have hunif : ∀ b ∈ B, #b = q + 1 := fun b hb ↦ hS.card_block hb
    have hk : 3 ≤ q + 1 := by omega
    have hn : (q + 1 - 1) ^ 2 < q ^ 2 + q + 1 := by
      simp only [Nat.add_sub_cancel]
      omega
    obtain ⟨hmul, hbq⟩ := (theoremD_mul K hk hn hunif).mp hS
    have hpos : 0 < (q + 1) * (q + 1 - 1) := Nat.mul_pos (by omega) (by omega)
    have hb1 : bettiNumber K (blockIdeal K B) 1 = q ^ 2 + q + 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (hmul.trans (plane_order_mul_identities q).symm)
    have hbq' : bettiNumber K (blockIdeal K B) q = (q ^ 2 + q + 1).choose q := by
      simpa [Nat.add_sub_cancel, hb1] using hbq
    exact hAlg q hq (blockIdeal K B) ⟨B, hunif, rfl⟩ hb1 hbq'
  · rintro hPPC q hq M ⟨B, hunif, rfl⟩ hb1 hbq
    have hk : 3 ≤ q + 1 := by omega
    have hn : (q + 1 - 1) ^ 2 < q ^ 2 + q + 1 := by
      simp only [Nat.add_sub_cancel]
      omega
    have hmul : (q + 1) * (q + 1 - 1) * bettiNumber K (blockIdeal K B) 1 =
        (q ^ 2 + q + 1) * (q ^ 2 + q + 1 - 1) := by
      rw [hb1]
      exact plane_order_mul_identities q
    have hbq' : bettiNumber K (blockIdeal K B) (q + 1 - 1) =
        (bettiNumber K (blockIdeal K B) 1).choose (q + 1 - 1) := by
      simpa [Nat.add_sub_cancel, hb1] using hbq
    have hS : IsSteinerSystem 2 (q + 1) B := (theoremD_mul K hk hn hunif).mpr ⟨hmul, hbq'⟩
    exact hPPC q hq ⟨B, (isSteinerSystem_def 2 (q + 1) B).mp hS⟩

/-- Over every field `K`, `SteinerBetti.AlgebraicPrimePowerAbstractStatement K` is equivalent to
`Configuration.PrimePowerConjecture`. -/
theorem algebraicPrimePowerAbstractStatement_iff_primePowerConjecture (K : Type*) [Field K] :
    AlgebraicPrimePowerAbstractStatement K ↔ Configuration.PrimePowerConjecture := by
  rw [ ← algebraicPrimePowerStatement_iff_primePowerConjecture K,
    algebraicPrimePowerAbstractStatement_def, algebraicPrimePowerStatement_def]
  constructor
  · intro hAbs q hq M hM hb1 hbq
    obtain ⟨B, hunif, rfl⟩ := hM
    have hk : 3 ≤ q + 1 := by omega
    have hn : (q + 1 - 1) ^ 2 < q ^ 2 + q + 1 := by
      simp only [Nat.add_sub_cancel]
      omega
    have hmul : (q + 1) * (q + 1 - 1) * bettiNumber K (blockIdeal K B) 1 =
        (q ^ 2 + q + 1) * (q ^ 2 + q + 1 - 1) := by
      rw [hb1]
      exact plane_order_mul_identities q
    have hbq' : bettiNumber K (blockIdeal K B) (q + 1 - 1) =
        (bettiNumber K (blockIdeal K B) 1).choose (q + 1 - 1) := by
      simpa [Nat.add_sub_cancel, hb1] using hbq
    have hS : IsSteinerSystem 2 (q + 1) B := (theoremD_mul K hk hn hunif).mpr ⟨hmul, hbq'⟩
    obtain ⟨_, hbetti⟩ := theorem7 K (by omega : 2 ≤ q + 1) hS
    have hdiv_eq : (q ^ 2 + q + 1) * (q ^ 2 + q + 1 - 1) / ((q + 1) * (q + 1 - 1)) =
        q ^ 2 + q + 1 := by
      rw [← plane_order_mul_identities q,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]
    exact hAbs q hq (blockIdeal K B) ⟨B, hunif, rfl⟩ fun s hs ↦ by
      have hs' : s ≤ q + 1 - 1 := by omega
      rw [hbetti s hs', hdiv_eq]
  · intro hAlg q hq M hM hall
    have hb1 : bettiNumber K M 1 = q ^ 2 + q + 1 := by
      simpa [Nat.choose_one_right] using hall 1 (by omega)
    exact hAlg q hq M hM hb1 (hall q le_rfl)

/-- Equivalence of the two-Betti and all-degrees Algebraic Prime Power Conjecture statements over
any field `K`. -/
theorem algebraicPrimePowerStatement_iff_abstract (K : Type*) [Field K] :
    AlgebraicPrimePowerStatement K ↔ AlgebraicPrimePowerAbstractStatement K := by
  rw [algebraicPrimePowerStatement_iff_primePowerConjecture,
    algebraicPrimePowerAbstractStatement_iff_primePowerConjecture]

/-- Conditional corollary of `Configuration.PrimePowerConjecture`: if `2 ≤ q` and `M` is a uniform
degree-`(q + 1)` squarefree monomial ideal in `MvPolynomial (Fin (q ^ 2 + q + 1)) K` with
`b₁(S / M) = q ^ 2 + q + 1` and `b_q(S / M) = (q ^ 2 + q + 1).choose q`, then `IsPrimePow q`. -/
theorem primePowerConjecture_implies_isPrimePow_of_betti
    (h : Configuration.PrimePowerConjecture) {K : Type*} [Field K] {q : ℕ} (hq : 2 ≤ q)
    {M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K)}
    (hM : IsUniformSquarefreeMonomialIdeal K (q + 1) M)
    (hb1 : bettiNumber K M 1 = q ^ 2 + q + 1)
    (hbq : bettiNumber K M q = (q ^ 2 + q + 1).choose q) :
    IsPrimePow q :=
  ((algebraicPrimePowerStatement_iff_primePowerConjecture K).mpr h) q hq M hM hb1 hbq

/-- Unconditional prime-power realization: for every prime power `q` and every field `K`, there
exists a uniform degree-`(q + 1)` squarefree monomial ideal `M` in
`MvPolynomial (Fin (q ^ 2 + q + 1)) K` satisfying `b_s(S / M) = (q ^ 2 + q + 1).choose s` for all
`s ≤ q` (and in particular `b₁ = q ^ 2 + q + 1` and `b_q = (q ^ 2 + q + 1).choose q`). -/
theorem exists_uniformSquarefreeMonomialIdeal_betti_of_isPrimePow
    (K : Type*) [Field K] {q : ℕ} (hq : IsPrimePow q) :
    ∃ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
      IsUniformSquarefreeMonomialIdeal K (q + 1) M ∧
        (∀ s ≤ q, bettiNumber K M s = (q ^ 2 + q + 1).choose s) ∧
        bettiNumber K M 1 = q ^ 2 + q + 1 ∧
        bettiNumber K M q = (q ^ 2 + q + 1).choose q := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨B, hdes⟩ := Configuration.exists_isTDesign_of_isPrimePow hq
  have hS : IsSteinerSystem 2 (q + 1) B := (isSteinerSystem_def 2 (q + 1) B).mpr hdes
  have hunif : ∀ b ∈ B, #b = q + 1 := fun b hb ↦ hS.card_block hb
  obtain ⟨_, hbetti⟩ := theorem7 K (by omega : 2 ≤ q + 1) hS
  have hdiv_eq : (q ^ 2 + q + 1) * (q ^ 2 + q + 1 - 1) / ((q + 1) * (q + 1 - 1)) =
      q ^ 2 + q + 1 := by
    rw [← plane_order_mul_identities q,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]
  have hall : ∀ s ≤ q, bettiNumber K (blockIdeal K B) s = (q ^ 2 + q + 1).choose s := fun s hs ↦ by
    have hs' : s ≤ q + 1 - 1 := by omega
    rw [hbetti s hs', hdiv_eq]
  refine ⟨blockIdeal K B, ⟨B, hunif, rfl⟩, hall, ?_, hall q le_rfl⟩
  simpa [Nat.choose_one_right] using hall 1 (by omega)

end AlgebraicPrimePower

/-! ### 6. Guarded `S(2, q + 1, q ^ 2 + q + 1)` equivalence and `q < 2` boundary counterexamples -/

section BoundaryCounterexamples

/-- Guarded Steiner `2`-design characterization of `Configuration.PrimePowerConjecture`:
`Configuration.PrimePowerConjecture` holds if and only if for every `q ≥ 2`, an
`S(2, q + 1, q ^ 2 + q + 1)` exists if and only if `IsPrimePow q`. -/
theorem primePowerConjecture_iff_exists_steinerSystem :
    Configuration.PrimePowerConjecture ↔
      ∀ q : ℕ, 2 ≤ q →
        ((∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), IsSteinerSystem 2 (q + 1) B) ↔
          IsPrimePow q) := by
  rw [Configuration.primePowerConjecture_iff_isTDesign]
  refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
  simp_rw [isSteinerSystem_def]
  exact ⟨fun h ↦ ⟨h, Configuration.exists_isTDesign_of_isPrimePow⟩, fun h hB ↦ h.mp hB⟩

/-- Boundary counterexample at `q = 1` to the unguarded `S(2, q + 1, q ^ 2 + q + 1)` projective
plane remark: `(Finset.univ : Finset (Fin 3)).powersetCard 2` is an `S(2, 1 + 1, 1 ^ 2 + 1 + 1)`,
yet no finite projective plane of order `1` exists and `¬ IsPrimePow 1`. -/
theorem counterexample_line99_steiner_projective_q_one :
    IsSteinerSystem 2 (1 + 1)
        ((Finset.univ : Finset (Fin (1 ^ 2 + 1 + 1))).powersetCard 2) ∧
      ¬ Configuration.ExistsFiniteProjectivePlane 1 ∧
      ¬ IsPrimePow 1 := by
  obtain ⟨hdes, hno_plane, hno_pp⟩ :=
    Configuration.powersetCard_two_fin_three_isTDesign_and_not_plane
  exact ⟨(isSteinerSystem_def 2 (1 + 1) _).mpr hdes, hno_plane, hno_pp⟩

/-- Refutation of the unguarded implication `∃ B, IsSteinerSystem 2 (q + 1) B → IsPrimePow q` over
all `q : ℕ` without `2 ≤ q`. -/
theorem not_forall_exists_steinerSystem_imp_isPrimePow :
    ¬ ∀ q : ℕ,
      (∃ B : Finset (Finset (Fin (q ^ 2 + q + 1))), IsSteinerSystem 2 (q + 1) B) →
        IsPrimePow q := by
  intro h
  obtain ⟨hS, _, hno_pp⟩ := counterexample_line99_steiner_projective_q_one
  exact hno_pp (h 1 ⟨_, hS⟩)

/-- Boundary counterexample at `q = 1` for the Algebraic Prime Power Conjecture (covering both the
all-degrees condition `SteinerBetti.AlgebraicPrimePowerAbstractStatement` and the two-Betti
condition `SteinerBetti.AlgebraicPrimePowerStatement`): over any field `K`, the block ideal `M`
of `(Finset.univ : Finset (Fin 3)).powersetCard 2` is generated by squarefree monomials of degree
`1 + 1 = 2` and satisfies `b_s(S / M) = (1 ^ 2 + 1 + 1).choose s` for all `s ≤ 1` (in particular
`b₁ = 3 = 1 ^ 2 + 1 + 1` and `b₁ = 3.choose 1`), yet `¬ IsPrimePow 1`. -/
theorem counterexample_algebraicPrimePower_q_one (K : Type*) [Field K] :
    let B : Finset (Finset (Fin (1 ^ 2 + 1 + 1))) := Finset.univ.powersetCard 2
    let M : Ideal (MvPolynomial (Fin (1 ^ 2 + 1 + 1)) K) := blockIdeal K B
    IsSteinerSystem 2 (1 + 1) B ∧
      IsUniformSquarefreeMonomialIdeal K (1 + 1) M ∧
      (∀ s ≤ 1, bettiNumber K M s = (1 ^ 2 + 1 + 1).choose s) ∧
      bettiNumber K M 1 = 1 ^ 2 + 1 + 1 ∧
      bettiNumber K M 1 = (1 ^ 2 + 1 + 1).choose 1 ∧
      ¬ IsPrimePow 1 := by
  intro B M
  obtain ⟨hS, _, hno_pp⟩ := counterexample_line99_steiner_projective_q_one
  have hunif : ∀ b ∈ B, #b = 1 + 1 := fun b hb ↦ hS.card_block hb
  obtain ⟨_, hbetti⟩ := theorem7 K (by decide : 2 ≤ 1 + 1) hS
  have hall : ∀ s ≤ 1, bettiNumber K M s = (1 ^ 2 + 1 + 1).choose s := fun s hs ↦ by
    simpa using hbetti s hs
  refine ⟨hS, ⟨B, hunif, rfl⟩, hall, ?_, hall 1 le_rfl, hno_pp⟩
  simpa using hall 1 le_rfl

/-- Boundary counterexample at `q = 0` for the Algebraic Prime Power Conjecture: over any field `K`,
the block ideal `M` of `{Finset.univ}` on `Fin 1` is generated by squarefree monomials of degree
`0 + 1 = 1` and satisfies `b_s(S / M) = (0 ^ 2 + 0 + 1).choose s` for all `s ≤ 0`,
`b₁(S / M) = 0 ^ 2 + 0 + 1`, and `b₀(S / M) = (0 ^ 2 + 0 + 1).choose 0`, yet `¬ IsPrimePow 0`. -/
theorem counterexample_algebraicPrimePower_q_zero (K : Type*) [Field K] :
    let B : Finset (Finset (Fin (0 ^ 2 + 0 + 1))) := {Finset.univ}
    let M : Ideal (MvPolynomial (Fin (0 ^ 2 + 0 + 1)) K) := blockIdeal K B
    IsSteinerSystem 2 (0 + 1) B ∧
      IsUniformSquarefreeMonomialIdeal K (0 + 1) M ∧
      (∀ s ≤ 0, bettiNumber K M s = (0 ^ 2 + 0 + 1).choose s) ∧
      bettiNumber K M 1 = 0 ^ 2 + 0 + 1 ∧
      bettiNumber K M 0 = (0 ^ 2 + 0 + 1).choose 0 ∧
      ¬ IsPrimePow 0 := by
  intro B M
  have hunif : ∀ b ∈ B, #b = 0 + 1 := by
    intro b hb
    rw [Finset.mem_singleton.mp hb, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hS : IsSteinerSystem 2 (0 + 1) B := isSteinerSystem_iff.mpr ⟨hunif, fun T hT ↦ by
    have hle : #T ≤ 1 := by simpa using Finset.card_le_univ T
    omega⟩
  have hcardB : #B = 1 := Finset.card_singleton Finset.univ
  have hb1 : bettiNumber K M 1 = 0 ^ 2 + 0 + 1 := by
    rw [bettiNumber_blockIdeal_one K (by decide : 1 ≤ 0 + 1) hunif, hcardB]
    norm_num
  have hcf : B.IsCoverFree 1 := isCoverFree_one_of_card_eq (by decide : 1 ≤ 0 + 1) hunif
  have hb0 : bettiNumber K M 0 = 1 := by
    have h0 := (lemma5_blockIdeal_forall (K := K) hunif 1).mp hcf 0 (by decide)
    simpa [hcardB] using h0
  have hall : ∀ s ≤ 0, bettiNumber K M s = (0 ^ 2 + 0 + 1).choose s := fun s hs ↦ by
    obtain rfl : s = 0 := by omega
    simpa using hb0
  exact ⟨hS, ⟨B, hunif, rfl⟩, hall, hb1, hall 0 le_rfl, not_isPrimePow_zero⟩

/-- Without the lower bound `2 ≤ q`, the two-Betti Algebraic Prime Power Conjecture statement is
false over every field `K` (refuted at `q = 1`, hence also false even under `1 ≤ q`). -/
theorem not_algebraicPrimePower_without_two_le (K : Type*) [Field K] :
    ¬ ∀ q : ℕ,
      ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
        IsUniformSquarefreeMonomialIdeal K (q + 1) M →
        bettiNumber K M 1 = q ^ 2 + q + 1 →
        bettiNumber K M q = (q ^ 2 + q + 1).choose q →
        IsPrimePow q := by
  intro h
  obtain ⟨_, hM, _, hb1, hbq, hno_pp⟩ := counterexample_algebraicPrimePower_q_one K
  exact hno_pp (h 1 _ hM hb1 hbq)

/-- Without the lower bound `2 ≤ q`, the all-degrees Algebraic Prime Power Conjecture statement is
false over every field `K` (refuted at `q = 1`, hence also false even under `1 ≤ q`). -/
theorem not_algebraicPrimePowerAbstract_without_two_le (K : Type*) [Field K] :
    ¬ ∀ q : ℕ,
      ∀ M : Ideal (MvPolynomial (Fin (q ^ 2 + q + 1)) K),
        IsUniformSquarefreeMonomialIdeal K (q + 1) M →
        (∀ s ≤ q, bettiNumber K M s = (q ^ 2 + q + 1).choose s) →
        IsPrimePow q := by
  intro h
  obtain ⟨_, hM, hall, _, _, hno_pp⟩ := counterexample_algebraicPrimePower_q_one K
  exact hno_pp (h 1 _ hM hall)

end BoundaryCounterexamples

end Papers.arxiv_2609_31783
