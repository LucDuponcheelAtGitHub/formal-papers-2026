module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12526.AlternatingLargePiles
public import Papers.arxiv_2608_12526.Antipodal
public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.FourPileAffine
public import Papers.arxiv_2608_12526.Parity
public import Papers.arxiv_2608_12526.PowerDecks
public import Papers.arxiv_2608_12526.ThreePileBoundary

import Mathlib.Tactic.NormNum

/-!
# Complete Classification of Cyclic and Cycle-Containing Pile Shuffle Groups

This module combines the power-deck wreath product identification (`PowerDecks.lean`), the
four-pile binary affine identification (`FourPileAffine.lean`), the generator sign and parity
dichotomy (`Parity.lean`), universal $2$-transitivity (`Antipodal.lean`), and alternating-group
containment for $k \ge 5$, $k = 4$, and $k = 3$ (`AlternatingLargePiles.lean`,
`ThreePileBoundary.lean`) to establish the main classification theorems of Benjamin Marsh,
*Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification*
(`arXiv:2608.12526`):

1. **Theorem 1.1**:
   - `cyclicShuffleGroup_alternatingGroup_le_of_generic`: for every $k \ge 3$ and $n \ge 1$ outside
     $n = k^f$ and $(k, n) = (4, 2 \cdot 4^j)$, one has
     $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$.
   - `cyclicShuffleGroup_generic_dichotomy`: in the generic case above, $H_{k, n} =
     \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ when $n(k - 1)$ and $\binom{k}{2}\binom{n}{2}$ are
     both even, and $H_{k, n} = \top$ otherwise.
   - `cyclicShuffleGroup_classification`: full three-part classification of $(H_{k, n},
     \mathrm{Fin}(k \cdot n))$ for all $k \ge 3$ and $n \ge 1$.
2. **Theorem 9.1**:
   - `pileShuffleGroup_alternatingGroup_le_of_generic`: for every $k \ge 3$, $C_k \le P \le
     \mathrm{Sym}(\mathrm{Fin}(k))$, and generic $n \ge 1$,
     $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le J_{P, n}$.
   - `pileShuffleGroup_generic_dichotomy` and `pileShuffleGroup_classification`: complete
     three-part classification of $(J_{P, n}, \mathrm{Fin}(k \cdot n))$ for all $k \ge 3$,
     $n \ge 1$, and $C_k \le P \le \mathrm{Sym}(\mathrm{Fin}(k))$.
3. **Corollary 9.2**:
   - `pileShuffleGroup_alternatingGroup_odd_classification`: for every odd $k \ge 3$ and every
     $n \ge 1$, resolves the odd-$k$ alternating pile group $\mathrm{Sh}(\mathrm{Alt}(k), n)$
     as $\mathrm{Alt}(k) \wr C_{f + 1}$ ($n = k^f$), $\mathrm{Alt}(\mathrm{Fin}(k \cdot n))$
     (when $\binom{k}{2}\binom{n}{2}$ is even), or $\top$ (when $\binom{k}{2}\binom{n}{2}$
     is odd).
4. **Joint non-vacuity witnesses**:
   - Explicit instantiations verifying all three branches of Theorem 1.1, Theorem 9.1, and
     Corollary 9.2 on genuine card decks (`k = 3, n = 1, 2, 3, 4`; `k = 4, n = 2, 3, 4`;
     `k = 5, n = 1, 2, 3, 5`).

## Main declarations

- `Papers.arxiv_2608_12526.cyclicShuffleGroup_alternatingGroup_le_of_generic`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_generic_dichotomy`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_classification`.
- `Papers.arxiv_2608_12526.pileShuffleGroup_alternatingGroup_le_of_generic`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_generic_dichotomy`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_classification`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_alternatingGroup_odd_classification`.
- Non-vacuity witnesses `cyclicShuffleGroup_class_power_three_three`,
  `cyclicShuffleGroup_class_four_two`, `cyclicShuffleGroup_class_generic_three_four`,
  `cyclicShuffleGroup_class_generic_four_three`, `pileShuffleGroup_alt_three_two_eq_top`,
  `pileShuffleGroup_alt_five_one_eq_wreath`, `pileShuffleGroup_alt_five_two_eq_alt`.

## Source correspondence

- `main.tex` (`arXiv:2608.12526`):
  - Section 1, Theorem 1.1 (`\label{thm:classification}`, `lines 99–129`):
    `cyclicShuffleGroup_alternatingGroup_le_of_generic`, `cyclicShuffleGroup_generic_dichotomy`,
    `cyclicShuffleGroup_classification`.
  - Section 9, Theorem 9.1 (`\label{thm:cycle-containing-pile-groups}`, `lines 1173–1212`):
    `pileShuffleGroup_alternatingGroup_le_of_generic`, `pileShuffleGroup_generic_dichotomy`,
    `pileShuffleGroup_classification`.
  - Section 9, Corollary 9.2 (`\label{cor:alternating-pile-groups-odd}`, `lines 1214–1233`):
    `pileShuffleGroup_alternatingGroup_odd_classification`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Generic alternating containment and Theorem 1.1 classification of `H_{k, n}` -/

/-- **Generic alternating-group containment**: for every $k \ge 3$ and $n \ge 1$ outside
the power-deck family $n = k^f$ and the four-pile binary affine family $(k, n) = (4, 2 \cdot 4^j)$,
one has $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$. -/
theorem cyclicShuffleGroup_alternatingGroup_le_of_generic {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) (hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
  · exact alternatingGroup_le_three_piles hn hnpow
  · exact alternatingGroup_le_four_piles_of_not_pow hn hnpow (hnaff rfl)
  · exact alternatingGroup_le_of_five_le_of_not_pow hk5 hn hnpow

/-- **Theorem 1.1(iii)**:
for every $k \ge 3$ and $n \ge 1$ outside the power-deck and four-pile affine exceptions,
$H_{k, n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if $n(k - 1)$ and
$\binom{k}{2}\binom{n}{2}$ are both even, and $H_{k, n} = \top$ otherwise. -/
theorem cyclicShuffleGroup_generic_dichotomy {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) (hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) ∧
        cyclicShuffleGroup k n = alternatingGroup (Fin (k * n))) ∨
      (¬ (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2)) ∧
        cyclicShuffleGroup k n = ⊤) :=
  cyclicShuffleGroup_dichotomy_of_alternatingGroup_le
    (cyclicShuffleGroup_alternatingGroup_le_of_generic hk hn hnpow hnaff)

/-- **Theorem 1.1**: complete classification of cyclic shuffle
groups $(H_{k, n}, \mathrm{Fin}(k \cdot n))$ for every $k \ge 3$ and $n \ge 1$:
- **(i)** if $n = k^f$,
  `H_{k, n} ≃* C_k ≀ C_{f + 1}` and is permutation-isomorphic to $C_k^{f+1} \rtimes C_{f+1}$
  in product action on $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$;
- **(ii)** if $k = 4$ and $n = 2 \cdot 4^j$,
  `H_{4, n}` is permutation-isomorphic to $\mathrm{AGL}(2 j + 3, 2)$ on $\mathbb{F}_2^{2 j + 3}$;
- **(iii)** in all remaining cases,
  $H_{k, n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if $n(k - 1)$ and
  $\binom{k}{2}\binom{n}{2}$ are both even, and $H_{k, n} = \top$ otherwise. -/
theorem cyclicShuffleGroup_classification {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (∃ f : ℕ, n = k ^ f ∧
        Nonempty (cyclicShuffleGroup k (k ^ f) ≃*
          TauCeti.PermSubgroupWreathProduct (cyclicPileGroup k) (Fin (f + 1))
            (cyclicPileGroup (f + 1))) ∧
        MulAction.IsPermActionEquiv (cyclicShuffleGroup k (k ^ f)) (Fin (k * k ^ f))
          (pileWreathCyclicSubgroup (cyclicPileGroup k) f) (Fin (f + 1) → Fin k)) ∨
      (k = 4 ∧ ∃ j : ℕ, n = 2 * 4 ^ j ∧
        Nonempty (cyclicShuffleGroup 4 (2 * 4 ^ j) ≃*
          AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)) ∧
        MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j)))
          (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
          (Fin (2 * j + 3) → ZMod 2)) ∨
      ((∀ f : ℕ, n ≠ k ^ f) ∧ (k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) ∧
        ((Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) ∧
            cyclicShuffleGroup k n = alternatingGroup (Fin (k * n))) ∨
          (¬ (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2)) ∧
            cyclicShuffleGroup k n = ⊤))) := by
  by_cases hpow : ∃ f : ℕ, n = k ^ f
  · obtain ⟨f, hf⟩ := hpow
    exact Or.inl ⟨f, hf, ⟨cyclicShuffleGroup_power_mulEquiv (by omega) f⟩,
      isPermActionEquiv_cyclicShuffleGroup_power (by omega) f⟩
  · push Not at hpow
    by_cases haff : k = 4 ∧ ∃ j : ℕ, n = 2 * 4 ^ j
    · obtain ⟨hk4, j, hj⟩ := haff
      exact Or.inr (Or.inl ⟨hk4, j, hj, ⟨cyclicShuffleGroup_four_affine_mulEquiv j⟩,
        isPermActionEquiv_cyclicShuffleGroup_four_affine j⟩)
    · have hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j := fun hk4 j hj ↦ haff ⟨hk4, j, hj⟩
      exact Or.inr (Or.inr ⟨hpow, hnaff,
        cyclicShuffleGroup_generic_dichotomy hk hn hpow hnaff⟩)

/-! ### 2. Theorem 9.1 and Corollary 9.2 for cycle-containing pile groups `J_{P, n}` -/

/-- **Generic alternating containment for cycle-containing pile shuffle groups**:
whenever $k \ge 3$, $C_k \le P \le \mathrm{Sym}(\mathrm{Fin}(k))$, and $n \ge 1$ avoids
$n = k^f$ and $(k, n) = (4, 2 \cdot 4^j)$, one has
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le J_{P, n}$. -/
theorem pileShuffleGroup_alternatingGroup_le_of_generic {k n : ℕ}
    {P : Subgroup (Equiv.Perm (Fin k))} (hk : 3 ≤ k) (hn : 1 ≤ n) (hP : cyclicPileGroup k ≤ P)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) (hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    alternatingGroup (Fin (k * n)) ≤ pileShuffleGroup P n :=
  (cyclicShuffleGroup_alternatingGroup_le_of_generic hk hn hnpow hnaff).trans
    (cyclicShuffleGroup_le_pileShuffleGroup hP)

/-- **Theorem 9.1(iii)**:
for every $k \ge 3$, $C_k \le P \le \mathrm{Sym}(\mathrm{Fin}(k))$, and generic $n \ge 1$,
$J_{P, n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if $\binom{k}{2}\binom{n}{2}$ is even and
either $n$ is even or $P \le \mathrm{Alt}(\mathrm{Fin}(k))$, and $J_{P, n} = \top$ otherwise. -/
theorem pileShuffleGroup_generic_dichotomy {k n : ℕ}
    {P : Subgroup (Equiv.Perm (Fin k))} (hk : 3 ≤ k) (hn : 1 ≤ n) (hP : cyclicPileGroup k ≤ P)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) (hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) :
    ((Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
        pileShuffleGroup P n = alternatingGroup (Fin (k * n))) ∨
      (¬ (Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
        pileShuffleGroup P n = ⊤) :=
  pileShuffleGroup_dichotomy_of_alternatingGroup_le P n
    (pileShuffleGroup_alternatingGroup_le_of_generic hk hn hP hnpow hnaff)

/-- **Theorem 9.1**: complete classification of
generalized pile shuffle groups $(J_{P, n}, \mathrm{Fin}(k \cdot n))$ for all $k \ge 3$, $n \ge 1$,
and $C_k \le P \le \mathrm{Sym}(\mathrm{Fin}(k))$:
- **(i)** if $n = k^f$, $J_{P, n} \simeq^* P \wr C_{f + 1}$ in product action;
- **(ii)** if $k = 4$ and $n = 2 \cdot 4^j$, $J_{P, n}$ coincides with $H_{4, n}$ and is
  permutationally equivalent to $\mathrm{AGL}(2 j + 3, 2)$;
- **(iii)** in all remaining cases, $J_{P, n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if
  $\binom{k}{2}\binom{n}{2}$ is even and either $n$ is even or
  $P \le \mathrm{Alt}(\mathrm{Fin}(k))$, and $J_{P, n} = \top$ otherwise. -/
theorem pileShuffleGroup_classification {k n : ℕ} {P : Subgroup (Equiv.Perm (Fin k))}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hP : cyclicPileGroup k ≤ P) :
    (∃ f : ℕ, n = k ^ f ∧
        Nonempty (pileShuffleGroup P (k ^ f) ≃*
          TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1))) ∧
        MulAction.IsPermActionEquiv (pileShuffleGroup P (k ^ f)) (Fin (k * k ^ f))
          (pileWreathCyclicSubgroup P f) (Fin (f + 1) → Fin k)) ∨
      (k = 4 ∧ ∃ j : ℕ, n = 2 * 4 ^ j ∧
        ∃ hk4 : k = 4,
          let P4 : Subgroup (Equiv.Perm (Fin 4)) := hk4 ▸ P
          cyclicPileGroup 4 ≤ P4 ∧
          Nonempty (pileShuffleGroup P4 (2 * 4 ^ j) ≃*
            AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)) ∧
          MulAction.IsPermActionEquiv (pileShuffleGroup P4 (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j)))
            (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
            (Fin (2 * j + 3) → ZMod 2)) ∨
      ((∀ f : ℕ, n ≠ k ^ f) ∧ (k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j) ∧
        (((Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
            pileShuffleGroup P n = alternatingGroup (Fin (k * n))) ∨
          (¬ (Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
            pileShuffleGroup P n = ⊤))) := by
  by_cases hpow : ∃ f : ℕ, n = k ^ f
  · obtain ⟨f, hf⟩ := hpow
    exact Or.inl ⟨f, hf, ⟨pileShuffleGroup_power_permSubgroupWreath_mulEquiv (by omega) P f⟩,
      isPermActionEquiv_pileShuffleGroup_power (by omega) P f⟩
  · push Not at hpow
    by_cases haff : k = 4 ∧ ∃ j : ℕ, n = 2 * 4 ^ j
    · obtain ⟨rfl, j, hj⟩ := haff
      refine Or.inr (Or.inl ⟨rfl, j, hj, rfl, hP, ⟨?_⟩,
        isPermActionEquiv_pileShuffleGroup_four_affine j hP⟩)
      exact (MulEquiv.subgroupCongr (pileShuffleGroup_four_eq_cyclicShuffleGroup j hP)).trans
        (cyclicShuffleGroup_four_affine_mulEquiv j)
    · have hnaff : k = 4 → ∀ j : ℕ, n ≠ 2 * 4 ^ j := fun hk4 j hj ↦ haff ⟨hk4, j, hj⟩
      exact Or.inr (Or.inr ⟨hpow, hnaff,
        pileShuffleGroup_generic_dichotomy hk hn hP hpow hnaff⟩)

/-- **Corollary 9.2**:
for every odd $k \ge 3$ and every $n \ge 1$, the alternating pile shuffle group
$\mathrm{Sh}(\mathrm{Alt}(k), n) = J_{\mathrm{Alt}(k), n}$ is completely classified:
- if $n = k^f$, then $J_{\mathrm{Alt}(k), k^f} \simeq^* \mathrm{Alt}(k) \wr C_{f + 1}$ in
  product action on $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$;
- if $n \ne k^f$ for all $f$ and $\binom{k}{2}\binom{n}{2}$ is even, then
  $J_{\mathrm{Alt}(k), n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$;
- if $n \ne k^f$ for all $f$ and $\binom{k}{2}\binom{n}{2}$ is odd, then
  $J_{\mathrm{Alt}(k), n} = \top$. -/
theorem pileShuffleGroup_alternatingGroup_odd_classification {k n : ℕ} (hk : 3 ≤ k)
    (hkodd : Odd k) (hn : 1 ≤ n) :
    (∃ f : ℕ, n = k ^ f ∧
        Nonempty (pileShuffleGroup (alternatingGroup (Fin k)) (k ^ f) ≃*
          TauCeti.PermSubgroupWreathProduct (alternatingGroup (Fin k)) (Fin (f + 1))
            (cyclicPileGroup (f + 1))) ∧
        MulAction.IsPermActionEquiv (pileShuffleGroup (alternatingGroup (Fin k)) (k ^ f))
          (Fin (k * k ^ f)) (pileWreathCyclicSubgroup (alternatingGroup (Fin k)) f)
          (Fin (f + 1) → Fin k)) ∨
      ((∀ f : ℕ, n ≠ k ^ f) ∧
        ((Even (k.choose 2 * n.choose 2) ∧
            pileShuffleGroup (alternatingGroup (Fin k)) n = alternatingGroup (Fin (k * n))) ∨
          (¬ Even (k.choose 2 * n.choose 2) ∧
            pileShuffleGroup (alternatingGroup (Fin k)) n = ⊤))) := by
  have hP : cyclicPileGroup k ≤ alternatingGroup (Fin k) :=
    cyclicPileGroup_le_alternatingGroup_of_odd hkodd
  have hne4 : k ≠ 4 := by rintro rfl; exact (by decide : ¬ Odd 4) hkodd
  by_cases hpow : ∃ f : ℕ, n = k ^ f
  · obtain ⟨f, hf⟩ := hpow
    exact Or.inl ⟨f, hf,
      ⟨pileShuffleGroup_power_permSubgroupWreath_mulEquiv (by omega) _ f⟩,
      isPermActionEquiv_pileShuffleGroup_power (by omega) _ f⟩
  · push Not at hpow
    have hAlt := pileShuffleGroup_alternatingGroup_le_of_generic hk hn hP hpow
      (fun hk4 ↦ absurd hk4 hne4)
    exact Or.inr ⟨hpow, pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le hAlt⟩

/-! ### 3. Joint non-vacuity benchmarks across all branches -/

/-- Non-vacuity witness for Theorem 1.1(i): $k = 3, n = 3 = 3^1$ yields the wreath product
$C_3 \wr C_2$ (standard Lean axioms only). -/
theorem cyclicShuffleGroup_class_power_three_three :
    Nonempty (cyclicShuffleGroup 3 (3 ^ 1) ≃*
      TauCeti.PermSubgroupWreathProduct (cyclicPileGroup 3) (Fin 2) (cyclicPileGroup 2)) ∧
      MulAction.IsPermActionEquiv (cyclicShuffleGroup 3 (3 ^ 1)) (Fin (3 * 3 ^ 1))
        (pileWreathCyclicSubgroup (cyclicPileGroup 3) 1) (Fin 2 → Fin 3) :=
  ⟨⟨cyclicShuffleGroup_power_mulEquiv (by decide) 1⟩,
    isPermActionEquiv_cyclicShuffleGroup_power (by decide) 1⟩

/-- Non-vacuity witness for Theorem 1.1(ii): $k = 4, n = 2 = 2 \cdot 4^0$ yields
$\mathrm{AGL}(3, 2)$ on $\mathbb{F}_2^3$ (standard Lean axioms only). -/
theorem cyclicShuffleGroup_class_four_two :
    Nonempty (cyclicShuffleGroup 4 (2 * 4 ^ 0) ≃*
      AffineGeneralLinearGroup (ZMod 2) (Fin 3 → ZMod 2)) ∧
      MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 (2 * 4 ^ 0)) (Fin (4 * (2 * 4 ^ 0)))
        (AffineGeneralLinearGroup (ZMod 2) (Fin 3 → ZMod 2)) (Fin 3 → ZMod 2) :=
  ⟨⟨cyclicShuffleGroup_four_affine_mulEquiv 0⟩, isPermActionEquiv_cyclicShuffleGroup_four_affine 0⟩

/-- Non-vacuity witness for Theorem 1.1(iii) alternating branch: $H_{3, 4} = \mathrm{Alt}(12)$
(standard Lean axioms only). -/
theorem cyclicShuffleGroup_class_generic_three_four :
    cyclicShuffleGroup 3 4 = alternatingGroup (Fin (3 * 4)) :=
  (cyclicShuffleGroup_eq_alternatingGroup_iff
    (alternatingGroup_le_three_piles_boundary (Or.inr (Or.inl rfl)))).mpr (by decide)

/-- Non-vacuity witness for Theorem 1.1(iii) symmetric branch: $H_{4, 3} = \mathrm{Sym}(12)$
(uses the allowlisted fixed-point-ratio megatheorems). -/
theorem cyclicShuffleGroup_class_generic_four_three :
    cyclicShuffleGroup 4 3 = ⊤ := by
  have hAlt : alternatingGroup (Fin (4 * 3)) ≤ cyclicShuffleGroup 4 3 :=
    alternatingGroup_le_four_piles_of_not_pow (n := 3) (by decide)
      (fun f h ↦ by
        match f with
        | 0 => norm_num at h
        | f + 1 =>
          have h4 : 4 ^ 1 ≤ 4 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (fun j h ↦ by
        match j with
        | 0 => norm_num at h
        | j + 1 =>
          have h4 : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
  rcases cyclicShuffleGroup_dichotomy_of_alternatingGroup_le hAlt with
    ⟨heven, _, _⟩ | ⟨_, htop⟩
  · exact False.elim ((by decide : ¬ Even (3 * (4 - 1))) heven)
  · exact htop

/-- Non-vacuity witness for Corollary 9.2 symmetric branch: $\mathrm{Sh}(\mathrm{Alt}(3), 2) =
\mathrm{Sym}(6)$ (standard Lean axioms only). -/
theorem pileShuffleGroup_alt_three_two_eq_top :
    pileShuffleGroup (alternatingGroup (Fin 3)) 2 = ⊤ := by
  have hP : cyclicPileGroup 3 ≤ alternatingGroup (Fin 3) :=
    cyclicPileGroup_le_alternatingGroup_of_odd (by decide)
  have hAlt : alternatingGroup (Fin (3 * 2)) ≤ pileShuffleGroup (alternatingGroup (Fin 3)) 2 :=
    (alternatingGroup_le_three_piles_boundary (Or.inl rfl)).trans
      (cyclicShuffleGroup_le_pileShuffleGroup hP)
  rcases pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le hAlt with
    ⟨heven, _⟩ | ⟨_, htop⟩
  · exact False.elim ((by decide : ¬ Even ((3 : ℕ).choose 2 * (2 : ℕ).choose 2)) heven)
  · exact htop

/-- Non-vacuity witness for Corollary 9.2 power branch ($k = 5, n = 5^1$, standard Lean axioms
only). -/
theorem pileShuffleGroup_alt_five_one_eq_wreath :
    Nonempty (pileShuffleGroup (alternatingGroup (Fin 5)) (5 ^ 1) ≃*
      TauCeti.PermSubgroupWreathProduct (alternatingGroup (Fin 5)) (Fin 2)
        (cyclicPileGroup 2)) ∧
      MulAction.IsPermActionEquiv (pileShuffleGroup (alternatingGroup (Fin 5)) (5 ^ 1))
        (Fin (5 * 5 ^ 1)) (pileWreathCyclicSubgroup (alternatingGroup (Fin 5)) 1)
        (Fin 2 → Fin 5) :=
  ⟨⟨pileShuffleGroup_power_permSubgroupWreath_mulEquiv (by decide) _ 1⟩,
    isPermActionEquiv_pileShuffleGroup_power (by decide) _ 1⟩

/-- Non-vacuity witness for Corollary 9.2 alternating branch ($k = 5, n = 2$:
$\mathrm{Sh}(\mathrm{Alt}(5), 2) = \mathrm{Alt}(10)$). -/
theorem pileShuffleGroup_alt_five_two_eq_alt :
    pileShuffleGroup (alternatingGroup (Fin 5)) 2 = alternatingGroup (Fin (5 * 2)) := by
  have hP : cyclicPileGroup 5 ≤ alternatingGroup (Fin 5) :=
    cyclicPileGroup_le_alternatingGroup_of_odd (by decide)
  have hAlt : alternatingGroup (Fin (5 * 2)) ≤ pileShuffleGroup (alternatingGroup (Fin 5)) 2 :=
    pileShuffleGroup_alternatingGroup_le_of_generic (by decide) (by decide) hP
      (fun f h ↦ by
        match f with
        | 0 => norm_num at h
        | f + 1 =>
          have h5 : 5 ^ 1 ≤ 5 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      (fun hk4 ↦ by omega)
  rcases pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le hAlt with
    ⟨_, heq⟩ | ⟨hnot, _⟩
  · exact heq
  · exact False.elim (hnot (by decide))

end Papers.arxiv_2608_12526
