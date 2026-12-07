# Counting Votes with Multisets (`arXiv:2606.05218v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bart Jacobs, Michael Johnson, and Richard Buckland, *"Counting Votes with Multisets"* (`arXiv:2606.05218v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counting Votes with Multisets*
- **Author(s)**: Bart Jacobs, Michael Johnson, Richard Buckland
- **Copyright**: Copyright © 2026 Bart Jacobs, Michael Johnson, Richard Buckland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05218 (`arXiv:2606.05218v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, conventions, categorical properties, general vote-counting algorithms, worked examples, and figures in `arXiv:2606.05218v1` (`multiset-counting.tex`), proved unconditionally under standard Lean axioms:

1. **Multisets and List Accumulation (Sections 2–3)**:
   - Finite natural-number multisets $\mathcal{N}(X)$ modeled as finitely supported functions `X →₀ ℕ` (`NatMlt X`), ket generators `ket n x`, total size homomorphism `mltSize` / `mltSizeHom`, and the free commutative additive monoid universal property `natMltLift`.
   - Ket conventions (`mltConv_order`, `mltConv_zero`, `mltAddEqn`), the urn and bar-chart illustrations (`urnChartExample`, `urnJoin_eq`), and the four-option weighted preferendum example (`threeOptionEx_eq`, `threeOptionEx_winner`).
   - List accumulation `acc : Lst X → NatMlt X`, concatenation additivity (`acc_append`), bundled free-monoid homomorphism `accMonoidHom`, the yes/no ballot accumulation example (`accExEqn`), and the three-ballot-box polling identity (`polling_three_boxes`).

2. **Functoriality and Instant-Runoff Voting (Section 4)**:
   - Functorial action `lstMap` on lists and `natMltMap` on multisets, composition and identity laws, length/size preservation, naturality `acc ∘ lstMap f = natMltMap f ∘ acc`, and the urn repainting illustration (`repaintUrn_eq`).
   - Head extraction (`headNE`, `headOpt`, `firstPrefs`), candidate deletion (`deleteCand`), general single- and multi-round instant-runoff voting (`hasAbsoluteMajority`, `irvElimStep`, `irvRun`, `irvRun_winner_spec`), and the 100-voter four-candidate worked example (`irvPrefTable`, `irvPhi1`, `irvPhi2`, `irvPrefTable_run`).

3. **The Multiset Monad and De Borda Counts (Section 5)**:
   - Monadic unit `mltUnit`, flattening `mltFlatten`, and `CategoryTheory.Monad (Type u)` structure `mltMonad`, together with the numerical flattening example (`bordaFlattenExample`).
   - General weighted De Borda vote counting (`weightedBallot`, `bordaCount`), additivity, total-score conservation (`bordaCount_size`), and the four-candidate De Borda worked example (`bordaPrefTable_eq`, `bordaPrefTable_winner`).

4. **Single Transferable Vote Counting and Permutation Invariance (Sections 6–7)**:
   - Non-negative rational multisets $\mathcal{M}(X)$ (`RatMlt X := X →₀ ℚ≥0`), monad structure `ratMltMonad`, and natural-number embedding `natToRatMlt`.
   - The Droop quota `droopQuota` and general winner-uniqueness theorem (`droopQuota_winner_uniqueness`: whenever `S` distinct candidates reach the Droop quota out of total votes `≤ N`, every other candidate has strictly fewer votes than the quota and than every elected candidate).
   - Weighted Gregory surplus transfer (`stvElectStep`, `stvElectStep_eq_transfer`, `ratSize_stvElectStep`, `stvElectManyStep`), candidate elimination (`stvElimStep`), multi-round STV execution (`stvRun`), ballot-permutation invariance across accumulation, De Borda counting, instant-runoff voting, and STV (`acc_perm_invariant`, `bordaCount_perm_invariant`, `irvRun_perm_invariant`, `stvRun_perm_invariant`), and the 250-voter five-candidate STV worked example including the Round 3 elimination discrepancy and repaired outcome (`stvStep3_erratum_d_lt_b`, `stvPhi3Repaired`, `stvPrefTable_run`).

## Module Map

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sections 2–3 | `Papers/arxiv_2606_05218/MultisetBasics.lean` | `NatMlt`, `ket`, `mltSize`, `natMltLift`, `urnChartExample`, `mltConv_order`, `mltConv_zero`, `mltAddEqn`, `urnJoin_eq`, `threeOptionEx_eq`, `acc`, `accMonoidHom`, `accExEqn`, `polling_three_boxes` |
| Section 4 | `Papers/arxiv_2606_05218/InstantRunoff.lean` | `lstMap`, `natMltMap`, `repaintUrn_eq`, `acc_lstMap`, `headNE`, `firstPrefs`, `deleteCand`, `irvElimStep`, `irvRun`, `irvRun_winner_spec`, `irvPrefTable`, `irvPhi1`, `irvPhi2`, `irvPrefTable_run` |
| Section 5 | `Papers/arxiv_2606_05218/BordaCount.lean` | `mltUnit`, `mltFlatten`, `mltMonad`, `bordaFlattenExample`, `weightedBallot`, `bordaCount`, `bordaCount_eq_flatten_map`, `bordaCount_size`, `bordaPrefTable_eq`, `bordaPrefTable_winner` |
| Sections 6–7 | `Papers/arxiv_2606_05218/SingleTransferableVote.lean` | `RatMlt`, `ratMltMonad`, `natToRatMlt`, `droopQuota`, `droopQuota_winner_uniqueness`, `stvElectStep`, `stvElectStep_eq_transfer`, `ratSize_stvElectStep`, `stvElectManyStep`, `stvElimStep`, `stvRun`, `stvRun_perm_invariant`, `stvPhi1`, `stvPhi2`, `stvStep3_erratum_d_lt_b`, `stvPhi3Repaired`, `stvPrefTable_run` |

## Formalization Notes

One mathematical discrepancy in the Round 3 elimination choice of the worked STV example (Section 6, Step 3, `multiset-counting.tex`, lines 1485–1517 of `arXiv:2606.05218v1`) and associated two-decimal display rounding in Section 6 are documented and repaired below.

All citations below refer to the compiled LaTeX source `multiset-counting.tex` of Bart Jacobs, Michael Johnson, and Richard Buckland, *"Counting Votes with Multisets"* (`arXiv:2606.05218v1`, submitted 2026-05-29, updated 2026-06-05).

---

### 1. Round 3 Elimination Choice and Final Seat Outcome in the Worked STV Example

- **Source location**: `multiset-counting.tex` (`arXiv:2606.05218v1`), Section 6, Steps 3–4, lines 1485–1517.
- **Discrepancy**:
  After electing `a` in Step 1 and `e` in Step 2 with Droop quota `63`, the remaining rational multiset of preferences `stvPhi2` ($\varphi_2$) is
  $$\varphi_2 = \frac{102643}{12958}\ket{b,c,d} + \frac{881}{31}\ket{b,d,c} + \frac{685}{418}\ket{c,b,d} + \frac{1572}{31}\ket{c,d,b} + \frac{2991}{209}\ket{d,b,c} + 21\ket{d,c,b},$$
  whose first-preference counts (line 1492) are
  $$\mathcal{M}(\mathsl{hd})(\varphi_2) = \frac{470901}{12958}\ket{b} + \frac{678331}{12958}\ket{c} + \frac{7380}{209}\ket{d} \approx 36.34\ket{b} + 52.35\ket{c} + 35.31\ket{d}.$$
  Line 1496 states that *"candidate $b$ with the lowest number of votes is removed from the current multiset $\varphi_2$"*, obtaining $\mathcal{M}(\mathsl{del}_b)(\varphi_2) = \frac{390487}{6479}\ket{c,d} + \frac{412909}{6479}\ket{d,c} \approx 60.27\ket{c,d} + 63.73\ket{d,c}$ and concluding in Step 4 (line 1516) that candidate $d$ wins the third seat.

  However, comparing the three Round 3 first-preference totals shows that candidate $d$ has strictly fewer votes than candidate $b$:
  $$\frac{7380}{209} = \frac{457560}{12958} < \frac{470901}{12958} < \frac{678331}{12958} \qquad (35.3110\dots < 36.3405\dots < 52.3484\dots).$$
  Thus candidate $d$ (not $b$) has the lowest number of first-preference votes in Round 3. Under the weighted Gregory STV rule specified in the paper, eliminating $d$ yields
  $$\varphi_3^{\mathrm{corr}} = \mathcal{M}(\mathsl{del}_d)(\varphi_2) = \frac{656343}{12958}\ket{b,c} + \frac{950449}{12958}\ket{c,b} \approx 50.65\ket{b,c} + 73.35\ket{c,b},$$
  with first-preference tally $\mathcal{M}(\mathsl{hd})(\varphi_3^{\mathrm{corr}}) = \frac{656343}{12958}\ket{b} + \frac{950449}{12958}\ket{c}$. Since $\frac{950449}{12958} \ge 63$, **candidate $c$** wins the third and final seat, giving the elected three-member committee `[a, e, c]` rather than `[a, e, d]`.

- **Lean verification and repair** (`Papers/arxiv_2606_05218/SingleTransferableVote.lean`):
  - `stvRound3_heads`: establishes the exact rational first-preference tally of `stvPhi2`.
  - `stvStep3_erratum_d_lt_b` and `stvStep3_erratum_d_lt_c`: prove `firstPrefs stvPhi2 .d < firstPrefs stvPhi2 .b` (`7380 / 209 < 470901 / 12958`) and `firstPrefs stvPhi2 .d < firstPrefs stvPhi2 .c` (`7380 / 209 < 678331 / 12958`).
  - `stvPhi3_hypothetical_elim_b`: verifies the exact rational expansion $\frac{390487}{6479}\ket{c,d} + \frac{412909}{6479}\ket{d,c}$ obtained if $b$ were removed.
  - `stvPhi3Repaired`, `stvPhi3Repaired_eq`, `stvRound4_repaired_heads`, `stvRound4_repaired_winner`, and `stvPrefTable_run`: formalize eliminating $d$, prove that $c$ reaches quota (`63 ≤ 950449 / 12958`), and prove `stvRun 3 Finset.univ stvPhi0 = [.a, .e, .c]`.

---

### 2. Two-Decimal Display Rounding in Section 6 Equalities

- **Source location**: `multiset-counting.tex` (`arXiv:2606.05218v1`), Section 6, Steps 1–4, lines 1401–1512.
- **Discrepancy**:
  In Notation 6.1 (`multiset-counting.tex`, lines 1254–1259), $\mathcal{M}(X)$ is defined over exact non-negative rational multiplicities $q_i \in \mathbb{Q}_{\ge 0}$, and the intermediate transfers in Step 2 (lines 1465–1472) propagate the unrounded rational values from Step 1—for example, candidate $e$ has Step 2 first-preference tally $\frac{2090}{31}$ and surplus transfer fraction $\frac{2090/31 - 63}{2090/31} = \frac{137}{2090}$, while $\ket{e,b,c,d}$ has Step 1 multiplicity $15 + \frac{230}{31} = \frac{695}{31}$, yielding $\frac{200}{31} + \frac{137}{2090}\cdot\frac{695}{31} = \frac{102643}{12958} \approx 7.9212$. In the displayed equations for $\varphi_1$, $\mathcal{M}(\mathsl{hd})(\varphi_1)$, Step 2's ratio $\frac{63}{67.42}$, $\varphi_2$, $\mathcal{M}(\mathsl{hd})(\varphi_2)$, $\varphi_3$, and $\mathcal{M}(\mathsl{hd})(\varphi_3)$, the source prints `=` before two-decimal rounded display values (such as $6.45\ket{b,c,e,d}$ in place of $\frac{200}{31}\ket{b,c,e,d}$, where $\frac{200}{31} \ne \frac{645}{100}$).
- **Display-rounding checks and exact formalization** (`Papers/arxiv_2606_05218/SingleTransferableVote.lean`):
  - `stvStep1_erratum_rounding_ne`, `stvStep2_erratum_transfer_ratio_ne`, and `stvStep2_erratum_rounding_ne`: verify that the exact Step 1 multiplicity `200 / 31` (`≠ 645 / 100`), Step 2 quota-to-tally ratio `63 / (2090 / 31)` (`≠ 63 / (6742 / 100)`), and Step 2 multiplicity `102643 / 12958` (`≠ 792 / 100`) are distinct from the printed two-decimal rounded display values.
  - All computations are formalized over exact `ℚ≥0` (`NNRat`) in `stvPhi1_eq`, `stvRound2_heads`, `stvPhi2_eq`, `stvRound3_heads`, `stvPhi3_hypothetical_elim_b`, `stvPhi3Repaired_eq`, and `stvRound4_repaired_heads`, preserving exact rational mass conservation (`stvPhi1_size : ratSize stvPhi1 = 187`, `stvPhi2_size : ratSize stvPhi2 = 124`, `stvPhi3Repaired_size : ratSize stvPhi3Repaired = 124`).
