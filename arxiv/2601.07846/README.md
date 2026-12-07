# Patterned Numbers (`arXiv:2601.07846v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John TM Campbell, *Patterned Numbers: A Novel Number Classification with
Structural and Quantum Algebraic Perspectives* (`arXiv:2601.07846v1`, January 2026), proven
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Patterned Numbers: A Novel Number Classification with Structural and Quantum Algebraic Perspectives*
- **Author(s)**: John TM Campbell
- **Copyright**: Copyright © 2026 John TM Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07846 (`arXiv:2601.07846v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Notes

Every mathematical definition, arithmetic criterion, planar curve construction, operator-algebraic
model, and directed acyclic graph example in `main.tex` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two local
discrepancies in the preprint are formally refuted and repaired (see
[Formalization Notes](#formalization-notes) for exact line references and theorem names):

1. **Enumeration up to `100` (Sections 4–5)**: There are `69` patterned numbers in `{1, ..., 100}`
   (empirical density `69 / 100 = 0.69`), rather than `72` (`0.72`). The discrepancy arises from a
   mislabeled `25`-element fifth bullet (`main.tex:128-130`), `9` duplicates across bullets, `3`
   non-patterned entries (`54, 56, 87`), and `10` omitted patterned entries
   (`{25, 26, 42, 62, 64, 82, 85, 93, 95, 100}`).
2. **Patterned seahorse prefixes (Section 8.1.4 & 8.2.1)**: No finite prefix `patternedTurns k` of
   the patterned-number turn sequence satisfies all three seahorse conditions simultaneously
   (`not_isPatternedSeahorse`), because the first `11` patterned numbers `1..11` all evaluate to
   left turns `Turn.L`. Decoupling the geometric definition (`IsSeahorseTurns`) from the
   patterned-number prefix restores non-vacuity, witnessed by `seahorseWitnessTurns`
   (`isSeahorseTurns_seahorseWitnessTurns`).
3. **Prose-only analogies and Prime DAG shading**: Physical analogies (materials science, phononic
   crystals, excitonic transport, protein folding landscapes) and the external simulation code link
   in the Data Availability section are informal remarks with no mathematical claims beyond the
   formalized operator and graph constructions. In Prime DAG Examples 2–4 (`main.tex:784-895`), all
   eight vertex primes `{2, 3, 5, 7, 11, 13, 17, 19}` are patterned (`primeDagVertices_prime_and_isPatterned`);
   the smallest non-patterned prime is `23` (`prime_not_isPatterned_23`).

## Module Map

- `Papers.arxiv_2601_07846` (`Papers/arxiv_2601_07846.lean`): public top-level re-export of all
  nine library modules below.
- `Papers.arxiv_2601_07846.Defs` (`Defs.lean`): `IsPatterned`, decidable `isPatternedBool`,
  generation criterion (`isPatterned_iff_inter_nonempty`,
  `isPatterned_iff_divisors_inter_digits_nonempty`), two-digit criteria
  (`isPatterned_twoDigit_summary_iff`), counting function `patternedCount`, density
  `patternedDensity`, infinitude (`infinite_isPatterned`), strictly monotone sequence
  `patternedSeq`, and turn operator `turnOp`.
- `Papers.arxiv_2601_07846.CountingAndPrimes` (`CountingAndPrimes.lean`): exact enumeration up
  to `100` (`patternedCount_100 = 69`, `patternedCount_99 = 68`), disproofs (`patternedCount_100_ne_72`,
  `not_isPatterned_54`, `not_isPatterned_56`, `not_isPatterned_87`, `patternedDensity_100_ne`),
  reconciliation of the five source lists (`patternedUpTo100_eq_repaired_paper_lists`), primes vs.
  composites (`infinite_patterned_composites`, `patternedPrimes100_lt_nonPatternedPrimes100`),
  prime characterization (`isPatterned_iff_of_prime`, using `PaperLib`'s `Nat.OmitsDigit`), and
  the number-line jump sequence `numberLineJumpList`.
- `Papers.arxiv_2601_07846.PlanarWalk` (`PlanarWalk.lean`): Euclidean plane `Plane`, positive
  orientation `planeOrientation`, `turnRot` (`±π / 2` rotations via `Orientation.rotation`),
  unit-step `turtleStep`/`turtleVertices`, compact `polylineSet`, coordinate segment
  characterizations, and open rectangle complement helpers (`connectedComponentIn_compl_rectIoo`).
- `Papers.arxiv_2601_07846.DragonAndSeahorse` (`DragonAndSeahorse.lean`): patterned dragon
  curves `patternedDragonSet`, rigid-motion tessellations `dragonTessellation`, formal seahorse
  predicates (`NoThreeConsecutiveSame`, `HasUniqueBoundedComplement`, `HasReflectionSymmetry`,
  `HasEndpointReflectionSymmetry`, `IsSeahorseTurns`), self-intersection of `Γ₄`, and the prefix
  non-existence theorem `not_isPatternedSeahorse`.
- `Papers.arxiv_2601_07846.SeahorseWitness` (`SeahorseWitness.lean`): 12-turn Swiss-cross
  witness `seahorseWitnessTurns` proving joint non-vacuity `isSeahorseTurns_seahorseWitnessTurns`,
  reflection-symmetric tessellation `symmetricTessellation_antiDiag`, and TikZ seahorse figure
  `seahorseFigVertices`.
- `Papers.arxiv_2601_07846.SeahorseTilings` (`SeahorseTilings.lean`): recursive curve iteration
  `iteratedCurve`, Order 2 TikZ figure `iteratedOrder2FigSet` with exact glide reflection
  `order2Glide` and enclosed unit square `(0,1) × (0,1)`, and 4-tile disjoint arrangement
  `seahorseTilingSet`.
- `Papers.arxiv_2601_07846.SeahorseOrders` (`SeahorseOrders.lean`): Orders 1–5 TikZ curves
  (`order1Set`–`order5Set`), continuous injective parameterization `order1Path` (`injOn_order1Path`),
  Order 3 overlap (`order3_self_inter`), enclosed unit squares in Orders 2–5
  (`order2Set_enclosed`–`order5Set_enclosed`), and the `10 × 10` Order 10 schematic grid
  `order10SchematicSet`.
- `Papers.arxiv_2601_07846.QuantumWalk` (`QuantumWalk.lean`): acyclic patterned-number digraph
  `patternedGraph` (using `Digraph.IsAcyclic`), coin space `CoinSpace`, pure tensor embedding
  `posCoinProd`, bounded discrete-time quantum walk operator `quantumWalkTurnOp`, and self-adjoint
  energy Hamiltonian `patternedEnergyOp`.
- `Papers.arxiv_2601_07846.QuantumOscillator` (`QuantumOscillator.lean`): multi-mode bosonic
  Fock space `OscillatorFockSpace`, creation/annihilation operators satisfying CCR (`osc_ccr_comm`),
  Bargmann–Fock inner product (`fockInner_oscAnnihilate_left`), single-mode Schwartz Hermite CCR
  link to `TauCeti` (`singleMode_hermite_ccr`), adiabatic Hamiltonian `oscAdiabaticH`
  (`fockInner_oscAdiabaticH_symm`), and acyclic Prime DAG Examples 1–4 (`primeDag1`–`primeDag4`).

## Formalization Notes

This note documents the discrepancies found while formalizing John TM Campbell, *Patterned
Numbers: A Novel Number Classification with Structural and Quantum Algebraic Perspectives*
(`main.tex`, `arXiv:2601.07846v1`), together with the corresponding
disproofs and repaired theorems in `Papers.arxiv_2601_07846` under standard Lean axioms.

### 1. Enumeration Count and Density up to `100` (Sections 4 and 5)

- **Source location**: `main.tex:60`, `main.tex:115-135`, `main.tex:144`, `main.tex:150-153`.
- **Discrepancy**: The paper claims that `72` of the first `100` positive integers are patterned
  (`9 + 10 + 8 + 19 + 26 = 72`), yielding density `P(100) / 100 = 0.72`. Inspecting the five
  category lists in Step 4 (`main.tex:120-131`) reveals four accounting discrepancies:
  1. Bullet 5 (`main.tex:128-130`) contains `25` entries (`[12, 15, 18, 14, 16, 21, 28, 32, 35, 39, 45, 48, 52, 54, 56, 63, 65, 72, 75, 81, 84, 87, 91, 92, 96]`), not `26`.
  2. `9` of those `25` entries (`12, 14, 15, 16, 18, 21, 48, 81, 91`) already appeared in Bullets 2–4.
  3. `3` entries in Bullet 5 (`54, 56, 87`) are not patterned:
     - `54`: divisors `{1, 2, 3, 6, 9, 18, 27, 54}` and digits `{4, 5}` are disjoint.
     - `56`: divisors `{1, 2, 4, 7, 8, 14, 28, 56}` and digits `{5, 6}` are disjoint.
     - `87`: divisors `{1, 3, 29, 87}` and digits `{7, 8}` are disjoint.
  4. `10` genuinely patterned numbers in `{1, ..., 100}` are omitted from all five bullets:
     `{25, 26, 42, 62, 64, 82, 85, 93, 95, 100}` (note `42` was used as an example in Step 3c at
     `main.tex:113`, and `100` contains digit `1`).
  Thus `46` (Bullets 1–4, pairwise disjoint) `+ 25 - 9 - 3 + 10 = 69` (or `68` in `{1, ..., 99}`).
- **Formal disproofs and repairs (`Papers/arxiv_2601_07846/CountingAndPrimes.lean`)**:
  - `Papers.arxiv_2601_07846.filter_isPatterned_Icc_100` (`= patternedUpTo100`, card `69`)
  - `Papers.arxiv_2601_07846.patternedCount_100` (`= 69`),
    `Papers.arxiv_2601_07846.patternedCount_99` (`= 68`)
  - `Papers.arxiv_2601_07846.patternedCount_100_ne_72`,
    `Papers.arxiv_2601_07846.patternedCount_99_ne_72`
  - `Papers.arxiv_2601_07846.not_isPatterned_54`,
    `Papers.arxiv_2601_07846.not_isPatterned_56`,
    `Papers.arxiv_2601_07846.not_isPatterned_87`
  - `Papers.arxiv_2601_07846.paperUnitsDvdList_length` (`= 25`),
    `Papers.arxiv_2601_07846.paperUnitsDvdList_overlap_card` (`= 9`)
  - `Papers.arxiv_2601_07846.omittedPatterned100_card` (`= 10`),
    `Papers.arxiv_2601_07846.isPatterned_of_mem_omittedPatterned100`
  - `Papers.arxiv_2601_07846.patternedUpTo100_eq_repaired_paper_lists`
  - `Papers.arxiv_2601_07846.patternedDensity_100_eq_decimal` (`= 0.69`),
    `Papers.arxiv_2601_07846.patternedDensity_100_ne` (`≠ 0.72`)

### 2. Patterned Seahorse Prefixes vs. General Seahorse Curves (Sections 8.1.4 and 8.2.1)

- **Source location**: `main.tex:301-308`, `main.tex:348`.
- **Discrepancy**: Section 8.1.4 defines a *patterned seahorse* as a patterned dragon $\Gamma_k$
  generated by the first $k$ patterned numbers whose turn sequence $\tau(p_1), \dots, \tau(p_k)$
  satisfies: (1) no more than two consecutive identical turns, (2) a unique bounded enclosed planar
  region, and (3) a head–tail reflection symmetry. Section 8.2.1 (`main.tex:348`) similarly asks
  for a patterned seahorse generated from the first $k$ patterned numbers. However, the first
  `11` patterned numbers `1, 2, ..., 11` satisfy $|D(p_i) \cap \Delta(p_i)| = 1$ (odd), so
  $\tau(p_i) = L$ for all $1 \le i \le 11$ (`turnOp_patternedSeq_lt_eleven`; the first right turn
  occurs at `12`). Consequently:
  - For $k \ge 3$, $\tau(p_1), \tau(p_2), \tau(p_3) = (L, L, L)$, violating Condition 1.
  - For $k \le 2$, $\Gamma_k$ is a single point (`k = 0`), unit segment (`k = 1`), or two-segment
    corner (`k = 2`), whose planar complement $\mathbb{R}^2 \setminus \Gamma_k$ is path-connected
    and unbounded, violating Condition 2.
  Hence no finite patterned-number prefix `patternedTurns k` satisfies all three seahorse
  conditions.
- **Formal disproof and repair (`DragonAndSeahorse.lean`, `SeahorseWitness.lean`, `SeahorseTilings.lean`)**:
  - Disproof: `Papers.arxiv_2601_07846.not_isPatternedSeahorse` (`∀ k : ℕ, ¬ IsPatternedSeahorse k`),
    combining `not_noThreeConsecutiveSame_patternedTurns` (`k ≥ 3`) and
    `isPathConnected_compl_patternedDragonSet_le_two` (`k ≤ 2`).
  - Repair and non-vacuity: Decoupling the geometric conditions (`IsSeahorseTurns`) from the
    patterned-number prefix yields a nonempty, consistent class. `SeahorseWitness.lean` constructs
    the 12-turn closed Swiss-cross loop `seahorseWitnessTurns` (`[.L, .L, .R, ...]`) and proves
    `Papers.arxiv_2601_07846.isSeahorseTurns_seahorseWitnessTurns`, while `SeahorseTilings.lean`
    defines the general recursive iteration `iteratedCurve` on an arbitrary compact planar set.

### 3. TikZ Vertex Coloring in Prime DAG Examples 2, 3, and 4 (Section 9.2)

- **Source location**: `main.tex:784-895`.
- **Discrepancy**: In Prime DAG Examples 2, 3, and 4, the text describes blue-shaded nodes as
  patterned primes and unshaded nodes as non-patterned prime "gaps", shading `{11, 13, 17}` in
  Example 2 (`main.tex:796-798`), `{2, 5, 11, 17}` in Example 3 (`main.tex:827-835`), and
  `{2, 11, 13, 17}` in Example 4 (`main.tex:856-895`) while leaving `{3, 5, 7, 19}` unshaded.
  By the paper's own Prime Characterization Theorem (`main.tex:710-724`), every prime `p ≤ 9` and
  every prime containing digit `1` is patterned; hence all eight primes
  `{2, 3, 5, 7, 11, 13, 17, 19}` in Examples 1–4 are patterned primes (the smallest non-patterned
  prime is `23`).
- **Formal verification (`CountingAndPrimes.lean`, `QuantumOscillator.lean`)**:
  - `Papers.arxiv_2601_07846.primeDagVertices_prime_and_isPatterned` verifies that every vertex
    in `{2, 3, 5, 7, 11, 13, 17, 19}` is both prime and patterned.
  - `Papers.arxiv_2601_07846.prime_not_isPatterned_23` and
    `Papers.arxiv_2601_07846.filter_prime_not_isPatterned_100` (`nonPatternedPrimes100`) record
    the genuine prime gaps up to `100`.
