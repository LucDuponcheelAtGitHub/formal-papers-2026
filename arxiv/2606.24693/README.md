# An Aperiodic Set of Wang Tiles for Every Quadratic Irrational

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jarkko Kari, Sébastien Labbé, and Pieter Mostert, *"An aperiodic set of
Wang tiles for every quadratic irrational"* (`arXiv:2606.24693v1`), formalized in namespace
`Papers.arxiv_2606_24693` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement and computational discrepancies noted in the compiled LaTeX source of Jarkko Kari,
Sébastien Labbé, and Pieter Mostert, *"An aperiodic set of Wang tiles for every quadratic
irrational"* (`arXiv:2606.24693v1`, `main.tex`), together with the
corresponding counterexamples and amended statements proved in `Papers.arxiv_2606_24693`.

---

### 1. Transposed $B \leftrightarrow C$ Vertex Order in the Proof of Theorem 4.3 (`main.tex`, line 2120)

- **Compiled location**: Section 4.3, proof of Theorem 4.3,
  `main.tex` line 2120 (compared with lines 2072–2076 and 2092–2096).
- **Observation**: Under the constructed edge encodings $\mathbf{v}_2(u_0, u_1, u_2) = (u_1, u_2)$
  and $\mathbf{h}_2(v_0, v_1, v_2) = (v_2, v_1)$, lines 2072–2076 compute
  $\mathrm{Id}_{2 \times 3} M_\tau (1, 1, -1, -1)^\top = (1, 1 - n)^\top$ for $\tau \in
  \mathcal{T}_{\boxbar}$ (the vertex $C$ in Definition 3.1) and lines 2092–2096 compute
  $(1 - n, 1)^\top$ for $\tau \in \mathcal{T}_{\boxminus}$ (the vertex $B$ in Definition 3.1). On
  line 2120, the summary matrix writes $B = (1, 1 - n)$ and $C = (1 - n, 1)$ with $B$ and $C$
  transposed.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2606_24693.not_determinesQuadWith_metallicVV2_swapped` (`Applications.lean`)
    proves that for every integer $n \ge 1$, `metallicStripedSet n` does not satisfy
    `DeterminesQuadWith (metallicVV2 n) (metallicHH2 n)` with $B = (1, 1 - n)$ and
    $C = (1 - n, 1)$.
  - `Papers.arxiv_2606_24693.determinesQuadWith_metallicStripedSet` (`Applications.lean`) proves
    `DeterminesQuadWith` for $A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$ under
    `(metallicVV2 n, metallicHH2 n)` (and `determinesQuad_metallicStripedSet_swapped` shows that
    composing both encodings with `Prod.swap` yields `DeterminesQuad` for the swapped order as
    well). Theorem 4.3 (`hasNoPeriodicTiling_metallicStripedSet`) holds as stated for all $n \ge 1$.

---

### 2. Metallic Mean Label and Tile Cardinalities in Table 1 (`main.tex`, line 2568)

- **Compiled location**: Section 5.2, Table 1, row 6,
  `main.tex` line 2568 (for the label set $V_n$ and tile set $\mathcal{C}_n$ defined in Section 4.3,
  `main.tex` lines 1933–2004).
- **Observation**: Row 6 of Table 1 lists $\#I = \#J = 3(n + 1)$ and $\#\mathcal{T} = (n + 3)^2$ for
  the metallic mean Wang tile set $\mathcal{C}_n$. From the definition
  $V_n = \{(v_0, v_1, v_2) \in \mathbb{N}^3: 0 \le v_0 \le v_1 \le 1 \text{ and } v_1 \le v_2 \le
  n + 1\}$ (`main.tex` lines 1935–1939), the three fibers $(v_0, v_1) = (0, 0), (0, 1), (1, 1)$ have
  sizes $(n + 2) + (n + 1) + (n + 1) = 3n + 4$, and for every $n \ge 1$ the compatibility condition
  $\theta_n(u, v), \theta_n(v, u) \in V_n$ (`main.tex` lines 1972–2003) yields
  $\#\mathcal{C}_n = n^2 + 8n + 13$ (for instance at $n = 1$, $\#V_1 = 7 \ne 6$ and
  $\#\mathcal{C}_1 = 22 \ne 16$). The two nullity entries `4` and `6` in the same row are exact for
  all $n \ge 1$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2606_24693.metallic_table1_n1_witness` (`KernelMetallic.lean`) proves at $n = 1$
    that `Nat.card ↥(metallicLabelSet 1) = 7 ≠ 3 * (1 + 1)` and
    `Nat.card ↥(metallicChipTiles 1) = 22 ≠ (1 + 3) ^ 2`.
  - `Papers.arxiv_2606_24693.card_metallicLabelSet` and
    `Papers.arxiv_2606_24693.card_metallicChipTiles` (`KernelMetallic.lean`) prove
    `Nat.card ↥(metallicLabelSet n) = 3 * n + 4` for all $n \in \mathbb{N}$ and
    `Nat.card ↥(metallicChipTiles n) = n ^ 2 + 8 * n + 13` for all $n \ge 1$, together with
    `finrank_ker_incidenceLinMap_metallicStripedSet` (`= 4`) and
    `finrank_ker_augmentedIntMatrix_metallicStripedSet` (`= 6`).

---

### 3. Inline Sign in the Three-Term Plücker Relation (`main.tex`, line 3061)

- **Compiled location**: Section 6.2, proof of Proposition 6.2,
  case (vi), `main.tex` line 3061.
- **Observation**: Line 3061 writes the Plücker relation as $p_{AD}p_{BC} = p_{AB}p_{CD} +
  p_{AC}p_{BD}$, whereas for $2 \times 2$ planar determinants $p_{XY} = \det(X, Y)$ the three-term
  Plücker identity is $p_{AC}p_{BD} = p_{AB}p_{CD} + p_{AD}p_{BC}$ (equivalently,
  $p_{AD}p_{BC} = p_{AC}p_{BD} - p_{AB}p_{CD}$). The equality of discriminants $\Delta_1 = \Delta_2$
  deduced on line 3061 uses the true identity and holds without change.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2606_24693.not_plucker_printed_sign_ammann` (`QuadBasic.lean`) refutes
    $p_{AD}p_{BC} = p_{AB}p_{CD} + p_{AC}p_{BD}$ on Ammann's vertices
    $A = (1, 0), B = (0, 1), C = (-1, 1), D = (0, -1)$ ($0 \ne -2$).
  - `Papers.arxiv_2606_24693.plucker_identity` (`QuadBasic.lean`) proves
    $\det_2(A, C)\det_2(B, D) = \det_2(A, B)\det_2(C, D) + \det_2(A, D)\det_2(B, C)$ over any
    commutative ring, and `quadDiscr_eq_alt` (`EquationSymmetries.lean`) proves $\Delta_1 = \Delta_2$.

---

### 4. Table 2 Entries in Rows 2, 3, and 7 (`main.tex`, lines 3175–3182, 3204, and 3248)

- **Compiled location**: Section 6.2, Table 2,
  `main.tex` lines 3175–3182 (row 2), line 3204 (row 3), and line 3248 (row 7).
- **Observation**:
  1. In row 2 (`main.tex` lines 3175–3182), for $A = (-1, 1), B = (4, 2), C = (3, -2),
     D = (-3, -4)$, the table lists $\Delta = 72$ and irrational roots
     $(\frac{19}{49} \pm \frac{3}{49}\sqrt{2}, 2 \pm \frac{3}{2}\sqrt{2})$, whereas for these
     vertices $\Delta = 9$ and the exact solution set of $E(\alpha, \beta) = (0, 0)$ is
     $\{(\frac{1}{3}, -\frac{1}{4}), (\frac{2}{5}, -1)\}$.
  2. In row 3 (`main.tex` line 3204), the factorization of $\Delta = 481$ is printed as $13 \cdot 7$
     instead of $13 \cdot 37$.
  3. In row 7 (`main.tex` line 3248), for $A = (-9, -3), B = (-2, 8), C = (7, 9), D = (0, -2)$, the
     explanatory note states "only one solution because $ABDC$ is a parallelogram". Here
     $A - B = (-7, -11) = -(C - D)$ so $AB \parallel CD$, while $A - C = (-16, -12)$ and
     $B - D = (-2, 10)$ are not parallel ($\det(A - C, B - D) = -184 \ne 0$); thus $ABCD$ in cyclic
     order is a parallelogram and $ABDC$ is a crossed trapezium under Proposition 6.2(v), which
     still yields the unique listed solution $(\frac{39}{46}, \frac{15}{16})$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2606_24693.table2_row2_printed_disproof` (`EquationSolutions.lean`) proves
    `quadDiscr A B C D ≠ 72` and refutes membership of both printed irrational pairs in
    `quadSolSet A B C D` for $A = (-1, 1), B = (4, 2), C = (3, -2), D = (-3, -4)$.
  - `Papers.arxiv_2606_24693.table2_row2_solutions`, `table2_row3_solutions`, and
    `table2_row7_solutions` (`EquationSolutions.lean`) establish the exact discriminants, geometric
    side-parallelism predicates (`AreParallel (A - B) (C - D) ∧ ¬ AreParallel (A - C) (B - D)` in
    row 7), and solution sets.

---

### 5. Fractional-Part Sign in the Vertical Carry Formula (`main.tex`, lines 3974–3975)

- **Compiled location**: Section 8, proof of Theorem 8.1, `main.tex`
  lines 3974–3975.
- **Observation**: Lines 3974–3975 state the fractional-part expressions for the vertical carries
  $d_{i,j}$ as $d_{i,j} = \{j z_{i+1}\} - \{j z_i\} - \{j\beta\}(C_2 - D_2)$ when
  $\mathrm{bal}_\alpha(i) = 1$ and $d_{i,j} = \{j z_{i+1}\} - \{j z_i\} - \{j\beta\}(A_2 - B_2)$
  when $\mathrm{bal}_\alpha(i) = 0$. Rewriting $\lfloor x \rfloor = x - \{x\}$ in the floor
  definition of $d_{i,j}$ and subtracting $j(z_i - z_{i+1} + \beta D_2 + (1 - \beta) C_2) = 0$
  (when $\mathrm{bal}_\alpha(i) = 1$) or $j(z_i - z_{i+1} + \beta B_2 + (1 - \beta) A_2) = 0$
  (when $\mathrm{bal}_\alpha(i) = 0$) gives a plus sign $+ \{j\beta\}(C_2 - D_2)$ and
  $+ \{j\beta\}(A_2 - B_2)$, matching the horizontal carries $c_{i,j}$ on lines 3971–3972 and the
  vertical carry bounds used subsequently in the proof of Lemma 8.3 (`main.tex` lines 4034–4035)
  and in Example 8.5 (`main.tex` line 4144).
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2606_24693.ex85_vertical_carry_sign_witness` (`MainTheoremB.lean`) evaluates
    Example 8.5 ($A = (1, 1), B = (0, 1), C = (1, 0), D = (-1, -1)$, $\alpha = \beta = \varphi^{-1}$,
    $z_0 = 0$) at $(i, j) = (1, 1)$, proving $\mathrm{bal}_\alpha(1) = 1$ and $d_{1,1} = 1$, whereas
    $\{z_2\} - \{z_1\} - \{\beta\}(C_2 - D_2) = 3 - 2\varphi < 0$, so the minus-sign formula does
    not equal $d_{1,1}$.
  - `Papers.arxiv_2606_24693.cast_balCarry_of_balDigit_eq_one` and
    `cast_balCarry_of_balDigit_eq_zero` (`BalancedDigit.lean`) prove the exact plus-sign fractional
    identities, and Theorem 8.1 (`exists_finite_stripedWangSet_of_quadEval_eq_zero`) and Lemma 8.3
    (`ColorBounds.lean`) hold as stated.

## Source & Attribution

- **Title**: *An aperiodic set of Wang tiles for every quadratic irrational*
- **Author(s)**: Jarkko Kari, Sébastien Labbé, Pieter Mostert
- **Copyright**: Copyright © 2026 Jarkko Kari, Sébastien Labbé, Pieter Mostert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24693 (`arXiv:2606.24693v1`, `arXiv:2606.24693`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, constructions, and benchmark tables in
`arXiv:2606.24693v1` (Sections 1–8 and the five `SAGEOUTPUTS/` kernel-method tables) are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiomatized pillars and no conditional conjecture or preprint hypotheses.

Canonical shared carriers used across the formalization include:

- `Dynamics.WangTile`, `Dynamics.IsWangTiling`, `Dynamics.wangSubshift`, `Dynamics.wangTileSubshift`,
  `Dynamics.HasIndependentPeriods`, `Dynamics.WangSet.HasPeriodicTiling`,
  `Dynamics.WangSet.HasNoPeriodicTiling`, and `Dynamics.WangSet.IsAperiodic` from
  `PaperLib.Dynamics.SymbolicDynamics.WangTiling` and
  `PaperLib.Dynamics.SymbolicDynamics.WangPeriodicity` (built on Mathlib's
  `SymbolicDynamics.FullShift.Subshift` and `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType`);
- `IntermediateField ℚ ℝ` and `Module.finrank ℚ ↥K = 2` for real quadratic number fields (together
  with number field embeddings `K →+* ℝ` for `[K : ℚ] = 2`);
- `DihedralGroup 4` for the 8-element dihedral symmetry group of the bilinear quadrilateral equation;
- `Real.goldenRatio`, `Irrational`, and `Matrix.rank`.

Statement and computational discrepancies noted during formalization (each accompanied by a
compiling counterexample on the intended carriers) are documented in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2606_24693.lean`](Papers/arxiv_2606_24693/): Umbrella module re-exporting all 17
  leaf modules in `Papers.arxiv_2606_24693`.
- [`QuadBasic.lean`](Papers/arxiv_2606_24693/QuadBasic.lean): Planar $2 \times 2$ determinants (`det2`), three-term Plücker
  identity (`plucker_identity`), parallelism and collinearity (`AreParallel`, `AreCollinearFour`,
  `AreCollinearSet`), the bilinear quadrilateral map `quadEval`, determinant-condition reduction to
  single-variable quadratics (`det_conditions_quadratic`), and root irrationality
  (`irrational_of_quad_int_not_isSquare`, Lemma 3.3).
- [`StripedTiles.lean`](Papers/arxiv_2606_24693/StripedTiles.lean): Striped Wang tile sets (`StripeType`, `StripedWangSet`),
  quadrilateral determination (`DeterminesQuadWith`, `DeterminesQuad`, Definition 3.1), $(n + 1)
  \times 4$ integer/real tile matrices (`tileMatrix`, Remark 4.1), symmetric-box tile and stripe
  densities (`HasTileDensity`, `HasVertStripeDensity`, `HasHorizStripeDensity`), and rational
  stripe densities of periodic tilings.
- [`QuadrilateralCriterion.lean`](Papers/arxiv_2606_24693/QuadrilateralCriterion.lean): Doubly-periodic stripe-density
  equation (`doubly_periodic_densities_satisfy_quadEval`, Lemma 3.2), the quadrilateral
  non-periodicity criterion (`hasNoPeriodicTiling_of_determinesQuad`,
  `hasNoPeriodicTiling_of_determinesQuad_finite`, Main Theorem A), Ammann's 16 Wang tiles
  (`ammannStripedSet`, `hasNoPeriodicTiling_ammannStripedSet`, Corollary 3.4), and
  trivial-partition degeneracies (Remark 3.5).
- [`Applications.lean`](Papers/arxiv_2606_24693/Applications.lean): The 24 Penrose Wang tiles (`penroseStripedSet`,
  `hasNoPeriodicTiling_penroseStripedSet`, Theorem 4.2), the infinite metallic mean Wang tile
  family $\mathcal{C}_n$ (`metallicStripedSet`, `hasNoPeriodicTiling_metallicStripedSet`, Theorem
  4.3), metallic means `metallicMean`, and exact stripe densities $\varphi^{-1}$ and $\tau_n^{-1}$
  for Ammann, Penrose, and metallic mean tilings (Table 3).
- [`PullbackNullity.lean`](Papers/arxiv_2606_24693/PullbackNullity.lean): Pullback of two linear maps (`pullbackSubmodule`,
  `pullbackDiff`), the four-way rank/nullity equivalence (`pullback_nullity_tfae`, Lemma 5.1), and
  $2 \times 4$ integer quadrilateral matrix rank characterizations.
- [`KernelMethod.lean`](Papers/arxiv_2606_24693/KernelMethod.lean): Stripe-type and edge-incidence linear maps
  (`stripeLinMap`, `incidenceLinMap`), the five-way kernel-method equivalence (`kernel_method_tfae`,
  Lemma 5.2), partition-indicator kernel vectors, minimal nonnegative kernel shifts attaining `0` on
  each stripe class (`exists_minimal_nonneg_partitionMatrix_shift`,
  `exists_nonneg_int_maps_of_determinesQuadWith`, Remark 5.3), extra-kernel color identifications
  (Remark 5.4), and exact integer rank/kernel certificate verification
  (`rank_and_ker_eq_span_of_int_certificates`).
- [`KernelAmmannPenrose.lean`](Papers/arxiv_2606_24693/KernelAmmannPenrose.lean): Exact ranks, nullities, and integer kernel
  bases for Ammann's 16 Wang tiles, the 17-tile periodic extension (`ammann17StripedSet`, nullity
  drop from 6 to 5 and explicit periodic tiling, Remark 5.6), and the 24 Penrose Wang tiles
  (Example 5.7, Table 1 rows 1–2).
- [`KernelMetallic.lean`](Papers/arxiv_2606_24693/KernelMetallic.lean): Exact label and tile cardinalities
  (`card_metallicLabelSet`, `card_metallicChipTiles`) and uniform kernel nullities `4` and `6`
  (`finrank_ker_incidenceLinMap_metallicStripedSet`,
  `finrank_ker_augmentedIntMatrix_metallicStripedSet`, Table 1 row 6) for $\mathcal{C}_n$ ($n \ge 1$).
- [`KernelSelfSimilar.lean`](Papers/arxiv_2606_24693/KernelSelfSimilar.lean): Kernel-method ranks, nullities,
  non-periodicity proofs, and exact stripe densities $\varphi^{-2}$ for the self-similar Wang tile
  sets $U_{19}$ (`u19StripedSet`) and $Z_{16}$ (`z16StripedSet`, via the horizontal color quotient
  from $U_{19}$) and the 20-tile Jeandel–Rao Wang tile set $T_7$ (`t7StripedSet`, Sections 5.4–5.6,
  Table 1 rows 3–5, Table 3 rows 3–5).
- [`EquationSymmetries.lean`](Papers/arxiv_2606_24693/EquationSymmetries.lean): Complex-integer solution locus
  `quadComplexSolSet`, dihedral $D_4$ group action and isomorphism (`thetaDihedralMulEquiv`, Lemma
  6.1), real solution set `quadSolSet`, discriminant `quadDiscr`, and Proposition 6.2 cases (i)–(iii)
  (coinciding vertices, collinear off-origin and through the origin, and non-degenerate
  parallelogram).
- [`EquationSolutions.lean`](Papers/arxiv_2606_24693/EquationSolutions.lean): Proposition 6.2 cases (iv)–(v) (trapezium with
  $AC \parallel BD$ or $AB \parallel CD$) and (vi) generic position
  (`quadSolSet_of_generic_discr_nonneg`, `quadSolSet_eq_empty_of_generic_discr_lt_zero`), finiteness
  of `quadSolSet` (`finite_quadSolSet_of_hasNonParallelOppositeSides`), irrationality propagation
  (`irrational_of_mem_quadSolSet_generic_int`), and all nine benchmark quadrilaterals of Table 2
  (`table2_row1_solutions`–`table2_row9_solutions`).
- [`QuadraticPairs.lean`](Papers/arxiv_2606_24693/QuadraticPairs.lean): Realization of every pair $(\alpha, \beta)$ in a
  real quadratic field $K / \mathbb{Q}$ (`Module.finrank ℚ ↥K = 2`) by a non-collinear integer
  quadrilateral (`exists_noncollinear_int_quad_of_finrank_two`, Lemma 6.3(i)) and the
  same-irrationality characterization of generic position (`exists_generic_int_quad_iff_same_irrationality`,
  Lemma 6.3(ii) and Remark 8.4).
- [`StripeDensity.lean`](Papers/arxiv_2606_24693/StripeDensity.lean): Compactness/diagonal extraction and telescope bounds
  proving unconditional existence of vertical and horizontal stripe densities satisfying
  $E(\alpha, \beta) = (0, 0)$ when `quadSolSet` is finite (`exists_stripe_densities_of_finite_solutions`,
  `hasStripeDensities_of_det_conditions_unique`, Proposition 7.1).
- [`BalancedDigit.lean`](Papers/arxiv_2606_24693/BalancedDigit.lean): Mechanical/Sturmian words `balDigit`, affine balance
  sequences `balSeq`, horizontal and vertical carry sequences `balCarry`, fractional-part identities,
  and sharp finite carry bounds.
- [`BalanceConstruction.lean`](Papers/arxiv_2606_24693/BalanceConstruction.lean): Default balanced tiling `balDefaultTiling`,
  finite striped Wang tile set `balStripedSet`, proof of Theorem 8.1
  (`exists_finite_stripedWangSet_of_quadEval_eq_zero`), and effective saturated integer-box
  enclosures (Remark 8.2).
- [`ColorBounds.lean`](Papers/arxiv_2606_24693/ColorBounds.lean): Explicit upper bounds on active horizontal and vertical
  edge-color cardinalities with and without stripes at $y_0 = z_0 = 0$
  (`natCard_balActiveHZeros_le`, `natCard_balActiveHOnes_le`, `natCard_balActiveVZeros_le`,
  `natCard_balActiveVOnes_le`, Lemma 8.3).
- [`MainTheoremB.lean`](Papers/arxiv_2606_24693/MainTheoremB.lean): Main Theorem B (`exists_stripedWangSet_of_quadraticField_pair`,
  `exists_aperiodic_stripedWangSet_of_irrational_quadraticField_pair`, and
  `exists_stripedWangSet_of_numberField_hom`), the explicit 108-tile aperiodic golden-ratio Wang
  tile set (`ex85StripedSet`, `natCard_ex85StripedSet_tiles`, `isAperiodic_ex85StripedSet`,
  `stripeDensities_ex85StripedSet`, Example 8.5), and concrete quadratic field instantiations on
  $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(\sqrt{7})$.
