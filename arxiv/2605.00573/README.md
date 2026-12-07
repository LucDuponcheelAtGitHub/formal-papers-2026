# Exponent-One Blockers and a Mordell–Weil Construction of Euler Bricks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **René Peschmann**, *"Exponent-one blockers and a Mordell-Weil construction of Euler bricks"* (`arXiv:2605.00573v1`).

## Formalization Notes

The notes below record two minor discrepancies encountered while formalizing René Peschmann, *"Exponent-one blockers and a Mordell-Weil construction of Euler bricks"* (`arXiv:2605.00573v1`). Neither affects the main conjectures, structural propositions, or the correctness of the Mordell–Weil generator.

---

### 1. Cardinality of the deduplicated canonical parameter set $\mathcal{P}(a, b, m, n)$

- **Source location**: `arXiv:2605.00573v1`, Section 2, following Equation (5).
- **Source statement**: After noting the six symbolic identities $a^2 - b^2 = U_1$, $a^2 + b^2 = W_1$, $2ab = V_1$, $m^2 - n^2 = U_2$, $m^2 + n^2 = W_2$, and $2mn = V_2$ among the $29$ entries of $\mathcal{L}(a, b, m, n)$, the text writes: *"The number of distinct positive integers in $\mathcal{L}(a,b,m,n)$ is therefore $23$. We write $\mathcal{P}(a,b,m,n) := \{\text{distinct positive integers occurring in }\mathcal{L}(a,b,m,n)\}$, a finite subset of $\mathbb{N}$ of size $|\mathcal{P}| = 23$ depending on $(a,b,m,n)$."*
- **Note**: Removing the six algebraic abbreviations leaves $23$ distinct polynomial expressions, so $|\mathcal{P}(a, b, m, n)| \le 23$ always holds, and equality holds generically. However, for specific Master-Hits $(a, b, m, n) \in \mathcal{M}$ satisfying all standing assumptions of Definition 2.1, distinct expressions among the remaining $23$ can evaluate to the same positive integer. On the Master-Hit $(a, b, m, n) = (8, 3, 5, 2)$ (`EulerBrick.isMasterHit_8_3_5_2`, with $M(8, 3, 5, 2) = 1492^2$), one has $b = m - n = 3$ and $m = a - b = 5$, so $|\mathcal{P}(8, 3, 5, 2)| = 21 < 23$. Note that coprimality to every $N \in \mathcal{P}(a, b, m, n)$ in Conjecture 4.1 is unaffected by duplicate evaluations because `canonicalSet` is the set of distinct values of `canonicalList`.
- **Lean counterexample and sharp statement (`Papers/arxiv_2605_00573/Setup.lean`)**:
  - Counterexample on a genuine Master-Hit: `EulerBrick.not_forall_canonicalSet_card_eq_23` (`¬ ∀ a b m n : ℕ, IsMasterHit a b m n → (canonicalSet a b m n).card = 23`, witnessed by `EulerBrick.isMasterHit_8_3_5_2`).
  - Sharp upper bound: `EulerBrick.canonicalSet_card_le` (`(canonicalSet a b m n).card ≤ 23`) together with `EulerBrick.canonicalList_length` (`(canonicalList a b m n).length = 29`).

---

### 2. Auxiliary $Y$-coordinate display in the proof of Lemma 3.1

- **Source location**: `arXiv:2605.00573v1`, Section 3.1, proof of Lemma 3.1.
- **Source text**: In the proof of Lemma 3.1, the quartic-to-Weierstrass map from $H_{m,n} : s^2 = f(t) = \gamma^2 t^4 + B t^2 + \gamma^2$ to $E_{m,n}$ is written with $s' = s$ as
  $$X(t, s) = \frac{2\gamma(s + \gamma)}{t^2}, \qquad Y(t, s) = \frac{2\gamma\bigl(2\gamma\,s'\,t - (s + \gamma) f'(t)\bigr)}{t^3}.$$
- **Note**: As the preprint itself notes in Section 3.1, neither the statement of Lemma 3.1 nor Algorithm $\mathcal{A}_{\mathrm{MW}}$ uses the $Y$-coordinate formula directly, relying only on $X(t, s)$ and $\tau(X)$. In the proof step constructing $\phi_{m,n} : H_{m,n} \dashrightarrow E_{m,n}$, however, substituting $s' = s$ and $f'(t) = 4\gamma^2 t^3 + 2 B t$ into the displayed $Y(t, s)$ does not satisfy the Cassels Weierstrass cubic $Y^2 = (X + B)(X - 2\gamma^2)(X + 2\gamma^2)$ (for example, on the Master-Hit $(a, b, m, n) = (8, 3, 5, 2)$ with $t = 8/3$ and $s = 1492/9$, one has $X = 1045$ and $(X + B)(X - 2\gamma^2)(X + 2\gamma^2) = 908{,}118{,}225$, whereas the displayed expression gives $Y^2 = 15{,}576{,}322{,}970{,}419{,}600 / 81$). Using the standard Cassels birational $Y$-coordinate
  $$Y(t, s) = \frac{(X(t, s)^2 - 4\gamma^4)\,t}{2\gamma}$$
  (`EulerBrick.phiY`) satisfies the cubic identically on $H_{m,n} \setminus \{t = 0\}$ (`EulerBrick.equation_phiPoint`), and choosing $s = t^2 X(P)/(2\gamma) - \gamma$ in the "if" direction of Lemma 3.1 recovers $\phi_{m,n}(t, s) = P$ cleanly for one of the two square roots $\pm t$ of $\tau(P)$.
- **Lean counterexample and repaired formalization (`Papers/arxiv_2605_00573/Fibration.lean`)**:
  - Counterexample on the genuine Master-Hit $(8, 3, 5, 2)$: `EulerBrick.not_equation_paperPrintedPhiY` (`EulerBrick.paperPrintedPhiY`).
  - Verified birational map and Lemma 3.1: `EulerBrick.phiX`, `EulerBrick.phiY`, `EulerBrick.equation_phiPoint`, `EulerBrick.phiPoint`, `EulerBrick.exists_quartic_lift_iff_tauMap_pos_isSquare`, `EulerBrick.quartic_lift_unique_up_to_sign`, and `EulerBrick.isMasterHit_of_quartic_lift_iff`.

## Source & Attribution

- **Title**: *Exponent-one blockers and a Mordell-Weil construction of Euler bricks*
- **Author / Creator**: René Peschmann
- **Source**: [https://arxiv.org/abs/2605.00573](https://arxiv.org/abs/2605.00573) (`arXiv:2605.00573v1`, May 2026)
- **Copyright**: Copyright © 2026 René Peschmann (retained under the Creative Commons Attribution 4.0 International License)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work and this adapted formalization are provided "as-is" and "as-available", without warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2605_00573/` (exported via `Papers/arxiv_2605_00573.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2605.00573v1`.
- **Non-Endorsement**: Nothing in this formalization implies that the original author endorses this adaptation or any of its modifications.

## Scope & Foundations

- **Axiomatic foundation**: All theorems and lemmas in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms, building on `Mathlib`, `TauCeti` (Weierstrass curves, admissible variable changes, torsion reduction, Mordell–Weil finite generation, and explicit $2$-descent), and `PaperLib.NumberTheory.EulerBrick`.
- **Namespace convention (`EulerBrick.*` and `GaussianInt.*`)**: The modules under `Papers/arxiv_2605_00573/` intentionally extend the shared `PaperLib.NumberTheory.EulerBrick` API (`EulerBrick.*`) and provide auxiliary Gaussian-integer lemmas (`GaussianInt.*`) alongside the paper-specific definitions, so that Master-Hit, fibration, blocker, and semi-scaled results are accessible directly via dot notation on `EulerBrick` types.
- **Open conjectures as `Prop` predicates**: The four conjectures formulated in `arXiv:2605.00573v1` — Conjecture 4.1 (`EulerBrick.ExponentOneBlockerConjecture`), Conjecture 4.7 (`EulerBrick.BasisBlockerConjecture`), Conjecture 4.14 / Conjecture E1 (`EulerBrick.CanonicalDecompositionConjecture`), and Conjecture 6.2 (`EulerBrick.SingleBlockerSemiScaledConjecture`) — remain open mathematically and are defined as `Prop` predicates. Conditional implications such as Corollary 4.8 (`EulerBrick.not_isPerfectCuboid_of_basisBlockerConjecture`), Proposition 4.15 (`EulerBrick.basisBlockerConjecture_iff_canonicalDecompositionConjecture`), and the conditional emptiness of arithmetic integer points on the surface $S$ take those conjectures as explicit hypotheses.
- **External database dumps and computer-algebra upper bounds**:
  - Empirical checks over external PostgreSQL/CSV files distributed outside the arXiv TeX bundle (Verifications 4.2, 4.9, 6.3, and 8.1 over the $151{,}575$-record dataset $\mathcal{D}_{\mathrm{fact}}$, the $506$-record set $\mathcal{D}_{\mathrm{part}}$, and the $1{,}284{,}670$-record database $\mathcal{D}_{\mathrm{all}}$) are computational dataset claims rather than general mathematical theorems; all algebraic identities underlying Verification 8.1 and all eight concrete Master-Hit tuples tabulated in Remark 4.5, Appendix A, and Appendix B are proved in Lean.
  - On the benchmark elliptic curve $E_{88,7}$ (Section 3.2), we formalize the isomorphism to the minimal integral model $y^2 + xy = x^3 - 71{,}221{,}066{,}018{,}500\,x + 230{,}819{,}306{,}124{,}825{,}756{,}432$, prove the exact rational torsion isomorphism $E_{88,7}(\mathbb{Q})_{\mathrm{tors}} \simeq \mathbb{Z}/2 \oplus \mathbb{Z}/4$ by good-reduction point counts at $p = 13$ and $p = 17$, and prove the unconditional $2$-descent rank lower bound $\mathrm{rank}\,E_{88,7}(\mathbb{Q}) \ge 3$; the Magma `RankBounds = [3, 3]` upper bound and conductor computation reported in Section 3.2 are external computer-algebra outputs.
  - In Section 6, the Saunderson and Lenhart closed-form families and their Master-Hit lifts are formalized in full; Himane's three 2024 parametrizations are cited only by external reference without explicit formulas in the preprint and are therefore not formalized here.
- **Terminology note on Conjecture 6.2**: Throughout the paper, "primitive Master-Hit" refers to a Master-Hit $(a, b, m, n) \in \mathcal{M}$ (whose two Euclid pairs $(a, b)$ and $(m, n)$ are each coprime and opposite-parity), rather than a primitive Euler brick with $\gcd(x, y, z) = 1$: since $\gcd(x, y, z) = \gcd(U_1, U_2) = g_+ g_-$ by Lemma 6.1 and Verification 8.1, requiring $\gcd(x, y, z) = 1$ forces $(g_+, g_-) = (1, 1)$ and excludes strict semi-scaling ($\max(g_+, g_-) > 1$). Both this terminology and the exclusion theorem `EulerBrick.not_isStrictlySemiScaled_of_isPrimitiveEulerBrick` are recorded explicitly in `Families.lean`.

## Module Map

| Module | Sections of `arXiv:2605.00573v1` | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_00573/Setup.lean` | Section 2 & Section 5.1 ($\sigma$-swap) | Euclid pairs $(m, n)$, Master-Hit edges $(x, y, z)$, $M(a,b,m,n)$, space-diagonal norm $f_1(a,b,m,n)$, bridges to `IsEulerBrick` / `IsBodyCuboid` / `IsPerfectCuboid`, Halcke brick non-representability (Remark 2.3), Gaussian integer $\zeta = W_1 U_2 + i\,U_1 V_2$ and split/inert prime valuations (Remark 2.2), blocker set $\mathrm{Blk}(a,b,m,n)$ (Definition 2.4), and canonical expressions $\mathcal{L}, \mathcal{P}$ (Equation (5)). |
| `Papers/arxiv_2605_00573/Fibration.lean` | Section 3 | Genus-one quartic $H_{m,n}$, Cassels Weierstrass elliptic curve $E_{m,n}$, birational maps $\phi_{m,n}$ and $\tau$, $2$-torsion pole set $\mathcal{T}_\tau \subset E_{m,n}[2]$, lifting correspondence Lemma 3.1, universal $\mathbb{Z}/2 \oplus \mathbb{Z}/4 \hookrightarrow E_{m,n}(\mathbb{Q})_{\mathrm{tors}}$ torsion, and benchmark fibre $E_{88,7}$ minimal model, exact torsion $\simeq \mathbb{Z}/2 \oplus \mathbb{Z}/4$, and rank $\ge 3$. |
| `Papers/arxiv_2605_00573/Blocker.lean` | Section 4 & Appendices A–B | Conjecture 4.1, Conjecture 4.7, conditional perfect-cuboid non-existence Corollary 4.8, $p$-adic valuation dichotomy Proposition 4.10, canonical decomposition $f_1 = g_0^2(\xi^2 + \eta^2)$ Lemma 4.13, Conjecture E1 equivalence Proposition 4.15, blocker-product exposure Proposition 4.18, $\mathbb{Z}[i]$-gcd universal divisibility and disjointness Proposition 4.21, Remark 4.5 witness $(55, 48, 44, 9)$, Appendix B counterexamples, and Appendix A exceptional single-blocker tuples (with Lucas primality certificates). |
| `Papers/arxiv_2605_00573/MordellWeil.lean` | Section 5 & Section 7 | Exact rational square-root test, Step 3 point extraction `mwExtractHit`, Mordell–Weil generator $\mathcal{A}_{\mathrm{MW}}$ (`mwGenerator`, `mwFullGenerator`), correctness Theorem 5.1, completeness on lifted Master-Hits, database-lift fallback on $E_{88,7}$, slot-swap $\sigma$-orbit canonicalization (`sigmaCanon`) and $2$-to-$1$ deduplication, and Open Question 4 affine surface $S \subset \mathbb{A}^6_{\mathbb{Q}}$ equivalence. |
| `Papers/arxiv_2605_00573/Families.lean` | Section 1 (Lenhart), Section 6, & Section 8 | Semi-scaled fibration coordinates $(g_+, g_-)$, structural identity Lemma 6.1, four-strata partition and `IsStrictlySemiScaled`, Conjecture 6.2 and refutation of its converse, Saunderson family Master-Hit lift and unconditional strict semi-scaling, Lenhart family $u^2 + v^2 = 5w^2$ Euler bricks, and Verification 8.1 primitive brick reduction identities. |
| `Papers/arxiv_2605_00573.lean` | Umbrella | Re-exports `Setup`, `Fibration`, `Blocker`, `MordellWeil`, and `Families`. |

## Statement & Proof Notes

See [Formalization Notes](#formalization-notes) for two minor statement/proof notes in `arXiv:2605.00573v1` (numerical collisions among the $23$ symbolic expressions in $\mathcal{P}(a,b,m,n)$ in Section 2, and the auxiliary display formula for $Y(t,s)$ in the proof of Lemma 3.1 in Section 3.1).
