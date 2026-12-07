# LINEture: novel signature cryptosystem (`arXiv:2601.07071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gennady Khalimov and Yevgen Kotukh, *"LINEture: novel signature
cryptosystem"* (`arXiv:2601.07071v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Summary

This package formalizes all mathematical definitions, algebraic constructions (Sections 3.1–3.3 and
Section 4), worked Example 1 / Table 2, `GL_m(𝔽₂)` cardinality bounds, Section 5 restricted
brute-force/combinatorial estimates, and Tables 3–4 byte-size and security-bit formulas of
`arXiv:2601.07071v1`. All sound constructions and repaired algebraic identities are proved in full,
and LINEture is instantiated as a canonical random-oracle signature scheme using
`Cslib.Crypto.Protocols.ROMSignature.Scheme` with full completeness proofs.

In addition, formal verification uncovered **two irreparably false central cryptographic security
claims** in `arXiv:2601.07071v1`—Section 3.3 factorization secrecy and the claimed brute-force
unforgeability of LINEture—together with several localized formula and arithmetic discrepancies
that admit sharp repairs. Both central security claims are formally refuted by public theorems under
standard Lean axioms on genuine intended-domain parameters, and downstream claims that depend on
those refuted security properties (such as the post-quantum NIST 128/192/256-bit security-level
claims in Table 5 and Section 6) are omitted rather than wrapped in vacuous assumptions.

## Source & Attribution

- **Title**: *LINEture: novel signature cryptosystem*
- **Author(s)**: Gennady Khalimov, Yevgen Kotukh
- **Copyright**: Copyright © 2026 Gennady Khalimov, Yevgen Kotukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07071v1 (`arXiv:2601.07071v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Refuted Key Security Claims

All refutations below hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and all standing hypotheses of `arXiv:2601.07071v1`, paired with the unconditional non-degenerate
intended-domain witness `Papers.arxiv_2601_07071.nonvacuity_lineture_honest`.

- **Equation (11) / Section 3.3 factorization secrecy claim (Section 3.3, following Eq. (11),
  `arXiv:2601.07071v1`)** — disproved by
  `Papers.arxiv_2601_07071.public_inversion_without_factorization` (via
  `Papers.arxiv_2601_07071.evalSubMatrix_eq_affine`). The source asserts *"To compute the inverse
  transformation, $g^{-1}(y) = x$ one must know the factorization $g$."* In fact, every type-2
  `[2m × m]` substitution matrix $G$ over $\mathbb{F}_2$ evaluates as the affine map
  $x \mapsto c_G + x \cdot D_G$ where $c_G = \sum_j G(j, 0)$ and row $j$ of $D_G$ is
  $G(j, 0) + G(j, 1)$. Whenever $G$ is bijective, $D_G \in \mathrm{GL}_m(\mathbb{F}_2)$ and
  $x = (y + c_G) D_G^{-1}$ inverts $G$ directly from the public matrix rows without knowing the
  Transformation 1 parameters $(\rho_1, \dots, \rho_6)$.
- **Table 4 / Section 5 forgery-resistance and brute-force security claims (Abstract, Section 1,
  Section 3.2, Section 5, Table 4, and Section 6, `arXiv:2601.07071v1`)** — disproved by
  `Papers.arxiv_2601_07071.lineture_eufCma_break`,
  `Papers.arxiv_2601_07071.lineture_strong_eufCma_break`,
  `Papers.arxiv_2601_07071.lineture_eufCma_exceeds_claimed_bounds`,
  `Papers.arxiv_2601_07071.exists_public_kernel_matrix`,
  `Papers.arxiv_2601_07071.single_signature_difference_kernel`,
  `Papers.arxiv_2601_07071.universal_forgery_from_kernel_and_base`,
  `Papers.arxiv_2601_07071.keyOnly_direct_linear_forgery`,
  `Papers.arxiv_2601_07071.keyOnly_direct_linear_forgery_example`,
  `Papers.arxiv_2601_07071.lineture_directLinear_ufCma0_break`,
  `Papers.arxiv_2601_07071.lineture_directLinear_ufCma0_break_example`,
  `Papers.arxiv_2601_07071.keyOnly_direct_linear_strong_forgery`,
  `Papers.arxiv_2601_07071.lineture_directLinear_strong_ufCma0_break`,
  `Papers.arxiv_2601_07071.lineture_directLinear_strong_ufCma0_break_example`, and
  `Papers.arxiv_2601_07071.lineture_ufCma0_break`. The source claims exponential forgery secrecy
  ($C_{\psi,t} = t m^2$, $C_{x,t} = m l (t - 1)$, $C_{S,t} = 2 m^2 l (t - 1)$,
  $C_{\psi,t} = t m^2 (q - 1)$) requiring brute-force search. In fact, every honest public key $B$
  admits a publicly solvable $\mathbb{F}_2$-linear kernel matrix
  $K = \begin{bmatrix} K_{\mathrm{top}} \\ I_m \end{bmatrix}$ with $B_i K = 0$ (and closed form
  $K = (\psi_1 - \psi_2)(\psi_{1,q} - \psi_{2,q})^{-1}$ from a single signature with invertible
  difference), which together with any base session key $\psi_0$ yields polynomial-time universal
  forgeries passing both Table 1 verification (`verifySignature`) and strengthened shared-secret
  equality verification (`verifySignatureStrong`, Section 5). In
  `Cslib.Crypto.Protocols.ROMSignature`:
  1. `Papers.arxiv_2601_07071.linetureLinearForger` (`CallBounded 1 (t + 1)`) wins `eufCmaGame`
     with probability `1` on both `linetureROMScheme` and `linetureROMSchemeStrong` for all
     $q \ge 2, t \ge 1$ using only the $\mathbb{F}_2$ linear kernel solve `findPublicKernelMatrix`
     (strictly exceeding every bound $2^{-k}$, $k \ge 1$).
  2. With **zero** signing queries, whenever the $[l \times m(q - 1)]$ evaluation matrix
     $U_{\mathrm{top}}$ admits a right inverse $R$ (a pure $\mathbb{F}_2$ linear system generic
     for $l \le m(q - 1)$, covering all parameter rows of Tables 3 and 4),
     `Papers.arxiv_2601_07071.linetureDirectLinearKeyOnlyForger` (`CallBounded 0 (t + 1)`) wins
     `ufCma0Game` on `linetureROMScheme` with probability `1` via explicit linear algebra
     (`lineture_directLinear_ufCma0_break`, witnessed on
     `Papers.arxiv_2601_07071.nondegenerateSecretParams` without `Classical.choose` in
     `lineture_directLinear_ufCma0_break_example`), and combining $R$ with a public kernel matrix
     $K$ via $\psi'_v = \mathrm{stackTopBot}(R Y_{\mathrm{msg}}, 0) + K \varpi_q(h_v)$ gives
     `Papers.arxiv_2601_07071.linetureDirectLinearStrongKeyOnlyForger` (`CallBounded 0 (t + 1)`),
     which wins `ufCma0Game` with probability `1` on **both** `linetureROMScheme` and
     `linetureROMSchemeStrong` (`lineture_directLinear_strong_ufCma0_break`, witnessed without
     `Classical.choose` in `lineture_directLinear_strong_ufCma0_break_example`).
  3. For arbitrary `(m, l, q, t)` (`2 ≤ q`) and both `linetureROMScheme` and
     `linetureROMSchemeStrong`, `Papers.arxiv_2601_07071.linetureKeyOnlyForger`
     (`CallBounded 0 (t + 1)`) wins `Cslib`'s query-bounded-only `ufCma0Game` with probability `1`
     (`lineture_ufCma0_break`). Because `Cslib`'s `ROMSignature.ufCma0Game` imposes no runtime
     bound on `Forger` and `findBijectiveBaseSession` uses `Classical.choose` over the nonlinear
     determinantal predicate $\exists \psi_0,\, \forall i,\, \mathrm{IsUnit}(\mathrm{subDiffMat}(B_i \psi_0))$,
     `lineture_ufCma0_break` establishes query-model key-only breakability (with random sampling
     of $\psi_0$ remaining practical for small $l \le 16$) rather than an asymptotically
     polynomial-time key-only break for arbitrary $l$.

Downstream results not formalized (depend on the refuted Section 3.3 factorization secrecy and
Section 5 unforgeability claims): Section 5 overall security claim (Section 5, following Table 4,
claiming that a collision attack has the least security), Table 5 NIST security-level claims
(AES128 / AES192 / AES256 equivalence for LINEture 128/192/256, Section 5, Table 5), and Section 6
post-quantum security conclusions (Section 6).

### Algebraic, Notational, and Arithmetic Repairs

The following observations document localized algebraic, notational, and arithmetic discrepancies
identified in the source preprint (`arXiv:2601.07071v1`), together with the formal counterexample
theorems and sharp repairs proved in this package:

1. **Eqs. (5)–(6) block stacking vs. entrywise transpose (Section 3.1, Eqs. (4)–(6), and Section 5,
   `arXiv:2601.07071v1`)**:
   - Eq. (4) writes $E = [\varpi_1 \Vert \dots \Vert \varpi_q]$ horizontally, and Eq. (5) writes
     $S_i = \beta_i E^T$. Under literal entrywise matrix transpose, $\beta_i E^T = \sum_j \beta_{ij} \varpi_j^T$,
     which disagrees with Eq. (6) ($\sum_j \beta_{ij} \varpi_j$) whenever any block $\varpi_j$ is
     non-symmetric (`Papers.arxiv_2601_07071.eq5_literalTranspose_counterexample`).
   - Replacing entrywise transpose by vertical block stacking `stackBlocks ϖ` matches Eq. (6) and
     the block-column representation in Section 5 identically
     (`Papers.arxiv_2601_07071.eq5_eq6_blockTranspose`).
2. **Transformation 1 inverse formulas: Eq. (12) and Eq. (14) (Section 3.3, Transformation 1 and
   Eqs. (12)–(14), `arXiv:2601.07071v1`)**:
   - Printed Eq. (12) writes $y_3 = y \varphi^{-1} \gamma^{-1} + v_\Sigma$, omitting the inverse of
     step $\rho_6$ (adding $\tau_\Sigma = \sum_j \tau_j$ before applying $\varphi^{-1}$). This fails
     whenever $\tau_\Sigma \neq 0$, including on Example 1 itself where $\tau_\Sigma = 000101$
     (`Papers.arxiv_2601_07071.eq12_literal_counterexample`).
   - Printed Eq. (14) writes $\rho_1^{-1}(\rho_2^{-1}(x_3)) = x$, whereas the forward composition
     $g_3 = \rho_2(\rho_1(g_1))$ satisfies $g_3(x) = g_1((x \circ \pi) + p)$, so inverting $g_3$
     requires undoing $\rho_1$ ($+ p$) before $\rho_2$ ($\circ \pi^{-1}$). Reversing the order fails
     whenever $p \circ \pi^{-1} \neq p$ (`Papers.arxiv_2601_07071.eq14_literal_counterexample`).
   - The repaired inverse $y_3 = (y + \tau_\Sigma) \varphi^{-1} \gamma^{-1} + v_\Sigma$ and
     $x = (x_3 + p) \circ \pi^{-1}$ is proved exact in
     `Papers.arxiv_2601_07071.transform1_inv_repaired` (requiring $\gamma$ invertible modulo the
     degree-$m$ modulus polynomial $p$).
   - Example 1 / Table 2 (Section 3.3, Example 1 and Table 2) matches bit-for-bit across all 6
     stages $\rho_1$–$\rho_6$ (`Papers.arxiv_2601_07071.example1_table2_verified`) under the
     primitive modulus $X^6 + X + 1 \in \mathbb{F}_2[X]$ with LSB-first bit ordering and
     $\gamma^{-1} = X^3 + X^4$.
3. **Transformation 4 and Eq. (22) session-block formula (Section 4, Transformations 3–4 and
   Eqs. (20)–(22), `arXiv:2601.07071v1`)**:
   - Transformation 3 defines $\beta_{i1} = R_{i1} + \tau_i + \sum_{j=2}^{q-1} R_{ij} \delta_j$,
     $\beta_{ij} = R_{ij} \gamma_j$ (with $\gamma_j$ non-singular), and
     $\beta_{iq} = \sum_{j=2}^{q-1} R_{ij} \lambda_j$ (with arbitrary random $\lambda_j$).
   - Printed Transformation 4 and Eq. (22) (Section 4) write
     $\varpi_j = (\gamma_j \varpi_q + \delta_j \varpi_1) \lambda_j^{-1}$, which swaps the roles of
     $\gamma_j$ and $\lambda_j$ and multiplies by an inverse on the right rather than the left. Even
     when all matrices lie in $\mathrm{GL}_2(\mathbb{F}_2)$, this literal formula fails Eq. (21) and
     produces unequal secrets $S_1 \neq S_2$
     (`Papers.arxiv_2601_07071.transform4_literal_counterexample`).
   - The sharp repair $\varpi_j = \gamma_j^{-1}(\lambda_j \varpi_q + \delta_j \varpi_1)$ uses only
     the invertibility of $\gamma_j$ assumed in Transformation 3 and yields exact cancellation
     $\beta_i E^{\mathrm{blkT}} = (R_{i1} + \mathrm{dupRows}\;\tau_i) \varpi_1$
     (`Papers.arxiv_2601_07071.eq20_eq21_repaired`,
     `Papers.arxiv_2601_07071.publicKey_mul_sessionKey`,
     `Papers.arxiv_2601_07071.sharedSecret_independent_of_hq`).
   - In addition, bijectivity of $S_i$ requires $\varpi_1 \in \mathrm{GL}_m(\mathbb{F}_2)$
     (`Papers.arxiv_2601_07071.sharedSecret_isUnit_diffMat`), and distinctness of individual
     middle blocks $\varpi_{j1} \neq \varpi_{j2}$ when $\varpi_q(h_1) \neq \varpi_q(h_2)$
     (Section 4, following Eq. (22)) requires non-degeneracy of $\lambda_j$
     (`Papers.arxiv_2601_07071.sessionBlock_mid_distinct_of_isUnit_lam`, contrasted with
     `Papers.arxiv_2601_07071.sessionBlock_mid_eq_when_lam_zero`), whereas distinctness of the
     full matrices $E(h_1) \neq E(h_2)$ and $\psi_1 \neq \psi_2$ holds unconditionally
     (`Papers.arxiv_2601_07071.sessionKey_distinct_of_hq_ne`).
4. **Section 5 formula and Tables 3–4 arithmetic discrepancies (Section 5, Tables 3–4,
   `arXiv:2601.07071v1`)**:
   - Section 5 prints $P_\psi = 2^{-m^2}(q - 1)$ instead of $2^{-m^2(q-1)}$, while the subsequent
     complexity formula confirms the intended exponent $C_{\psi,t} = t m^2 (q - 1)$, formalized in
     `Papers.arxiv_2601_07071.sessionKeyGuess_prob`.
   - Table 3 row 1 (Section 5, Table 3, $m = 8, l = 8, q = 4, t = 2$) prints $n_\psi = 32$ and total
     signature size $160$, whereas the stated formulas $t q m^2 / 8$ and $n_x + n_\psi + n_r$ yield
     $n_\psi = 64$ and total $136$ (`Papers.arxiv_2601_07071.table3_row1_discrepancy`). All 9
     remaining rows of Table 3 are verified exact in
     `Papers.arxiv_2601_07071.table3_consistent_rows_verified`.
   - Table 4 (Section 5, Table 4) prints $C_{S,t} = 4095$ for $(8, 8, 3, 5)$ and $C_{S,t} = 4096$
     for $(16, 8, 3, 3)$, whereas $2 m^2 l (t - 1)$ evaluates to $4096$ and $8192$ respectively
     (`Papers.arxiv_2601_07071.table4_arithmetic_discrepancies`).
5. **Cryptanalytic refutations (Section 3.3, Section 5, Table 4, and Section 6,
   `arXiv:2601.07071v1`)**:
   - Section 3.3 factorization secrecy (following Eq. (11)) and the claimed forgery resistance of
     LINEture are refuted as detailed in `### Refuted Key Security Claims` above.

## Module Structure & Result Map

| Module | Source Coverage | Key Lean Declarations (`Papers.arxiv_2601_07071.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §§3.1–3.3, §4, Table 1, Eqs. (3)–(11), (20)–(22) | `Word`, `SubMatrix`, `ShareMatrix`, `SessionMatrix`, `evalSubMatrix`, `evalSubMatrix_eq_affine`, `evalSubMatrix_mul`, `bijective_evalSubMatrix_iff`, `blockDiagOmegaGL`, `rho1`–`rho6`, `transform1`, `SecretParams`, `Signature`, `verifySignature`, `verifySignatureStrong` |
| `Factorization.lean` | §3.3, Transformation 1, Example 1 / Table 2, Eqs. (12)–(14), `GL_m(𝔽₂)` bounds | `transform1_bijective`, `transform1_inv_repaired`, `eq12_literal_counterexample`, `eq14_literal_counterexample`, `public_inversion_without_factorization`, `example1_table2_verified`, `card_GL_ZMod2`, `card_GL_ZMod2_le_pow`, `card_GL_ZMod2_gt_pow_sub_two`, `factorization_memory_le_table` |
| `SecretSharing.lean` | §§3.1–3.2, §4, Table 1, Transformations 2–4, Eqs. (5)–(9), (20)–(22) | `eq5_eq6_blockTranspose`, `eq5_literalTranspose_counterexample`, `sharedSecret_reconstruct`, `singleKey_verify_correct`, `sessionKey_lastBlock_eq`, `eq20_eq21_repaired`, `publicKey_mul_sessionKey`, `sharedSecret_independent_of_hq`, `sharedSecret_isUnit_diffMat`, `sessionKey_distinct_of_hq_ne`, `transform4_literal_counterexample`, `sessionBlock_mid_eq_when_lam_zero`, `honestSign`, `linetureROMScheme`, `linetureROMSchemeStrong`, `linetureROMScheme_correct`, `linetureROMSchemeStrong_correct`, `nonvacuity_lineture_honest` |
| `SecurityAnalysis.lean` | §5, Tables 3–4, Abstract & §6 refutations | `fixedSessionCollision_prob`, `randomVectorCollision_prob`, `randomSecretCollision_prob`, `reliability_condition_iff`, `sessionKeyGuess_prob`, `databaseCollision_prob`, `analytical_uncertainty_two_keys`, `analytical_complexity_reduced_omega`, `singleSessionFactorizationsEquiv`, `table3_consistent_rows_verified`, `table3_row1_discrepancy`, `table4_arithmetic_discrepancies`, `exists_public_kernel_matrix`, `single_signature_difference_kernel`, `universal_forgery_from_kernel_and_base`, `linetureLinearForger_callBounded`, `lineture_eufCma_break`, `lineture_strong_eufCma_break`, `lineture_eufCma_exceeds_claimed_bounds`, `keyOnly_direct_linear_forgery`, `keyOnly_direct_linear_forgery_example`, `linetureDirectLinearKeyOnlyForger_callBounded`, `lineture_directLinear_ufCma0_break`, `lineture_directLinear_ufCma0_break_example`, `keyOnly_direct_linear_strong_forgery`, `linetureDirectLinearStrongKeyOnlyForger_callBounded`, `lineture_directLinear_strong_ufCma0_break`, `lineture_directLinear_strong_ufCma0_break_example`, `linetureKeyOnlyForger_callBounded`, `lineture_ufCma0_break` |

## Upstream Library Reuse

- **`Mathlib`**: `ZMod 2`, `Matrix`, `Matrix.GeneralLinearGroup` (`GL`), `Matrix.card_GL_field`
  (`Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card`), `Polynomial.modByMonic`
  (`Mathlib.Algebra.Polynomial.Div`), `LinearEquiv.ofBijective`, `PMF`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_apply`,
  `Cslib.Probability.PMF.monad_bind_eq_bind`, `monad_pure_eq_pure`.
- **`CslibFrontier`**: `Cslib.Crypto.Protocols.ROMSignature.Scheme`, `Forger`, `Forger.CallBounded`,
  `Scheme.Correct`, `eufCmaGame`, `ufCma0Game`, `oracle`, `handler`,
  `eval_world_worldRealize_liftOracleForger`, `runWith_world_runLoggedForger_liftOracleForger`
  (`CslibFrontier.Crypto.Protocols.Signature.RandomOracle`).
