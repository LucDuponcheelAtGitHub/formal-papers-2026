# Two-Site Bose-Hubbard Hopping and Schrödinger Cat States (`arXiv:2605.04598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Madeline Berezowski, Artur Sowa, and Jonas Fransson,
*"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

All definitions, propositions, lemmas, theorems, and errata counterexamples in this formalization
live inside `namespace Papers.arxiv_2605_04598` and are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers Sections I–VI of `arXiv:2605.04598v1` (including Figures 1 and 2 and
Remarks 1–2) on the canonical Mathlib carriers `FockCore := ℕ+ →₀ ℂ` and
`FockHilbert := lp (fun _ : ℕ+ => ℂ) 2`:

1. **Number-theoretic bosonic Fock space (Section I)**: Basis kets $|n\rangle$ indexed by
   $n \in \mathbb{N}_+$, site occupation numbers $a_p(n) = v_p(n)$, lowering and creation operators
   $\hat{a}_p, \hat{a}_p^\dagger$, formal adjointness in $\ell^2(\mathbb{N}_+)$, the Bosonic
   Canonical Commutation Relations $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$ and
   $[\hat{a}_p, \hat{a}_q] = [\hat{a}_p^\dagger, \hat{a}_q^\dagger] = 0$, site number operators
   $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$, and the truncated $M$-site Bose-Hubbard Hamiltonian.
2. **Bose-Hubbard dimer and $k$-particle subspaces (Section II)**: Hopping Hamiltonian
   $\mathcal{H} = \hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2$, two-site number
   operator $\hat{N} = \hat{N}_2 + \hat{N}_3$, invariant $k$-particle subspaces
   $\mathbb{H}^{\odot k} = \mathrm{span}\{|2^\alpha 3^{k-\alpha}\rangle : 0 \le \alpha \le k\}$,
   and the $(k+1) \times (k+1)$ symmetric tridiagonal spin-$x$ matrix representation (and
   outer-product form).
3. **Eigenvalues and eigenvectors (Section III)**: Rotated bosonic operators
   $\hat{c} = (\hat{a}_2 + \hat{a}_3)/\sqrt{2}$, $\hat{d} = (\hat{a}_2 - \hat{a}_3)/\sqrt{2}$,
   their commutation relations, diagonal representation
   $\mathcal{H} = \hat{c}^\dagger \hat{c} - \hat{d}^\dagger \hat{d}$ (Remark 1), the inductive
   proof of **Theorem III.1** that $(\hat{c}^\dagger)^m (\hat{d}^\dagger)^{k-m} |2^0 3^0\rangle$ is
   an eigenvector of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ with eigenvalue $-k + 2m$, exact
   orthogonality and squared norms $m!(k-m)!$, completeness of the orthonormal eigenbasis of
   $\mathbb{H}^{\odot k}$, matrix eigenvector correspondence, integer spectrum $\mathbb{Z}$, and
   explicit verification of the $k = 0, 1, 2, 3$ cascade (Figure 1).
4. **Normalization and eigenbasis tree (Section IV)**: Scaled lowering operators
   $\hat{c}_k, \hat{d}_k : \mathbb{H}^{\odot k} \to \mathbb{H}^{\odot(k-1)}$, norm preservation
   $\|\hat{c}_k x\|^2 + \|\hat{d}_k x\|^2 = \|x\|^2$, $k \times (k+1)$ matrix representations,
   $(2k) \times (k+1)$ unitary immersion block matrix ($M_k^* M_k = I_{k+1}$), and the recursive
   binary-tree expansion of eigenbasis coefficients (Figure 2).
5. **Coherent states and energy measurement statistics (Section V)**: Two-mode coherent states
   $|u, v\rangle_0$ and $|w, z\rangle$ in `FockHilbert`, rotated-mode equivalence
   $|w, z\rangle = |(w+z)/\sqrt{2}, (w-z)/\sqrt{2}\rangle_0$, exact overlaps and unit norm,
   coordinate-level actions of $\hat{c}, \hat{d}, \mathcal{H}$ on `FockHilbert`, annihilation
   eigenvalue equations $\hat{c}|w,z\rangle = w|w,z\rangle$ and $\hat{d}|w,z\rangle = z|w,z\rangle$,
   energy expectation value $\langle w, z | \mathcal{H} | w, z \rangle = |w|^2 - |z|^2$, and the
   energy probability distribution $\mathcal{P}(E = \alpha)$ for $\alpha \in \mathbb{Z}$ (with
   normalization $\sum_{\alpha \in \mathbb{Z}} \mathcal{P}(E = \alpha) = 1$).
6. **Dynamics under $\mathcal{H}^2$ and Schrödinger cat states (Section VI)**: Normal-ordered
   expansions of $\mathcal{H}^2$ and $\hat{N}^2$, sector-level unitary evolution
   $e^{i\mathcal{H}^2 t}$ solving $\frac{d}{dt}\psi(t) = i\mathcal{H}^2\psi(t)$, evolved coherent
   states $|w, z, t\rangle \in \mathrm{FockHilbert}$, $2\pi$-periodicity
   $|w, z, t + 2\pi\rangle = |w, z, t\rangle$, $\pi$-reflection
   $|w, z, t + \pi\rangle = |-w, -z, t\rangle$, the Gauss phase identity at $\pi/2$, quarter-period
   Schrödinger cat state formation
   $|w, z, t + \pi/2\rangle = \frac{e^{i\pi/4}}{\sqrt{2}}|w, z, t\rangle + \frac{e^{-i\pi/4}}{\sqrt{2}}|-w, -z, t\rangle$,
   and non-degeneracy $|w, z\rangle \ne |-w, -z\rangle$ for $(w, z) \ne (0, 0)$.

Three minor typographical sign/exponent errors in the source preprint (Section V,
`dimer_hopping_eig_v2.tex:502`, and Section VI, `dimer_hopping_eig_v2.tex:509,513`) are documented
in [Formalization Notes](#formalization-notes) with verified counterexamples and repaired proofs. Section VII
(Conclusion) is prose-only and carries no additional formal claims.

## Module Map

| File | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2605_04598.lean` | Umbrella | Re-exports all six modules below |
| `Papers/arxiv_2605_04598/Basic.lean` | Section I | `FockCore`, `FockHilbert`, `toHilbert`, `annihilOp`, `createOp`, `annihilOp_createOp_commutator`, `annihilOp_commutator`, `createOp_commutator`, `numberOp`, `boseHubbardTruncatedH` |
| `Papers/arxiv_2605_04598/Dimer.lean` | Section II | `dimerNumberOp`, `hoppingH`, `dimerKet`, `dimerBasisKet`, `dimerSubspace`, `hoppingH_mapsTo_dimerSubspace`, `hoppingMatrix`, `hoppingMatrix_isSymm`, `inner_dimerBasisKet_hoppingH`, `hoppingH_eq_sum_outer` |
| `Papers/arxiv_2605_04598/Eigenvectors.lean` | Section III | `cOp`, `dOp`, `cDagOp`, `dDagOp`, `hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp`, `eigenvec`, `hoppingH_eigenvec` (Theorem III.1), `inner_eigenvec`, `normalizedEigenvec`, `mem_dimerSubspace_eq_sum_normalizedEigenvec`, `eigenvec_characterization`, `hoppingMatrix_mulVec_eigenvec`, `spectrum_hoppingH_eq_int`, `cascade_small_sectors` |
| `Papers/arxiv_2605_04598/Normalization.lean` | Section IV | `cScaledOp`, `dScaledOp`, `norm_sq_cScaledOp_add_norm_sq_dScaledOp`, `cScaledMatrix`, `dScaledMatrix`, `stackedScaledMatrix`, `stackedScaledMatrix_conjTranspose_mul_self`, `treeBranchOp`, `sqrt_choose_mul_inner_ket_one_treeBranchOp`, `sum_norm_sq_treeBranchOp` |
| `Papers/arxiv_2605_04598/CoherentStates.lean` | Section V | `coherentState0`, `coherentState`, `coherentState_eq_coherentState0`, `inner_coherentState`, `norm_coherentState`, `cCoord_coherentState`, `dCoord_coherentState`, `hoppingHCoherentState`, `inner_coherentState_hoppingH`, `energyProb`, `energyProb_nonneg`, `energyProb_neg_corrected`, `tsum_energyProb`, `erratum_energyProb_neg_counterexample` |
| `Papers/arxiv_2605_04598/CatStates.lean` | Section VI | `hoppingH_sq_normal_order`, `erratum_hoppingH_sq_counterexample`, `dimerNumberOp_sq_normal_order`, `erratum_dimerNumberOp_sq_counterexample`, `hoppingSqExpSector`, `hasDerivAt_toHilbert_hoppingSqExpSector`, `evolvedCoherentState`, `evolvedCoherentState_add_two_pi`, `evolvedCoherentState_add_pi`, `cexp_sq_mul_pi_div_two_eq`, `evolvedCoherentState_add_pi_div_two`, `evolvedCoherentState_pi_div_two`, `coherentState_ne_neg` |

## Source & Attribution

- **Title**: *Two-site Bose-Hubbard hopping and Schrödinger cat states*
- **Author(s)**: Madeline Berezowski, Artur Sowa, Jonas Fransson
- **Copyright**: Copyright © 2026 Madeline Berezowski, Artur Sowa, Jonas Fransson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04598 (`arXiv:2605.04598v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records minor mathematical discrepancies identified in the compiled LaTeX source of
Madeline Berezowski, Artur Sowa, and Jonas Fransson, *"Two-site Bose-Hubbard hopping and
Schrödinger cat states"* (`arXiv:2605.04598v1`, `dimer_hopping_eig_v2.tex`). Each item below is a
local typographical sign or exponent discrepancy that does not affect the main theorem
(Theorem III.1) or the Schrödinger cat state derivation in Section VI; in each case we provide both
a verified counterexample to the literal printed formula and a proof of the repaired identity under
standard Lean axioms.

---

### 1. Negative-energy measurement probability exponent (Section V, `dimer_hopping_eig_v2.tex:502`)

- **Source statement** (`dimer_hopping_eig_v2.tex:502`, `arXiv:2605.04598v1`): For $\alpha < 0$, the
  energy measurement probability in the coherent state $|w, z\rangle$ is printed as
  $$\mathcal{P}(E = \alpha < 0) = e^{-|w|^2 - |z|^2} \, |z|^{2\alpha} \sum_{n=0}^{\infty} \frac{|wz|^{2n}}{n! (n - \alpha)!}.$$
- **Discrepancy**: Because $\alpha < 0$, the factor $|z|^{2\alpha}$ has a negative exponent rather
  than the positive exponent $-2\alpha = 2|\alpha|$ arising from summing
  $e^{-|w|^2 - |z|^2} \frac{|w|^{2n} |z|^{2(n - \alpha)}}{n!(n - \alpha)!}$ over $n \ge 0$.
- **Counterexample**: At $w = 0$, $z = 2$, $\alpha = -1$, the true Born probability is
  $\mathcal{P}(E = -1) = 4 e^{-4}$, whereas the literal printed expression evaluates to
  $\frac{1}{4} e^{-4}$.
  Formalized in `Papers.arxiv_2605_04598.erratum_energyProb_neg_counterexample`
  (`Papers/arxiv_2605_04598/CoherentStates.lean`).
- **Repair**: Replacing $|z|^{2\alpha}$ by $|z|^{-2\alpha} = |z|^{2|\alpha|}$ gives the exact
  formula
  $$\mathcal{P}(E = \alpha) = e^{-|w|^2 - |z|^2} \, |z|^{-2\alpha} \sum_{n=0}^{\infty} \frac{|wz|^{2n}}{n! (n - \alpha)!} \qquad (\alpha < 0),$$
  proved in `Papers.arxiv_2605_04598.energyProb_neg_corrected`, with total probability
  $\sum_{\alpha \in \mathbb{Z}} \mathcal{P}(E = \alpha) = 1$ proved in
  `Papers.arxiv_2605_04598.tsum_energyProb`.

---

### 2. Sign of the cross term in the normal-ordered expansion of $\mathcal{H}^2$ (Section VI, `dimer_hopping_eig_v2.tex:509`)

- **Source statement** (`dimer_hopping_eig_v2.tex:509`, `arXiv:2605.04598v1`): The unnumbered
  normal-ordered expansion of $\mathcal{H}^2$ is printed as
  $$\mathcal{H}^2 = (\hat{a}_2^\dagger)^2 \hat{a}_3^2 + (\hat{a}_3^\dagger)^2 \hat{a}_2^2 - 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}.$$
- **Discrepancy**: Expanding $(\hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2)^2$ using
  the bosonic canonical commutation relations $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$ gives
  $\hat{a}_2^\dagger \hat{a}_3 \hat{a}_3^\dagger \hat{a}_2 = \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}_2$
  and
  $\hat{a}_3^\dagger \hat{a}_2 \hat{a}_2^\dagger \hat{a}_3 = \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}_3$,
  so the cross term has coefficient $+2$ rather than $-2$.
- **Counterexample**: Evaluating on $|2^1 3^1\rangle$ gives $\mathcal{H}^2 |2^1 3^1\rangle = 4 |2^1 3^1\rangle$,
  whereas the literal printed right-hand side yields $0$.
  Formalized in `Papers.arxiv_2605_04598.erratum_hoppingH_sq_counterexample`
  (`Papers/arxiv_2605_04598/CatStates.lean`).
- **Repair**: The exact normal-ordered identity
  $$\mathcal{H}^2 = (\hat{a}_2^\dagger)^2 \hat{a}_3^2 + (\hat{a}_3^\dagger)^2 \hat{a}_2^2 + 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}$$
  is proved in `Papers.arxiv_2605_04598.hoppingH_sq_normal_order`.

---

### 3. Signs of the quartic diagonal terms in the normal-ordered expansion of $\hat{N}^2$ (Section VI, `dimer_hopping_eig_v2.tex:513`)

- **Source statement** (`dimer_hopping_eig_v2.tex:513`, `arXiv:2605.04598v1`): The unnumbered
  normal-ordered expansion of $\hat{N}^2$ is printed as
  $$\hat{N}^2 = - (\hat{a}_2^\dagger)^2 \hat{a}_2^2 - (\hat{a}_3^\dagger)^2 \hat{a}_3^2 + 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}.$$
- **Discrepancy**: For each site $p \in \{2, 3\}$,
  $\hat{N}_p^2 = \hat{a}_p^\dagger \hat{a}_p \hat{a}_p^\dagger \hat{a}_p = \hat{a}_p^\dagger (\hat{a}_p^\dagger \hat{a}_p + 1) \hat{a}_p = (\hat{a}_p^\dagger)^2 \hat{a}_p^2 + \hat{N}_p$,
  so the quartic diagonal terms carry $+$ signs rather than $-$ signs.
- **Counterexample**: Evaluating on $|2^2 3^0\rangle$ gives $\hat{N}^2 |2^2 3^0\rangle = 4 |2^2 3^0\rangle$,
  whereas the literal printed right-hand side yields $0$.
  Formalized in `Papers.arxiv_2605_04598.erratum_dimerNumberOp_sq_counterexample`
  (`Papers/arxiv_2605_04598/CatStates.lean`).
- **Repair**: The exact normal-ordered identity
  $$\hat{N}^2 = (\hat{a}_2^\dagger)^2 \hat{a}_2^2 + (\hat{a}_3^\dagger)^2 \hat{a}_3^2 + 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}$$
  is proved in `Papers.arxiv_2605_04598.dimerNumberOp_sq_normal_order`.
