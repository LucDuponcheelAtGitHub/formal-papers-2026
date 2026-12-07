# Basis Rigidity of the AES S-box and Generic Rigidity of Inversion under Affine Transformations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zheng Zhang and Na Zhang, *Basis Rigidity of the AES S-box and Generic
Rigidity of Inversion under Affine Transformations* (`arXiv:2609.13644v1`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Basis Rigidity of the AES S-box and Generic Rigidity of Inversion under Affine Transformations*
- **Author(s)**: Zheng Zhang, Na Zhang
- **Copyright**: Copyright © 2026 Zheng Zhang, Na Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13644 (`arXiv:2609.13644v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every mathematical definition, lemma, proposition, theorem, corollary, and algebraic verification
table in Sections 2, 3, and 4.1–4.2 of `arXiv:2609.13644v1` is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Deterministic Basis Rigidity & AES S-box (Section 2)**:
  - Ordered $\mathbb{F}_2$-basis coordinate realizations $F_B = P_B^{-1} F P_B$, basis
    equivalence $B \sim_F B'$, linear stabilizers $\mathrm{Stab}(F)$, basis rigidity, and the
    orbit-stabilizer count $N_{\mathrm{rep}}(F) = |\mathrm{GL}_n(\mathbb{F}_2)| / |\mathrm{Stab}(F)|$.
  - Classification of two-sided $\mathbb{F}_2$-linear equivalences $J_n T = U J_n$ for $n \ge 4$
    (`thm:yuan`), stabilizer reduction for affine post-processed inversion $F_{A,c}(x) = A(J_n(x)) + c$
    (`lem:reduction`, `thm:stabilizer-reduction`), and $\mathrm{Stab}(J_n) = \langle \sigma \rangle$.
  - Linearized polynomial coefficient compatibility (`prop:coefficient-compatibility`),
    deterministic coefficient rigidity criterion (`thm:coefficient-rigidity`), and the $\lambda_0 \neq 0$
    coprime exponent remark (`rem:lambda-zero`).
  - Explicit construction of the AES field $\mathbb{F}_2[t]/(t^8 + t^4 + t^3 + t + 1)$, linearized
    polynomial verification, linear layer rigidity $\mathrm{Stab}(A_{\mathrm{AES}} \circ J_8) = \{I\}$
    (`thm:aes-linear-rigidity`), and full AES S-box basis rigidity (`cor:aes-rigidity`).
- **Generic Rigidity & Refined Bounds (Section 3)**:
  - Conjugator cosets and cardinalities (`lem:conjugator-cosets`), $(n/d_r)$-th powers of
    semilinear candidates (`lem:semilinear-power`), conjugacy of multiplication maps
    (`lem:multiplication-conjugacy`), relative-norm conjugacy characterization
    (`thm:semilinear-conjugacy`), and multiplicative order divisibility (`cor:conjugacy-indicator`).
  - Exact $\mathbb{F}_2$-dimensions $\dim_{\mathbb{F}_2} Z(T_{a,r}) = n d_r / e_{a,r}$ of
    centralizer algebras (`lem:multiplication-centralizer`, `lem:twisted-centralizer`).
  - Generic rigidity upper bound $p_n \le (n/c_0) 2^{-n^2/2 + n}$ for $n \ge 4$ with
    $c_0 = \prod_{j=1}^\infty (1 - 2^{-j}) > 0$ (`thm:generic-rigidity`) and its affine extension,
    inverse Frobenius degree parity characterization (`lem:inverse-frobenius-degree`), and the
    grouped finite-dimensional bound $B_n^{\mathrm{conj}}$ (`prop:grouped-refined-bound`).
- **Exact Algebraic Verifications (Section 4)**:
  - Irreducibility of the defining polynomials $m_3, \dots, m_8$ over $\mathbb{F}_2$, exact
    stabilizer orders $|\mathrm{Stab}(S_{\mathrm{AES}})| = 1$, $|\mathrm{Stab}(J_8)| = 8$, and
    $|\mathrm{Stab}(A_{\mathrm{AES}} \circ J_8)| = 1$, and exact orders $|\mathrm{GL}_n(\mathbb{F}_2)|$
    for $n = 3, 4, 5$. Section 4.3 describes empirical pseudorandom Monte Carlo experiments
    (with RNG seed `20260906+n`), which are numerical simulations rather than mathematical theorems.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_13644.lean` | Umbrella export | Re-exports all modules below |
| `Papers/arxiv_2609_13644/Defs.lean` | §2.1–2.2 (`def:basis-equivalence`, `def:basis-rigidity`, `def:transformed-inversion`, `lem:reduction`) | `basisChangeMatrix`, `coordRealization`, `BasisEquiv`, `IsBasisRigid`, `linearStabilizer`, `basisToGL`, `fieldInv`, `transformedInv`, `semilinearCand`, `semilinearConjCand` |
| `Papers/arxiv_2609_13644/InversionEquiv.lean` | §2.2 (`thm:yuan`, `thm:stabilizer-reduction`) | `yuan_inverse_equiv`, `mem_linearStabilizer_transformedInv_iff_semilinear`, `mem_linearStabilizer_fieldInv_iff` |
| `Papers/arxiv_2609_13644/LinearizedCoeffs.lean` | §2.3 & §3.3 linearized polynomials | `evalLinearized`, `linearizedCoeffsEquiv`, `linearizedCoeffs`, `comp_semilinearCand_eq_iff_linearizedCoeffs` |
| `Papers/arxiv_2609_13644/CoefficientRigidity.lean` | §2.3 (`prop:coefficient-compatibility`, `thm:coefficient-rigidity`, `rem:lambda-zero`) | `linearizedSupport`, `coeffRatioUnit`, `coefficient_compatibility`, `linearStabilizer_comp_fieldInv_eq_bot_of_coeff`, `gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero` |
| `Papers/arxiv_2609_13644/AESRigidity.lean` | §2.4 (`thm:aes-linear-rigidity`, `cor:aes-rigidity`) | `AESField`, `aesLinearMap`, `aesSBox`, `linearStabilizer_aesLinearMap_comp_fieldInv`, `linearStabilizer_aesSBox`, `isBasisRigid_aesSBox` |
| `Papers/arxiv_2609_13644/SemilinearConjugacy.lean` | §3.1–3.2 (`lem:conjugator-cosets`, `lem:semilinear-power`, `lem:multiplication-conjugacy`, `thm:semilinear-conjugacy`, `cor:conjugacy-indicator`) | `conjugatorSet`, `groupCentralizer`, `subIndex`, `normSubfield`, `relNormCand`, `semilinearCand_pow_div_gcd`, `isConj_mulLinearEquiv_iff`, `isConj_semilinearCand_semilinearConjCand_iff` |
| `Papers/arxiv_2609_13644/Centralizers.lean` | §3.3 (`def:centralizer-algebra`, `lem:multiplication-centralizer`, `lem:twisted-centralizer`) | `centralizerAlgebra`, `candNormDegree`, `finrank_centralizerAlgebra_mulLinearEquiv`, `finrank_centralizerAlgebra_semilinearCand`, `finrank_centralizerAlgebra_semilinearCand_unified` |
| `Papers/arxiv_2609_13644/GenericRigidity.lean` | §3.4–3.5 (`equpn`, `thm:generic-rigidity`, `lem:inverse-frobenius-degree`, `prop:grouped-refined-bound`) | `exceptionalProb`, `eulerProductTwo`, `generic_rigidity_bound`, `generic_rigidity_affine_bound`, `refinedConjBound`, `inv_eq_frobenius_iff_even_half`, `exactDegConjCount`, `refinedConjBound_eq_grouped` |
| `Papers/arxiv_2609_13644/ComputationalVerification.lean` | §4.1–4.2 (`tab:aes-exact-verification`, `tab:exact-probabilities`) | `irreducible_irredPoly3`–`7`, `natCard_linearStabilizer_aesSBox`, `natCard_linearStabilizer_fieldInv_aesField`, `natCard_gl_three_zmod2`–`five` |

## Building

```bash
lake build
```
