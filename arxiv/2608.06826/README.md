# Formalization of `arXiv:2608.06826` (POKEx)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **POKEx: Performance analysis of POKE-key exchange and SIDH-variants** by Hyeonhak Kim and Suhri Kim (`arXiv:2608.06826`, DOI `10.1109/ACCESS.2026.3660893`).

## Source & Attribution

- **Title**: *POKEx: Performance analysis of POKE-key exchange and SIDH-variants*
- **Author(s)**: Hyeonhak Kim, Suhri Kim
- **Copyright**: Copyright © 2026 Hyeonhak Kim, Suhri Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06826 (`arXiv:2608.06826v1`); DOI: https://doi.org/10.1109/ACCESS.2026.3660893
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2608_06826.Preliminaries` | Isogeny preliminaries (Section 2 & Section 4.1): SIDH shared-secret `j`-invariant agreement, Kani 2D isogeny matrix and kernel identity, M-SIDH masking group $\mu_2(N)$ and Weil-pairing check, artificial $A$-orientations (binSIDH/terSIDH), supersingularity of $E_0 : y^2 = x^3 + x$ ($j = 1728$) for $p \equiv 3 \pmod{4}$, and properties of the 431-bit POKEx prime $p = 2^{129}\cdot 3^{164}\cdot 5^{18} - 1$. |
| `Papers.arxiv_2608_06826.TightFO` | Hidden-bit advantage normalization (`|Pr[b' = b] - 1/2| = Adv_{2w} / 2`) and sharpened concrete ROM IND-CCA bounds for perfectly correct `FO-notbot` (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`). |
| `Papers.arxiv_2608_06826.PokePKE` | POKÉ PKE (Section 3.1, Figure 1) on genuine `Mathlib` / `TauCeti` supersingular elliptic curves, Vélu isogenies, torsion bases, and $\mathrm{SL}_2(\mathbb{Z}/5^c\mathbb{Z})$ masking matrices, packaged as `Cslib.Crypto.Protocols.ExplicitCoinPKE`, with 2D-representation uniqueness and perfect (`0`-)correctness. |
| `Papers.arxiv_2608_06826.PokeINDCPA` | Problem 1 (C-POKE) and Theorem 1: explicit ROM IND-CPA reduction from POKÉ PKE (with `KDF` modeled as a random oracle) to C-POKE. |
| `Papers.arxiv_2608_06826.PokexKEM` | POKEx KEM (Section 3.2, Algorithms 1–3, Figure 2), perfect KEM correctness, implicit pseudorandom rejection, and Theorem 2 (IND-CCA security of POKEx). |
| `Papers.arxiv_2608_06826.Witness` | Unconditional non-degenerate intended-domain witnesses over a genuine finite field $F/\mathbb{F}_{11}$ (and $\overline{\mathbb{F}}_{11}$ for the Weil-pairing check) on $E_0 : y^2 = x^3 + x$ with separable Vélu isogenies. |

## Paper-to-Lean Mapping

All source locators refer to `main.tex` (`arXiv:2608.06826`).

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_06826.*`) |
|---|---|
| §2.1 SIDH shared secret (`main.tex:168-172, 179-185`) | `sidh_shared_secret_j_eq` |
| §2.1 Kani 2D isogeny & kernel (`main.tex:179-198`) | `kaniMap`, `kaniDual`, `kaniDual_comp_kaniMap`, `kaniMap_comp_kaniDual`, `kaniMap_kernel_point` |
| §2.2 M-SIDH $\mu_2(N)$ & Weil pairing (`main.tex:205-220`) | `msidhMaskGroup`, `mem_msidhMaskGroup_iff`, `msidh_weilPairing_masked` |
| §2.3 Artificial $A$-orientation (`main.tex:226-237`) | `ArtificialOrientation`, `ArtificialOrientation.card_sup_eq_mul` |
| §3.1 POKÉ PKE & Fig. 1 (`main.tex:247-353`) | `PokeSetup`, `PokeIsogenyWitness`, `pokePublicKeyOfIsogeny`, `pokeKeyGen`, `pokeEncapCore`, `pokeEncryptDet`, `pokeRecoverSecret`, `pokeDecrypt`, `pokeExplicitCoinPKE` |
| §3.1 / §3.2.4 POKÉ perfect correctness (`main.tex:275-282, 535`) | `poke_pushforward_kernel_eq`, `poke_existsUnique_pushforward_isogeny`, `poke_recoverSecret_eq_some`, `poke_decrypt_encryptDet`, `poke_perfect_on_support`, `poke_deltaCorrect_zero` |
| §3.2 POKEx Algorithms 1–3 & Fig. 2 (`main.tex:379-473`) | `pokexScheme`, `pokexScheme256`, `pokexKeyGen`, `pokexEncap`, `pokexDecap`, `pokex_decaps_encap_eq`, `pokex_decaps_reencrypt_fail_eq` |
| Problem 1: C-POKE (`main.tex:480-514`) | `cpokeExperiment`, `cpokeAdvantage` |
| Theorem 1: ROM IND-CPA of POKÉ (`main.tex:516-524`) | `pokeIndCpaRomGame`, `pokeIndCpaRomAdvantage`, `pokeIndCpaToCPoke`, `theorem_1_poke_indCpa_rom_le_cpoke`, `theorem_1_poke_indCpa_of_cpoke_bound` |
| Theorem 2: ROM IND-CCA of POKEx (`main.tex:526-536`) | `theorem_2_pokex_indCca_le`, `theorem_2_pokex_indCca_explicit_le`, `theorem_2_pokex_indCca_tight_le`, `theorem_2_pokex_indCca_twoWorld_le` |
| §3.1 & §4.1.3 Starting curve & prime (`main.tex:247, 573-579`) | `pokeStartingCurve`, `pokeStartingCurve_Δ`, `pokeStartingCurve_isElliptic`, `pokeStartingCurve_j`, `pokeStartingCurve_isSupersingular`, `pokexPrime`, `pokexPrime_bitLength`, `pokexPrime_mod_four` |
| Non-vacuity witnesses | `witness_pokeSetup_and_isogeny`, `witness_poke_and_pokex_theorem_2`, `witness_theorem_1_poke_indCpa`, `witness_alg1_swapped_kernel_discrepancy`, `witness_kani_neg_d1_discrepancy`, `witness_msidh_bob_exponent_discrepancy` |

Section 4.2 (Tables 1–2, `main.tex:580-632`) reports empirical C benchmark runtimes and key/ciphertext byte sizes rather than mathematical theorems and is therefore outside the mathematical proof scope.

## Formalization Notes

Three minor typographical slips appear in `main.tex` (`arXiv:2608.06826`); each is witnessed by both a general counterexample theorem and a concrete intended-domain witness under standard Lean axioms, and the formalization uses the mathematically consistent formulas from the surrounding sections:

1. **Swapped $(R_0, S_0)$ in Algorithm 1 and Figure 2 (`main.tex:394, 456`)**: Algorithm 1 line 7 (`main.tex:394`) and Figure 2 (`main.tex:456`) write $R_A, S_A = [\gamma_3]\phi(S_0), [\gamma_3]\phi(R_0)$, swapping $R_0$ and $S_0$ relative to Section 3.1 (`main.tex:254`), Figure 1 (`main.tex:323`), and Problem 1 (`main.tex:487`), which all specify $R_A, S_A = [\gamma_3]\phi(R_0), [\gamma_3]\phi(S_0)$. Swapping the basis points causes Bob's $3^b$-isogeny kernel $\langle R_A + [\delta] S_A\rangle$ to disagree with the pushforward $\phi(\langle R_0 + [\delta] S_0\rangle)$ already at $\delta = 0$, as proved in `Papers.arxiv_2608_06826.poke_alg1_swapped_kernel_counterexample` and instantiated over $F/\mathbb{F}_{11}$ in `Papers.arxiv_2608_06826.witness_alg1_swapped_kernel_discrepancy`. `pokePublicKeyOfIsogeny` follows Section 3.1 and Problem 1.
2. **Sign in Kani's 2D isogeny kernel (`main.tex:198`)**: Section 2.1 (`main.tex:193-198`) defines $\rho = \begin{pmatrix} \phi & \hat{\gamma}' \\ -\gamma & \hat{\phi}' \end{pmatrix} : E_0 \times E_3 \to E_1 \times E_2$ (`Papers.arxiv_2608_06826.kaniMap`, satisfying $\tilde{\rho}\circ\rho = [d_1 + d_2]$ in `kaniDual_comp_kaniMap`), and writes the kernel generator as $([-d_1]P_0, \gamma' \circ \phi(P_0))$ for $P_0 \in E_0[d_1 + d_2]$. Evaluating $\rho$ directly gives $\phi([d_1]P_0) + \hat{\gamma}'(\gamma'(\phi(P_0))) = [d_1 + d_2]\phi(P_0) = 0$ and $-\gamma([d_1]P_0) + \hat{\phi}'(\phi'(\gamma(P_0))) = 0$, so the kernel element is $([d_1]P_0, \gamma'(\phi(P_0))) = ([-d_2]P_0, \gamma'(\phi(P_0)))$ (`Papers.arxiv_2608_06826.kaniMap_kernel_point`). Using $[-d_1]$ instead of $[d_1]$ leaves first coordinate $[d_2 - d_1]\phi(P_0)$, which is nonzero already for $d_1 = 1$, $d_2 = 2$, $\phi = \mathrm{id}$, and any nonzero $P_0 \in E_0[3]$, as proved in `Papers.arxiv_2608_06826.kani_neg_d1_counterexample` and instantiated on $E_0 / F$ in `Papers.arxiv_2608_06826.witness_kani_neg_d1_discrepancy`.
3. **Exponent in M-SIDH Bob's Weil-pairing check (`main.tex:220`)**: Section 2.2 (`main.tex:220`) writes Bob's pairing verification for Alice's public key $(R_B, S_B) = ([\alpha]\phi_A(P_B), [\alpha]\phi_A(Q_B))$ with $\deg\phi_A = A$ and $\alpha \in \mu_2(B)$ ($\alpha^2 \equiv 1 \pmod B$) as $e_B(R_B, S_B) = e_B(P_B, Q_B)^B$ instead of $e_B(P_B, Q_B)^A$. Since $e_B$ takes values in $\mu_B$, raising to the $B$-th power collapses to $1$, whereas $e_B(R_B, S_B) = e_B(P_B, Q_B)^{\alpha^2 A} = e_B(P_B, Q_B)^A$ (`Papers.arxiv_2608_06826.msidh_weilPairing_masked`). The discrepancy is proved in `Papers.arxiv_2608_06826.msidh_bob_exponent_counterexample` and instantiated on $E_0 / \overline{\mathbb{F}}_{11}$ with $A = 2$, $B = 3$, $\alpha = -1 \in \mu_2(3)$ in `Papers.arxiv_2608_06826.witness_msidh_bob_exponent_discrepancy`.

## Upstream Reuse

The formalization reuses canonical upstream definitions and theorems across `Mathlib`, `TauCeti`, and `CslibFrontier`:

- **Elliptic curves & isogenies (`Mathlib`, `TauCeti`)**: `WeierstrassCurve`, `WeierstrassCurve.IsElliptic`, `WeierstrassCurve.IsSupersingular`, `WeierstrassCurve.isSupersingular_iff_card_point_modEq_one`, `WeierstrassCurve.isSupersingular_baseChange_iff`, `WeierstrassCurve.Affine.veluCurve`, `WeierstrassCurve.Affine.veluIsogeny`, `WeierstrassCurve.nonempty_basis_torsionBy`, `TauCeti.Isogeny.Isogeny`, `TauCeti.Isogeny.Hom`, `TauCeti.Isogeny.Hom.degreeForm`, `TauCeti.Isogeny.Hom.torsionLinearMap`, `TauCeti.Isogeny.weilPairing`, `TauCeti.Isogeny.weilPairing_nondegenerate`.
- **Probabilistic cryptography & Fujisaki–Okamoto (`CslibFrontier`)**: `Cslib.BitString`, `Cslib.Crypto.Protocols.ExplicitCoinPKE`, `Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect`, `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`, `Scheme.keyGenNotBot`, `Scheme.encapsNotBot`, `Scheme.decapsNotBot`, `Scheme.roIndCcaGame`, `Scheme.romCpaReduction`, `Cslib.OracleComp.IdenticalUntilBad`, `Cslib.RandomOracle.run_interpret_memoize`, `Cslib.Probability.CloseTo`.
