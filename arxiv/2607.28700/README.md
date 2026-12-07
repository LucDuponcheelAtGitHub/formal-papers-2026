# Formalization of `arXiv:2607.28700`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations and homomorphic vector analytics of the Boneh–Goh–Nissim (BGN) somewhat homomorphic cryptosystem from *Bridging the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic BGN Cryptosystem* (`arXiv:2607.28700`).

## Source & Attribution

- **Title**: *Bridging the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic BGN Cryptosystem*
- **Author(s)**: Sefik Serengil, Alper Ozpinar
- **Copyright**: Copyright © 2026 Sefik Serengil, Alper Ozpinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28700 (`arXiv:2607.28700v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic identities, cryptographic correctness theorems, and homomorphic vector analytics in Sections 2 and 3 (Equations (1)–(14) and Snippets 1–2 of `main.tex`), together with the Encrypted × Plain linear collapse (Section 4.1) and the fixed-point decimal quantization discrete-logarithm scaling bound (Sections 2.4.2 and 4), are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_28700`.

Section 4's hardware execution-time, key-size, and accuracy tables (Tables 2–4, measured empirically on LFW/FaceNet embeddings using `lightphe` and `TenSEAL`) report empirical benchmark measurements rather than deductive mathematical theorems and are accordingly outside the scope of formal proof.

## Module Structure

- [Papers/arxiv_2607_28700.lean](Papers/arxiv_2607_28700/) — Public umbrella re-exporting all submodules.
- [Papers/arxiv_2607_28700/Curve.lean](Papers/arxiv_2607_28700/Curve.lean) — Section 2.1: the supersingular elliptic curve $E(\mathbb{F}_p) : y^2 = x^3 + x$ (`bgnCurve`), exact point count $\#E(\mathbb{F}_p) = p + 1$ (`card_bgnCurve_point`), supersingularity equivalence $p \equiv 3 \pmod 4$ (`isSupersingular_bgnCurve_iff`), and unconditional existence of cofactor-scaled order-$n$ generators (`exists_cofactor_generator`, `torsionBy_eq_zmultiples_of_addOrderOf`).
- [Papers/arxiv_2607_28700/Pairing.lean](Papers/arxiv_2607_28700/Pairing.lean) — Section 2.3: the quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p[i]$ (`BGNTargetField`), distortion automorphism $\phi(x, y) = (-x, i \cdot y)$ (`distortionAut`), and non-degenerate modified Weil pairing $\hat{e} : E(\mathbb{F}_p)[n] \times E(\mathbb{F}_p)[n] \to \mu_n(\mathbb{F}_{p^2})$ (`modifiedWeilPairing`, `isPrimitiveRoot_modifiedWeilPairingMul_self`), constructed directly by Galois descent from `TauCeti.Isogeny.weilPairing`, `WeierstrassCurve.weilPairing_torsionGaloisAction`, and `WeierstrassCurve.Affine.Point.addEquivVariableChange`.
- [Papers/arxiv_2607_28700/Scheme.lean](Papers/arxiv_2607_28700/Scheme.lean) — Sections 2.1–2.4 & 3: complete BGN key pair (`BGNKey`), exact subgroup orders (`addOrderOf_h`, `addOrderOf_decBase₁`, `orderOf_targetGen`, `orderOf_targetBlind`, `orderOf_decBaseT`), source-group additive/scalar homomorphisms (`encrypt₁_add`, `encrypt₁_zsmul`), target-group bilinear pairing multiplication and unbounded aggregation (`pairing_encrypt₁_expand`, `pairing_encrypt₁`, `encryptT_mul`, `encryptT_prod`), cross-layer lifting (`lift₁_encrypt₁`, `cross_add_encrypt`), two-tiered bounded discrete-logarithm decryption (`decrypt₁_encrypt₁`, `decryptT_encryptT`, `decryptT_pairing`), unified two-tiered ciphertext API with depth-1 guardrail (`BGNCiphertext`, Snippet 1), and unconditional concrete non-vacuity witnesses (`exists_bgnKey_of_params`, `nonempty_bgnKey_59`, `nonempty_bgnKey_947`).
- [Papers/arxiv_2607_28700/VectorMetrics.lean](Papers/arxiv_2607_28700/VectorMetrics.lean) — Sections 3.1 & 4.1: encrypted × encrypted dot product (`encDotProduct`, `decryptT_encDotProduct_int`), $L_2$-normalized cosine similarity bridge (`cosineSimilarity_eq_sum_of_norm_eq_one`), encrypted × encrypted squared Euclidean distance (`encSqEuclideanDistNeg`, `encSqEuclideanDist`, `decryptT_encSqEuclideanDistNeg`, `sq_dist_euclideanSpace`), encrypted × plain linear evaluation (`encPlainDotProduct`, `decrypt₁_encPlainDotProduct`), fixed-point quantization scaling bounds (`quantized_dot_product_scale`, `quantized_dot_product_bound`), and exact Snippet 2 verifications (`snippet2_dot_product`, `snippet2_sq_euclidean_distance`, `snippet2_concrete_947`).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Claim | Lean Declaration (`Papers.arxiv_2607_28700.*`) |
| :--- | :--- | :--- |
| §2.1, Eqs. (1)–(2) (`L166-172`) | $n = q_1 q_2$, $p = n l - 1$, $4 \mid l \implies p \equiv 3 \pmod 4$ | `mod_four_eq_three_of_bgn_params` |
| §2.1, Eq. (3) (`L172-177`) | $E(\mathbb{F}_p): y^2 = x^3 + x$ is supersingular iff $p \equiv 3 \pmod 4$, with $\#E(\mathbb{F}_p) = p + 1$ | `isElliptic_bgnCurve_zmod`, `card_bgnCurve_point`, `frobeniusTrace_bgnCurve`, `isSupersingular_bgnCurve_iff` |
| §2.1, Step 4 (`L178`) | Cofactor scaling $G = l \cdot Q$ gives $n$-torsion points and an exact order-$n$ generator exists | `cofactor_nsmul_mem_torsion`, `exists_cofactor_generator`, `torsionBy_eq_zmultiples_of_addOrderOf` |
| §2.1, Step 5, Eq. (4) (`L179-184`) | $u = r_0 \cdot G$ has order $n$; $h = q_2 \cdot u = (q_2 r_0) \cdot G$ has order $q_1$ | `BGNKey.addOrderOf_u`, `BGNKey.h_eq`, `BGNKey.n_nsmul_u`, `BGNKey.addOrderOf_h` |
| §2.2, Eqs. (5)–(7) (`L192-204`) | $C = m \cdot G + r \cdot h$ supports unbounded addition and scalar multiplication in $\mathbb{G}_1$ | `BGNKey.encrypt₁`, `BGNKey.encrypt₁_add`, `BGNKey.encrypt₁_zsmul`, `BGNKey.encrypt₁_sum`, `BGNKey.encrypt₁_linear_comb` |
| §2.3, Eq. (8) (`L207-238`) | Quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p[i]$, distortion map $\phi$, non-degenerate bilinear pairing $\hat{e}$ | `BGNTargetField`, `targetI_sq`, `distortionAut`, `modifiedWeilPairingMul`, `isPrimitiveRoot_modifiedWeilPairingMul_self` |
| §2.3, Eqs. (9)–(11) (`L213-229`) | Bilinear multiplication $e(C_1, C_2) = g^{m_1 m_2} h_T^R$ and unbounded target-group aggregation | `BGNKey.pairing_encrypt₁_expand`, `BGNKey.pairing_encrypt₁`, `BGNKey.encryptT_mul`, `BGNKey.encryptT_prod` |
| §2.4.1, Eq. (12) (`L243-249`) | $q_1 \cdot C = m \cdot (q_1 \cdot G)$ with $\operatorname{ord}(q_1 \cdot G) = q_2$ and unique DLP recovery on $[0, q_2)$ | `BGNKey.addOrderOf_decBase₁`, `BGNKey.stripBlind₁`, `BGNKey.decBase₁_nsmul_inj`, `BGNKey.decrypt₁_encrypt₁` |
| §2.4.2, Eqs. (13)–(14) (`L250-260`) | $C_T^{q_1} = (g^{q_1})^m$ with $\operatorname{ord}(g^{q_1}) = q_2$ and unique target-group DLP recovery on $[0, q_2)$ | `BGNKey.orderOf_decBaseT`, `BGNKey.stripBlindT`, `BGNKey.decBaseT_pow_inj`, `BGNKey.decryptT_encryptT`, `BGNKey.decryptT_pairing` |
| §3, Snippet 1 (`L264-316`) | Two-tiered API: addition, multiplication, iterated scaling, cross-layer addition, and depth-1 rejection | `BGNCiphertext`, `BGNCiphertext.decrypt_add_encrypt`, `BGNCiphertext.decrypt_mul_encrypt`, `BGNCiphertext.decrypt_double_add`, `BGNCiphertext.decrypt_iterated_zsmul`, `BGNCiphertext.decrypt_cross_layer_add`, `BGNCiphertext.mul_layer2_left` |
| §3.1, Snippet 2 (`L321-361`) | Encrypted dot product, $L_2$-normalized cosine similarity, and squared Euclidean distance | `BGNKey.decryptT_encDotProduct_int`, `cosineSimilarity_eq_sum_of_norm_eq_one`, `BGNKey.decryptT_encSqEuclideanDistNeg`, `sq_dist_euclideanSpace`, `snippet2_dot_product`, `snippet2_sq_euclidean_distance`, `snippet2_concrete_947` |
| §2.4.2 & §4 (`L260, 433-437, 493`) | Encrypted × Plain source-group linear dot product; $10^{2\delta}$ quantization DLP range scaling | `BGNKey.decrypt₁_encPlainDotProduct`, `quantized_dot_product_scale`, `quantized_dot_product_bound` |

## Implementation Notes

- **Pairing instantiation**: Section 2.3 (`main.tex:207, 238`) notes that BGN operates with either a modified Weil or modified Tate pairing coupled with a distortion map on $E : y^2 = x^3 + x$ over $\mathbb{F}_{p^2} = \mathbb{F}_p[i]$. This formalization constructs the modified Weil pairing $\hat{e}(P, Q) = e_n(\iota(P), \phi(\iota(Q)))$ by Galois descent from `TauCeti.Isogeny.weilPairing` (using `WeierstrassCurve.weilPairing_torsionGaloisAction` and `InfiniteGalois.mem_range_algebraMap_iff_fixed`) composed with the Weierstrass distortion automorphism $\phi(x, y) = (-x, i \cdot y)$, and proves unconditionally that $\hat{e}(G, G)$ is a primitive $n$-th root of unity in $\mathbb{F}_{p^2}$.
- **Plaintext and blinding domain**: Encryption accepts arbitrary integer plaintexts $m \in \mathbb{Z}$ and blinding scalars $r \in \mathbb{Z}$, accommodating negative inputs such as `cs.encrypt(-1)` in Snippet 2 (`main.tex:343`). Consistent with Section 2.4 (`main.tex:248, 260`), bounded discrete-logarithm decryption uniquely recovers non-negative result plaintexts in $[0, q_2)$ (the order of both decryption bases $q_1 \cdot G$ and $g^{q_1}$), while algebraic cancellation $q_1 \cdot (r \cdot h) = 0$ holds for every $r \in \mathbb{Z}$, including the interval $[1, q_2 - 1]$ written in Section 2.2 (`main.tex:192`).
- **Concrete non-vacuity**: `exists_bgnKey_of_params` establishes unconditional existence of a full `BGNKey` for every valid prime parameter tuple $(q_1, q_2, l, p)$, and `nonempty_bgnKey_59` ($p = 59 = 3 \cdot 5 \cdot 4 - 1$) and `nonempty_bgnKey_947` ($p = 947 = 3 \cdot 79 \cdot 4 - 1$, with `snippet2_concrete_947`) provide concrete ground witnesses.
