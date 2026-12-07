# Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Ayoub Ghriss** and **Sourav Chakraborty**, *Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones* (`arXiv:2607.17419v1`).

## Formalization Notes

- **Title**: *Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones*
- **Author(s)**: Ayoub Ghriss, Sourav Chakraborty
- **Source**: https://arxiv.org/abs/2607.17419 (`arXiv:2607.17419v1`, CC BY 4.0)

None.

## Source & Attribution

- **Title**: *Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones*
- **Author(s)**: Ayoub Ghriss, Sourav Chakraborty
- **Copyright**: Copyright © 2026 Ayoub Ghriss, Sourav Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17419 (`arXiv:2607.17419v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, standing assumptions, lemmas, propositions, theorems, constructive finite-field dictionaries, and algorithmic recurrence equivalences in `arXiv:2607.17419v1` are formalized inside `namespace Papers.arxiv_2607_17419` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems. Empirical hardware benchmarks on NVIDIA H100 GPUs and neural-network training/evaluation accuracy tables (Sections 4.3 and 5, Appendix E.2–E.4, Appendix F) report experimental measurements rather than mathematical theorems and are outside the scope of formalization; the mathematical recurrences, state-dimension formulas, RoPE attenuation ratios, and chunked/scan algorithms analyzed in Sections 4 and 5 and Appendices D–E.1 are formalized in full.

## Section-to-Module Mapping

| Source Section / Appendix (`arXiv:2607.17419v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2, Appendix A.1–A.2, Appendix B | `Papers.arxiv_2607_17419.ConicAttention` | Causal softmax and additive-state linearized attention; canonical exponential RKHS feature series and sphere norm; RMSNorm unit-sphere temperature lift; Assumptions 1–3; parameter-free convex output-level gating; unique orthogonal irreducible decomposition of symmetric cones and verification of the orthant $\mathbb{R}_+$, Lorentz $\mathcal{L}^m_+$ ($m \ge 3$), and PSD $\mathbb{S}^m_+$ ($m \ge 2$) families; classical orthant, Lorentz, rank-one PSD, and LDL/Cholesky feature maps. |
| Section 3.1–3.2, Appendix A.4, Appendix C.1–C.6 | `Papers.arxiv_2607_17419.ConePacking` | Cone interference $\mu(\mathcal{K}, T)$ and $\epsilon$-capacity $\mathsf{C}_\epsilon(\mathcal{K})$; Welch lower bound, orthant ceiling, equiangular tight frame equality characterization, and real Gerzon bound; Lorentz extreme-ray Rankin wall; one-sided uniform spherical-cap measure bound; rank-one PSD extreme-ray characterization, exponential spherical-cap packing bound, Welch floor, interior perturbation limit, and higher-order $(2r)$-symmetric tensor features of ambient dimension $\binom{p+2r-1}{2r}$; Haar-average Frobenius overlap minimization over $O(p)$; prime-power mutually unbiased basis realification and DeVore sparse polynomial dictionaries. |
| Section 3.3, Section 5.3, Appendix A.5, Appendix C.7–C.9 | `Papers.arxiv_2607_17419.RetrievalSNR` | Expected power signal-to-noise ratio under independent isotropic Gaussian values $\mathcal{N}(0, I_{d_v}/d_v)$ and deterministic orthonormal values; idealized Welch-scale retrieval for linear ($\Theta(p)$) and rank-one PSD ($\Theta(p^2)$) features; softmax temperature sharpening, partition cancellation, asymptotic capacity limit, and logarithmic inverse-temperature threshold; Taylor decomposition of $\exp(\langle q, k \rangle)$ through PSD and Lorentz-gated cone atoms; single-plane RoPE relative score attenuation. |
| Section 4.1–4.2, Appendix D.2, Appendix E.1 | `Papers.arxiv_2607_17419.ChunkedRecurrence` | Block-summed $\mathrm{KATA}\text{-}\Sigma g$ and block-product $\mathrm{KATA}\text{-}\mathrm{M}g$ PSD maps and state dimensions; exact equivalence of the zero-padded chunkwise forward pass with sequential linear attention; $\lceil \log_2 N_C \rceil$-round parallel associative tree-scan prefix sum. |
| Section 5.2, Appendix D.1 & D.3 | `Papers.arxiv_2607_17419.ChunkedDelta` | $\mathrm{GatedKATA}$ multiplicative unrolling and convex-gate Frobenius norm bound; $\mathrm{DeltaKATA}$ exact overwrite, $\mathrm{GatedDeltaKATA}$ recurrence, and causal forward-substitution unrolling; WY-free chunked delta-rule forward pass with $\lceil \log_2 C \rceil$ nilpotent Neumann doublings; complete 11-equation per-chunk reverse-mode backward pass, unconditional Frobenius cotangent VJP adjoint identity, and nonlinear directional derivatives. |

## Companion Reusable Prerequisites (`PaperLib`)

- `PaperLib.Optimization.Conic.SymmetricCone`: cone automorphisms, homogeneity, symmetric and irreducible symmetric cones, Krein–Milman extreme-ray span, orthogonal direct-product uniqueness, and irreducibility/homogeneity of orthant, Lorentz, and PSD cones.
- `PaperLib.Geometry.SpherePacking.WelchRankin`: mutual coherence, cone-restricted interference and $\epsilon$-capacity, real Welch and Gerzon bounds, Rankin obtuse spherical-code bounds, one-sided uniform spherical-cap measure bounds, and greedy antipodal spherical-cap packing.
- `PaperLib.Geometry.SpherePacking.ConstructiveFrames`: complex mutually unbiased bases for arbitrary prime powers (odd characteristic and characteristic $2$), realification into $\mathbb{R}^{2s}$, and DeVore's sparse finite-field polynomial coherence dictionaries.
