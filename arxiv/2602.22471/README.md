# Formalization of *Analogue of the theta group $\Gamma_\theta$* (`arXiv:2602.22471v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analogue of the theta group $\Gamma_\theta$*
- **Author(s)**: Kazuhide Matsuda
- **Copyright**: Copyright © 2026 Kazuhide Matsuda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22471 (`arXiv:2602.22471v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–5 of Kazuhide Matsuda, *"Analogue of the theta group $\Gamma_\theta$"* (`arXiv:2602.22471v3`) are formalized on canonical Mathlib/TauCeti types (`SL(2, ℤ)`, `Subgroup`, `UpperHalfPlane`, `ModularForm.eta`, `SlashInvariantForm`, `jacobiSym`, `ZMod.χ₄`, `OnePoint ℚ`) with no `sorry`s.

## Generator Convention Note

Starting in Section 3.2, Matsuda denotes $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ by $T$ and $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ by $S$, which is the opposite of Mathlib's convention (`ModularGroup.S = [[0, -1], [1, 0]]`, `ModularGroup.T = [[1, 1], [0, 1]]`). Throughout all Lean modules, `ModularGroup.S` and `ModularGroup.T` retain their standard Mathlib meanings, so Matsuda's $S^{3j}$ and $S^{4j}$ coset representatives appear as `ModularGroup.T ^ (3 * j)` and `ModularGroup.T ^ (4 * j)`, while Matsuda's $T$-evaluations appear as `nuF_S` and `nuG_S`.

## Section-to-Module Map

| Source section | Mathematical content | Lean module |
| :--- | :--- | :--- |
| Section 1 | Higher-level theta groups $\Gamma_{\theta, N}$, $\Gamma_{\theta, 2} = \Gamma_\theta$, congruence subgroup & finite index, `shiftDiv`, and mod-$N$ reduction `lambdaHom` | [`Basic.lean`](Papers/arxiv_2602_22471/Basic.lean) |
| Section 2 (`\label{sec:eta}`, `eqn-eta-multiplier`) | Knopp's sign, extended Jacobi symbols, explicit $24$-th root multiplier $\nu_\eta(M)$, cocycle relations, and `eta_smul_eq_etaMultiplier` | [`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DedekindEtaMultiplier/Basic.lean), [`Cocycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DedekindEtaMultiplier/Cocycle.lean), [`Transform.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/DedekindEtaMultiplier/Transform.lean) |
| Sections 3–3.5 (`\label{sec:level3}`–`\label{summary-level3}`) | Level-$3$ eta pair $F(\tau) = \eta((\tau-1)/3)\eta((\tau+1)/3)$, weight-$1$ transformation, character $\nu_F$, four case formulas, summary `nuF_summary`, $f(M)$, and `SlashInvariantForm` lifts | [`Level3Form.lean`](Papers/arxiv_2602_22471/Level3Form.lean) |
| Sections 3.6–3.8 (`\label{thmk=6-level3}`, `lem:level3-mod4`, `thmk=3-level3`) | Kernel $\ker \nu_{F^k}$ (`kerNuFPow`), congruence-subgroup and `SlashInvariantForm` properties, and right coset decompositions modulo `ModularGroup.T ^ (3 * j)` (Matsuda's $S^{3j}$) for $k \equiv 0, 6, \pm 3 \pmod{12}$ | [`Level3Kernels.lean`](Papers/arxiv_2602_22471/Level3Kernels.lean) |
| Sections 3.9–3.11 (`lem:level3-mod3`, `thmk=4-level3`, `thmk=2-level3`, `thmk=1and5`) | Kernel $\ker \nu_{F^k}$ (including the $18$ mod-$9$ classes) and right coset decompositions modulo `ModularGroup.T ^ (3 * j)` (Matsuda's $S^{3j}$) for $k \equiv \pm 4, \pm 2, \pm 1, \pm 5 \pmod{12}$ | [`Level3KernelsMod9.lean`](Papers/arxiv_2602_22471/Level3KernelsMod9.lean) |
| Sections 4–4.3 (`\label{sec:level4}`–`\label{summary-level4}`) | Level-$4$ eta pair $G(\tau) = \eta((\tau-1)/4)\eta((\tau+1)/4)$, character $\nu_G$ (`etaPairLevel4_character`), `lem:(c/d)^*`, `thm:M:c-odd-level4`, `thm:M:c-even-level4`, summary `nuG_summary`, $g(M)$, and `SlashInvariantForm` lifts | [`Level4Form.lean`](Papers/arxiv_2602_22471/Level4Form.lean) |
| Sections 4.4, 4.5, 4.7, 4.8 (`lem:level4-mod2`, `thmk=6-level4`, `lem:level4-mod3`, `thmk=4-level4`, `thmk=2-level4`) | Kernel $\ker \nu_{G^k}$ (`kerNuGPow`), congruence-subgroup and `SlashInvariantForm` properties, and right coset decompositions modulo `ModularGroup.T ^ (4 * j)` (Matsuda's $S^{4j}$) for $k \equiv 0, 6, \pm 4, \pm 2 \pmod{12}$ | [`Level4Kernels.lean`](Papers/arxiv_2602_22471/Level4Kernels.lean) |
| Sections 4.6, 4.9 (`lem:level4-mod4`, `thmk=3-level4`, `thmk=1and5-level4`) | Kernel $\ker \nu_{G^k}$ (including the $4 \times 32$ mod-$16$ classes) and right coset decompositions modulo `ModularGroup.T ^ (4 * j)` (Matsuda's $S^{4j}$) for $k \equiv \pm 3, \pm 1, \pm 5 \pmod{12}$ | [`Level4KernelsMod16.lean`](Papers/arxiv_2602_22471/Level4KernelsMod16.lean) |
| Section 5 | Index-$12$/$24$ representatives of $\mathrm{SL}_2(\mathbb{Z}) / \pm\Gamma(3), \pm\Gamma(4)$, index-$6$ right cosets of $\Gamma_{\theta,3}, \Gamma_{\theta,4}$, cusp orbits $\{\infty, -1\}$, and elliptic element classifications for $\Gamma_{\theta,3}, \Gamma_{\theta,4}$ (Theorems 5.2 and 5.4) | [`Cosets.lean`](Papers/arxiv_2602_22471/Cosets.lean) |
| Top-level umbrella | Re-exports all paper modules | [`../arxiv-2602.22471.lean`](Papers/arxiv_2602_22471/) |

## Formalization Notes

None.
