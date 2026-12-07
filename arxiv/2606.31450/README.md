# Formalization of `arXiv:2606.31450v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the Frame Property for Gabor Systems*
- **Author(s)**: Alexander Ulanovskii, Ilya Zlotnikov
- **Copyright**: Copyright © 2026 Alexander Ulanovskii, Ilya Zlotnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31450 (`arXiv:2606.31450v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition,
lemma, remark, theorem, and corollary in `arxiv.tex`
(`arXiv:2606.31450v1`). All declarations live in `namespace Papers.arxiv_2606_31450`, are stated
on canonical Gabor-analysis and Fourier-analysis carriers, and are proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

Two minor, locally repairable discrepancies in the source preprint (a reflection sign in Lemma 2.1
for general asymmetric windows and the scaling direction in a proof step of Corollary 3.3) are
documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes); all main theorems and
corollaries hold intact.

## Module Map

| Module | Source Sections | Summary |
| --- | --- | --- |
| `Papers.arxiv_2606_31450.Basic` | Section 2 | Continuous Wiener norm `‖g‖_{W₀}`, shift-stability equivalences, repaired Lemma 2.1 (`lem_gabor_frames_uniqueness_sets` and parity/symmetric specializations), Lemma 2.2 (`lem_mutual_stable`), and formal counterexamples (`errata_lem21_counterexample`, `errata_cor33_proof_counterexample`). |
| `Papers.arxiv_2606_31450.PeriodicSets` | Sections 3.1, 4 | Symmetric point set `F_n`, `k`-periodic sets `Λ_k`, `Γ_k`, `Θ_k` and their `[0, k)` cardinalities; auxiliary shift series `f_k`, `φ_k`, Lemma 4.1, Corollary 4.2, Lemma 4.3, and Corollary 4.4. |
| `Papers.arxiv_2606_31450.SingleGenerator` | Sections 3.1, 4 | Theorem 3.1 (`thm_non_uniq_approx_lattice`), Corollary 3.2 (`cor_gabor_even_odd`), Corollary 3.3 (`cor_lyub_nes`, plus `cor_lyub_nes_via_shiftInvariant` and even-`m` footnote `cor_lyub_nes_even_footnote`), and Gaussian/Hermite witnesses. |
| `Papers.arxiv_2606_31450.MultiGenerator` | Sections 3.2, 5 | Multi-generator periodic sets `A_N`, `B_N` and their `[0, 1)` cardinalities, Remark 3.4 lattice specializations, Theorem 3.5 (`thm_multi_non_uniqueness`), Corollary 3.6 (`cor_AN_g`, `cor_multiSetA_span_window`, `cor_multiSetB_span_window`), and `N = 2` Gaussian witnesses. |
| `Papers.arxiv_2606_31450.GaussianSharpness` | Section 3.2 | Gaussian-weighted monomial Fourier transforms and mutual independence (`areMutuallyIndependent_gaussianMonomials`), Corollary 3.7 (`cor_sharp_hermite`) for all `N : ℕ`, and `N = 0, 1, 2, 3` non-vacuity witnesses. |
| `Papers.arxiv_2606_31450` | Full paper | Top-level export module re-exporting all five submodules. |

## Source-to-Lean Correspondence

| Source Item (`arxiv.tex`) | Lean Declaration (`Papers.arxiv_2606_31450`) |
| --- | --- |
| Eq. `(2.1)` (`wiener`, L138) | `contWienerNorm`, `isContWiener_iff_summable_norm` |
| Eqs. `(2.2)`–`(2.3)` (`eq:stability`, `eq:stability_fourier`, L146–159) | `hasStableIntegerShifts_of_exists_lp`, `hasStableIntegerShifts_iff_no_common_fourier_zero` |
| Lemma 2.1 (`lem:gabor_frames_uniquenes_sets`, L168–170) | `lem_gabor_frames_uniqueness_sets`, `lem_gabor_frames_uniqueness_sets_of_parity`, `lem_gabor_frames_uniqueness_sets_of_neg_eq`, `errata_lem21_counterexample` |
| Lemma 2.2 (`lem:mutual_stable`, L196–207) | `lem_mutual_stable` |
| Sets `F_n`, `Λ_k`, `Γ_k`, `Θ_k` (L216–233) | `symmetricPointSet`, `periodicSetLambda`, `periodicSetGamma`, `periodicSetTheta`, `ncard_periodicSet{Lambda,Gamma,Theta}_inter_Ico` |
| Theorem 3.1 (`non_uniq_approx_lattice`, L235–244) | `thm_non_uniq_approx_lattice`, `thm_non_uniq_approx_lattice_odd`, `thm_non_uniq_approx_lattice_even_odd`, `thm_non_uniq_approx_lattice_even_even` |
| Corollary 3.2 (`cor:Gabor_even_odd`, L247–252) | `cor_gabor_even_odd`, `cor_gabor_even_odd_odd`, `cor_gabor_even_odd_even_odd`, `cor_gabor_even_odd_even_even` |
| Corollary 3.3 (`cor:lyub_nes`, L255–268) | `cor_lyub_nes`, `cor_lyub_nes_via_shiftInvariant`, `cor_lyub_nes_even_footnote`, `errata_cor33_proof_counterexample` |
| Sets `A_N`, `B_N` & Remark 3.4 (`rem:lattice`, L280–286) | `multiSetA`, `multiSetB`, `ncard_multiSet{A,B}_inter_Ico`, `latticeNodesA`, `multiSetA_latticeNodesA`, `latticeNodesB`, `multiSetB_latticeNodesB` |
| Theorem 3.5 (`t`, L291–295) | `thm_multi_non_uniqueness`, `thm_multi_non_uniqueness_odd`, `thm_multi_non_uniqueness_even` |
| Corollary 3.6 (`cor:AN_g`, L300–309) | `cor_AN_g`, `cor_multiSetA_span_window`, `cor_multiSetB_span_window` |
| Corollary 3.7 (`cor:sharp_hermite`, L323–355) | `cor_sharp_hermite` |
| Lemma 4.1 (`lem:f_k_properties`, L367–385) | `auxFk`, `lem_f_k_properties` |
| Corollary 4.2 (`claim:linear_indep`, L390–399) | `oddEvenFamily`, `oddOddFamily`, `cor_claim_linear_indep_even`, `cor_claim_linear_indep_odd` |
| Lemma 4.3 (`lem:fk_phi_k`, L451–464) | `auxPhik`, `lem_fk_phi_k` |
| Corollary 4.4 (`lem:phi_f_linear_independence`, L466–478) | `evenOddFamily`, `cor_phi_f_linear_independence_odd`, `cor_phi_f_linear_independence_even` |

## Formalization Notes

This document records genuine mathematical discrepancies found in the compiled LaTeX source
(`arxiv.tex`, `arXiv:2606.31450v1`) of Alexander Ulanovskii and Ilya
Zlotnikov, *"Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions
to the Frame Property for Gabor Systems"*. Both items are minor, locally repairable discrepancies
whose repairs preserve every downstream result of the paper.

### 1. Reflection sign in Lemma 2.1 (`\label{lem:gabor_frames_uniquenes_sets}`, `arxiv.tex:168-170`)

- **Compiled statement (`arxiv.tex:168-170`, `arXiv:2606.31450v1`)**:
  Under the paper's Gabor system definition (`arxiv.tex:82`),
  $$\mathcal{G}(g, \Lambda \times \Gamma) = \{ g(x - \lambda) e^{2\pi i \gamma x} : \lambda \in \Lambda,\ \gamma \in \Gamma \},$$
  Lemma 2.1 states that if $g \in W_0$ has stable integer shifts and $\Lambda + x$ fails to be a
  uniqueness set for $V^\infty(g)$ for some $x \in [0, 1)$, then $\mathcal{G}(g, \Lambda \times \mathbb{Z})$
  does not form a frame for $L^2(\mathbb{R})$.
- **Discrepancy**:
  With the translation convention $g(x - \lambda)$, the sampling duality between
  $\mathcal{G}(g, \Lambda \times \mathbb{Z})$ and $V^\infty(g)$ evaluates shifted combinations at
  $-\lambda + x$ rather than $\lambda + x$. For a general asymmetric window $g \in W_0$ and an
  asymmetric time set $\Lambda$, $\Lambda + x$ can fail to be a uniqueness set for $V^\infty(g)$
  while $\mathcal{G}(g, \Lambda \times \mathbb{Z})$ is still a frame for $L^2(\mathbb{R})$.
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2606_31450.errata_lem21_counterexample` (`Papers/arxiv_2606_31450/Basic.lean`)
  constructs the continuous compactly supported three-tent window `lem21CounterWindow`
  ($g \in W_0$ with stable $\mathbb{Z}$-shifts, supported on $[0, 1]$ and vanishing at
  $\{0, 1/6, 1/2, 1\}$) and the asymmetric $1$-periodic set
  `lem21CounterSet` $= \{0, 1/6, 1/2\} + \mathbb{Z}$. For $x = 0 \in [0, 1)$,
  $\Lambda + 0 = \Lambda$ fails to be a uniqueness set for $V^\infty(g)$ (since the nonzero
  periodization $\sum_{n \in \mathbb{Z}} g(\cdot - n)$ vanishes on $\Lambda$), yet
  $\mathcal{G}(g, \Lambda \times \mathbb{Z})$ forms a frame for $L^2(\mathbb{R})$ (with lower
  frame bound $1/16$).
- **Sharp repair & downstream impact**:
  Replacing $\Lambda + x$ by the reflected translate $-\Lambda + x$ yields the exact statement
  proved in `Papers.arxiv_2606_31450.lem_gabor_frames_uniqueness_sets`. Whenever $g$ is even or
  odd (`Papers.arxiv_2606_31450.lem_gabor_frames_uniqueness_sets_of_parity`), or $-\Lambda = \Lambda$
  (`Papers.arxiv_2606_31450.lem_gabor_frames_uniqueness_sets_of_neg_eq`), the reflected and
  unreflected conditions coincide. Every downstream application in the paper (Corollaries 3.2, 3.3,
  3.6, and 3.7) uses even or odd windows and holds without modification.

### 2. Scaling direction in the proof of Corollary 3.3 (`\label{cor:lyub_nes}`, `arxiv.tex:260-262`)

- **Compiled claim (`arxiv.tex:256, 260-262`, `arXiv:2606.31450v1`)**:
  Corollary 3.3 assumes that $g \in W_0$ is odd and has stable $\beta\mathbb{Z}$-shifts. Its proof
  defines $g_\beta(x) := g(\beta^{-1} x)$ and asserts at line 262 that "$g_\beta$ has stable
  $\mathbb{Z}$-shifts."
- **Discrepancy**:
  Under the dilation $x \mapsto \beta^{-1} x$, integer shifts $g_\beta(x - n) = g(\beta^{-1} x - \beta^{-1} n)$
  correspond to $\beta^{-1}\mathbb{Z}$-shifts of $g$, rather than $\beta\mathbb{Z}$-shifts. For
  $\beta \neq 1$, stable $\beta\mathbb{Z}$-shifts of $g$ do not imply stable $\mathbb{Z}$-shifts of
  $g_\beta$.
- **Formal counterexample (standard Lean axioms)**:
  `Papers.arxiv_2606_31450.errata_cor33_proof_counterexample` (`Papers/arxiv_2606_31450/Basic.lean`)
  constructs the odd window `cor33CounterWindow` $(x) = g_0(x - 1/4) - g_0(x + 1/4) \in W_0$
  (where $g_0(x) = 2^{1/4} e^{-\pi x^2}$) at $\beta = 2$. It has stable $2\mathbb{Z}$-shifts, yet
  $x \mapsto g(x / 2)$ fails to have stable $\mathbb{Z}$-shifts because $\widehat{g}(2n) = 0$ for
  every $n \in \mathbb{Z}$.
- **Repair & downstream impact**:
  The statement of Corollary 3.3 itself holds unconditionally for every odd $g \in W_0$ (without
  any shift-stability assumption): `Papers.arxiv_2606_31450.cor_lyub_nes`
  (`Papers/arxiv_2606_31450/SingleGenerator.lean`) proves it directly via Zibulski–Zeevi matrix
  rank parity. In addition, `Papers.arxiv_2606_31450.cor_lyub_nes_via_shiftInvariant` and
  `Papers.arxiv_2606_31450.cor_lyub_nes_even_footnote` formalize the paper's shift-invariant proof
  and even-$m$ footnote under the corrected hypothesis that $g$ has stable $\beta^{-1}\mathbb{Z}$-shifts.
