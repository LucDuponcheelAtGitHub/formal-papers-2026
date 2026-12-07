# Formalization of *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual braids* (`arXiv:2603.26851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Candidate kernel element in the proof of Theorem 2 (`main.tex`, lines 128–130, `arXiv:2603.26851v1`)**:
   - *Source text*: For an even integer $n = 2m$ ($m \ge 1$) and $d = 1$, Theorem 2 states that the Manturov–Nikonov map $\rho \circ f_1 \circ p_k : PB_{n+1} \to \mathrm{GL}_n(\mathbb{Z}[t^{\pm 1}, s^{\pm 1}])$ is not faithful. The proof considers the pure braid $\beta = \sigma_k^{-2m} \in PB_{n+1}$ and writes that since $p_k(\sigma_k^{-1}) = \zeta$, one has $p_k(\beta) = \zeta^{2m}$, whence $f_1(\zeta^{2m}) = \zeta^{2m}$ and $\rho(\zeta^{2m}) = \rho(\zeta)^n = I_n$.
   - *Formalization note*: While the statement of Theorem 2 holds for every positive even integer $n = 2m$ ($m \ge 1$) and every strand index $k \in \{1, \dots, 2m + 1\}$, the elementary crossing $\sigma_k^{-1}$ does not belong to $PB_{n+1}$ and transposes strands $k$ and $k + 1$. Under the strand-projection cocycle on $B_{n+1}$, the second factor of $\sigma_k^{-2}$ is evaluated at strand $k + 1$ rather than strand $k$, yielding $p_k(\sigma_k^{-2}) = p_k(\sigma_k^{-1}) \, p_{k+1}(\sigma_k^{-1}) = \zeta \Delta_c$ and
     $$p_k(\sigma_k^{-2m}) = (\zeta \Delta_c)^m \neq \zeta^{2m}$$
     (`Papers.arxiv_2603_26851.strandProjHom_sigma_inv_even_pow` and `Papers.arxiv_2603_26851.strandCocycle_sigma_inv_even_pow_ne_zeta_pow`). Moreover, over $\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$, $\det(\rho(\zeta)) = (-1)^{2m-1} = -1$ and $\det(\rho(\Delta_c)) = (-t)^{2m-1} = -t^{2m-1}$, so
     $$\det\bigl((\rho \circ f_1 \circ p_k)(\sigma_k^{-2m})\bigr) = t^{m(2m - 1)} \neq 1,$$
     establishing that $\sigma_k^{-2m} \notin \ker(\rho \circ f_1 \circ p_k)$ for all $m \ge 1$ (`Papers.arxiv_2603_26851.sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom`, with the concrete $m = 1, n = 2$ counterexample `Papers.arxiv_2603_26851.sigma_inv_sq_not_mem_ker_manturovNikonovUniversalHom_two`, where $(\rho \circ f_1 \circ p_1)(\sigma_1^{-2}) = \begin{pmatrix} 1 & 0 \\ 1 - t & t \end{pmatrix} \neq I_2$).
   - *Resolution in Lean*: Replacing $\sigma_k^{-2m}$ by the inverse central full twist $(\Delta_{n+1}^2)^{-1} \in PB_{n+1}$ (`(TauCeti.BraidGroup.pureFullTwist (n + 1))⁻¹`) carries out the exact $\zeta^{2m} \mapsto I_n$ argument of the proof for every $k \in \{1, \dots, n + 1\}$: $p_k((\Delta_{n+1}^2)^{-1}) = \zeta^n = \zeta^{2m}$ (`Papers.arxiv_2603_26851.strandProjHom_fullTwist_inv`), $f_1(\zeta^{2m}) = \zeta^{2m}$, and $\rho(\zeta^{2m}) = \rho(\zeta)^n = I_n$, proving Theorem 2 unconditionally (`Papers.arxiv_2603_26851.not_injective_manturovNikonovUniversalHom_even_one` and `Papers.arxiv_2603_26851.not_injective_manturovNikonovHom_even_one`).

## Source & Attribution

- **Title**: *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual braids*
- **Author(s)**: Yangzhou Liu
- **Copyright**: Copyright © 2026 Yangzhou Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26851 (`arXiv:2603.26851v1`, version `arXiv:2603.26851v1`, March 2026); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Yangzhou Liu's preprint *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual braids* (`arXiv:2603.26851v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

Starting from the classical Artin braid group `TauCeti.BraidGroup`, its pure braid subgroup `TauCeti.BraidGroup.pureSubgroup` ($PB_{n+1}$), the unreduced Burau representation `TauCeti.KnotTheory.burau`, the cylindrical and virtual cylindrical braid groups `KnotTheory.CylindricalBraidGroup` ($CB_n$) and `KnotTheory.VirtualCylindricalBraidGroup` ($VCB_n$), Bigelow's five-strand Burau kernel element `KnotTheory.bigelowBraid`, and the bivariate Laurent polynomial ring `LaurentPolynomial.BivariateLaurent ℤ` ($\mathbb{Z}[t^{\pm 1}, s^{\pm 1}]$), the formalization establishes every definition, remark, and theorem of the preprint:

1. **Strand Projection $p_k : PB_{n+1} \to CPB_n$** (Section 2, Definition 1): Construction of the strand-projection cocycle on `BraidGroup (n + 1)` via a permutational wreath homomorphism and its restriction to the pure-braid group homomorphism `strandProjHom`, together with all elementary crossing formulas, contiguous strand-block reversals, and evaluation on the central full twist $\Delta_{n+1}^2$.
2. **Cylindrical $d$-Fold Covering $f_d : CPB_n \to VCB_n$ and Linear Representation $\rho : VCB_n \to \mathrm{GL}_n(\mathbb{Z}[t^{\pm 1}, s^{\pm 1}])$** (Section 2, Definitions 2–3 and Remark 1): Construction of $f_d$ (`virtualCoveringHom` and `pureVirtualCoveringHom`) for all $d \in \mathbb{Z}$, construction of $\rho$ (`mnLinearRep` over arbitrary commutative rings with unit parameters and `mnUniversalLinearRep` over `BivariateLaurent ℤ`), verification that $\rho|_{B_n}$ agrees with the unreduced Burau representation, and assembly of the composite Manturov–Nikonov homomorphism `manturovNikonovHom` and `manturovNikonovUniversalHom` ($\rho \circ f_d \circ p_k$).
3. **Unfaithfulness of the Manturov–Nikonov Map** (Abstract, Introduction, and Section 3, Theorems 1–2):
   - Injective subgroup embedding of the pure five-strand Burau kernel into $\ker(\rho \circ f_d \circ p_k)$ whenever the tracked strand index satisfies $k \ge 6$ (`5 ≤ k.1` in $0$-indexed `Fin (n + 1)`), proving Theorem 1 (`not_injective_manturovNikonovUniversalHom_of_five_le` and `not_injective_manturovNikonovHom_of_five_le`) for all $d \in \mathbb{Z}$.
   - Unfaithfulness of $\rho \circ f_1 \circ p_k$ for every positive even integer $n = 2m$ ($m \ge 1$) and $d = 1$ (`not_injective_manturovNikonovUniversalHom_even_one` and `not_injective_manturovNikonovHom_even_one`, generalized to all $n \ge 1$), proved via the inverse central full twist $(\Delta_{n+1}^2)^{-1} \in PB_{n+1}$ projecting to $\zeta^n$ with $\rho(\zeta^n) = I_n$; see `## Formalization Notes` for a formalization note on the proof's candidate element $\sigma_k^{-2m}$.

## Module Structure

- `Papers/arxiv_2603_26851/StrandProjection.lean`: Definition 1 (`strandStep`, `wreathHom`, `strandCocycle`, `strandProjHom`), contiguous reversed block embeddings, full-twist projection `strandCocycle_fullTwist`, and evaluation on $\sigma_i^{-2m}$.
- `Papers/arxiv_2603_26851/CoveringMap.lean`: Definition 2 (`psiElem`, `zetaCoveringImg`, `virtualCoveringHom`, `pureVirtualCoveringHom`), cylindrical braid relation verification for $f_d$ across all $d \in \mathbb{Z}$, and compatibility with Artin braid inclusions and strand permutations.
- `Papers/arxiv_2603_26851/LinearRepresentation.lean`: Definition 3 (`virtualCrossingMatrix`, `virtualCrossingGL`, `cyclicShiftMatrix`, `cyclicShiftGL`, `mnLinearRep`, `mnUniversalLinearRep`) and Remark 1 (`mnLinearRep_comp_ofBraid`, `mnLinearRep_ofBraid`, `mnUniversalLinearRep_ofBraid`).
- `Papers/arxiv_2603_26851/Unfaithfulness.lean`: Composite Manturov–Nikonov homomorphisms (`manturovNikonovHom`, `manturovNikonovUniversalHom`), pure Burau-kernel subgroup embedding (`pureReversedLiftHom`), Theorem 1 (`bigelowMNLift`, `not_injective_manturovNikonovUniversalHom_of_five_le`), Theorem 2 (`not_injective_manturovNikonovUniversalHom_even_one`), proof-witness analysis (`sigma_inv_even_pow_not_mem_ker_manturovNikonovUniversalHom`), and intended-domain specializations.
- `Papers/arxiv_2603_26851.lean`: Top-level umbrella module re-exporting `Papers.arxiv_2603_26851`.
