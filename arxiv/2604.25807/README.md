# Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2604.25807v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*
- **Author(s)**: Domenico D'Alessandro, Phattharaporn Singkanipa, Daniel Lidar
- **Copyright**: Copyright © 2026 Domenico D'Alessandro, Phattharaporn Singkanipa, Daniel Lidar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25807 (`arXiv:2604.25807v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This directory formalizes the complete mathematical content of `arXiv:2604.25807v1` in Lean 4
under standard Lean axioms inside `namespace Papers.arxiv_2604_25807`, using canonical
`Mathlib` and `TauCeti` carriers (`TauCeti.SU2`, `Matrix (Fin 2) (Fin 2) ℂ`,
`Matrix (Fin 2) (Fin 2) (Polynomial ℂ)`, `Fin m ↪o Fin n`, `IsPrimitiveRoot`,
`Asymptotics.IsBigO`, and `Asymptotics.IsTheta`):

1. **Effective pulse-cycle propagator and UR phase prescription (Section II)**:
   The single-pulse matrix $U_\epsilon(\varphi)$, $n$-pulse propagator $U_\epsilon$, ideal
   propagator $U_0$, normalized Hilbert–Schmidt overlap $G(\epsilon) = \frac{1}{2}\mathrm{Tr}(U_0^\dagger U_\epsilon)$,
   fidelity $F(\epsilon) = |G(\epsilon)|$, decomposition into $z$-axis rotations $R(\varphi)$
   and modified $Y$ gates, gauge invariance under uniform phase shifts, and evaluation of $U_0$
   for the universally robust (UR$n$) phase prescription across both even-length families
   $n = 4m$ and $n = 4m + 2$.
2. **Polynomial expansion and trace cancellation criterion (Section III.A)**:
   Expansion of $U_\epsilon$ into combinatorial matrix sums $\tilde P_l$, vanishing of odd-$l$
   trace contributions for even $n$ (Remark 1), rearrangement of $\mathrm{Tr}(U_0^\dagger U_\epsilon)$
   for $|\epsilon| \le 1$ into an explicit polynomial $\sum_{k=0}^{n/2} a_k \epsilon^{2k}$, and
   the necessary and sufficient trace condition $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n-2k}) = 2\binom{n/2}{k}$
   for the vanishing of $a_1, \dots, a_{k_{\max}}$ (Theorem 2).
3. **Alternating linear forms and signature decomposition (Section III.B, Section IV, Appendices A–B)**:
   Sign-pattern definition of the generalized alternating form $\mathcal{L}_r(X)$, proof of the
   recursive block decomposition (Appendix A), representations of $\tilde P_{n-2k}$ in terms of
   $\mathcal{L}_r$, the signature $S(r)$, and the weighted signature $W(r)$ (Lemmas 1–3,
   Appendix B, and Corollary 1), and reduction of $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n-2k})$
   to the signature-restricted root-of-unity sums $A_s^{(k)}$.
4. **Nonzero- and zero-signature Fourier identities (Section IV, Section V)**:
   Root-of-unity properties $\omega^n = 1$ and primitivity of $q = \omega^2$ of order $n/2$,
   reflection symmetry $A_s^{(k)} = \omega^s (A_s^{(k)})^*$ (Lemma 4), internal/boundary
   involution proof of $A_s^{(k)} = -(A_{-s}^{(k)})^*$ for nonzero even $s$ with $|s| < n$
   (Theorem 3), and noncommutative $2 \times 2$ polynomial transfer-matrix proof of
   $A_0^{(k)} = (A_0^{(k)})^* = (-1)^k \binom{n/2}{k}$ across all three cases ($n = 4m$,
   $n = 4m + 2$ with $m$ odd, and $n = 4m + 2$ with $m$ even; Theorem 4).
5. **Endpoint obstruction and UR$n$ error scaling (Theorem 5 and Theorem 1)**:
   Closed-form evaluation of the endpoint coefficient $a_{n/2}$, proof that no $\alpha$-independent
   choice of $n$ phases can cancel all nonconstant coefficients of $G(\epsilon) - 1$ through order
   $\epsilon^n$ identically in $\alpha$, proof of $G(\epsilon) = 1 + O(\epsilon^n)$ and
   $1 - F(\epsilon) = O(\epsilon^n)$ for the UR$n$ phase family, exact asymptotic order
   $1 - F(\epsilon) = \Theta(\epsilon^n)$ on an open dense set of $\alpha$, and concrete
   instantiations for UR4, UR6, and UR10.

## Module Map

- `Papers/arxiv_2604_25807/Defs.lean`: Core definitions of propagators, rotations, UR$n$ phases,
  expansion operators $\tilde P_l$, coefficients $a_k$, alternating forms $\mathcal{L}_r$,
  signatures $S(r)$ and $W(r)$, and Fourier sums $A_s^{(k)}$.
- `Papers/arxiv_2604_25807/TaylorExpansion.lean`: Section II pulse decomposition, gauge
  invariance, UR$n$ ideal propagator $U_0$, Section III.A Remark 1, polynomial expansion in
  $\epsilon^2$, and Theorem 2.
- `Papers/arxiv_2604_25807/AlternatingForms.lean`: Section III.B and Appendices A–B (block
  decomposition of $\mathcal{L}_r$, Lemmas 1–3, Corollary 1) and Section IV trace expansion in
  terms of $A_s^{(k)}$.
- `Papers/arxiv_2604_25807/NonzeroSignature.lean`: Root-of-unity properties, reflection Lemma 4,
  internal/boundary involutions, and Theorem 3 (nonzero-signature identity).
- `Papers/arxiv_2604_25807/ZeroSignature.lean`: Transfer-matrix generating function over
  `Polynomial ℂ` across all three parity regimes and Theorem 4 (zero-signature identity).
- `Papers/arxiv_2604_25807/ErrorScaling.lean`: Theorem 5 (endpoint obstruction and exact
  fidelity expansion), Theorem 1 (UR$n$ error scaling, generic exact order, and optimality),
  and concrete UR4/UR6/UR10 instantiations.
- `Papers/arxiv_2604_25807.lean`: Top-level umbrella re-exporting all modules.
