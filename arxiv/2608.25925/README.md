# Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees (`arXiv:2608.25925v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 (`v4.36.0`) formalization of Miara Sung, *Jump Closure and Limit
Uniformization in the Ideal Completion of the Turing Degrees*, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** Jump Closure and Limit Uniformization in the Ideal Completion of the Turing Degrees
- **Author:** Miara Sung (`jbaek080@berkeley.edu`)
- **Copyright:** Copyright © 2026 Miara Sung (retained under CC BY 4.0)
- **Source:** [https://arxiv.org/abs/2608.25925](https://arxiv.org/abs/2608.25925) (`arXiv:2608.25925v1`, dated `2026-08-26`; compiled LaTeX source in `jump_closure_turing_ideals.tex`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this adaptation are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2608_25925.lean` and `Papers/arxiv_2608_25925/*.lean`) along with `README.md` are an AI-generated formalization adapted from the source preprint, translating its definitions, propositions, theorems, corollaries, and proofs into Lean 4.
- **Non-Endorsement Notice:** No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, propositions, theorems,
corollaries, and numbered equations in `jump_closure_turing_ideals.tex`
(`arXiv:2608.25925v1`), with zero `sorry`s, zero external pillar axioms, and zero unproven-conjecture
hypotheses:

- **Section 2 (`Turing degrees and ideal completion`, lines 146–256):**
  The upper semilattice `TuringDegree.Total` ($\mathcal{D}_T$) of classical (set/total) Turing
  degrees with least element $\mathbf{0}$ (`⊥`), binary join $\mathbf{a} \vee \mathbf{b} = \deg_T(A \oplus B)$,
  monotone and strictly increasing Turing jump $\mathbf{a} <_T \mathbf{a}'$ (`TuringDegree.Total.lt_jump`)
  having no fixed degree, the join-semilattice characterization of Turing ideals
  `Order.Ideal TuringDegree.Total` ($\mathrm{Idl}(\mathcal{D}_T)$, Definition 2.1,
  `Papers.arxiv_2608_25925.isIdeal_iff`), principal-ideal embedding $\eta(\mathbf{a}) = {\downarrow}\mathbf{a}$,
  directed-completeness with directed suprema given by set unions, and **Proposition 2.2** establishing that the canonical ideal extension
  $\widehat{f}(I) = {\downarrow} f[I]$ (`Order.Ideal.map`) of any monotone poset self-map is
  well-defined, Scott-continuous, and satisfies $\widehat{f}({\downarrow} x) = {\downarrow} f(x)$.
- **Section 3 (`The jump-closure fixed point`, lines 257–373):**
  The lifted jump operator $\Gamma(I) = {\downarrow}\{\mathbf{a}' : \mathbf{a} \in I\}$
  (`Papers.arxiv_2608_25925.jumpClosure`, Definition 3.1), Scott continuity, inflationarity,
  **Proposition 3.2** characterizing $\Gamma(I) = I$ as closure under
  the Turing jump, **Theorem 3.3** proving
  $\Gamma^n({\downarrow}\mathbf{a}) = {\downarrow}\mathbf{a}^{(n)}$,
  $\mathrm{lfp}_{\ge {\downarrow}\mathbf{a}}(\Gamma) = \mathrm{Arith}(\mathbf{a}) = \bigcup_{n < \omega} {\downarrow}\mathbf{a}^{(n)}$,
  and closure ordinal $\omega$, **Corollary 3.4** identifying
  $\mathrm{lfp}(\Gamma) = \mathrm{ARITH} = \bigcup_{n < \omega} {\downarrow}\mathbf{0}^{(n)}$ with
  the ideal of degrees of arithmetical sets via Post's theorem (together with the reverse-mathematical
  correspondence to $\mathsf{ACA}_0$ $\omega$-models), and **Corollary 3.5** proving that no principal Turing ideal is fixed by $\Gamma$.
- **Sections 4 & 5 (`Uniformization at a limit` and `A closure ordinal of ω · 2`, lines 374–610):**
  Limit-uniformization gates $U_{A, \mathbf{b}}$ (`Papers.arxiv_2608_25925.uniformizationGate`,
  Definition 4.1, ), **Theorem 4.2**
  proving monotonicity, inflationarity, and failure of Scott continuity, specialization to the
  $\omega$-jump gate $U_\omega$ (`Papers.arxiv_2608_25925.omegaGate`) at
  $\mathbf{0}^{(\omega)} = \deg_T(\bigoplus_{n < \omega} 0^{(n)}) \notin \mathrm{ARITH}$ with
  $U_\omega(\mathrm{ARITH}) = {\downarrow}\mathbf{0}^{(\omega)}$, the composite operator
  $\Theta_2 = U_\omega \circ \Gamma$ (`Papers.arxiv_2608_25925.thetaTwo`), exact transfinite stage
  evaluations across both $\omega$-blocks, and **Theorem 5.1**
  proving that $\Theta_2$ from ${\downarrow}\mathbf{0}$ has closure ordinal $\omega \cdot 2$ and least
  fixed point $A_{\omega \cdot 2} = \bigcup_{n < \omega} {\downarrow}\mathbf{0}^{(\omega + n)}$.
- **Sections 6, 7.1 & 9 (`Finite blocks and closure ordinal ω²` and synthesis, lines 611–1010):**
  Canonical $\omega \cdot k + n$ Euclidean representation below $\omega^2$, the transfinite jump
  sets $0^{(\alpha)}$ and degrees $\mathbf{j}_\alpha = \mathbf{0}^{(\alpha)}$ for $\alpha < \omega^2$
  with strict monotonicity $\alpha < \beta < \omega^2 \iff \mathbf{j}_\alpha <_T \mathbf{j}_\beta$,
  initial-segment ideals $A_\lambda = \bigcup_{\beta < \lambda} {\downarrow}\mathbf{j}_\beta$,
  discontinuous block-boundary gates $U_{\omega k}$, combined $m$-block operators $\mathcal{U}_m$
  and $\Theta_m = \mathcal{U}_m \circ \Gamma$ ($\Theta_1 = \Gamma$, $\Theta_2 = U_\omega \circ \Gamma$),
  **Theorem 6.1** proving closure ordinal $\omega \cdot m$ and
  $\mathrm{lfp}(\Theta_m) = A_{\omega m}$ for all $m \ge 1$, global $<\omega^2$ operators
  $\mathcal{U}_{<\omega^2}$ and $\Theta_{<\omega^2} = \mathcal{U}_{<\omega^2} \circ \Gamma$,
  **Theorem 6.2** proving closure ordinal $\omega^2$ and
  $\mathrm{lfp}(\Theta_{<\omega^2}) = A_{\omega^2}$, discontinuity of $\Theta_m$ ($m \ge 2$) and
  $\Theta_{<\omega^2}$ both via Kleene's $\omega$-bound and concretely on
  $({\downarrow}\mathbf{0}^{(n)})_{n \in \mathbb{N}}$, and the fixed-ideal versus uniform-limit
  dichotomy summarized in Sections 7.1 and 9.

Problem 7.1 (, lines 918–926) is an open problem posed by the author
concerning arbitrary recursive ordinals below $\omega_1^{\mathrm{CK}}$, and Sections 7.2–8 consist
of conceptual commentary comparing semantic closure ordinals with proof-theoretic ordinals and
finitary computational chains outside formal theorem scope. See `## Formalization Notes` (`None.`).

## Module Map

### Paper Modules (`Papers/arxiv_2608_25925/`)

| Module | Contents | Source (`jump_closure_turing_ideals.tex`) |
|:--- |:--- |:--- |
| [`Papers.arxiv_2608_25925`](Papers/arxiv_2608_25925/) | Umbrella re-exporting all paper modules | Full paper |
| [`JumpClosure.lean`](Papers/arxiv_2608_25925/JumpClosure.lean) | Turing ideals, Proposition 2.2, lifted jump $\Gamma$, Proposition 3.2, $\mathrm{Arith}(\mathbf{a})$, Theorem 3.3 (closure ordinal $\omega$), Corollary 3.4 ($\mathrm{ARITH}$ & Post/$\mathsf{ACA}_0$ bridges), Corollary 3.5 | Sections 2–3 (lines 146–373) |
| [`UniformizationGate.lean`](Papers/arxiv_2608_25925/UniformizationGate.lean) | Uniformization gates $U_{A,\mathbf{b}}$ (Definition 4.1), Theorem 4.2 (discontinuity), $\omega$-jump gate $U_\omega$, $\Theta_2 = U_\omega \circ \Gamma$, stage dynamics, Theorem 5.1 (closure ordinal $\omega \cdot 2$) | Sections 4–5 (lines 374–610) |
| [`TransfiniteJumps.lean`](Papers/arxiv_2608_25925/TransfiniteJumps.lean) | Canonical $\omega \cdot k + n$ decomposition below $\omega^2$, transfinite jumps $0^{(\alpha)}$ and $\mathbf{j}_\alpha$, strict monotonicity, ideals $A_\lambda$, limit gates $U_{\omega k}$ | Section 6 (lines 611–656) |
| [`FiniteBlockClosure.lean`](Papers/arxiv_2608_25925/FiniteBlockClosure.lean) | Cross-section bridges, combined $m$-block operators $\mathcal{U}_m$ & $\Theta_m$, Theorem 6.1 (closure ordinal $\omega \cdot m$ and $\mathrm{lfp}(\Theta_m) = A_{\omega m}$) | Section 6 (lines 633–743) |
| [`OmegaSquareClosure.lean`](Papers/arxiv_2608_25925/OmegaSquareClosure.lean) | Global $<\omega^2$ operators $\mathcal{U}_{<\omega^2}$ & $\Theta_{<\omega^2}$, Theorem 6.2 (closure ordinal $\omega^2$), discontinuity proofs for $\Theta_m$ and $\Theta_{<\omega^2}$, Sections 7.1 & 9 dichotomy | Sections 6–9 (lines 745–1010) |

### Reusable Infrastructure (`PaperLib/`)

- [`PaperLib/Computability/TuringDegree/TotalDegree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TuringDegree/TotalDegree.lean):
  The upper semilattice `TuringDegree.Total` of classical (set/total) Turing degrees, the jump
  operator `TuringDegree.Total.jump` and finite iterates, $\omega$-jump bounds
  (`TuringDegree.Total.omegaJumpZero`), arithmetical degree predicates
  `TuringDegree.Total.IsArithmeticalIn` / `TuringDegree.Total.IsArithmetical` with Post's theorem
  characterization, and the order isomorphism `TuringDegree.Total.idealOrderIso` between
  `Order.Ideal TuringDegree.Total` and Turing-ideal $\omega$-models.
- [`PaperLib/Order/Domain/IdealCompletion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Domain/IdealCompletion.lean):
  Join-semilattice characterization `Order.isIdeal_iff_nonempty_lower_supClosed`, principal-ideal
  order embedding `Order.Ideal.principalOrderEmbedding`, directed-completeness
  `Order.Ideal.instIsDirectedComplete` with directed-union suprema and `span` formulas, the
  canonical Scott-continuous lifting `Order.Ideal.map` with fixed-point and inflationary
  characterizations, and `[Nontrivial]` separating benchmarks (`Order.Ideal.scottContinuous_map_natSucc`
  and `Order.Ideal.not_isInflationaryOperator_map_const_zero`).
- [`PaperLib/Order/CompleteLattice/TransfiniteIteration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/CompleteLattice/TransfiniteIteration.lean):
  Transfinite ordinal iteration `Order.transfiniteIter` built over Mathlib's `transfiniteIterate`,
  Hartogs stabilization and closure ordinals `Order.closureOrdinal` with identification with least
  fixed points (`OrderHom.nextFixed`, `OrderHom.lfp`), Kleene's $\omega$-closure bound and
  transfinite discontinuity criterion (`Order.IsInflationaryOperator.not_scottContinuous_of_omega0_lt_closureOrdinal`),
  and `[Nontrivial]` benchmarks attaining closure ordinals $\omega$
  (`Order.Ideal.closureOrdinal_map_natSucc_bot`) and $\omega + 1$ (`Order.Ideal.gatedWithTopSucc`).
