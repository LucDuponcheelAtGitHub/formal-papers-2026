# A Counterexample to the Kato Conjecture for Positive Commutators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rupert L. Frank and Paata Ivanisvili, *A counterexample to the Kato conjecture for positive commutators* (`arXiv:2608.07805`, source file `main_v4.tex`, August 7, 2026).

## Source & Attribution

- **Title**: *A counterexample to the Kato conjecture for positive commutators*
- **Author(s)**: Rupert L. Frank, Paata Ivanisvili
- **Copyright**: Copyright © 2026 Rupert L. Frank, Paata Ivanisvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07805 (`arXiv:2608.07805v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All numbered definitions, lemmas, propositions, theorems, and corollaries in `main_v4.tex` are formalized in Lean 4.

## Main Results

- **Theorem 1 (`thm:main`, `Papers.arxiv_2608_07805.mainCommutator_pos_and_trace`)**: On $L^2(\mathbb{R})$, the commutator
  $$C := i[\arctan(P), \arctan(Q)]$$
  of the bounded Borel functional calculi of momentum $P = \mathcal{F}_B^{-1} Q \mathcal{F}_B$ and position $Q$ is nonnegative, trace class, and satisfies $\mathrm{Tr}\, C = \pi / 2$. Both the general derivation via Propositions `prop:poscommgen` and `prop:normbound` and the elementary derivation via Schur's test (`mainCommutator_pos_and_trace_of_schur`) are formalized.
- **Corollary 3 (`conj:Kato` refutation, `Papers.arxiv_2608_07805.not_katoConjecture`)**: Kato's conjectural converse (`Papers.arxiv_2608_07805.KatoConjecture`) fails.
- **Proposition 4 (`prop:poscommgen`, `Papers.arxiv_2608_07805.commutatorArctanScaled_pos_and_trace`)**: For all $\alpha, \beta \in \mathbb{R}$ with $0 < \alpha\beta \le 2 \|T_{\mathrm{even}}\|^{-1}$, the commutator $i[\arctan(\alpha P), \arctan(\beta Q)]$ is nonnegative, trace class, and has trace $\pi / 2$.
- **Proposition 5 (`prop:normbound`, `Papers.arxiv_2608_07805.norm_katoTeven_le`)**: $\|T_{\mathrm{even}}\| \le 0.64$ (complemented by the lower bound $0.62 \le \|T_{\mathrm{even}}\|$ in `Papers.arxiv_2608_07805.ge_norm_katoTeven`).
- **Proposition 15 (`prop:arctan-strip`, `Papers.arxiv_2608_07805.thetaFun_mem_katoClass`, `thetaFun_notMem_katoClass_of_lt`, `neg_thetaFun_notMem_katoClass`)**: For every $s > 0$, $\vartheta_s(x) = \arctan(x/s)$ belongs to the Kato class $K_s$, does not belong to $K_a$ for any $a > s$, and $-\vartheta_s$ does not belong to $K_a$ for any $a > 0$.

## Module Structure

- `Papers/arxiv-2608.07805.lean`: root umbrella importing all modules below.
- `Papers/arxiv-2608.07805/Defs.lean`: unbounded self-adjoint operators $Q$ and $P$ on $L^2(\mathbb{R})$, bounded Borel functional calculi $f(P)$ and $g(Q)$, the commutator $i[f(P), g(Q)]$, trace-class operators, scaled arctangent commutators $C_s$ and $C$, Kato strips $S_a$, Kato classes $K_a$, and `KatoConjecture`.
- `Papers/arxiv-2608.07805/LogSinc.lean`: smooth even function $F(t) = -\ln(\mathrm{sinc}\, t)$ on $(-\pi, \pi)$ and its derivatives, parity subspaces $L^2_{\mathrm{even}}(I) \oplus L^2_{\mathrm{odd}}(I)$ on $I = (-\pi/2, \pi/2)$, Hilbert--Schmidt integral operator $T$ with parity restrictions $T_{\mathrm{even}}, T_{\mathrm{odd}}$, and step functions $h_x$.
- `Papers/arxiv-2608.07805/Kernel.lean`: integral kernel formula for $C_s$ (`lem:intkernel`), integral operator $B_s$, $A_s = 2sI - B_s$, and quadratic representation $D_s(x, y) = \frac{1}{2}\langle h_x - h_y, A_s(h_x - h_y)\rangle$ (`lem:drep`).
- `Papers/arxiv-2608.07805/ParityTrace.lean`: cotangent series and Laplace integral representation for $F''(t)$, parity signs $T_{\mathrm{even}} \ge 0$ and $T_{\mathrm{odd}} \le 0$ (`lem:T-parity`), cosine Hilbert basis $(e_n)_{n \ge 0}$ of $L^2_{\mathrm{even}}(I)$, and the trace--residual norm bound (`lem:trace-residual`).
- `Papers/arxiv-2608.07805/FockFactorization.lean`: unitary equivalence $B_s \simeq s^{-1} T$, nonnegativity of $A_s$, symmetric Fock space factorization $C_s = V^* V$ with $\|V\|_{\mathrm{HS}}^2 = \pi / 2$, and scaling reduction proving Proposition `prop:poscommgen`.
- `Papers/arxiv-2608.07805/SchurBound.lean`: monotonicity of $F''$ on $[0, \pi/2]$, kernel bound $0 \le T(\theta, \varphi) \le 3/5$, and Schur's test $\|T_{\mathrm{even}}\| \le \|T\| \le 3\pi / 5$ (`lem:k-bound`).
- `Papers/arxiv-2608.07805/SiCinBounds.lean`: sine and cosine integrals $\mathrm{Si}(x)$ and $\mathrm{Cin}(x)$ with alternating Taylor enclosures at $\pi$ and $2\pi$.
- `Papers/arxiv-2608.07805/TraceRayleigh.lean`: trace-class property and exact formulas for $\tau = \mathrm{Tr}\, T_{\mathrm{even}}$ and $a_0 = \langle e_0, T_{\mathrm{even}} e_0 \rangle$ (`lem:trace-and-rayleigh`), plus $\|T_{\mathrm{even}}\| \ge 0.62$.
- `Papers/arxiv-2608.07805/KatoBSequence.lean`: monotonicity and convexity of $b(x) = \ln x / (x^2 - 1)$ on $[3, \infty)$, telescoping tail bound, and rational enclosures for $\Delta_1, \Delta_2, \Delta_3, b_3$.
- `Papers/arxiv-2608.07805/NormBound.lean`: matrix elements $\langle e_n, T_{\mathrm{even}} e_0 \rangle$, residual estimate $\rho_0^2 < 0.0089$ (`lem:e0-residual`), and sharp operator norm bound $\|T_{\mathrm{even}}\| \le 0.64$ (`prop:normbound`).
- `Papers/arxiv-2608.07805/ArctanStrip.lean`: maximal Kato strip determination for $\vartheta_s$ and $-\vartheta_s$ (`prop:arctan-strip`).
- `Papers/arxiv-2608.07805/Main.lean`: Theorem 1 (`thm:main`) and refutation of Kato's conjecture (Corollary 3).
