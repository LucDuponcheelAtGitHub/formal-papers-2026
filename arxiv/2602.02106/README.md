# A Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics (`arXiv:2602.02106v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeff Murugan and Hendrik J. R. van Zyl, *A Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics* (`arXiv:2602.02106v2`), inside `namespace Papers.arxiv_2602_02106` ([Papers/arxiv_2602_02106/](Papers/arxiv_2602_02106/)).

## Formalization Notes

Source paper: Jeff Murugan and Hendrik J. R. van Zyl, *A Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics*, `arXiv:2602.02106v2` (`main.tex`).

The nine notes below document the source-paper adjustments, counterexamples, and formal refinements made under the standing conventions of `arXiv:2602.02106v2`. Eight of these (Notes 1–4 and 6–9) are repairable sign, index-shift, operator-ordering, coordinate-pairing, terminology, or asymptotic-expansion discrepancies whose downstream conclusions hold under their sharp formulations. By contrast, **Note 5 formally refutes the literal existence of the long-time Krylov susceptibility** $\chi_K = \lim_{t\to\infty} t^{-1}\mathrm{Var}[n(t)] \in \mathbb{R}$ in the chaotic and integrability–chaos crossover regimes (proving exponential divergence to $+\infty$), replacing it with sharp $\Theta(t_\ast)$ bounds at the crossover exit time $t = t_\ast$ and for the exponentially rescaled post-crossover variance $e^{-4\alpha(t - t_\ast)}\mathrm{Var}[n(t)]$. All formalizations and concrete counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2602_02106/`, with counterexamples collected in `Papers.arxiv_2602_02106` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).

---

### 1. Tight-Binding Heisenberg Equation Sign (Section 2, Eq. (2.5))

- **Source statement**: With $O(t) = e^{iHt} O_0 e^{-iHt}$, $|O(t)\rangle = \sum_{n\ge 0} \varphi_n(t)|O_n\rangle$ (Section 2, Eq. (2.4)), and $\varphi_n(t) = \langle O_n | O(t)\rangle$, the prose between Eqs. (2.4) and (2.5) writes $\partial_t |O(t)\rangle = -i\mathcal{L}|O(t)\rangle$ and Eq. (2.5) concludes $i\,\partial_t \varphi_n(t) = b_{n+1}\varphi_{n+1}(t) + b_n\varphi_{n-1}(t)$.
- **Note**: Differentiating $O(t) = e^{iHt} O_0 e^{-iHt}$ yields $\partial_t O(t) = +i[H, O(t)] = +i\mathcal{L}(O(t))$, so $\varphi_n(t) = \langle O_n | O(t)\rangle$ satisfies $\partial_t \varphi_n(t) = +i(b_{n+1}\varphi_{n+1}(t) + b_n\varphi_{n-1}(t))$, i.e., $i\,\partial_t \varphi_n(t) = -(b_{n+1}\varphi_{n+1}(t) + b_n\varphi_{n-1}(t))$. Conversely, Eq. (2.5) holds with the original sign for the conjugate amplitudes $\varphi_n^*(t) = \langle O(t) | O_n\rangle$ (or for $O(t) = e^{-iHt} O_0 e^{iHt}$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2602_02106.tightBinding_hopping_sign_counterexample` (`H = σ_x`, `O₀ = σ_z` in `Matrix (Fin 2) (Fin 2) ℂ`, giving $i\,\partial_t \varphi_1(0) = -2 \neq 2$).
  - Repairs: `Papers.arxiv_2602_02106.hasDerivAt_lanczosCoeff_heisenbergOp` ([`TightBinding.lean`](Papers/arxiv_2602_02106/TightBinding.lean)) and `Papers.arxiv_2602_02106.hasDerivAt_conj_lanczosCoeff_heisenbergOp` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).

---

### 2. Lattice Weyl Symbol Midpoint Shift (Section 4.1, Eqs. (4.12)–(4.14))

- **Source statement**: Section 4.1, Eqs. (4.12)–(4.13) express $\langle n_{k+1} | e^{-i\Delta t \hat{H}} | n_k \rangle$ via the Fourier integral $\int_{-\pi}^{\pi} \frac{dp}{2\pi} e^{ip(n_{k+1}-n_k) - i\Delta t H_{\mathrm{eff}}(n_{k+1/2}, p)}$ evaluated at the midpoint $n_{k+1/2} = (n_{k+1} + n_k)/2$, with $H_{\mathrm{eff}}(n, p) = b(n + \tfrac{1}{2})e^{ip} + b(n - \tfrac{1}{2})e^{-ip}$.
- **Note**: Because the discrete off-diagonal matrix element `tightBindingMatrix b m k` is defined on site edges (`b (k + 1)` when `m = k + 1` or `b m` when `k = m + 1`, matching `H_TB = ∑ b_{n+1}(|n+1⟩⟨n| + |n⟩⟨n+1|)`), evaluating $H_{\mathrm{eff}}(n, p)$ literally at the midpoint $(m + k)/2$ misses the half-step shift between hopping index and midpoint (`B(1)e^{ip} + B(0)e^{-ip}` gives a `2 - 0` harmonic at `(m, k) = (1, 0)` instead of `b 1 = 1`). Evaluating at `(m : ℝ) + 1/2` (for `H_eff`), or evaluating `2 b cos p` at `(m + k)/2 + 1/2`, recovers `tightBindingMatrix b m k` identically (both at order $\Delta t$ and in the short-time kernel $\langle m | e^{-i\Delta t \hat{H}} | k\rangle$ up to $\mathcal{O}(\Delta t^2)$); reversing the Fourier sign `exp(-i p (m - k))` likewise fails at `(0, 1)`.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2602_02106.fourier_midpoint_latticeWeylSymbol_counterexample`, `Papers.arxiv_2602_02106.fourier_midpoint_symmetricCos_counterexample`, and `Papers.arxiv_2602_02106.fourier_midpoint_reversedSign_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.tightBindingMatrix_eq_fourier_latticeWeylSymbol`, `Papers.arxiv_2602_02106.tightBindingMatrix_eq_fourier_symmetricCos`, `Papers.arxiv_2602_02106.exp_tightBindingMatrix_sub_fourier_weyl_isBigO`, and `Papers.arxiv_2602_02106.exp_tightBindingMatrix_sub_fourier_symmetricCos_isBigO` ([`KeldyshAction.lean`](Papers/arxiv_2602_02106/KeldyshAction.lean)).

---

### 3. Final-Time Counting-Field Kick Factor Ordering (Section 5.1, Eqs. (5.11), (5.14)–(5.16))

- **Source statement**: For a delta source $J(t') = \lambda\,\delta(t' - t)$ at final time $t$, Section 5.1, Eq. (5.11) writes $U_J(t, 0) = e^{-i\hat{H}t} e^{+i\lambda \hat{n}}$, and Eqs. (5.14)–(5.16) write $U_{J_+}(t, 0) = e^{-i\hat{H}t} e^{+i(\chi/2)\hat{n}}$ and $U_{J_-}^\dagger(t, 0) = e^{+i(\chi/2)\hat{n}} e^{+i\hat{H}t}$ inside the trace for $Z(\chi)$.
- **Note**: Because time ordering places later times on the left, a final-time kick at $t$ multiplies $e^{-i\hat{H}t}$ on the left: $U_J(t, 0) = e^{+i\lambda \hat{n}} e^{-i\hat{H}t}$ (and $U_{J_-}^\dagger(t, 0) = e^{+i\hat{H}t} e^{+i(\chi/2)\hat{n}}$). With the reversed ordering $e^{-i\hat{H}t} e^{\pm i(\chi/2)\hat{n}}$ of Eqs. (5.11) and (5.14)–(5.16), the unitaries $e^{\mp i\hat{H}t}$ cancel adjacent to $\rho_0$ and yield the $t = 0$ generating functional $\mathrm{Tr}(\rho_0 e^{i\chi\hat{n}})$ (which evaluates to `1` on the Fock vacuum $|0\rangle$). Note that the second line of Eq. (5.16) and the subsequent coherent-state calculation in Eqs. (5.17)–(5.21) already compute with the correct time-ordered expectation value $\langle 0|D^\dagger(\alpha)e^{i\chi\hat{n}}D(\alpha)|0\rangle$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2602_02106.reversedFinalKick_matrix_counterexample` (`1 ≠ -1` at `d = 2, H = σ_x`) and `Papers.arxiv_2602_02106.reversedFinalKick_fock_counterexample` (`1 ≠ exp(-2)` on Fock space) ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.skGenFun_finalTimeKick` vs `Papers.arxiv_2602_02106.skGenFun_reversedFinalKick_eq_timeZero` ([`SchwingerKeldysh.lean`](Papers/arxiv_2602_02106/SchwingerKeldysh.lean)); `Papers.arxiv_2602_02106.sqrtSKGenFun_eq_exp` vs `Papers.arxiv_2602_02106.naiveInitialPhaseOverlap_eq_one` ([`SquareRootHopping.lean`](Papers/arxiv_2602_02106/SquareRootHopping.lean)).

---

### 4. Phase Portrait Stability Labels and Radial Sign Typo (Section 6.1, Fig. 2, and Section 6.2, Eq. (6.12))

- **Source statement**: For $\dot n = -2\alpha n \sin p$, $\dot p = -2\alpha \cos p$ ($\alpha > 0$, $n > 0$; Section 6.1, Eq. (6.7)), the text in Section 6.1 states that $p = -\pi/2$ is dynamically attractive and $p = +\pi/2$ is repulsive, whereas the caption of Figure 2 (also referred to as "Figure. 1" in Section 6.1) writes "$p = -\pi/2$ is unstable (repels in $n$) and $p = +\pi/2$ is stable (attracts in $n$)". In Section 6.2 ("Linear growth as a universal fixed point"), Eq. (6.12) sets $\sin p \simeq -1$ near $p = -\pi/2$ and then misprints $\dot n \simeq 2b(n) \simeq -2\alpha n$.
- **Note**: Evaluating $\dot p = -2\alpha \cos p$ shows $\dot p < 0$ on $(-\pi/2, \pi/2)$ and $\dot p > 0$ on $(-3\pi/2, -\pi/2) \cup (\pi/2, 3\pi/2)$, so $p = -\pi/2$ is the angularly attracting manifold ($\delta\dot p \simeq -2\alpha\,\delta p$) with radial growth $\dot n = +2\alpha n$ ($n(t) = n_0 e^{2\alpha t}$), while $p = +\pi/2$ is the angularly repelling manifold with radial decay $\dot n = -2\alpha n$. In Section 6.2, Eq. (6.12), $2b(n) \simeq +2\alpha n$ (consistent with $\dot n = -2b(n)\sin p \simeq +2b(n)$).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2602_02106.linear_growingManifold_angular_attracting_and_repelling` and `Papers.arxiv_2602_02106.linear_growingManifold_radial_sign_mismatch` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.linear_growing_manifold_trajectory`, `Papers.arxiv_2602_02106.linearAngularSol_tendsto`, and `Papers.arxiv_2602_02106.linear_phase_portrait_angular_sign` ([`SemiclassicalFlow.lean`](Papers/arxiv_2602_02106/SemiclassicalFlow.lean)).

---

### 5. Large-Deviation Real-`χ` Tilt and Krylov Susceptibility Divergence (Section 7, Footnote 4, and Appendix B.2)

- **Source statement**: Footnote 4 in Section 7 defines the large-deviation rate function as $\Phi(v) = \sup_{\chi\in\mathbb{R}}[i\chi v - \Psi(\chi)]$. Near an integrability--chaos crossover, Section 7 and Appendix B.2 write $\chi_K \equiv \lim_{t\to\infty} t^{-1}\mathrm{Var}[n(t)] \propto t_\ast(h)$ as $h \to 0$.
- **Note**:
  1. For real $\chi \neq 0$ and real-valued $\Psi_0(\chi)$ (or $\Psi(\chi) = e^{i\chi} - 1$ at $\chi = \pi/2, v = 1$), $i\chi v - \Psi(\chi)$ is non-real (`Im ≠ 0`), so the real supremum in Legendre--Fenchel duality requires the Wick-rotated real tilt $\theta = i\chi \in \mathbb{R}$, matching the cumulant-generating derivative identities in Section 7 where derivatives are taken with respect to $i\chi$.
  2. When $b'(n) \ge \alpha > 0$ on $[t_\ast, t]$ (both on the linear fixed point $b(n) = \alpha n$ and after crossover at fixed $h > 0$), $\mathrm{Var}[n(t)]$ grows exponentially like $e^{4\alpha t}$, so $\lim_{t\to\infty} t^{-1}\mathrm{Var}[n(t)] = +\infty$ does not exist as a finite limit in $\mathbb{R}$. This formally refutes the literal existence of $\chi_K \in \mathbb{R}$ in the chaotic and crossover regimes. Instead, the parametric $\Theta(t_\ast)$ enhancement holds directly at the crossover exit time $t = t_\ast$, and globally after rescaling out the post-crossover chaotic exponential amplification $e^{-4\alpha(t - t_\ast)}\mathrm{Var}[n(t)]$. All standing crossover and divergence hypotheses are unconditionally inhabited by `krylovSusceptibility_crossover_nonvacuity_witness` ($b(x) = \sqrt{x^2 + 4}$, $n_\ast(u) = 2\sinh(2u)$, $D = 1$, $t_\ast = 1$, $\alpha = \tanh 2$).
- **Counterexample and formalization**:
  - Counterexamples / refutations / witness: `Papers.arxiv_2602_02106.realTilt_legendreFenchel_nonreal`, `Papers.arxiv_2602_02106.krylovSusceptibility_linearFixedPoint_diverges`, `Papers.arxiv_2602_02106.krylovSusceptibility_crossover_diverges`, and `Papers.arxiv_2602_02106.krylovSusceptibility_crossover_nonvacuity_witness` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.krylovRateFunction` (via `TauCeti.fenchelConjugate` on real $\theta$), `Papers.arxiv_2602_02106.countingCumulant_eq_cumulant` ([`PhaseTransitions.lean`](Papers/arxiv_2602_02106/PhaseTransitions.lean)); `Papers.arxiv_2602_02106.loopPositionVariance_crossover_bounds`, `Papers.arxiv_2602_02106.loopPositionVariance_postCrossover_ge`, and `Papers.arxiv_2602_02106.rescaled_loopPositionVariance_ge` ([`LoopFluctuations.lean`](Papers/arxiv_2602_02106/LoopFluctuations.lean)).

---

### 6. Appendix A Generalized Coherent-State Product Range (Appendix A)

- **Source statement**: With $L_+ = \sum_n b_n |K_{n+1}\rangle\langle K_n|$ in Appendix A and the standing convention $b_0 = 0$ (Section 2, following Eq. (2.3)), the overlap formula in Appendix A writes $(\bar z | z) = \sum_{n=0}^{\infty} \frac{(\bar z z)^n}{(n!)^2} \prod_{m=0}^n b_m^2$.
- **Note**: Under $L_+ = \sum_{m\ge 0} b_m |K_{m+1}\rangle\langle K_m|$ (with `n` raising steps), $L_+^n |K_0\rangle = \big(\prod_{m=0}^{n-1} b_m\big)|K_n\rangle$, so $\langle K_0 | L_-^n L_+^n | K_0 \rangle = \prod_{m=0}^{n-1} b_m^2$ (`Finset.range n`, empty product $= 1$ at $n = 0$; or $\prod_{m=1}^n b_m^2$ when the $b_n$ in the definition of $L_+$ are shifted so $L_+ |K_0\rangle = b_1 |K_1\rangle$). Including $m = 0$ through $m = n$ (`n + 1` factors) causes every term to vanish identically whenever $b_0 = 0$, and disagrees already at $n = 0$ even when $b_0 \neq 0$ (`1 ≠ b_0^2`).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2602_02106.lanczosZOverlap_inclusive_prod_vanishes`, `Papers.arxiv_2602_02106.lanczosZOverlap_inclusive_prod_counterexample`, and `Papers.arxiv_2602_02106.lanczosZOverlap_zero_degree_mismatch` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.lanczosProd`, `Papers.arxiv_2602_02106.iterate_lanczosLower_iterate_lanczosRaise_zero`, `Papers.arxiv_2602_02106.lanczosZOverlap`, and `Papers.arxiv_2602_02106.inner_lanczosZState_eq_lanczosZOverlap` ([`PhaseTransitions.lean`](Papers/arxiv_2602_02106/PhaseTransitions.lean)).

---

### 7. Appendix B.1 Quadratic MSRJD Response Pairing (Appendix B.1)

- **Source statement**: Appendix B.1 defines the linearized Schwinger--Keldysh action $S_{\mathrm{SK}}^{(1)} = \int_0^t dt\,[p_q(\dot n_c - \partial_p H_{\mathrm{eff}}) + n_q(-\dot p_c - \partial_n H_{\mathrm{eff}})]$. Expanding about the saddle with $\eta_c = (\delta n, \delta p)^{\sf T}$ and $\eta_q = (n_q, p_q)^{\sf T}$, the quadratic fluctuation action in Appendix B.1 is written as $\eta_q^{\sf T}(\partial_t - A(t))\eta_c + \frac{i}{2}\eta_q^{\sf T} D(t)\eta_q$.
- **Note**: In $S_{\mathrm{SK}}^{(1)}$, $p_q$ multiplies the $\dot n_c$ equation and $-n_q$ multiplies the $\dot p_c$ equation, so the symplectic conjugate response vector pairing with $(\partial_t - A(t))\eta_c$ is $(p_q, -n_q)^{\sf T}$ (`symplecticResponse η_q`), not $(n_q, p_q)^{\sf T}$. Using literal $\eta_q^{\sf T}(\partial_t - A(t))\eta_c$ swaps the `(n, p)` pairings in both the linear and noise terms.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2602_02106.msrjdQuadratic_literal_pairing_pointwise_counterexample` and `Papers.arxiv_2602_02106.msrjdQuadratic_literal_pairing_integral_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean)).
  - Repairs: `Papers.arxiv_2602_02106.symplecticResponse`, `Papers.arxiv_2602_02106.hasDerivAt_msrjdIntegrand_fluctuation`, and `Papers.arxiv_2602_02106.skQuadraticAction` ([`LoopFluctuations.lean`](Papers/arxiv_2602_02106/LoopFluctuations.lean)).

---

### 8. Liouvillian Self-Adjointness under the Hilbert--Schmidt Inner Product (Section 2)

- **Source statement**: Following Eq. (2.1) in Section 2, the prose states that the Liouvillian superoperator $\mathcal{L} = [H, \cdot]$ is "anti-Hermitian" with respect to the Hilbert--Schmidt inner product $\langle A | B \rangle = \mathcal{N}^{-1}\mathrm{Tr}(A^\dagger B)$ for closed systems.
- **Note**: For a Hermitian Hamiltonian $H = H^\dagger$, cyclicity of the trace yields $\langle \mathcal{L}(A) | B \rangle = \langle A | \mathcal{L}(B) \rangle$, so $\mathcal{L} = [H, \cdot]$ is **self-adjoint (Hermitian)** with respect to the Hilbert--Schmidt inner product (it is $i\mathcal{L}$ that is anti-Hermitian). This is consistent with the real, symmetric tridiagonal Lanczos representation in Section 2, Eq. (2.3).
- **Formalization**: `Papers.arxiv_2602_02106.hsInner_liouvillian_left` ([`TightBinding.lean`](Papers/arxiv_2602_02106/TightBinding.lean)).

---

### 9. $\mathfrak{su}(1,1)$ Lanczos Asymptotic Constant Shift (Section 6.2, Eq. (6.15))

- **Source statement**: In Section 6.2 ("Linear growth as a universal fixed point"), Eq. (6.15) expands the $\mathfrak{su}(1,1)$ Lanczos coefficients as $b_{n+1} = \alpha\sqrt{(n+1)(n+2k)} = \alpha(n + k + \mathcal{O}(1/n))$, identifying the asymptotic constant shift as $c = k$.
- **Note**: Expanding $\sqrt{(n+1)(n+2k)} = \sqrt{(n + k + \tfrac{1}{2})^2 - (k - \tfrac{1}{2})^2}$ at large $n$ yields $\sqrt{(n+1)(n+2k)} = n + k + \frac{1}{2} + \mathcal{O}(1/n)$, so the true constant shift is $c = k + \tfrac{1}{2}$ rather than $k$. Because constant shifts are irrelevant perturbations of the linear fixed point, the downstream conclusion that the universal exponential growth rate $2\alpha$ is unaffected remains intact.
- **Formalization**: `Papers.arxiv_2602_02106.su11_lanczos_half_shift_bound` and `Papers.arxiv_2602_02106.su11_lanczos_asymptotic` ([`IrrelevantPerturbations.lean`](Papers/arxiv_2602_02106/IrrelevantPerturbations.lean)).

## Source & Attribution

- **Title**: *A Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics*
- **Author(s)**: Jeff Murugan, Hendrik J. R. van Zyl
- **Copyright**: Copyright © 2026 Jeff Murugan, Hendrik J. R. van Zyl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02106 (`arXiv:2602.02106v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned Source**: `arXiv:2602.02106v2` (`main.tex`, Figures `SK-contour.png` and `Phasediagram.png`).
- **Formalization notes**: Nine source-paper discrepancies in `main.tex` (eight repairable sign, shift, operator-ordering, coordinate-pairing, terminology, or asymptotic-expansion discrepancies, plus a formal refutation of the literal $t\to\infty$ Krylov susceptibility limit $\chi_K$ in chaotic/crossover regimes replaced by finite-time and exponentially rescaled $\Theta(t_\ast)$ bounds and an unconditional crossover non-vacuity witness) are logged in `## Formalization Notes`, witnessed by standard-Lean-axioms counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2602_02106/ErrataCounterexamples.lean), and formalized in the corresponding modules below.

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| [`TightBinding.lean`](Papers/arxiv_2602_02106/TightBinding.lean) | Section 2 | Hilbert--Schmidt operator space (`hsInner`), Liouvillian, Krylov tight-binding chain (`KrylovChain`, `IsTightBindingWavefunction`), norm conservation, complexity & variance, finite-dim Lanczos tridiagonalization, Heisenberg Krylov ODE. |
| [`SchwingerKeldysh.lean`](Papers/arxiv_2602_02106/SchwingerKeldysh.lean) | Sections 3–4, Fig. 1 | In--in amplitude trace decomposition, SK generating functional (`skGenFun`), Duhamel source variations, final-time counting kick, Keldysh rotation, free-particle & harmonic-oscillator contour actions. |
| [`KeldyshAction.lean`](Papers/arxiv_2602_02106/KeldyshAction.lean) | Section 4.1, App. B.1 | Short-time source splitting `O(Δt²)` & `N`-slice Lie--Trotter product convergence (`tendsto_trotter_source_splitting`), lattice Fourier orthogonality, `latticeWeylSymbol`, short-time Weyl kernel `O(Δt²)` asymptotics (`exp_tightBindingMatrix_sub_fourier_weyl_isBigO`), `O(h³)` & `h = 1/2` gradient bounds, Keldysh action (`keldyshAction`) & Hamilton saddle equations. |
| [`SquareRootHopping.lean`](Papers/arxiv_2602_02106/SquareRootHopping.lean) | Section 5.1 | 1-mode bosonic Fock space (`SymmetricFock.SymFock ℂ`), Schrödinger ODE & uniqueness, Poisson spread (`sqrtSpreadProb`), `K(t) = g² t²`, SK counting functional (`sqrtSKGenFun`), and chain bridge. |
| [`SU11Algebra.lean`](Papers/arxiv_2602_02106/SU11Algebra.lean) | Section 5.2 | Abstract $\mathfrak{su}(1,1)$ via `IsSl2Triple`, lowest-weight $D^+(k)$ tower, $2\times 2$ realization, and Perelomov disentangling (`su11Mat_perelomov_disentangling`). |
| [`SU11Model.lean`](Papers/arxiv_2602_02106/SU11Model.lean) | Section 5.2 | $D^+(k)$ Krylov chain (`su11Lanczos`), negative-binomial spread probabilities, SK generating functional (`su11SKGenFun_eq_closedForm`), $K(t) = 2k\sinh^2(\alpha t) \sim (k/2)e^{2\alpha t}$, and cumulants. |
| [`SU11Evolution.lean`](Papers/arxiv_2602_02106/SU11Evolution.lean) | Section 5.2 | Unitary $D^+(k)$ evolution group (`su11EvolutionOp`) on `KrylovChain`, reproducing-kernel frame (`su11KernelVec`), Perelomov disentangled coherent-state series (`su11_perelomov_coherent_series`), Hilbert-space Schrödinger ODE (`hasDerivAt_su11CoherentState`), Cartan conjugation (`su11PhaseOp_conj_su11RaiseAction`), and SK expectation (`su11SKGenFun_eq_inner_evolutionOp`). |
| [`SemiclassicalFlow.lean`](Papers/arxiv_2602_02106/SemiclassicalFlow.lean) | Section 6, 6.1, Fig. 2 | Effective Hamiltonian `semiclassicalHam`, invariant $n \cos p$, growing/decaying manifolds (`p = ±π/2`), transverse stability, exact 2D trajectories (`linearRadialSol`, `linearAngularSol`), phase-portrait flow & turnaround minimum. |
| [`IrrelevantPerturbations.lean`](Papers/arxiv_2602_02106/IrrelevantPerturbations.lean) | Section 6.2 (Classes 1–2) | Constant shifts `b(n) = α(n + c)`, exact $\mathfrak{su}(1,1)$ shift comparison, `O(1/n)` perturbations, and logarithmic drift `b(n) = α n + β log n`. |
| [`LanczosPerturbations.lean`](Papers/arxiv_2602_02106/LanczosPerturbations.lean) | Section 6.2 (Classes 3–4) | Marginal `1 / log n` slope deformation (`marginalLambdaEff`, implicit solution, late-time growth) and relevant sublinear power-law `n^γ` trajectories & polynomial growth. |
| [`PhaseTransitions.lean`](Papers/arxiv_2602_02106/PhaseTransitions.lean) | Section 7, App. A | Dynamical free energy, Wick-rotated `ProbabilityTheory.cumulant` bridge (`countingCumulant_eq_cumulant`), `TauCeti.fenchelConjugate` rate function (`krylovRateFunction`), crossover profile & escape time, and Appendix A generalized coherent states (`lanczosZState`, `lanczosZOverlap`, `eulerDeriv_lanczosZOverlap`). |
| [`LoopFluctuations.lean`](Papers/arxiv_2602_02106/LoopFluctuations.lean) | App. B, Section 7 | Linearized MSRJD action, trace-free `stabilityMatrix`, symplectic pairing `symplecticResponse`, `skQuadraticAction`, retarded propagator & Duhamel Langevin covariance, genuine Wiener-integral stochastic solution (`duhamelNoiseVec`, `hasGaussianLaw_duhamelNoiseVec`, `covariance_duhamelNoiseVec`, `exists_duhamelNoiseVec_witness`), Lyapunov ODE, exact `growingManifoldPropagator`, and parametric `Θ(t_*)` crossover enhancement. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2602_02106/ErrataCounterexamples.lean) | `## Formalization Notes` | Formal counterexamples, adjusted formulations, crossover susceptibility divergence refutation, and unconditional joint crossover non-vacuity witness (`krylovSusceptibility_crossover_nonvacuity_witness`). |
