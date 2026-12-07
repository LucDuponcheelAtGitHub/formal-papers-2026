# $\varrho$: The Self-Referential Fixed Point of the Complex Exponential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Bickford's preprint *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*.

## Formalization Notes

The items below record the six mathematical statement discrepancies observed while formalizing Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential* (`arXiv:2606.01668v1`, `varrho-paper-draft.tex`, dated `2026-06-01`). Every discrepancy has a compiling counterexample witness on the paper's canonical spaces (`Complex`, `TauCeti.DivisionOctonionReal`) and a sharp amended theorem in `Papers/arxiv_2606_01668/ErrataWitnesses.lean`.

### 1. Trailing Decimal Digits of $\varrho$ (`thm:existence`, lines 98–100 and 117)

- **Source location**: `varrho-paper-draft.tex`, Section 2 (`thm:existence`), lines 98–100 and 117.
- **Note**: The manuscript prints
  $$\varrho = 0.31813150520473746\ldots + 1.3372357014306598\ldots\,i, \qquad |\varrho| = 1.374557010743673\ldots$$
  and states that direct evaluation confirms $\exp(\varrho) = \varrho$ to within $10^{-14}$. Those decimal expansions drift from the true root starting at the 14th decimal place (the exact value is $\varrho \approx 0.3181315052047641 + 1.3372357014306895\,i$, $|\varrho| \approx 1.3745570107437075$), and at the printed approximation $z_{\mathrm{printed}}$ the residual satisfies $\|\exp(z_{\mathrm{printed}}) - z_{\mathrm{printed}}\| \approx 5.98 \times 10^{-14} > 10^{-14}$.
- **Lean witness and repair**: `Papers.arxiv_2606_01668.paper_approx_discrepancy` (`Papers/arxiv_2606_01668/FixedPoint.lean`) and `Papers.arxiv_2606_01668.erratum_existence_approx` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) prove that $z_{\mathrm{printed}}$ lies strictly below $\varrho$ in real part, imaginary part, and modulus, with $10^{-14} < \|\exp(z_{\mathrm{printed}}) - z_{\mathrm{printed}}\|$, paired with the certified 14-digit bounds `Papers.arxiv_2606_01668.varrho_re_gt_d14`, `Papers.arxiv_2606_01668.varrho_re_lt_d14`, `Papers.arxiv_2606_01668.varrho_im_gt_d14`, `Papers.arxiv_2606_01668.varrho_im_lt_d14`, `Papers.arxiv_2606_01668.norm_varrho_gt_d14`, and `Papers.arxiv_2606_01668.norm_varrho_lt_d14`.

### 2. Principal-Branch Fixed Points of $T_\varrho(w) = w^\varrho$ (Section 5, Properties, line 205)

- **Source location**: `varrho-paper-draft.tex`, Section 5 (`Properties`), line 205.
- **Note**: The text states that the fixed points of $T_\varrho$ satisfy $z^{\varrho - 1} = 1$, namely $z = \exp(2\pi i k / (\varrho - 1))$ for $k \in \mathbb{Z}$. On the principal branch of $\log$, however, $w^\varrho = \exp(\varrho \log w)$ equals $w$ if and only if $\log w = 2\pi i k / (\varrho - 1)$ with $\Im(\log w) \in (-\pi, \pi]$. Because $(1 - \Re\varrho) / \|\varrho - 1\|^2 \in (1/4, 1/2)$, the imaginary part of $2\pi i k / (\varrho - 1)$ lies in $(-\pi, \pi]$ if and only if $k \in \{-1, 0, 1\}$. For $|k| \ge 2$, the principal logarithm shifts the exponent by a nonzero integer multiple of $2\pi i$, introducing an extra factor $\exp(2\pi i m \varrho)$ of non-unit modulus.
- **Lean witness and repair**: `Papers.arxiv_2606_01668.cpow_varrho_k_two_counterexample` (`Papers/arxiv_2606_01668/TransposeAndHyperop.lean`) and `Papers.arxiv_2606_01668.erratum_transpose_fixed_pt_k_two` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) prove that $w_2 = \exp(4\pi i / (\varrho - 1))$ lies in the slit plane $\mathbb{C} \setminus (-\infty, 0]$ yet satisfies $\|w_2^\varrho\| < \|w_2\|$ (hence $w_2^\varrho \neq w_2$). The exact repaired classification for all $w \neq 0$ (and on $\mathbb{C}^+$) is `Papers.arxiv_2606_01668.cpow_varrho_eq_self_iff`, restricting $k$ to $\{-1, 0, 1\}$.

### 3. Global vs. Local Divergence of $\exp^n(z)$ (Corollary 3, Section 7, line 266)

- **Source location**: `varrho-paper-draft.tex`, Section 7 (Corollary 3), line 266.
- **Note**: Corollary 3 states globally that the iterated exponential $\exp^n(z)$ diverges from $\varrho$ unless $z = \varrho$. Because $\exp$ is $2\pi i$-periodic, every point $\varrho + 2\pi i k$ ($k \in \mathbb{Z} \setminus \{0\}$) maps directly to $\varrho$ in one step and remains fixed thereafter. The intended property is local repelling escape on a neighborhood of $\varrho$.
- **Lean witness and repair**: `Papers.arxiv_2606_01668.exp_iterate_varrho_add_two_pi_I` (`Papers/arxiv_2606_01668/DynamicsAndLattice.lean`) and `Papers.arxiv_2606_01668.erratum_exp_global_divergence` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) verify that $\varrho + 2\pi i \neq \varrho$ satisfies $\exp^{[n]}(\varrho + 2\pi i) = \varrho$ for all $n \ge 1$ and hence belongs to `Dynamics.attractingBasin Complex.exp Papers.arxiv_2606_01668.varrho`. The repaired local escape theorem is `Papers.arxiv_2606_01668.exists_ball_exp_escape_varrho`.

### 4. Rounded vs. Truncated Decimal Prefix for $\Re(\varrho)\,\pi$ (`thm:gap`, line 322)

- **Source location**: `varrho-paper-draft.tex`, Section 9 (`thm:gap`), line 322.
- **Note**: The theorem writes $\Re(\varrho) \cdot \pi = 0.99944\ldots$ with a trailing ellipsis suggesting truncation. The true product is $\Re(\varrho) \cdot \pi \approx 0.9994395996 < 0.99944$, so $0.99944$ is rounded to five decimal places (the true 6-digit truncated prefix is $0.999439\ldots$).
- **Lean witness and repair**: `Papers.arxiv_2606_01668.erratum_gap_rounding_vs_truncation` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) and `Papers.arxiv_2606_01668.varrho_re_mul_pi_bounds` (`Papers/arxiv_2606_01668/DynamicsAndLattice.lean`) prove the strict enclosure $0.9994395 < \Re(\varrho)\,\pi < 0.99943965 < 0.99944$, together with the sharp gap bounds $0.0005603 < 1 - \Re(\varrho)\,\pi < 0.00056045$ (`Papers.arxiv_2606_01668.varrho_gap_bounds`).

### 5. Subleading Asymptotic Term of the Quantized Spectrum (`thm:spectrum`, line 343)

- **Source location**: `varrho-paper-draft.tex`, Section 10 (`thm:spectrum`), line 343.
- **Note**: For the quantized spectrum solutions $z_n$ of $\exp(z) - \log(z) = 2\pi i n$ ($n \ge 1$), the theorem reports the asymptotic level expansion $E_n = |\exp(z_n)| \approx 2\pi n - 0.92$. In fact, on the upper half-plane $0 < \Im(z_n) < \pi$ we have $\exp(z_n) = 2\pi i n + \log(z_n)$ with $\Im(\log z_n) = \arg z_n > 0$ and $\Re(\log z_n) = \log |z_n| > 0$, so $|\exp(z_n)| > \Im(\exp(z_n)) > 2\pi n$ strictly for every $n \ge 1$, and $E_n - 2\pi n \to 0^+$ as $n \to \infty$ (the $-0.92$ offset does not match the true asymptotic remainder, which vanishes).
- **Lean witness and repair**: `Papers.arxiv_2606_01668.two_pi_mul_lt_norm_exp_spectrumSol`, `Papers.arxiv_2606_01668.tendsto_norm_exp_spectrumSol_sub`, `Papers.arxiv_2606_01668.existsUnique_spectrumEq_in_strip` (`Papers/arxiv_2606_01668/DynamicsAndLattice.lean`), and `Papers.arxiv_2606_01668.erratum_spectrum_subleading_term` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) prove unconditionally that for all $n \ge 1$ a unique strip solution $z_n$ exists, satisfies $2\pi n < E_n$, and obeys $E_n - 2\pi n \to 0$ as $n \to \infty$.

### 6. Maximal Associator Condition for Pairwise Orthogonal Triples (Corollary 6, Section 11, lines 386 and 390)

- **Source location**: `varrho-paper-draft.tex`, Section 11 (Corollary 6), lines 386 and 390.
- **Note**: Corollary 6 states that $|[\varrho_U, \varrho_V, \varrho_W]| = 2\,\Im(\varrho)^3$ (equivalently $|[U, V, W]| = 2$) when $U, V, W \in S^6$ are pairwise orthogonal and generic. By the octonionic Pythagorean identity (`thm:octpythag`), any pairwise orthogonal unit triple $(U, V, W)$ obeys
  $$\|[U, V, W]\| = 2\sqrt{1 - \langle U \times V, W \rangle^2}.$$
  Hence the maximum $|[U, V, W]| = 2$ (and $|[\varrho_U, \varrho_V, \varrho_W]| = 2\,\Im(\varrho)^3$) holds if and only if $\langle U \times V, W \rangle = 0$, i.e. $W \in (\mathrm{span}_{\mathbb{R}}\{U, V, U \times V\})^\perp$ ($(U, V, W)$ is a Cayley triple). On $\{U, V\}^\perp \cap S^6 \cong S^4$, the Cayley triples form a codimension-1 great $3$-sphere ($I_4 = 0$), so a generic pairwise orthogonal unit triple has $I_4 \neq 0$ and strictly smaller associator magnitude $\|[\varrho_U, \varrho_V, \varrho_W]\| < 2\,\Im(\varrho)^3$.
- **Lean witness and repair**: `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_generic_associator` (`Papers/arxiv_2606_01668/ErrataWitnesses.lean`) exhibits the concrete pairwise orthogonal non-associative unit triple $U = \mathbf{i}$, $V = \mathbf{j}$, $W = (\mathbf{k} + \ell)/\sqrt{2}$ satisfying $\|[U, V, W]\| = \sqrt{2} < 2$ and $\|[\varrho_U, \varrho_V, \varrho_W]\| = \sqrt{2}\,\Im(\varrho)^3 < 2\,\Im(\varrho)^3$, and `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_family` verifies the continuous family $W(t) = \cos t\,\ell + \sin t\,(\mathbf{i} \times \mathbf{j}) \in \{\mathbf{i}, \mathbf{j}\}^\perp \cap S^6$ with $\|[\varrho_{\mathbf{i}}, \varrho_{\mathbf{j}}, \varrho_{W(t)}]\| = 2|\cos t|\,\Im(\varrho)^3$. The exact repaired necessary and sufficient criterion for arbitrary pairwise orthogonal triples is `Papers.arxiv_2606_01668.norm_associator_varrhoSpherePt_eq_two_mul_iff` (`Papers/arxiv_2606_01668/OctonionicSphere.lean`).

## Source & Attribution

- **Title**: $\varrho$: The Self-Referential Fixed Point of the Complex Exponential
- **Author**: Michael Bickford
- **Copyright**: Copyright © 2026 Michael Bickford (retained under CC BY 4.0; no separate copyright notice is printed inside the `.tex` manuscript).
- **Source**: https://arxiv.org/abs/2606.01668v1 (`arXiv:2606.01668v1`, `varrho-paper-draft.tex`, dated `2026-06-01`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Under Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original preprint is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2606_01668.lean`, `Papers/arxiv_2606_01668/*.lean`, and `README.md`) is an AI-generated adapted work translating the mathematical statements and proofs of the source preprint into Lean 4. No endorsement by or affiliation with Michael Bickford or any copyright holder is implied.

## Scope

Every formal theorem across Sections 2–13 of the preprint is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no imported external axioms:

- **Conditional results matching the preprint**: In Section 8 (`thm:quasicrystal`), aperiodicity of the $\varrho$-lattice $\Lambda_\varrho$ and exclusion of nontrivial roots of unity (`Papers.arxiv_2606_01668.bijOn_exp_varrhoLogPolar_varrhoLattice`, `Papers.arxiv_2606_01668.no_finite_rotational_symmetry_varrhoLattice`) are proved under the explicit hypothesis `Irrational (Complex.arg Papers.arxiv_2606_01668.varrho / Real.pi)`, matching the preprint's explicit assumption and Open Question 2.
- **Results proved unconditionally beyond the preprint's numerical checks**:
  - Certified 14-digit enclosures for $\Re(\varrho)$, $\Im(\varrho)$, and $\|\varrho\|$, plus modulus bounds on the second upper-half-plane branch `Papers.arxiv_2606_01668.varrhoBranch 1` (`Papers/arxiv_2606_01668/FixedPoint.lean`).
  - Unconditional existence and uniqueness of the quantized spectrum solution `Papers.arxiv_2606_01668.spectrumSol n` in $0 < \Im(z) < \pi$ for every $n \ge 1$ via a contraction mapping on `Papers.arxiv_2606_01668.spectrumBox n`, resolving Section 14, Open Question 3, together with exact asymptotics $\Re(z_n) - \log(2\pi n) \to 0$, $\Im(z_n) \to \pi / 2$, and $\|\exp(z_n)\| - 2\pi n \to 0$ (`Papers/arxiv_2606_01668/DynamicsAndLattice.lean`).
  - Complete proofs of $G_2$-transitivity, the order-gate operator identity, escaping volume, the octonionic Pythagorean identity, twist-angle $G_2$-completeness, and Jacobian rank $4$ away from associative triples on $\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$ (`PaperLib/Analysis/Octonion/` and `Papers/arxiv_2606_01668/OctonionicSphere.lean`).
- **Statement discrepancies**: Six minor statement discrepancies in `varrho-paper-draft.tex` are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes` and `Papers/arxiv_2606_01668/ErrataWitnesses.lean`.

## Section-to-Module Mapping

| Preprint Section | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 2–4: Definition, existence, nonexistence on $\mathbb{R}$, self-consistent trigonometry | `Papers/arxiv_2606_01668/FixedPoint.lean` | `Papers.arxiv_2606_01668.varrhoBranch`, `Papers.arxiv_2606_01668.varrho`, `Papers.arxiv_2606_01668.existsUnique_exp_eq_self_in_strip`, `Papers.arxiv_2606_01668.not_exists_real_exp_eq_self`, `Papers.arxiv_2606_01668.varrho_re_eq_log_norm`, `Papers.arxiv_2606_01668.arg_varrho_eq_im`, `Papers.arxiv_2606_01668.existsUnique_im_varrho_transcendental`, certified 14-digit bounds |
| Sections 5–6: $\varrho$-transpose and hyperoperation ladder | `Papers/arxiv_2606_01668/TransposeAndHyperop.lean` | `Papers.arxiv_2606_01668.transposeMap`, `Papers.arxiv_2606_01668.forall_mem_slitPlane_cpow_eq_iff`, `Papers.arxiv_2606_01668.not_involutive_transposeMap_varrho`, `Papers.arxiv_2606_01668.cpow_varrho_eq_self_iff`, `Papers.arxiv_2606_01668.hyperopNat`, `Papers.arxiv_2606_01668.hyperopNat_diag_eq_self_iff`, `Papers.arxiv_2606_01668.powerTower`, `Papers.arxiv_2606_01668.tendsto_realPowerTower_exp_one_atTop` |
| Section 7: Exponential–logarithm duality and Koenigs linearization | `PaperLib/Dynamics/Complex/{Multiplier,KoenigsLinearization}.lean`, `Papers/arxiv_2606_01668/DynamicsAndLattice.lean` | `Papers.arxiv_2606_01668.isRepellingFixedPt_exp_varrho`, `Papers.arxiv_2606_01668.isAttractingFixedPt_log_varrho`, `Papers.arxiv_2606_01668.exists_ball_subset_attractingBasin_log_varrho`, `Papers.arxiv_2606_01668.exists_ball_exp_escape_varrho`, `Papers.arxiv_2606_01668.exists_koenigs_pair_exp_and_log_varrho` |
| Section 8: $\varrho$-quasicrystal lattice | `Papers/arxiv_2606_01668/DynamicsAndLattice.lean` | `Papers.arxiv_2606_01668.varrhoLattice`, `Papers.arxiv_2606_01668.linearIndependent_varrhoLogPolarGens`, `Papers.arxiv_2606_01668.bijOn_exp_varrhoLogPolar_varrhoLattice`, `Papers.arxiv_2606_01668.mapsTo_varrho_sq_mul_varrhoLattice`, `Papers.arxiv_2606_01668.no_finite_rotational_symmetry_varrhoLattice` |
| Section 9: The irreducible gap | `Papers/arxiv_2606_01668/DynamicsAndLattice.lean` | `Papers.arxiv_2606_01668.varrho_re_mul_pi_bounds`, `Papers.arxiv_2606_01668.varrho_gap_bounds`, `Papers.arxiv_2606_01668.not_exists_exp_eq_self_and_re_eq_inv_pi`, `Papers.arxiv_2606_01668.arccos_exp_neg_inv_pi_div_pi_lt_of_eq`, `Papers.arxiv_2606_01668.norm_varrho_cpow_pi_div_exp_one_bounds` |
| Section 10: Quantized spectrum | `Papers/arxiv_2606_01668/DynamicsAndLattice.lean` | `Papers.arxiv_2606_01668.spectrumEq`, `Papers.arxiv_2606_01668.existsUnique_spectrumEq_in_strip`, `Papers.arxiv_2606_01668.spectrumSol`, `Papers.arxiv_2606_01668.two_pi_mul_lt_norm_exp_spectrumSol`, `Papers.arxiv_2606_01668.tendsto_spectrumSol_re_sub_log`, `Papers.arxiv_2606_01668.tendsto_spectrumSol_im`, `Papers.arxiv_2606_01668.tendsto_norm_exp_spectrumSol_sub` |
| Sections 11–13: Octonionic fixed-point sphere, spherical trigonometry, concentric shells, and $\Omega$ | `PaperLib/Analysis/Octonion/{Exponential,Automorphism,SphericalGeometry,TwistAngle}.lean`, `Papers/arxiv_2606_01668/OctonionicSphere.lean` | `Papers.arxiv_2606_01668.varrhoSpherePt`, `varrhoFixedSphere`, `exp_fixedPt_and_norm_imag_mem_Ioo_iff`, `associator_varrhoSpherePt`, `norm_associator_varrhoSpherePt_eq_two_mul_iff`, `orderGate_varrhoSphere`, `assocNorm_escaping_volume`, `octPythagorean_varrhoSphere`, `twistAngle_extremes_and_completeness`, `recovery_from_projections_of_orthonormal`, `varrhoBranchShell`, `exp_fixedPt_set_eq_iUnion_varrhoBranchShell`, `tendsto_varrhoBranch_im_succ_sub`, `existsUnique_omega_real` |
| Statement discrepancies | `Papers/arxiv_2606_01668/ErrataWitnesses.lean`, `## Formalization Notes` | Six counterexample witnesses and amended theorems |
| Umbrella module | `Papers/arxiv_2606_01668.lean` | Public re-export of all paper modules |
