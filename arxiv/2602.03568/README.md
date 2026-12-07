# Stability of Haagerup Property under Graph Product

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Shubhabrata Das and Partha Sarathi Ghosh
- **arXiv version**: `arXiv:2602.03568v1`
- **Journal reference**: *Archiv der Mathematik* 121 (2023), 257–265 (`DOI: 10.1007/s00013-023-01904-8`)
- **Umbrella module**: `Papers.arxiv_2602_03568` (`Papers/arxiv_2602_03568.lean`)

## Formalization Notes

- **Paper**: *Stability of Haagerup Property under Graph Product*
- **Authors**: Shubhabrata Das and Partha Sarathi Ghosh
- **Source version**: `arXiv:2602.03568v1` (published in *Archiv der Mathematik* 121 (2023), 257–265, DOI `10.1007/s00013-023-01904-8`)

None of the minor statement discrepancies noted below affect the paper's main result (Theorem 1.1 / Theorem 4.5), which holds unconditionally.

---

### 1. Omitted Scale Quantifier $t > 0$ in Lemma 2.1

- **Source location**: `main.tex`, lines 174–176 (`arXiv:2602.03568v1`), Lemma 2.1, citing Schoenberg (1938) and Brown–Ozawa (2008, Theorem D.11).
- **Statement in source**:
  > "$k : G \times G \to \mathbb{C}$ is conditionally negative definite if and only if $e^{-k} : G \times G \to \mathbb{C}$ is positive definite."
- **Mathematical note**: In Schoenberg's theorem (Brown–Ozawa, Theorem D.11), a Hermitian kernel $k$ is conditionally negative definite if and only if $e^{-t k}$ is positive definite **for every $t > 0$** (the paper itself applies the forward implication to $\phi / n$ for $n \ge 1$ on line 186). While the forward implication at $t = 1$ holds unconditionally, positive definiteness of $e^{-k}$ at the single scale $t = 1$ does not imply conditional negative definiteness of $k$, even for a left-invariant, real-valued, symmetric, zero-diagonal kernel on the finitely generated infinite group $\mathbb{Z}$: defining $\phi : \mathbb{Z} \to \mathbb{R}$ via residue classes modulo $4$ by $\phi(0) = 0$, $\phi(\pm 1) = 1$, and $\phi(2) = 3 \pmod 4$, the kernel $k(g, h) = \phi(g - h)$ satisfies
  $$\sum_{i, j \in \mathbb{Z}/4\mathbb{Z}} \overline{z_i}\, e^{-\phi(i - j)} z_j = (1 - 2e^{-1} - e^{-3})\sum_{i} |z_i|^2 + e^{-1}\sum_{i} |z_i + z_{i+1}|^2 + e^{-3}\bigl(|z_0 + z_2|^2 + |z_1 + z_3|^2\bigr) \ge 0,$$
  so $e^{-k}$ is positive definite on $\mathbb{Z}$, whereas for $x = (0, 1, 2, 3)$ and $c = (1, -1, 1, -1)$ ($\sum_i c_i = 0$) one has $\sum_{i, j = 0}^3 c_i c_j k(x_i, x_j) = 4 > 0$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2602_03568/Background.lean`):
  - Single-scale forward implication: `Papers.arxiv_2602_03568.posSemidef_cexp_neg_of_isComplexConditionallyNegDef`
  - Full Schoenberg equivalence over all $t > 0$: `Papers.arxiv_2602_03568.schoenberg_complex_kernel_iff`
  - Counterexample on `Multiplicative ℤ`: `Papers.arxiv_2602_03568.schoenberg_single_scale_converse_counterexample`

---

### 2. Unaugmented Hilbert Map in the Concluding Sentence of Section 4.1

- **Source location**: `main.tex`, line 313 (`arXiv:2602.03568v1`), Section 4.1 (*Haagerup property for free product*).
- **Statement in source**: After constructing the Bass–Serre Hilbert direct sum $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$ and map $R : A * B \to \mathcal{H}$ in Equation (4) with $\tilde{\phi}(h^{-1} g) = \|R(g) - R(h)\|^2$, and defining $\phi(g) := l_r(g) + \tilde{\phi}(g)$, line 313 concludes:
  > "Therefore $(G, \phi, \mathcal{H}, R)$ is a Haagerup tuple."
- **Mathematical note**: By the paper's definition on line 191, a Haagerup tuple $(G, \phi, \mathcal{H}, R)$ requires Equation (1): $\phi(h^{-1} g) = \|R(g) - R(h)\|^2$ for all $g, h \in G$. For the map $R$ of Equation (4), one has $\|R(g) - R(h)\|^2 = \tilde{\phi}(h^{-1} g) = \phi(h^{-1} g) - l_r(h^{-1} g)$, which differs from $\phi(h^{-1} g)$ by $l_r(h^{-1} g) \ge 1$ whenever $g \ne h$ (for example, on $\mathbb{Z} * \mathbb{Z}$ with $\mathcal{H}_A = \mathcal{H}_B = \mathbb{R}$ and $R_A(n) = R_B(n) = n$, at $g = \iota_A(1)$ one has $\phi(g) = 2$ while $\|R(g) - R(1)\|^2 = 1$). Taking the $\ell^2$ orthogonal direct sum of $(\mathcal{H}, R)$ with a Hilbert realization of $l_r$ yields a genuine Haagerup realization of $\phi = l_r + \tilde{\phi}$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2602_03568/FreeProduct.lean`):
  - Disproof for the unaugmented pair on `(Multiplicative ℤ) ∗ (Multiplicative ℤ)`: `Papers.arxiv_2602_03568.freeProd_unaugmented_not_isHaagerupRealization_int`
  - Proper symmetric conditional negative definiteness of $\phi$: `Papers.arxiv_2602_03568.isProperSymmetricCND_freeProdPhi`
  - Orthogonal-sum Hilbert realization of $\phi$: `Papers.arxiv_2602_03568.isHaagerupRealization_freeProdPhi_augmented`

---

### 3. Identity-Element Boundary Value in Remark 4.3

- **Source location**: `main.tex`, lines 354–357 (`arXiv:2602.03568v1`), Remark 4.3.
- **Statement in source**:
  > "For any $v \in V(\Gamma)$ one has, $\phi_\Gamma|_{G_v} \equiv 1 + \phi_v$."
- **Mathematical note**: For every non-identity vertex element $g \in G_v \setminus \{e_v\}$, its canonical image in $G(\Gamma)$ has reduced syllable length $l_r(g) = 1$ and $\tilde{\phi}(g) = \phi_v(g)$, so $\phi_\Gamma(g) = 1 + \phi_v(g)$. At the identity element $e_v \in G_v$, however, $l_r(e_v) = 0$ and $\phi_v(e_v) = \|R_v(e_v) - R_v(e_v)\|^2 = 0$, giving $\phi_\Gamma(e_v) = 0 \ne 1 = 1 + \phi_v(e_v)$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2602_03568/MainTheorem.lean`):
  - Exact formula on all of $G_v$: `Papers.arxiv_2602_03568.phiGamma_of`
  - Identity on $G_v \setminus \{1\}$: `Papers.arxiv_2602_03568.phiGamma_of_ne_one`
  - Counterexample at $1 \in G_v$ on `Multiplicative ℤ`: `Papers.arxiv_2602_03568.phiGamma_restriction_counterexample_at_one`

## Source & Attribution

- **Title**: *Stability of Haagerup property under graph product*
- **Author(s)**: Shubhabrata Das, Partha Sarathi Ghosh
- **Copyright**: Copyright © 2026 Shubhabrata Das, Partha Sarathi Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03568 (`arXiv:2602.03568`); DOI: https://doi.org/10.1007/s00013-023-01904-8; Archiv der Mathematik 121 2023 257 - 265
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of `arXiv:2602.03568v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no `sorry`s, no `megatheorem` axioms, and no conditional conjecture hypotheses.

Every definition, remark, lemma, equation, and theorem in Sections 1–4 of the paper is formalized on canonical group-theoretic and functional-analytic carriers:
- Discrete groups with the Haagerup property (`TauCeti.HasHaagerupProperty`), positive-definite kernels (`Matrix.PosSemidef`), GNS unitary representations, conditionally negative-definite kernels (`TauCeti.IsConditionallyNegDef` and `HaagerupProperty.IsComplexConditionallyNegDef`), Schoenberg's exponential criterion, and Kolmogorov–Delorme–Guichardet squared-distance realizations in complete real Hilbert spaces.
- Graph products `Γ.GraphProduct G` of arbitrary vertex groups `G : V → Type*` over simple graphs `Γ : SimpleGraph V`, defined as quotients of the free product `Monoid.CoprodI G` by edge commutators, together with Green's reduced-word normal form, parabolic star subgroups $G(\mathrm{st}(v))$, Reckwerdt's wallspace metric identity $d_{\mathcal{W}}(g, h) = 2\,d_r(g, h)$, and the star-coset $\ell^2$ Hilbert direct sum $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$.
- While the paper assumes finitely generated vertex groups so that the Haagerup property is witnessed by a single proper conditionally negative-definite function (`Papers.arxiv_2602_03568.hasProperSymmetricCND`), combining the countable/finitely generated proof with finitely generated subgroup reduction and zero-extension of positive-definite functions yields the main stability theorem (`Papers.arxiv_2602_03568.hasHaagerupProperty`) for **arbitrary** discrete vertex groups over any finite simple graph `Γ`.

## Module Structure and Section Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| §2 (Haagerup Property) | `Papers/arxiv_2602_03568/Background.lean` | Left-invariant kernels $k_\phi(g, h) = \phi(h^{-1} g)$, positive-definite functions and unitary GNS characterization, conditionally negative-definite functions and Hilbert realizations (Eq. 1), Schoenberg's criterion (Lemma 2.1), sequential vs. proper conditionally negative-definite Haagerup characterizations (Definitions 2.2 and 2.3), and word-length equivalences on finitely generated groups. |
| §3 (Graph Product) & §4 prelims | `Papers/arxiv_2602_03568/GraphProductWords.lean` | Star parabolic subgroups $G(\mathrm{st}(v))$, raw vertex words and elementary shuffle/identity-drop/merge steps (Remark 3.2), minimal raw words vs. Green's reduced syllable words, reduced length $l_r$ (Eq. 2) and closed-star separation (Remark 3.3), star-coset coordinates `cosetSyllable`, Reckwerdt's genuine-partition wallspace, Eq. (3) ($d_{\mathcal{W}}(g, h) = 2\,d_r(g, h)$), and conditional negative definiteness of $d_r$ and $l_r$. |
| §4.1 (Free products) | `Papers/arxiv_2602_03568/FreeProduct.lean` | Bass–Serre coset index set $T = (G/A) \sqcup (G/B)$ for `A ∗ B`, Hilbert direct sum $\mathcal{H} = \bigoplus_{t \in T} \mathcal{H}_t$, normal-form map $R : A * B \to \mathcal{H}$ (Eq. 4), left-invariance of $\|R(g) - R(h)\|^2$ (Lemma 4.1), proper conditionally negative-definite sum $\phi = l_r + \tilde{\phi}$ and its orthogonal Hilbert realization, and `Papers.arxiv_2602_03568.freeProd_hasHaagerupProperty`. |
| §1 & §4.2 (Main result) | `Papers/arxiv_2602_03568/MainTheorem.lean` | Star-coset Hilbert direct sum `GraphProdHilbertSpace`, shuffle-invariant map `graphProdHilbertMap`, left-invariance of `graphProdKernel` (Lemma 4.2), Bożejko-type syllable splitting $\tilde{\phi}(g) = \sum_{i=1}^m \phi_{v_i}(g_i)$ (Eq. 5), combined function $\phi_\Gamma = l_r + \tilde{\phi}$ and vertex restriction (Remark 4.3), cofinite and word-length properness of $\phi_\Gamma$ (Lemma 4.4), Theorem 1.1 / Theorem 4.5 (`Papers.arxiv_2602_03568.hasProperSymmetricCND` and `Papers.arxiv_2602_03568.hasHaagerupProperty`), and a concrete non-abelian four-cycle witness (`Papers.arxiv_2602_03568.hasHaagerupProperty_cycleFourGraphProduct`). |

## Formalization Context

Three minor boundary/statement notes encountered during formalization (the omitted scale quantifier $t > 0$ in the converse of Lemma 2.1, the orthogonal $l_r$-summand needed to realize $\phi = l_r + \tilde{\phi}$ on line 313, and the identity-element value $\phi_\Gamma(1) = 0$ in Remark 4.3) are documented with compiling `Multiplicative ℤ` examples and amended theorems in `## Formalization Notes`.
