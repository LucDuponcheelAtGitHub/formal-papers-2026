# Quasi-Derivations of the (Extended) Schrödinger–Witt Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ivan Kaygorodov, Abror Khudoyberdiyev, and Zarina Shermatova**,
*"Quasi-derivations of the (extended) Schrödinger–Witt algebras"* (`arXiv:2610.23382`).

## Source & Attribution

- **Title**: *Quasi-derivations of the (extended) Schrödinger–Witt algebras*
- **Author(s)**: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.23382 (`arXiv:2610.23382v1`); arXiv `math.RA` (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and mathematical remark in the compiled
preprint `arXiv:2610.23382` is formalized and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero
open-conjecture hypotheses. In particular, the cited external classifications of the derivations
of $\mathfrak{sv}(\varepsilon)$ (Roger–Unterberger), the $\frac{1}{2}$-derivations and transposed
Poisson structures of $\mathfrak{sv}(\varepsilon)$ (Yuan–Hua), and the Lie biderivations of
$\mathfrak{sv}(\varepsilon)$ (Li–Tang) are proved from first principles in Lean with standard
axioms. All paper-specific declarations reside inside `namespace Papers.arxiv_2610_23382`.

## Mathematical Overview

For $\varepsilon \in \{0, \frac{1}{2}\}$, the **Schrödinger–Witt Lie algebra**
$\mathfrak{sv}(\varepsilon)$ over $\mathbb{C}$ (called the *original* algebra at
$\varepsilon = \frac{1}{2}$ and the *twisted* algebra at $\varepsilon = 0$) has canonical basis
$\{L_m, Y_n, M_m \mid m \in \mathbb{Z},\, n \in \varepsilon + \mathbb{Z}\}$ and brackets

$$
[L_m, L_n] = (m - n) L_{m+n}, \qquad [L_m, Y_n] = \Big(\frac{m}{2} - n\Big) Y_{m+n}, \qquad
[L_m, M_n] = -n M_{m+n}, \qquad [Y_m, Y_n] = (m - n) M_{m+n}.
$$

The **extended Schrödinger–Witt Lie algebra** $\mathfrak{esv}(\varepsilon)$ adjoins the abelian
family $\{N_m \mid m \in \mathbb{Z}\}$ with $[L_m, N_n] = -n N_{m+n}$, $[N_m, Y_n] = Y_{m+n}$, and
$[N_m, M_n] = 2 M_{m+n}$. Both families carry a $\frac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$ Lie
algebra grading and are perfect, with $Z(\mathfrak{sv}(\varepsilon)) = \langle M_0 \rangle$ and
$Z(\mathfrak{esv}(\varepsilon)) = 0$.

1. **Quasi-derivations and $\delta$-structures on $\mathfrak{sv}(\varepsilon)$**:
   Every quasi-derivation $D \in \mathrm{Q}\mathfrak{Der}(\mathfrak{sv}(\varepsilon))$ decomposes
   uniquely as
   $$
   D = d + \lambda\,\mathrm{Id} + \sum_{t \neq 0} \alpha_t \Omega_t
     + \sum_{t \neq 0} \beta_t \Psi_t + \sum_{s \in \varepsilon + \mathbb{Z}} \gamma_s \Theta_s
     + \zeta,
   $$
   where $d \in \mathfrak{Der}(\mathfrak{sv}(\varepsilon)) = \mathrm{Inn}(\mathfrak{sv}(\varepsilon)) \oplus \langle D_1 \rangle \oplus \langle D_2 \rangle \oplus \langle D_3 \rangle$,
   $\lambda \in \mathbb{C}$, $\alpha, \beta, \gamma$ are finitely supported, $\zeta$ takes values in
   $Z(\mathfrak{sv}(\varepsilon)) = \langle M_0 \rangle$, and $\Omega_t, \Psi_t, \Theta_s$ are three
   families of non-derivation quasi-derivations. Consequently,
   $\mathrm{Q}\mathfrak{Der}(\mathfrak{sv}(\varepsilon)) = \mathfrak{Der}(\mathfrak{sv}(\varepsilon)) \oplus \Delta_{1/2}(\mathfrak{sv}(\varepsilon)) \oplus \mathcal{Q}(\mathfrak{sv}(\varepsilon)) \oplus \mathrm{Hom}(\mathfrak{sv}(\varepsilon), Z(\mathfrak{sv}(\varepsilon)))$,
   $\Delta_\delta(\mathfrak{sv}(\varepsilon)) = 0$ for $\delta \notin \{\frac{1}{2}, 1\}$,
   $\Delta_{1/2}(\mathfrak{sv}(\varepsilon)) = \langle \mathrm{Id} \rangle$, every
   $\delta$-biderivation for $\delta \neq 1$ vanishes, every $1$-biderivation has the form
   $\lambda [-,-] + \chi_\mu$, and transposed $\delta$-Poisson structures vanish for $\delta \neq 1$
   while coinciding with the central multiplications $\chi_\mu$ at $\delta = 1$.

2. **Rigidity of $\mathfrak{esv}(\varepsilon)$**:
   Every quasi-derivation $D \in \mathrm{Q}\mathfrak{Der}(\mathfrak{esv}(\varepsilon))$ has the
   unique form $D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$ with associated map
   $D' = \mathrm{ad}_x + 2\lambda\,\mathrm{Id}$, giving
   $\mathrm{Q}\mathfrak{Der}(\mathfrak{esv}(\varepsilon)) = \mathrm{Inn}(\mathfrak{esv}(\varepsilon)) \oplus \langle \mathrm{Id} \rangle$.
   Consequently, all derivations of $\mathfrak{esv}(\varepsilon)$ are inner, $\Delta_\delta(\mathfrak{esv}(\varepsilon))$
   equals $\mathrm{Inn}(\mathfrak{esv}(\varepsilon))$ at $\delta = 1$, $\langle \mathrm{Id} \rangle$
   at $\delta = \frac{1}{2}$, and $0$ otherwise, its Lie quasicentroid is $\langle \mathrm{Id} \rangle$,
   every $\delta$-biderivation vanishes for $\delta \neq 1$ while $1$-biderivations are scalar
   multiples of the Lie bracket, and all transposed $\delta$-Poisson structures (under both
   standard normalizations) are trivial for all $\delta \in \mathbb{C}$.

## Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 1 & Subsection 2.1 | `Papers.arxiv_2610_23382.Preliminaries` | Quasi-derivations, central maps, $\delta$-(bi)derivations, transposed $\delta$-Poisson structures, unique associated map on perfect Lie algebras, graded projections, Lie quasicentroid, and the three Witt/half-weight/zero-weight functional equations |
| Sections 2 & 3 (definitions & centers) | `Papers.arxiv_2610_23382.Algebras` | Shift parameter $\varepsilon \in \{0, \frac{1}{2}\}$, coset $\varepsilon + \mathbb{Z}$, grading group $\frac{1}{2}\mathbb{Z} \times \mathbb{Z}_2$, Lie algebras $\mathfrak{sv}(\varepsilon)$ and $\mathfrak{esv}(\varepsilon)$, Lie subalgebra embedding, outer derivations $D_1, D_2, D_3$, perfectness, and center formulas |
| Subsection 2.2 (homogeneous classification) | `Papers.arxiv_2610_23382.SchrodingerWittHomogeneous` | Non-derivation quasi-derivation families $\Omega_t, \Psi_t, \Theta_s$ and associated maps $\Omega'_t, \Psi'_t, \Theta'_s$, plus classification of even and odd homogeneous quasi-derivations of $\mathfrak{sv}(\varepsilon)$ |
| Section 2 & Subsection 2.2 (main theorem) | `Papers.arxiv_2610_23382.SchrodingerWittQuasiDerivations` | Full classification and uniqueness of quasi-derivations of $\mathfrak{sv}(\varepsilon)$, explicit basis action and associated map formulas, and $\mathfrak{Der}(\mathfrak{sv}(\varepsilon)) = \mathrm{Inn}(\mathfrak{sv}(\varepsilon)) \oplus \langle D_1 \rangle \oplus \langle D_2 \rangle \oplus \langle D_3 \rangle$ |
| Subsections 2.2 & 2.3 ($\delta$-derivations & splitting) | `Papers.arxiv_2610_23382.SchrodingerWittCorollaries` | Four-summand direct-sum decomposition of $\mathrm{Q}\mathfrak{Der}(\mathfrak{sv}(\varepsilon))$, strict containment, and classification of $\Delta_\delta(\mathfrak{sv}(\varepsilon))$ for all $\delta \in \mathbb{C}$ |
| Subsection 2.3 (biderivations & Poisson) | `Papers.arxiv_2610_23382.SchrodingerWittBiderivations` | Central symmetric biderivations $\chi_\mu$, complete classification of $1$-biderivations and $\delta$-biderivations, transposed $\delta$-Poisson classification, and concrete non-vacuity witnesses |
| Subsection 3.1 | `Papers.arxiv_2610_23382.ExtendedQuasiDerivations` | Homogeneous even and odd quasi-derivations of $\mathfrak{esv}(\varepsilon)$, main rigidity theorem $D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$, uniqueness, and $\mathrm{Q}\mathfrak{Der}(\mathfrak{esv}(\varepsilon)) = \mathrm{Inn}(\mathfrak{esv}(\varepsilon)) \oplus \langle \mathrm{Id} \rangle$ |
| Subsection 3.2 | `Papers.arxiv_2610_23382.ExtendedCorollaries` | Inner derivation completeness, $\Delta_\delta(\mathfrak{esv}(\varepsilon))$, Lie quasicentroid rigidity, $\delta$-biderivations, transposed $\delta$-Poisson rigidity (both normalizations), and concrete non-vacuity witnesses |
| Umbrella | `Papers.arxiv_2610_23382` | Public re-export of all modules for `arXiv:2610.23382` |
