# Formalization of Zhu and Richard (`arXiv:2610.10967`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qingying Zhu and Serge Richard, *"Elementary cellular automata: spectral
properties of Koopman operator for finite periodic realizations"* (`arXiv:2610.10967`,
submitted October 7, 2026), compiled source `ECA.tex`.

## Formalization Notes

Formalization notes for Qingying Zhu and Serge Richard, *"Elementary cellular automata: spectral
properties of Koopman operator for finite periodic realizations"* (`arXiv:2610.10967`,
`ECA.tex`).

1. **Category $\mathrm{I}_{1/2}$ multiplicity of eigenvalue $1$ for Rule 160 and odd $n$ (`ECA.tex:679`)**
   - *Source statement*: Section 3 (`ECA.tex:679`) characterizes family $\mathrm{I}_{1/2}$ (Rules
     $32$ and $160$) as having Koopman spectrum excluding $0$ composed only of $1$ of multiplicity
     $1$ for $n$ odd, and of $\{-1, 1\}$ of multiplicity at most $3$ for $n$ even.
   - *Discrepancy and repair*: For Rule $32$ and odd $n \ge 4$, the spectrum excluding $0$ is indeed
     $\{1\}$ with multiplicity $1$. However, for Rule $160$ ($R_{160}(l, c, r) = l \land r$), both
     uniform configurations $0\dots 0$ and $1\dots 1$ are fixed points for every $n \ge 4$. Hence for
     every odd $n \ge 4$, $\Gamma_{160_n} = \{1, 1\}$ (`cycleLengthSpectrum_rule160`), giving
     eigenvalue $1$ both algebraic and geometric multiplicity $2$ rather than $1$. (For even
     $n \ge 4$, $\Gamma_{160_n} = \{1, 1, 2\}$, giving $1$ multiplicity $3$ and $-1$ multiplicity
     $1$, matching "multiplicity at most $3$".)
   - *Verified Lean theorems* (in [`CategoryISpectra.lean`](Papers/arxiv_2610_10967/CategoryISpectra.lean)):
     - `Papers.arxiv_2610_10967.rule160_odd_rootMultiplicity_one_eq_two` (all odd $n \ge 4$:
       algebraic multiplicity `charpoly.rootMultiplicity 1 = 2` and geometric multiplicity
       `finrank (eigenspace 1) = 2`).
     - `Papers.arxiv_2610_10967.rule160_n5_erratum_witness` (concrete $n = 5$ witness showing
       `4 ≤ 5`, `Odd 5`, `rootMultiplicity 1 = 2 ≠ 1`, and `finrank (eigenspace 1) = 2 ≠ 1`).

2. **Membership of $0$ in the cycle length spectrum for prime $n$ (`ECA.tex:907`)**
   - *Source statement*: Section 4.1 (`ECA.tex:907`) states that for Category III when $n$ is a
     prime number and all cycle lengths divide $n$, the cycle length spectrum $\Gamma_{R_n}$
     contains only the numbers $0$, $1$, and $n$.
   - *Discrepancy and repair*: By Equation (1) (`ECA.tex:403`), $\Gamma_{R_n}$ is the
     multiset of lengths $m \in \mathbb{N}$ of periodic cycles $C_m$ (including fixed points $C_1$)
     across connected components, so every entry of $\Gamma_{R_n}$ satisfies $m \ge 1$ and
     $0 \notin \Gamma_{R_n}$ (`zero_notMem_cycleLengthSpectrum`). Zero can appear in the Koopman
     spectrum $\sigma(K_{R_n})$ (from Garden of Eden or transient states), not in $\Gamma_{R_n}$.
     Thus when $p$ is prime and every cycle length divides $p$, $\Gamma_{R_p}$ contains only $1$
     and $p$ (`prime_cycleLengthSpectrum_of_dvd`).
   - *Verified Lean theorems*:
     - `Papers.arxiv_2610_10967.zero_notMem_cycleLengthSpectrum` in
       [`TransitionNetwork.lean`](Papers/arxiv_2610_10967/TransitionNetwork.lean).
     - `Papers.arxiv_2610_10967.prime_cycleLengthSpectrum_of_dvd` and
       `Papers.arxiv_2610_10967.cycleLengthSpectrum_rule170_prime` in
       [`Classification.lean`](Papers/arxiv_2610_10967/Classification.lean).

3. **Notation note on Figure 3 vertex bitstrings (`ECA.tex:417-514`)**
   - In Figure 3 (ECA $74$, $n = 4$), the 4-bit node labels represent $(u_4, u_3, u_2, u_1)$ in
     right-to-left order rather than $(u_1, u_2, u_3, u_4)$ (for instance, `0010` denotes
     $u_2 = 1, u_1 = u_3 = u_4 = 0$, transitioning to `0001` where $u_1 = 1$). Both the natural
     site-order table (`eca74_n4_transitions`) and Figure 3's right-to-left bitstring labeling
     (`eca74_n4_fig3_lsb_transitions`) are verified in [`TransitionNetwork.lean`](Papers/arxiv_2610_10967/TransitionNetwork.lean).

## Source & Attribution

- **Title**: *Elementary cellular automata: spectral properties of Koopman operator for finite periodic realizations*
- **Author(s)**: Qingying Zhu, Serge Richard
- **Copyright**: Copyright © 2026 Qingying Zhu, Serge Richard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10967 (`arXiv:2610.10967v1`); arXiv math.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas in `Papers.arxiv_2610_10967` are proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
and zero `sorry`s.

- **Formalized mathematical content**: All definitions, constructions, propositions, examples,
  symmetry reductions, exact spectral characterizations, and analytical observations in Sections 2–4
  of `ECA.tex`:
  - **Section 2.1**: Binary alphabet `{0, 1}` (`Bool`), all 256 Wolfram rules, Figure 1 lookup
    table for ECA 74, mirror/complement symmetries and the 88 Li–Packard clusters, finite periodic
    realizations `R_n` (`n ≥ 4`), interior/boundary update formulas, and shift/mirror/complement
    equivariances.
  - **Section 2.2**: Directed state transition network (`GardenOfEden`, `Fixed`, `Cyclic`,
    `Transient`), cycle uniqueness per connected component, cycle length spectrum `Γ_{R_n}`,
    conjugacy invariance across all 88 clusters, and complete verification of Example 2.1 and
    Figure 3 (ECA 74, `n = 4`).
  - **Section 2.3**: Complex Hilbert space `ℋ_n = EuclideanSpace ℂ (State n)`, Koopman operator
    `K_{R_n}`, Kronecker delta orthonormal basis, matrix elements, exact characteristic polynomial
    factorization `X^{|V \ Per(T)|} ∏_{m ∈ Γ_T} (X^m - 1)`, Proposition 2.2, algebraic and
    geometric multiplicities (`0`, `1`, total `2^n`), unit-circle-or-zero spectrum inclusion, and
    Example 2.3 (`σ(K_{74_4})`).
  - **Section 3 & Section 4.1**: Polar angle uniqueness in `(0, 2π]` (Remark 3.1), maximal cycle
    length `C_max(n)`, 5-category / 13-row Table 1 partition of all 88 cluster representatives,
    exact Category I spectra and algebraic multiplicities (`0, 8, 32, 128, 136, 160`) for all
    `n ≥ 4`, canonical Category `II_1` (`204`), `II_2` (`51`), and `III_{1/2}` (`15`) spectral
    theorems, prime-size spectral uniformity (`n = p`), and exact multiplicities for Rule `170`
    (`p ≥ 5`).
  - **Section 4.2**: Equivalence between isometry/unitarity of `K_{R_n}`, bijectivity of `R_n`,
    absence of `0` from `σ(K_{R_n})`, vanishing zero eigenvalue ratio (Equation (4)), and
    absence of Garden of Eden/transient states, plus exact bijectivity/unitarity characterizations
    for Rules `204, 51, 170, 15` (all `n ≥ 4`), Rules `150, 105` (`↔ ¬ 3 ∣ n`), and Rules
    `154, 45` (`↔ Odd n`).
  - **Section 4.3**: Exact cycle length spectrum, characteristic polynomial, multiplicity, and
    spectrum identities linking Family `IV_3` (`18, 122, 126, 146`) for all `n ≥ 4`, balancedness of
    Family `IV_2` (`60, 90, 105, 150, 154`), and exact periodic-state counts `2^{n - 2^{v_2(n)}}`,
    non-unitarity, and zero eigenvalue ratios `1 - 2^{-2^{v_2(n)}}` for Rules `60` and `90` for
    all `n ≥ 4` (plus explicit verification on `n ∈ {13, ..., 24}`).
- **Heuristic plots & open empirical observations**: Numerical plots (`Figures/Rule*`,
  `Figures/Cmax`), external numerical cycle tables `[Zhu]`, heuristic cluster placement for Rules
  whose Table 1 assignment relies on finite-size observations for `n ∈ {13, ..., 24}` (defined
  explicitly in `classifyRule` / `table1Rows`), the empirical observation for even `n ∈ {13, ..., 27}`
  on Rules `154` and `45` (explicitly described in `ECA.tex:182-184` as future mathematical work),
  and the infinite `ℤ` extension discussed in the Epilogue are noted as outside deductive proof
  scope.
- **Discrepancies documented in `## Formalization Notes`**: Two minor statement discrepancies in
  `ECA.tex:679` (Rule `160` odd-`n` multiplicity of `1`) and `ECA.tex:907` (`0 ∉ Γ_{R_n}` at prime
  `n`) are proved with counterexamples and adjusted formulations.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2610.10967.lean`](Papers/arxiv_2610_10967/) | Root export module for `Papers.arxiv_2610_10967` |
| [`Basic.lean`](Papers/arxiv_2610_10967/Basic.lean) | Local rules, Wolfram encoding, 88 clusters, periodic `R_n`, equivariances (Sec. 2.1) |
| [`TransitionNetwork.lean`](Papers/arxiv_2610_10967/TransitionNetwork.lean) | Transition graph, vertex partition, `Γ_T`, cluster invariance, Ex. 2.1 / Fig. 3 (Sec. 2.2) |
| [`KoopmanOperator.lean`](Papers/arxiv_2610_10967/KoopmanOperator.lean) | `ℋ_n`, Koopman operator `K_T`, delta basis, `charpoly` factorization (Sec. 2.3) |
| [`KoopmanSpectrum.lean`](Papers/arxiv_2610_10967/KoopmanSpectrum.lean) | Prop. 2.2, multiplicities, Ex. 2.3, Remark 3.1, prime roots, unitarity iff (Sec. 2.3–4.2) |
| [`Classification.lean`](Papers/arxiv_2610_10967/Classification.lean) | `C_max(n)`, Table 1 (`88` clusters), Cat `I_1`/`I_2`, prime `n` & Rule `170` (Sec. 3, 4.1) |
| [`CategoryISpectra.lean`](Papers/arxiv_2610_10967/CategoryISpectra.lean) | Cat `I_{1/2}` (`32, 160`), Cat I bounds & mults, `ECA.tex:679` witness, Rules `204, 51, 15` |
| [`Unitarity.lean`](Papers/arxiv_2610_10967/Unitarity.lean) | Zero eigenvalue ratio and exact bijectivity/unitarity proofs (Sec. 4.2) |
| [`Balanced.lean`](Papers/arxiv_2610_10967/Balanced.lean) | Balanced Family `IV_2`, exact `60`/`90` zero eigenvalue ratios & `n = 13..24` (Sec. 4.3) |
| [`FamilyIV.lean`](Papers/arxiv_2610_10967/FamilyIV.lean) | All-`n ≥ 4` cycle spectrum and Koopman relations for Rules `18, 122, 126, 146` (Sec. 4.3) |

## Build & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2610_10967'
```
