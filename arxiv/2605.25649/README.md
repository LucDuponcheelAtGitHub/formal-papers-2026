# Formalization of `arXiv:2605.25649`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Paweł Nurowski, *"What if we decompose a simple tone? The Chinese remainder theorem and structured Levi graphs in music"* (`arXiv:2605.25649v1`, 2026-05-26), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Every item below cites the exact compiled location in `what_if.tex` (`arXiv:2605.25649v1`, dated `2026-05-26`), states the discrepancy, points to a compiling Lean counterexample on canonical carriers satisfying all standing hypotheses of the paper, and references the sharp amended statement proved under standard Lean axioms.

---

### 1. 4-Regularity of the 10-TET 2-Intersection Levi Graph (`Definition 1` / `Definition 3` vs. `Section 1` & `Section 4.2`)

- **Source location**: `what_if.tex` lines 271–273 (Section 3.1, Definition 1), lines 301–308 (Section 3.2, Definition 3, eq. (4)), and line 101 (Section 1).
- **Note**: Definition 1 states that the bipartite graph $\mathcal{G}(t,s)$ with edge condition $|\mu(P) \cap \mu(L)| = 2$ generates "a 3-regular bipartite network", and Section 1 specifies the three Tonnetz neighbors $m_r, m_{r+t}, m_{r-s}$ of $M_r$. In $\mathbb{Z}_{10}$, however, all four non-degenerate quartet systems $(6,5), (8,5), (2,5), (4,5)$ satisfy $s = 5$, so $2s \equiv 0 \pmod{10}$ and hence $r - s \equiv r + s \pmod{10}$. Consequently, for every $r \in \mathbb{Z}_{10}$,
  $$M_r = \{r, r+t, r+q\}, \qquad m_{r+q} = \{r+q, r+q+s, r+2q\} = \{r+q, r+t, r+2q\}$$
  also shares the two pitch classes $\{r+t, r+q\}$ with $M_r$ (since $q = t+s$ gives $q + s \equiv t + 2s \equiv t \pmod{10}$, and $M_r \neq m_{r+q}$ is distinct from $m_r, m_{r+t}, m_{r-s}$). Therefore the 2-intersection graph `S.leviGraph` is **4-regular** ($40$ edges), not 3-regular, and differs strictly from the 3-regular Tonnetz progression graph `S.tonnetzGraph` ($30$ edges) tabulated and plotted throughout Section 4.2.
- **Lean counterexample**: `Papers.arxiv_2605_25649.tenTET_leviGraph_four_regular` in [`TenTET.lean`](Papers/arxiv_2605_25649/TenTET.lean) proves for every `S ∈ quartet10` that `S.leviGraph.IsRegularOfDegree 4`, `¬ S.leviGraph.IsRegularOfDegree 3`, and `S.leviGraph ≠ S.tonnetzGraph`.
- **Formalized statement**: `Papers.arxiv_2605_25649.tenTET_tonnetzGraph_three_regular` in [`TenTET.lean`](Papers/arxiv_2605_25649/TenTET.lean) establishes 3-regularity for the Tonnetz graph `S.tonnetzGraph` (`M_r ↔ m_r, m_{r+t}, m_{r-s}`) across all systems in `quartet10`, matching all Section 4.2 tables and figures.

---

### 2. Orientation-Preserving Maps Between `(9,8)` and `{ (4,3), (8,3), (9,4) }` (`Theorem 2`, item 2)

- **Source location**: `what_if.tex` lines 332–338 (Section 3.3, Theorem 2, item 2) and lines 914–917 (Section 4.1.2, eq. (6)).
- **Note**: Under Definition 4 (`what_if.tex` lines 312–321), a note-induced isomorphism is defined on unordered 3-element subsets (`Finset (ZMod 12)`) rather than ordered triples $(r, r+t, r+q)$, and `AreAffineEquivalent` allows arbitrary affine maps $f(x) = ax + b$ ($a \in \mathbb{Z}_{12}^\times$). Theorem 2 item 2 asserts that *any* affine note bijection connecting `{(4,3), (8,3), (9,4)}` to `(9,8)` necessarily reverses chord polarities (Major maps to Minor). Yet as Section 4.1.2 eq. (6) itself observes, $M_k^{(9,8)} = M_{k+5}^{(4,3)}$ and $m_k^{(9,8)} = m_{k+5}^{(4,3)}$ as unordered sets! Because $5 + 7 \equiv 0 \pmod{12}$, the identity pitch-class map $f(x) = x$ sends $M_k^{(4,3)}$ to $M_{k+7}^{(9,8)}$ and $m_k^{(4,3)}$ to $m_{k+7}^{(9,8)}$, giving an orientation-**preserving** note-induced isomorphism `sys43 → sys98` (similarly $f(x) = 5x$ maps `sys83 → sys98` and `sys94 → sys98` orientation-preservingly, while $f(x) = 11x + 7$ gives an orientation-reversing self-isomorphism of `sys43`).
- **Lean counterexample**: `Papers.arxiv_2605_25649.theorem2_item2_polarityPreserving_counterexample` and `Papers.arxiv_2605_25649.theorem2_polarityReversing_self_43` in [`TwelveTET.lean`](Papers/arxiv_2605_25649/TwelveTET.lean) construct explicit valid `AreAffinePreservingEquivalent` witnesses from `sys43`, `sys83`, and `sys94` into `sys98`, plus an `AreAffineReversingEquivalent sys43 sys43` witness.
- **Formalized statement**: `Papers.arxiv_2605_25649.theorem2_part1_43_to_83`, `theorem2_part2_43_to_94`, `theorem2_part3_43_to_98`, and `theorem2_part4_83_to_98` formalize the four explicit maps $5x, 5x+1, 11x, 7x$ constructed in the proof of Theorem 2, and `every_iso_quartet12_is_note_induced` proves that every abstract Levi-graph isomorphism among `{sys43, sys83, sys94, sys98}` is note-induced (while reversing self-isomorphisms such as `theorem2_polarityReversing_self_43` combine with preserving maps to give reversing and preserving witnesses between every pair).

---

### 3. Orientation-Reversing Note-Induced Isomorphisms in 10-TET (`Theorem 3`)

- **Source location**: `what_if.tex` lines 388–390 (Section 3.4, Theorem 3) and lines 392–403 (proof of Theorem 3).
- **Note**: Theorem 3 states that in $\mathbb{Z}_{10}$, "*every single note-induced isomorphism generating these systems is strictly orientation-preserving*." While the four pure linear maps $f(x) = ax$ with $b = 0$ and vertex action $M_k \mapsto M_{ak}$ indeed preserve polarity, Definition 4 defines note-induced isomorphisms via unordered 3-element subsets and arbitrary affine maps $f(x) \equiv ax + b \pmod{10}$. In $\mathbb{Z}_{10}$, $M_k^{(6,5)} = \{k, k+6, k+1\} = \{k+1, (k+1)+5, (k+1)+9\} = m_{k+1}^{(4,5)}$ and $m_k^{(6,5)} = M_{k+1}^{(4,5)}$. Thus $f(x) = x$ induces an orientation-**reversing** isomorphism `sys65 → sys45`, $f(x) = 3x$ and $f(x) = 7x$ induce orientation-reversing isomorphisms `sys65 → sys25` and `sys65 → sys85`, and $f(x) = 9x + 1$ induces an orientation-reversing self-isomorphism `sys65 → sys65`.
- **Lean counterexample**: `Papers.arxiv_2605_25649.theorem3_polarityReversing_counterexample` and `Papers.arxiv_2605_25649.theorem3_self_polarityReversing_counterexample` in [`TenTET.lean`](Papers/arxiv_2605_25649/TenTET.lean).
- **Formalized statement**: `Papers.arxiv_2605_25649.theorem3_linear_preserving` in [`TenTET.lean`](Papers/arxiv_2605_25649/TenTET.lean) proves the sharp positive statement established by the paper's proof: for every unit $a \in (\mathbb{Z}/10\mathbb{Z})^\times$, the linear map $f(x) = ax$ with root-preserving vertex action $M_k \mapsto M_{ak}, m_k \mapsto m_{ak}$ is strictly orientation-preserving across `quartet10`.

---

### 4. Non-CRT Orbits of Non-Degenerate Harmonic Systems (`Theorem 4`, paragraph 2)

- **Source location**: `what_if.tex` lines 413–417 (Section 3.5, Theorem 4, second paragraph).
- **Note**: The first paragraph of Theorem 4 accurately states that across $n \in \{10, 12\}$, two valid non-degenerate harmonic systems have isomorphic Levi graphs if and only if they are affine note-equivalent (`orbit_iff_leviGraphIso_12`, `orbit_iff_leviGraphIso_10`). However, the second paragraph states that "*this universal orbit always intrinsically contains the foundational canonical system constructed purely from the primitive basis vectors $(1,0)$ and $(0,1)$ of the Chinese Remainder Theorem grid (namely, $(9,4)$ for 12-TET and $(6,5)$ for 10-TET)*."
  - In $\mathbb{Z}_{12}$, exhaustive search yields $32$ valid, non-degenerate harmonic systems partitioning into **4** distinct isomorphism/affine-equivalence orbits of size $8$: only the orbit of $(4,3)$ contains $(9,4)$, while the orbits represented by $(1,4)$, $(2,3)$, and $(1,6)$ are valid and non-degenerate yet pairwise non-isomorphic to $(9,4)$ (indeed $(1,6)$ has a 4-regular `leviGraph`, and $(4,3), (1,4), (2,3)$ are separated by closed-walk counts of lengths $4, 5, 6$).
  - In $\mathbb{Z}_{10}$, exhaustive search yields $24$ valid, non-degenerate harmonic systems partitioning into **2** orbits: the $8$-system orbit of $(6,5)$ (with 4-regular `leviGraph`) and a $16$-system orbit represented by $(1,2)$ (with 3-regular `leviGraph`).
- **Lean counterexample**: `Papers.arxiv_2605_25649.theorem4_extra_orbits_12` and `Papers.arxiv_2605_25649.theorem4_extra_orbits_10` in [`OrbitClassification.lean`](Papers/arxiv_2605_25649/OrbitClassification.lean).
- **Formalized statement**: `Papers.arxiv_2605_25649.theorem4_sharp_anchor_orbit` in [`OrbitClassification.lean`](Papers/arxiv_2605_25649/OrbitClassification.lean) characterizes the exact anchor orbits: in $\mathbb{Z}_{12}$, `S` has Levi graph isomorphic to `sys43` iff `AreAffineEquivalent S sys94`, and in $\mathbb{Z}_{10}$, `S` has Levi graph isomorphic to `sys65` iff `AreAffineEquivalent S sys65`.

## Source & Attribution

- **Title**: *What if we decompose a simple tone? The Chinese remainder theorem and structured Levi graphs in music*
- **Author(s)**: Paweł Nurowski
- **Copyright**: Copyright © 2026 Paweł Nurowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25649v1 (`arXiv:2605.25649v1`, version `2026-05-26`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, chord/progression tables, graph cycle verifications, orbit classifications, and formalization notes counterexamples from Sections 1–4.2 of `what_if.tex` (`arXiv:2605.25649`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). External Pianoteq 9 PRO `.wav` audio renderings linked in Sections 4.1.5 and 4.2.5 are acoustic audio artifacts outside formal mathematics.

Four statement discrepancies in Section 3 of `arXiv:2605.25649`—together with compiling Lean counterexamples on canonical carriers and sharp amended formulations—are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Decomposing the Tone: Chinese Remainder Theorem): Theorem 1, eqs. (1)–(3), Figures 1–2 | [`CRT.lean`](Papers/arxiv_2605_25649/CRT.lean) | `chineseRemainderPi`, `existsUnique_crt_basis`, `crt12`, `crt12_table`, `crt10`, `crt10_table` |
| Sections 1 & 3.1–3.2 (Introduction & Structured Networks): Definitions 1–4 | [`HarmonicSystem.lean`](Papers/arxiv_2605_25649/HarmonicSystem.lean) | `HarmonicSystem`, `HarmonicSystem.IsValid`, `HarmonicSystem.IsNondegenerate`, `HarmonicSystem.leviGraph`, `HarmonicSystem.leviGraphEquivConfiguration`, `HarmonicSystem.tonnetzGraph`, `NoteAffineMap`, `AreAffineEquivalent` |
| Sections 3.3 & 4.1 (12-TET Landscape & Musician's Guide): Theorem 2, Conclusion 1, Remark 1, Conclusions 3–4, eqs. (6)–(7), Figures 3–6 | [`TwelveTET.lean`](Papers/arxiv_2605_25649/TwelveTET.lean) | `sys43`, `sys83`, `sys94`, `sys98`, `sys43_leviGraph_eq_tonnetzGraph`, `theorem2_part1_43_to_83`, `theorem2_part2_43_to_94`, `theorem2_part3_43_to_98`, `theorem2_part4_83_to_98`, `eq_aut_sys43_note_induced`, `every_iso_quartet12_is_note_induced`, `sec4_chord_set_identities`, `quartet12_tonnetz_tables`, `quartet12_hamiltonian_cycles`, `theorem2_item2_polarityPreserving_counterexample`, `theorem2_polarityReversing_self_43` |
| Sections 3.4 & 4.2 (10-TET Landscape & Decaphonic Universe): Theorem 3, Conclusions 2 & 5, eq. (8), Figures 7–11 | [`TenTET.lean`](Papers/arxiv_2605_25649/TenTET.lean) | `sys65`, `sys85`, `sys25`, `sys45`, `tenTET_leviGraph_four_regular`, `tenTET_tonnetzGraph_three_regular`, `theorem3_linear_preserving`, `theorem3_polarityReversing_counterexample`, `theorem3_self_polarityReversing_counterexample`, `quartet10_tonnetz_tables`, `quartet10_hamiltonian_cycles`, `decaphonicMiniature_cycle` |
| Section 3.5 (Universal Orbit Theorem): Theorem 4 | [`OrbitClassification.lean`](Papers/arxiv_2605_25649/OrbitClassification.lean) | `validSystems12`, `validSystems10`, `valid_nondegenerate_12_exhaust`, `valid_nondegenerate_10_exhaust`, `orbit_iff_leviGraphIso_12`, `orbit_iff_tonnetzGraphIso_12`, `orbit_iff_leviGraphIso_10`, `orbit_iff_tonnetzGraphIso_10`, `theorem4_extra_orbits_12`, `theorem4_extra_orbits_10`, `theorem4_sharp_anchor_orbit` |

## Orbit Summary

- **12-TET ($\mathbb{Z}_{12}$)**: Exhaustive search across all $12^2 = 144$ pairs $(t, s)$ identifies $32$ valid, non-degenerate harmonic systems (`validSystems12`). Under both `leviGraph` isomorphism and `AreAffineEquivalent`, they partition into **4 orbits** of size $8$ represented by `sys43`, `sys14_12`, `sys23_12`, and `sys16_12` (the last having a $4$-regular `leviGraph` and $3$-regular `tonnetzGraph`).
- **10-TET ($\mathbb{Z}_{10}$)**: Exhaustive search across all $10^2 = 100$ pairs $(t, s)$ identifies $24$ valid, non-degenerate harmonic systems (`validSystems10`). Under both `leviGraph` isomorphism and `AreAffineEquivalent`, they partition into **2 orbits**: the $8$-system orbit of `sys65` (with $4$-regular `leviGraph` and $3$-regular `tonnetzGraph`, containing the $s = 5$ quartet `quartet10` and its $(t,s) \leftrightarrow (s,t)$ polarity-dual $t = 5$ quartet) and the $16$-system orbit of `sys12_10` (both graphs $3$-regular).
