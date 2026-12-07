# Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sandipan Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia, *Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$* (`arXiv:2603.03794v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Sandipan Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia, *Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$* (`arXiv:2603.03794v1`, `aruati3.tex`), together with machine-checked counterexamples and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Single-Sequence vs. $\varepsilon$-$\delta(x)$ Equi-Baire One Definitions (Definitions 2.4 & 2.5, Lemma 2.6, Lemmas 3.3, 3.8, 3.9, Theorem 1.2)

- **Source location**: `aruati3.tex`, Definition 2.4 (lines 333–337), Definition 2.5 (lines 338–341), Lemma 2.6 (lines 345–348), Lemma 3.3 (lines 447–470), Lemma 3.8 (lines 655–687), Lemma 3.9 (lines 689–713), and Theorem 1.2 (lines 250–256 and Section 4.2, lines 806–842).
- **Note**: Definition 2.4 (`IsSingleSeqEquiBaireOne`) defines a family $\mathcal{F} = \{f_t : X \to Y : t \in I\}$ to be Equi-Baire one if a *single* sequence of continuous functions $g_n : X \to Y$ converges pointwise to *every* $f_i \in \mathcal{F}$ simultaneously, whereas Definition 2.5 (`IsEquiBaireOne`) states the point-dependent $\varepsilon$-$\delta(x)$ characterization of Alikhani-Koopaei [Ali20]. Whenever $Y$ is Hausdorff (in particular $Y = \widehat{\mathbb{C}}$), uniqueness of limits forces any family satisfying Definition 2.4 to have $f_i = f_j$ for all $i, j \in I$ (`IsSingleSeqEquiBaireOne.eq_of_t2Space` in `EquiBaireOne.lean`). Consequently:
  1. **Lemma 2.6 and Lemma 3.3**: Both fail under Definition 2.4 (`not_isSingleSeqEquiBaireOne_scaled_id` in `EquiBaireOne.lean`; `not_isSingleSeqEquiBaireOne_iterates` in `LoxodromicIterates.lean`) and hold under Definition 2.5 (`IsEquiBaireOne.of_tendstoUniformly` in `EquiBaireOne.lean`; `isEquiBaireOne_iterates_on_nhds` in `LoxodromicIterates.lean`).
  2. **Lemma 3.8**: The proof in lines 664–687 relies on Definition 2.4 and requires $U$ to be open in $\widehat{\mathbb{C}}$ (not merely in the subspace topology of $K$) so that $U$ contains a point $z_0 \neq p$ (`lemma_3_8_singleSeq` vs. subspace-open counterexample `exists_subspace_open_collapse_singleSeq` with $K = U = \{0\}$ in `OneParameterSubgroups.lean`). Under Definition 2.5 (`IsEquiBaireOne`), Lemma 3.8 does not hold: for the hyperbolic contraction $f_t(z) = e^{-t} z$ (`hyperbolicGen`), $f_n(z) \to 0$ on the nonempty open set $U = \mathbb{C} \subset \widehat{\mathbb{C}}$, yet $\{f_t\}_{t \ge 0}$ is `IsEquiBaireOne` on $\widehat{\mathbb{C}}$ and on every compact subset $K$ (`not_lemma_3_8_isEquiBaireOne` in `OneParameterSubgroups.lean`).
  3. **Lemma 3.9**: In lines 708–712, separability of $\mathcal{G}_K$ yields a sequence approximating each $f \in \mathcal{F}$ via a *subsequence*, not a single sequence converging simultaneously to all $f \in \mathcal{F}$. Under Definition 2.4, Lemma 3.9 fails even for the elliptic rotation subgroup $f_t(z) = e^{2it} z$ in $\mathrm{SU}(2)$ (`not_lemma_3_9_singleSeq`), while compactness of $G$ gives global equicontinuity on $\widehat{\mathbb{C}}$ (`lemma_3_9_equicontinuous`) and hence `IsEquiBaireOne` under Definition 2.5 (`lemma_3_9_isEquiBaireOne`).
  4. **Theorem 1.2**: Under Definition 2.4, sufficiency ($\Leftarrow$) fails (`not_thm_main2_singleSeq` via `ellipticGen`). Under Definition 2.5 (`IsEquiBaireOne`), necessity ($\Rightarrow$) fails (`not_thm_main2_isEquiBaireOne` via `hyperbolicGen`, which is `IsEquiBaireOne` on every compact $K \subset \widehat{\mathbb{C}}$ despite being hyperbolic and not relatively compact in $\mathrm{SL}(2,\mathbb{C})$). Replacing Equi-Baire one by equicontinuity (`Equicontinuous`) restores the full equivalence (`theorem_main2_equicontinuous` in `OneParameterSubgroups.lean`).

### 2. Upper vs. Lower Semicontinuity of $r \mapsto S(x, r)$ (Lemma 3.4(iii))

- **Source location**: `aruati3.tex`, Lemma 3.4(iii) (line 484, proof lines 511–513, and Section 4.1, line 767).
- **Note**: Lemma 3.4(iii) states that $r \mapsto S(x, r) = \sup_{n \ge 0} \sup_{y \in B_r(x)} d(f^n(y), f^n(x))$ is upper semicontinuous, noting that enlarging $r$ enlarges the domain of the supremum. Enlarging the domain yields monotonicity (`monotone_oscSup`, `monotoneOn_oscSup`) and *lower* semicontinuity (`lowerSemicontinuous_oscSup`, `lowerSemicontinuousOn_oscSup`), whereas upper semicontinuity fails.
- **Counterexample (`LoxodromicIterates.lean`)**: For the hyperbolic transformation $f(z) = z / (2 - z)$ (`loxCeMat`) at the attracting fixed point $x = 0$, $S(0, r) \le 1/\sqrt{2}$ at $r_0 = 1/\sqrt{2}$ (`oscSup_loxCeMat_le`), whereas $S(0, r) = 1$ for every $r > 1/\sqrt{2}$ (`oscSup_loxCeMat_eq_one`), giving a counterexample to upper semicontinuity on $(0, \infty)$ (`not_upperSemicontinuousOn_oscSup_loxCeMat`).

### 3. Pole Exclusions in the Euclidean Bound of Lemma 3.5

- **Source location**: `aruati3.tex`, Lemma 3.5 (lines 515–527 and Section 4.1, lines 780–795).
- **Note**: Lemma 3.5 writes $|f^n(y) - f^n(x)| \le C |\lambda|^n |h(y) - h(x)|$ and $S(x, r) \le C' r$ using the Euclidean modulus $|\cdot|$ on $\widehat{\mathbb{C}}$ without excluding poles ($p = \infty$ or $f^n(x) = \infty$).
- **Counterexample and repair (`LoxodromicIterates.lean`)**: For $f(z) = 2z$ ($p = \infty$, $q = 0$, $h(z) = -1/z$, $\lambda = 1/2$) at $x = 1$, $|f^n(y) - f^n(1)| = 2^n |y - 1|$ while $|\lambda|^n |h(y) - h(1)| = 2^{-n} |y - 1| / |y|$, so the ratio grows as $4^n \to \infty$ (`not_norm_iterate_sub_le_mul_pow_at_infty`). In the chordal metric $d$, both bounds hold unconditionally (`chordalDist_iterate_le_mul_pow_conj`, `chordalDist_iterate_le_mul_pow`, `oscSup_le_mul`), and the Euclidean modulus bound holds under the explicit pole-free assumptions $p \neq \infty$, $x \neq \infty$, and $f^n(x) \neq \infty$ for all $n \ge 0$ (`norm_iterate_sub_le_mul_pow`).

### 4. Infinitesimal Generator Domain $A \in \mathfrak{sl}_2(\mathbb{C})$ (Theorem 1.2, Lemma 3.7)

- **Source location**: `aruati3.tex`, Section 1 (line 230), Theorem 1.2 (line 253), and Lemma 3.7 (line 623).
- **Note**: Lines 230, 253, and 623 write "$A \in \mathrm{SL}(2,\mathbb{C})$" for the infinitesimal generator of $\{\exp(tA)\}_{t \ge 0} \subset \mathrm{SL}(2,\mathbb{C})$, whereas $\exp(tA) \in \mathrm{SL}(2,\mathbb{C})$ for all $t \in \mathbb{R}$ holds precisely when $A \in \mathfrak{sl}_2(\mathbb{C})$, i.e., $\mathrm{tr}(A) = 0$ (as stated in the proof of Lemma 3.6 at line 588). In `OneParameterSubgroups.lean`, one-parameter subgroups are parameterized by `(A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)` (`det_exp_eq_one_of_trace_eq_zero`, `sl2Exp`).

## Source & Attribution

- **Title**: *Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$*
- **Author(s)**: Sandipan Dutta, Vanlalruatkimi, Jonathan Ramdikpuia
- **Copyright**: Copyright © 2026 Sandipan Dutta, Vanlalruatkimi, Jonathan Ramdikpuia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03794 (`arXiv:2603.03794v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, and theorems from `aruati3.tex` (`arXiv:2603.03794v1`) are formalized in `Papers/arxiv_2603_03794/` without `sorry` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`OnePoint ℂ`, `Matrix.SpecialLinearGroup (Fin 2) ℂ`, `Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ`, `Matrix.specialUnitaryGroup (Fin 2) ℂ`, `IsBaireClassOne`, `Equicontinuous`, `NormedSpace.exp`).

Where compiled statements in the preprint require qualification—notably the distinction between the single-sequence formulation of Definition 2.4 (`IsSingleSeqEquiBaireOne`) and the $\varepsilon$-$\delta(x)$ characterization of Definition 2.5 (`IsEquiBaireOne`), lower versus upper semicontinuity of $r \mapsto S(x, r)$ in Lemma 3.4(iii), pole exclusions in the Euclidean bound of Lemma 3.5, and the Lie algebra condition $\mathrm{tr}(A) = 0$ on infinitesimal generators—both counterexamples to the unqualified formulations and proofs of the amended statements are included (see `## Formalization Notes`).

## Module Map

- **`Papers/arxiv_2603_03794.lean`**: Root umbrella module re-exporting all formalization submodules.
- **`Papers/arxiv_2603_03794/ChordalAndMobius.lean`**:
  - Spherical (chordal) metric `chordalDist` on `OnePoint ℂ` (Definition 2.1), agreement with half the Euclidean chord distance on $S^2$ via `OnePoint.homeomorphSphere`, metric space instance `chordalMetricSpace`, open balls `chordalBall`, and uniform chordal convergence `TendstoUniformlyOnChordal`.
  - Fractional linear action `sl2Action` of $\mathrm{SL}(2,\mathbb{C})$ and $\mathrm{PSL}(2,\mathbb{C})$ on `OnePoint ℂ` (§2.1), homeomorphism and joint continuity properties, faithfulness (`psl2_faithful_on_onePoint`) and 3-transitivity (`exists_psl2_smul_zero_one_infty_eq`, §2.5), global chordal Lipschitz bounds (`chordalDist_sl2Action_le`, `exists_chordal_lipschitz_psl2`), and chordal isometry of $\mathrm{SU}(2)$ (`chordalDist_su2_smul`).
  - Trace and dynamical classification of $\mathrm{SL}(2,\mathbb{C})$ (`IsEllipticTrace`, `IsParabolicTrace`, `IsHyperbolicTrace`, `IsLoxodromicTrace`, `IsDynamicallyLoxodromic`, §2.2).
- **`Papers/arxiv_2603_03794/EquiBaireOne.lean`**:
  - Attracting basin `attractingBasin` (Definition 2.2) and Baire class one maps via `IsBaireClassOne` (Definition 2.3).
  - Single-sequence Equi-Baire one predicate `IsSingleSeqEquiBaireOne` (Definition 2.4), Hausdorff collapse (`IsSingleSeqEquiBaireOne.eq_of_t2Space`), and counterexample `not_isSingleSeqEquiBaireOne_scaled_id`.
  - $\varepsilon$-$\delta(x)$ Equi-Baire one predicate `IsEquiBaireOne` (Definition 2.5), stability properties, point-dependent oscillation bound for Baire-one maps on compact metric spaces (`IsBaireClassOne.exists_delta_bound_of_compactSpace`), and Lemma 2.6 (`IsEquiBaireOne.of_tendstoUniformly`, Alikhani-Koopaei Theorem 3.9).
- **`Papers/arxiv_2603_03794/LoxodromicIterates.lean`**:
  - Conjugation of dynamically loxodromic elements to $w \mapsto c w$ with $0 < |c| < 1$ and basin characterization $\mathcal{A}(p) = \widehat{\mathbb{C}} \setminus \{q\}$ (`lemma_3_1_loxodromic`, Lemma 3.1).
  - Uniform chordal convergence on compact neighborhoods in $\mathcal{A}(p)$ (`exists_compact_nhds_tendstoUniformlyOn`, Lemma 3.2).
  - Orbital Equi-Baire one and equicontinuity of $\{f^n\}$ on compact neighborhoods (`isEquiBaireOne_iterates_on_nhds`, `equicontinuous_iterates_on_nhds`, `equicontinuousAt_iterates`, Lemma 3.3), together with `not_isSingleSeqEquiBaireOne_iterates`.
  - Orbital chordal oscillation `oscSup`, boundedness (`lemma_3_4_i`), limit $S(x, r) \to 0$ as $r \to 0^+$ (`tendsto_oscSup_nhdsGT_zero`), monotonicity (`monotone_oscSup`), lower semicontinuity (`lowerSemicontinuousOn_oscSup`), and the hyperbolic counterexample `loxCeMat` refuting upper semicontinuity (`not_upperSemicontinuousOn_oscSup_loxCeMat`, Lemma 3.4).
  - Chordal contraction bounds (`chordalDist_iterate_le_mul_pow`, `oscSup_le_mul`), pole-free Euclidean contraction bound (`norm_iterate_sub_le_mul_pow`), and pole counterexample `not_norm_iterate_sub_le_mul_pow_at_infty` (Lemma 3.5).
  - Combined Theorem 1.1 (`theorem_main1`).
- **`Papers/arxiv_2603_03794/OneParameterSubgroups.lean`**:
  - Matrix exponential `sl2Exp` and `sl2ExpHom` for trace-zero generators $A \in \mathfrak{sl}_2(\mathbb{C})$.
  - Four-type conjugacy classification of one-parameter subgroups (`lemma_3_6_classification`) and equivalence between relative compactness in $\mathrm{SL}(2,\mathbb{C})$ and $\mathrm{SU}(2)$-conjugacy (`isCompact_closure_range_sl2Exp_iff`, Lemma 3.6).
  - Individual homeomorphism/Baire-one regularity (`lemma_3_7_homeomorph_and_baireOne`) contrasted with `not_isSingleSeqEquiBaireOne_elliptic` and `exists_continuous_seq_not_isEquiBaireOne_onePoint` (Lemma 3.7).
  - Open-set collapsing obstruction under Definition 2.4 (`lemma_3_8_singleSeq`), subspace-open counterexample `exists_subspace_open_collapse_singleSeq`, and hyperbolic contraction counterexample `not_lemma_3_8_isEquiBaireOne` under Definition 2.5 (Lemma 3.8).
  - Equicontinuity and Equi-Baire one regularity of relatively compact one-parameter subgroups (`lemma_3_9_equicontinuous`, `lemma_3_9_isEquiBaireOne`) contrasted with `not_lemma_3_9_singleSeq` (Lemma 3.9).
  - Repaired characterization (`theorem_main2_equicontinuous`) and counterexamples `not_thm_main2_singleSeq` and `not_thm_main2_isEquiBaireOne` (Theorem 1.2).
