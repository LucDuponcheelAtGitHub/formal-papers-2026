# Sublinear Time Algorithms for Abelian Group Property Testing (`arXiv:2606.23162`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nader H. Bshouty, *Sublinear Time Algorithms for Abelian
Group Property Testing* (`arXiv:2606.23162`), under `namespace Papers.arxiv_2606_23162`
(exported by `Papers/arxiv_2606_23162.lean`).

## Scope & Verification Summary

Every formalized result in this package is proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`,
and zero megatheorem axioms:

- **Sound algorithmic, algebraic, and lower-bound results proved in full:** bijection transport
  (Lemma 3.1), monomial abelian groups $\Gamma(K, L)$ and $\tilde O(\log^2 n)$ RAM
  multiplication/inversion (Lemma 3.2), deterministic $\mathrm{poly}(t, \log n)$ Smith
  Normal Form invariant-factor and basis computation (Lemma 3.3), deterministic
  $\tilde O(\lvert G\rvert)$ FS-model `Generators` and randomized $\tilde O(\sqrt{\lvert G\rvert})$
  PS-model and FS-model `Random-Generators` (Lemma 3.4), one-sided FS-model
  testers for abelian groups (Theorem 4.1) and isomorphism-closed subclasses (FS-model
  Theorem 4.2 and its four concrete subclasses), two-sided $\tilde O(\sqrt{\lvert G\rvert}
  + 1/\epsilon)$ FS-model testers (`abelianTester_spec`, `subclassTester_spec`, and the four
  concrete subclasses), $\tilde O(\sqrt{\lvert G\rvert}) + T(\lvert G\rvert)$ promised-abelian
  PS-model subclass testers (`psPromisedSubclassTester_spec`), non-isomorphic group $1/6$-farness
  (Lemma 7.3) and $1/4$-farness for the lower-bound families, FS-model
  $\Omega(\lvert G\rvert^{1/4})$ distinguishing lower bound (Lemma 7.1) and property-testing lower
  bound (Theorem 1.3 and Theorem 7.4), PS-model $\Omega(\sqrt{\lvert G\rvert})$ distinguishing
  lower bound (Lemma 7.2) and property-testing lower bound (Theorem 1.4 and Theorem 7.5), and the
  closing FS-model $\Omega(1/\epsilon)$ lower bound (`fs_tester_omega_inv_eps`).
- **Refuted literal unpromised PS-model statements (disproved under standard Lean axioms):** As
  documented in [Formalization Notes](#formalization-notes), the literal PS-model wording of one-sided subclass
  testing (Theorem 4.2, `main.tex:233-237`) and the unpromised PS-model sublinear testing
  claims (Introduction Theorems 1.1–1.2 at `main.tex:74-85`, Theorem 5.1 at
  `main.tex:329-331`, and Section 6 Theorems 6.1–6.2 at `main.tex:488-494`) do not hold for
  arbitrary finite magmas in the PS-model; each is formally disproved in `LowerBoundsPSRefute.lean`
  with explicit non-vacuity witnesses, and the corresponding positive testers are proved in the
  FS-model and (for promised abelian group inputs) in the PS-model.

## Source & Attribution

- **Title**: *Sublinear Time Algorithms for Abelian Group Property Testing*
- **Author(s)**: Nader H. Bshouty
- **Copyright**: Copyright © 2026 Nader H. Bshouty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23162 (`arXiv:2606.23162v1`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All PS-model disproofs below are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the exact PS-model definitions in `OracleModel.lean` (both bounded `PSTester` and
unbounded adaptive `PSAlgo Bool`), accompanied by the standing-hypothesis non-vacuity witness
`Papers.arxiv_2606_23162.witness_psModel_refutations_nonvacuous`:

1. **One-sided subclass testing model (Theorem 4.2, `main.tex:233-237`,
   `arXiv:2606.23162`):** Section 4 opens by explicitly stating that its two theorems are proved in
   the FS-model (`main.tex:224`) and explaining why no one-sided tester exists in the PS-model
   (`main.tex:226-227`), yet Theorem 4.2 at `main.tex:234` literally says "in the
   PS-model". The literal PS-model statement is disproved in
   `Papers.arxiv_2606_23162.psModel_oneSidedTester_subclass_false` (`PSTester`) and
   `Papers.arxiv_2606_23162.psAlgo_oneSidedTester_subclass_false` (`PSAlgo Bool`): even for the
   isomorphism-closed class `evenRankClass` (with explicit $O(1)$-time deterministic pure-RAM
   invariant-factor decider `evenRank_ramDecider`), embedding $\mathbb{Z}_2 \hookrightarrow
   \mathbb{Z}_2^2$ forces any PS-model tester rejecting $\mathbb{Z}_2$ with probability $\ge 2/3$
   to reject $\mathbb{Z}_2^2$ with positive probability, contradicting probability-$1$ acceptance.
   Downstream results not formalized (depend on the literal PS-model reading of Theorem 4.2): the
   literal PS-model one-sided subclass tester and its four literal PS-model one-sided
   concrete-subclass specializations at `main.tex:234-236`. We prove the FS-model theorem and its
   four concrete subclass corollaries (`oneSidedSubclassTester_spec`, `oneSidedTester_rankAtMost`,
   `oneSidedTester_cyclic`, `oneSidedTester_pGroup`, `oneSidedTester_vectorSpace`) matching
   `main.tex:224-227` in `TestersOneSided.lean`.
2. **Unpromised PS-model sublinear testing (Intro Thms 1.1–1.2 `main.tex:74-85`, Theorem 5.1
   `main.tex:329-331`, Sec. 6 Thms 6.1–6.2 `main.tex:488-494`, `arXiv:2606.23162`):** In
   Algorithm 2 (`main.tex:335-357`), Step 2 checks whether `Random-Generators` exceeds
   $\tilde O(\sqrt{\lvert G\rvert})$ steps and Step 4 checks $\prod_{i=1}^t k_i = \lvert G\rvert$,
   both of which require knowing $\lvert G\rvert$ (available in the FS-model, not in the
   PS-model). Indeed, as shown in `LowerBoundsPSRefute.lean`, without knowing $\lvert G\rvert$ or
   promising that the input magma is a group, adjoining an absorbing element $\star$ to any group
   $(G, *)$ of size $M \ge 16$ produces a magma $G \sqcup \{\star\}$ that is $1/7$-far from every
   group operation (`Papers.arxiv_2606_23162.absorbingOp_far_from_class`) while containing
   $(G, *)$ as an $M$-element submagma, forcing $M + 1 \le 2 q(M)$ ($\Omega(\lvert G\rvert)$
   queries) for every PS-model tester at proximity $0 < \epsilon \le 1/7$ (because any execution
   that never draws $\star$ observes an identical submagma distribution). We therefore formalize:
   - the exact $\Omega(\lvert G\rvert)$ disproofs
     `Papers.arxiv_2606_23162.psModel_sublinear_tester_false`,
     `Papers.arxiv_2606_23162.psModel_tester_omega_n` (`PSTester`),
     `Papers.arxiv_2606_23162.psAlgo_tester_omega_n` (`PSAlgo Bool`),
     `Papers.arxiv_2606_23162.psModel_tester_allAbelian_omega_n`,
     `Papers.arxiv_2606_23162.psAlgo_tester_allAbelian_omega_n`,
     `Papers.arxiv_2606_23162.psModel_tester_cyclic_omega_n`,
     `Papers.arxiv_2606_23162.psModel_tester_rankAtMost_omega_n`,
     `Papers.arxiv_2606_23162.psModel_tester_pGroup_omega_n`, and
     `Papers.arxiv_2606_23162.psModel_tester_vectorSpace_omega_n` for unpromised PS-model testing
     across all stated classes (`LowerBoundsPSRefute.lean`). Downstream results not formalized
     (depend on unpromised PS-model sublinear testing): literal unpromised PS-model sublinear
     testers for all abelian groups (`main.tex:74-76, 329-331`), general subclasses
     (`main.tex:81-83, 488-490`), and the four concrete subclasses (`main.tex:84, 492-494`);
   - the full $\tilde O(\sqrt{\lvert G\rvert} + 1/\epsilon)$ FS-model testers (`abelianTester_spec`,
     `subclassTester_spec`, `tester_rankAtMost`, `tester_cyclic`, `tester_pGroup`,
     `tester_vectorSpace` in `TestersTwoSided.lean`);
   - the promised-abelian PS-model subclass testers (`psPromisedSubclassTester_spec`,
     `psPromisedTester_rankAtMost`, `psPromisedTester_cyclic`, `psPromisedTester_pGroup`,
     `psPromisedTester_vectorSpace` in `TestersTwoSided.lean`), which run the size-oblivious
     doubling `randomGeneratorsPS` algorithm (`GeneratorsPS.lean`) in
     $\tilde O(\sqrt{\lvert G\rvert}) + T(\lvert G\rvert)$ time without knowing $\lvert G\rvert$.
3. **Relation-exponent upper bound (`main.tex:210, 246, 274, 343, 362`, `arXiv:2606.23162`):**
   Section 3.2 (`main.tex:170, 186`) states $0 \le \ell_{i,j} \le \kappa_j - 1$, whereas
   Lemma 3.4 and Algorithms 1–2 write $0 \le \lambda_{i,j} \le k_i - 1$ instead of
   $k_j - 1$. The formalization uses the canonical monomial bound $0 \le \lambda_{i,j} \le k_j - 1$
   throughout `MonomialGroup.lean`, `GeneratorsFS.lean`, `GeneratorsPS.lean`, and the testers.
4. **Proximity constant in lower bounds (`main.tex:93, 98, 558, 564, 576`, `arXiv:2606.23162`):**
   Introduction Theorems 1.3–1.4 state $\epsilon < 1/4$, while Section 7 Theorems 7.4–7.5
   invoke Lemma 7.3 ($1/23$-farness of non-isomorphic groups) and state $\epsilon < 1/23$.
   We prove both general $1/6$-farness of non-isomorphic groups (`nonIso_groups_sixth_far`,
   `nonIso_groups_far` in `GroupDistance.lean`, strengthening $1/23$) AND explicit $1/4$-farness
   for the two lower-bound families (`QuarterFarZ4.lean` via Fourier analysis on
   $\mathbb{Z}_4^m$, `QuarterFarZ2.lean` via coset/homomorphism counting on $\mathbb{Z}_2^{2m-1}$),
   so `theorem_lb03_fs`, `theorem_lb04_ps`, `theorem_lb04_psAlgo`, `intro_thm_1_3`, and
   `intro_thm_1_4` hold for every $0 < \epsilon \le 1/4$ (covering both $< 1/23$ and $< 1/4$).
5. **Closing $\Omega(1/\epsilon)$ lower bound (`main.tex:587-589`, `arXiv:2606.23162`):** The
   closing paragraph sketches modifying a random $\epsilon$-fraction of Cayley-table entries for
   $\epsilon < 1/46$. In `LowerBoundsFSEps.lean`, we give a self-contained deterministic
   $r$-column block modification ($r = \lceil 3\epsilon n\rceil$, $8r \le n$) proved via BLR
   almost-homomorphism stability (`exists_hom_of_almost_hom`) to be $\epsilon$-far from every group
   operation on `Fin n`, yielding `1 ≤ 15 * ε * Q` (`fs_tester_omega_inv_eps`) for every abelian
   class $\mathcal{C}$, every $0 < \epsilon < 1/46$, and every size $n$ with $1 \le \epsilon n$.

## Upstream Library Reuse

- **`Mathlib`:** Finite group theory (`Group`, `CommGroup`, `IsCyclic`, `IsPGroup`, `Subgroup`,
  `QuotientGroup`, `MulEquiv`, `AddSubgroup`), finite cardinality and combinatorics (`Fintype`,
  `Finset`, `ZMod`, `Multiplicative`, `Additive`), probability mass functions (`PMF`, `ENNReal`,
  `MeasureTheory.OuterMeasure`), and discrete Fourier analysis on finite cyclic groups (`Complex`,
  roots of unity in `QuarterFarZ4.lean`).
- **`CslibFrontier`:** Probabilistic oracle computations, query bounds, transcripts, stateful
  oracle simulation, and PMF event calculus via:
  - `CslibFrontier.Languages.Probabilistic.Oracle` (`OracleSpec`, `OracleComp`, `ProbOracleComp`)
  - `CslibFrontier.Languages.Probabilistic.Oracle.QueryCount` (`IsCostBounded`, `IsQueryBounded`)
  - `CslibFrontier.Languages.Probabilistic.Oracle.RunState` (`runWith`)
  - `CslibFrontier.Languages.Probabilistic.Oracle.Simulation` (`runWith_bind`, `runWith_pure`,
    simulation lemmas)
  - `CslibFrontier.Languages.Probabilistic.Oracle.Transcript` (`withTranscript`)
  - `CslibFrontier.Languages.Probabilistic.Oracle.Norm`
  - `CslibFrontier.Languages.Probabilistic.Semantics` (`ProbComp.eval`, `ProbComp.unifFin`)
  - `CslibFrontier.Probability.PMF`, `Event`, `EventBind` (`uniformOfFintype`, `uniformOfFinset`,
    `toOuterMeasure_add_compl_ennreal`).

## Module Map

| Area | Modules |
| :--- | :--- |
| Core definitions, distance, birthday | `Defs`, `GroupDistance`, `QuarterFarZ4`, `QuarterFarZ2`, `BirthdayCollision` |
| Monomial group, SNF, RAM basis & deciders | `MonomialGroup`, `MonomialGroupSNF`, `MonomialGroupStruct`, `OracleModel`, `MonomialGroupAlgo`, `SubclassDeciders`, `MonomialGroupConBasisOps`, `MonomialGroupConBasisSteps`, `MonomialGroupConBasis` |
| FS & PS generator discovery | `GeneratorsFSBounds`, `GeneratorsFSInit`, `GeneratorsFS`, `HandleOracle`, `RAMSort`, `GeneratorsPSBSGS`, `GeneratorsPSTrialDiv`, `GeneratorsPSRadix`, `GeneratorsPSSplitBoxLeft`, `GeneratorsPSSplitBox`, `GeneratorsPSMember`, `GeneratorsPSExtend`, `RAMSupport`, `GeneratorsPSBounds`, `RandHandleOracle`, `GeneratorsPS` |
| One-sided & two-sided testers | `TesterCommon`, `TesterEvalPsi`, `TestersOneSidedPrefix`, `TestersOneSided`, `TestersTwoSidedCollision`, `TestersTwoSidedHom`, `TestersTwoSided` |
| Lower bounds & PS-model refutations | `LowerBoundsPSRefute`, `LowerBoundsPS`, `LowerBoundsFSLazy`, `LowerBoundsFS`, `LowerBoundsFSEps` |
| Root export | `Papers/arxiv_2606_23162.lean` |

## Item-by-Item Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Intro Thm 1.1 (`main.tex:74-76`) | `psModel_tester_allAbelian_omega_n`, `psAlgo_tester_allAbelian_omega_n` (`LowerBoundsPSRefute.lean`); `abelianTester_spec` (`TestersTwoSided.lean`) | Source claims an unpromised PS-model (and FS-model) tester for abelian groups in $\tilde O(\sqrt{\lvert G\rvert} + 1/\epsilon)$ time; Lean disproofs assume $0 < \epsilon \le 1/7$ and any `IsPSTester` / monotone `IsPSAlgoTester` for `allAbelianClass`, while `abelianTester_spec` takes `n : ℕ` (`[NeZero n]`) and `0 < ε`. | Disproofs establish $M + 1 \le 2 q(M)$ for all $M \ge 16$ (ruling out sublinear PS-model testing); `abelianTester_spec` establishes an FS-model two-sided tester in $\tilde O(\sqrt{n} + 1/\epsilon)$ RAM steps and queries. | `IsPSTester`, `IsPSAlgoTester`, `IsFSTester`, `allAbelianClass`, `twoSidedTester`, `twoSidedStepBound`, `twoSidedQueryBound`. | Exact binder parity verified; non-vacuity proved by `witness_psModel_refutations_nonvacuous`, `witness_abelianTester_fin4`, and `witness_far_absorbing_fin17`; zero smuggled oracles. | `SOURCE_REFUTED (disproved by Papers.arxiv_2606_23162.psModel_tester_allAbelian_omega_n; logged in README.md ## Formalization Notes)` |
| Intro Thm 1.2 (`main.tex:81-85`) | `psModel_tester_omega_n`, `psAlgo_tester_omega_n`, `psModel_tester_{cyclic,rankAtMost,pGroup,vectorSpace}_omega_n` (`LowerBoundsPSRefute.lean`); `subclassTester_spec`, `tester_{rankAtMost,cyclic,pGroup,vectorSpace}`, `psPromisedSubclassTester_spec`, `psPromisedTester_*` (`TestersTwoSided.lean`) | Source assumes isomorphism-closed $\mathcal{G}$ and a $T$-time invariant-factor decider, claiming a PS-model tester in $T + \tilde O(\sqrt{\lvert G\rvert} + 1/\epsilon)$ time; Lean disproofs show $\Omega(\lvert G\rvert)$ queries for any unpromised PS-model tester (`0 < ε ≤ 1/7`), while FS-model and promised-abelian PS-model testers take `IsIsoClosed 𝒞` and `IsRAMSubclassDecider 𝒞 dec T`. | Literal unpromised PS-model claim refuted ($M + 1 \le 2 q(M)$); FS-model tester achieves `twoSidedStepBound n R T` and `twoSidedQueryBound n R`, and promised-abelian PS-model tester achieves `psCumStepBound + conBasisStepBound + T` with unknown size. | `IsIsoClosed`, `IsRAMSubclassDecider`, `rankAtMostClass`, `cyclicClass`, `pGroupClass`, `vectorSpaceClass`, `psPromisedSubclassTester`. | Every binder accounted for; non-vacuity proved by `witness_psModel_refutations_nonvacuous`, `witness_abelianTester_fin4`, `witness_psPromised_z2Sq`; concrete deciders compiled as pure `RAMStmt`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2606_23162.psModel_tester_omega_n; logged in README.md ## Formalization Notes)` |
| Intro Thm 1.3 (`main.tex:92-94`) | `intro_thm_1_3` (`LowerBoundsFS.lean`) | Source quantifies over all FS-model testers with $\epsilon < 1/4$; Lean quantifies over `0 < ε`, `ε < 1 / 4`, `T : FSTester (4 ^ m)`, `Q : ℕ`, `IsFSTester T 𝒞 ε Q`, `m ≥ 1`. | Exists isomorphism-closed `𝒞` (`isoZ4PowClass`) such that $2^m \le 81 Q^2$ and $4^m \le 6561 Q^4$ ($\Omega(\lvert G\rvert^{1/4})$ queries). | `AbelianClass`, `IsIsoClosed`, `isoZ4PowClass`, `FSTester`, `IsFSTester`. | Canonical `CommGroup` carriers; exact $1/4$-farness proved via `QuarterFarZ4.lean`; non-vacuity verified in `witness_lowerBoundsFS_nonvacuous`. | `FAITHFUL` |
| Intro Thm 1.4 (`main.tex:97-99`) | `intro_thm_1_4` (`LowerBoundsPS.lean`) | Source quantifies over all PS-model testers with $\epsilon < 1/4$; Lean quantifies over `0 < ε`, `ε < 1 / 4`, `T : PSTester`, `q : ℕ → ℕ`, `IsPSTester T 𝒞 ε q`, `m ≥ 1`. | Exists isomorphism-closed `𝒞` (`evenRankClass`) such that $2^{2m} \le 9 (q(2^{2m}))^2$ ($\Omega(\sqrt{\lvert G\rvert})$ queries). | `AbelianClass`, `IsIsoClosed`, `evenRankClass`, `PSTester`, `IsPSTester`. | Canonical `CommGroup` carriers; exact $1/4$-farness proved in `QuarterFarZ2.lean`; also holds for halting `PSAlgo Bool` (`theorem_lb04_psAlgo`). | `FAITHFUL` |
| Sec. 3.1 Structure Thm (`main.tex:153-160`) | `commGroup_equiv_prod_zmod_of_finite` (`MonomialGroupStruct.lean`) | Source takes any finite abelian group $G$; Lean takes `(G : Type*) [CommGroup G] [Fintype G]`. | Yields `r : ℕ`, `m : Fin r → ℕ` with $m_i \ge 2$, $m_i \mid m_{i+1}$, and `G ≃* ∀ i, Multiplicative (ZMod (m i))`. | `CommGroup`, `Fintype`, `MulEquiv`, `Multiplicative`, `ZMod`. | Universe-polymorphic on canonical `Mathlib` `CommGroup`; proved constructively from SNF. | `FAITHFUL` |
| Lemma 3.1 (`main.tex:164-167`) | `transportGroup`, `transportMulEquiv`, `transportCommGroup`, `transportCommMulEquiv` (`Defs.lean`) | Source takes a group $(G, \cdot)$ and bijection $\Pi : G \to A$; Lean takes `[Group G]` (or `[CommGroup G]`) and `e : G ≃ A`. | Defines $(A, \circ)$ with $a \circ b = e(e^{-1}(a) \cdot e^{-1}(b))$ as a `Group A` (resp. `CommGroup A`) isomorphic to `G` via `e`. | `transportOp`, `OnGroup`, `Equiv`, `MulEquiv`. | Universe-polymorphic; diamond-free `OnGroup` wrapper avoids `Fin.instMul` clashes. | `FAITHFUL` |
| Sec. 3.2 Example (`main.tex:177-181`) | `monomialGroup_example` (`MonomialGroup.lean`) | Concrete parameters $n = 36$, $K = (4, 3, 3)$, $L = (3, 2, 1)$. | $(x_1^2 x_2^2 x_3^2)(x_1^3 x_2 x_3^2) = x_1^2 x_2 x_3$ in `MonomialGroup`. | `MonomialGroup`, `exampleK`, `exampleL`. | Exact computation verified by kernel reduction with zero axioms beyond standard Lean axioms. | `FAITHFUL` |
| Lemma 3.2 (`main.tex:185-193`) | `MonomialGroup`, `instCommGroupMonomialGroup`, `card_monomialGroup` (`MonomialGroup.lean`); `monomialMulProg_spec`, `monomialInvProg_spec`, `monomialPowProg_spec` (`MonomialGroupAlgo.lean`) | Source takes $\kappa_i \ge 2$ ($\prod \kappa_i = n$) and $0 \le \ell_{i,j} \le \kappa_j - 1$; Lean takes `K : Fin t → ℕ` (`0 < K i`, or `2 ≤ K i` for RAM bounds) and `L : Fin t → Fin t → ℕ`. | `MonomialGroup K L hK` is a `CommGroup` of cardinality $\prod K_i$; `monomialMulProg` and `monomialInvProg` compute product and inverse in $O(t^2) \le O(\log^2 n)$ pure RAM steps. | `MonomialGroup`, `RAMStmt`, `RAMStmt.IsPure`, `RAMStmt.execPure`. | Bit-exact RAM step bounds; quotient construction agrees with mixed-radix normal form (`reduce`). | `GENERALIZES` |
| Lemma 3.3 (`main.tex:197-199`) | `snfRun_spec`, `snfMulEquiv`, `snfBasis`, `snfMulEquiv_snfBasis` (`MonomialGroupStruct.lean`); `conBasisProg_spec` (`MonomialGroupConBasis.lean`) | Source takes any monomial abelian group $\Gamma(K, L)$; Lean takes `K : Fin t → ℕ` (`2 ≤ K i`) and `L : Fin t → Fin t → ℕ` loaded in `RAMState`. | Deterministic pure `RAMStmt` `conBasisProg` computes invariant factors $m_1 \mid \cdots \mid m_r$ ($m_i \ge 2$) and basis $y_1, \dots, y_r$ in $O((t+1)^4 (\log n + 3)^3) = \mathrm{poly}(t, \log n)$ RAM steps. | `MonomialGroup`, `snfFactors`, `snfBasis`, `conBasisProg`, `conBasisStepBound`. | All arithmetic stays modulo $n = \prod K_i$ inside `RAMState`; isomorphism `snfMulEquiv` maps basis elements to canonical generators. | `FAITHFUL` |
| Lemma 3.4 (`main.tex:206-218`) | `generatorsFSProg_spec` (`GeneratorsFS.lean`); `randomGeneratorsPS_spec`, `randomGeneratorsFSProg_spec` (`GeneratorsPS.lean`); `fsGenQueryBound_le_tildeSqrt`, `fsGenStepBound_le_tildeSqrt`, `psCumQueryBound_le_tildeSqrt`, `psCumStepBound_le_tildeSqrt` (`GeneratorsPSBounds.lean`) | Source takes Cayley table of a finite abelian group $G$; Lean takes `CommGroup` operation `op` on `Fin n` (FS) or arbitrary `[CommGroup G] [Fintype G] [Nonempty G]` (PS). | Deterministic FS `generatorsFSProg` succeeds with probability $1$ in $\tilde O(n)$ steps/queries; randomized PS `randomGeneratorsPS` (size-oblivious doubling) and FS `randomGeneratorsFSProg` succeed with probability $\ge 11/12$ in $\tilde O(\sqrt{\lvert G\rvert})$ steps/queries, yielding $t \le \log_2 \lvert G\rvert$, $K$, $L$, generators $A$, and isomorphism $\Psi : \Gamma(K, L) \xrightarrow{\sim} G$. | `generatorsFSProg`, `randomGeneratorsPS`, `randomGeneratorsFSProg`, `IsFullGenPSInv`, `evalHom`. | Uses canonical $0 \le \lambda_{i,j} \le k_j - 1$ (see Formalization Note 3); zero external axioms; explicit step and query ceilings on every execution path. | `FAITHFUL` |
| Theorem 4.1 (`main.tex:229-231`) | `oneSidedAbelianTester_spec` (`TestersOneSided.lean`) | Source takes size $n = \lvert G\rvert$ and $\epsilon > 0$ in the FS-model; Lean takes `n : ℕ` (`[NeZero n]`) and `hε : 0 < ε`. | `oneSidedTester n ε none` is an `IsFSOneSidedTester` for `allAbelianClass` at proximity `ε`, accepting every abelian group with probability $1$, rejecting every $\epsilon$-far magma with probability $\ge 2/3$, in `oneSidedStepBound n ⌈2/ε⌉ 0 = Õ(n + 1/ε)` steps and queries. | `oneSidedTester`, `IsFSOneSidedTester`, `allAbelianClass`, `oneSidedStepBound`, `oneSidedQueryBound`. | Exact 1:1 Algorithm 1 implementation; non-vacuous on `Fin 4` (`witness_abelianTester_fin4`) and `Fin 17` (`witness_far_absorbing_fin17`). | `FAITHFUL` |
| Theorem 4.2 (`main.tex:233-237`) | `psModel_oneSidedTester_subclass_false`, `psAlgo_oneSidedTester_subclass_false` (`LowerBoundsPSRefute.lean`); `oneSidedSubclassTester_spec`, `oneSidedTester_{rankAtMost,cyclic,pGroup,vectorSpace}` (`TestersOneSided.lean`) | Literal source text states "in the PS-model" (contradicting `main.tex:224-227`); Lean disproofs refute the literal PS-model claim for `evenRankClass` (`0 < ε ≤ 1/4`), while the FS-model theorems take `IsIsoClosed 𝒞`, `IsRAMSubclassDecider 𝒞 dec T`, `n : ℕ`, `0 < ε`. | Literal PS-model claim is false for every `PSTester` and halting `PSAlgo Bool`; in the FS-model, `oneSidedTester n ε (some dec)` achieves one-sided testing in $T(n) + \tilde O(n + 1/\epsilon)$ steps and $\tilde O(n + 1/\epsilon)$ queries (including the 4 concrete subclasses). | `IsPSOneSidedTester`, `IsPSAlgoOneSidedTester`, `IsFSOneSidedTester`, `evenRankClass`, `evenRank_ramDecider`. | Disproved under standard Lean axioms with non-vacuity witness `witness_psModel_refutations_nonvacuous`; FS-model repair matches proof in `main.tex:321-324`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2606_23162.psModel_oneSidedTester_subclass_false; logged in README.md ## Formalization Notes)` |
| Theorem 5.1 (`main.tex:329-331`) | `psModel_tester_allAbelian_omega_n`, `psAlgo_tester_allAbelian_omega_n` (`LowerBoundsPSRefute.lean`); `abelianTester_spec` (`TestersTwoSided.lean`) | Source presents Algorithm 2 claiming $\tilde O(\sqrt{\lvert G\rvert} + 1/\epsilon)$ time (and mentions PS-model in footnote at `main.tex:359`); Lean refutes unpromised PS-model sublinear testing and proves the full FS-model bound for `n : ℕ` (`[NeZero n]`), `0 < ε`. | Unpromised PS-model requires $\Omega(n)$ queries; in the FS-model, `twoSidedTester n ε none` is an `IsFSTester` for `allAbelianClass` running in $\tilde O(\sqrt{n} + 1/\epsilon)$ RAM steps and queries. | `twoSidedTester`, `IsFSTester`, `IsPSTester`, `twoSidedQueryBound`, `twoSidedStepBound`. | Exact Algorithm 2 pipeline (`randomGeneratorsFSProg` + birthday collision + $O(1/\epsilon)$ hom checks); non-vacuous on `Fin 4` and `Fin 17`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2606_23162.psModel_tester_allAbelian_omega_n; logged in README.md ## Formalization Notes)` |
| Lemma 5.2 (`main.tex:397-407`) | `oror_lemma` (`Defs.lean`) | Source takes $x_1 \ne x_2 \in \Gamma(K, L)$ with $\Psi(x_1) = \Psi(x_2)$ and $y \in \Gamma(K, L)$; Lean takes any `[Mul Γ]`, `Ψ : Γ → G`, `op : G → G → G`, `hΨ : Ψ x₁ = Ψ x₂`, `y : Γ`. | At least one of $\Psi(x_1 y) \ne \Psi(x_1) * \Psi(y)$, $\Psi(x_2 y) \ne \Psi(x_2) * \Psi(y)$, or $\Psi(x_1 y) = \Psi(x_2 y)$ holds. | `Mul`. | Strictly more general (does not even require $x_1 \ne x_2$ or group axioms); directly wired into `disagreement_card_case_one`. | `GENERALIZES` |
| Lemma 5.3 (`main.tex:412-414`) | `birthday_collision_prob_ge` (`BirthdayCollision.lean`) | Source assumes $\lvert\Gamma_*\rvert \ge \lvert\Gamma\rvert / 8$ and $m = O(\sqrt{\lvert G\rvert})$ i.i.d. uniform samples; Lean assumes `[Fintype Γ] [Nonempty Γ] [DecidableEq Γ] [DecidableEq G]`, `8 * (nonUniqueImageSet Ψ).card ≥ Fintype.card Γ`, and `m ≥ birthdaySamples (Fintype.card Γ) = 8 * (Nat.sqrt (Fintype.card Γ) + 1)`. | Collision probability $\Pr[\exists i \ne j,\, x_i \ne x_j \land \Psi(x_i) = \Psi(x_j)] \ge 5/6$. | `nonUniqueImageSet`, `birthdaySamples`, `hasDistinctCollision`, `PMF.uniformOfFintype`. | Exact explicit constant $m = 8(\lfloor\sqrt{n}\rfloor + 1)$; directly wired into `TestersTwoSidedCollision.lean`. | `FAITHFUL` |
| Sec. 5.2 Case I (`main.tex:424-440`) | `disagreement_card_case_one` (`Defs.lean`) | Source assumes $\lvert\Gamma_*\rvert < \lvert\Gamma\rvert/8$ (uses `< |\Gamma|/2`) and $\lvert\Gamma_1\rvert \le (1 - \epsilon/8)\lvert\Gamma\rvert$; Lean assumes `2 * (nonUniqueImageSet Ψ).card < Fintype.card Γ` and `(uniqueImageSet Ψ).card ≤ (1 - ε/8) * Fintype.card Γ`. | `((ε / 48) * |Γ|²) ≤ (disagreementSet op Ψ).card` (strengthening $\epsilon/96$ in `main.tex:439`). | `uniqueImageSet`, `nonUniqueImageSet`, `disagreementSet`. | Exact equivalence-class pairing proof; wired into `disagreement_card_ge_of_small_nonUnique`. | `GENERALIZES` |
| Lemma 5.4 (`main.tex:449-451`) | `bulletOp_isAbelianGroup` (`Defs.lean`) | Source takes bijection $\tilde\Psi : \Gamma \to G$ from abelian group $\Gamma$; Lean takes `[CommGroup Γ]` and `Ψt : Γ ≃ G`. | `IsAbelianGroupOp (transportOp (· * ·) Ψt)`. | `IsAbelianGroupOp`, `transportOp`. | Universe-polymorphic; `exists_bijection_agree_on_uniqueImageSet` constructs $\tilde\Psi$ agreeing with $\Psi$ on $\Gamma_1$. | `FAITHFUL` |
| Lemma 5.5 (`main.tex:454-464`) | `goodTriple_card_ge`, `disagreement_card_case_two`, `disagreement_card_ge_of_small_nonUnique` (`Defs.lean`) | Source assumes $\lvert\Gamma_1\rvert > (1 - \epsilon/8)\lvert\Gamma\rvert$ (Lean: $\ge$); Case II adds `Γ ∈ 𝒞`, `IsIsoClosed 𝒞`, `IsFarFromClass 𝒞 op ε`. | $\lvert Y\rvert \ge (1 - 3\epsilon/8)\lvert\Gamma\rvert^2$; Case II yields $\ge (5\epsilon/8)\lvert\Gamma\rvert^2$ (strengthening $\epsilon/3$), and combined Case I + II yields $\ge (\epsilon/96)\lvert\Gamma\rvert^2$. | `goodTripleSet`, `uniqueImageSet`, `disagreementSet`, `IsFarFromClass`. | Exact union-bound proof; wired into `TestersTwoSidedHom.lean` and `TestersTwoSided.lean`. | `GENERALIZES` |
| Sec. 6 Thms 6.1–6.2 (`main.tex:488-494`) | `psModel_tester_omega_n`, `psAlgo_tester_omega_n`, `psModel_tester_{cyclic,rankAtMost,pGroup,vectorSpace}_omega_n` (`LowerBoundsPSRefute.lean`); `subclassTester_spec`, `tester_{rankAtMost,cyclic,pGroup,vectorSpace}`, `psPromisedSubclassTester_spec`, `psPromisedTester_*` (`TestersTwoSided.lean`) | Source takes isomorphism-closed $\mathcal{G}$ and $T$-time invariant-factor decider, and 4 concrete classes; Lean refutes unpromised PS-model reading and proves both FS-model (`n`, `ε > 0`) and promised-abelian PS-model (`CommGroup G`) testers. | Unpromised PS-model requires $\Omega(\lvert G\rvert)$ queries; FS-model tester runs in `twoSidedStepBound n R T = Õ(√n + 1/ε) + T n` and `twoSidedQueryBound n R`; promised-abelian PS-model runs in $\tilde O(\sqrt{\lvert G\rvert}) + T(\lvert G\rvert)$. | `IsRAMSubclassDecider`, `conBasisProg`, `decideRankAtMostProg`, `decideCyclicProg`, `decidePGroupProg`, `decideVectorSpaceProg`. | Note `main.tex:493` writes $O(\sqrt{\lvert G\rvert} + 1/\epsilon)$ while `main.tex:84, 489` write $\tilde O(\sqrt{\lvert G\rvert} + 1/\epsilon)$; Lean proves explicit $\tilde O$ bounds in FS-model and promised PS-model. | `SOURCE_REFUTED (disproved by Papers.arxiv_2606_23162.psModel_tester_omega_n; logged in README.md ## Formalization Notes)` |
| Lemma 6.3 (`main.tex:524-533`) | `bulletOp_far_from_op` (`Defs.lean`) | Source assumes $\Gamma \in \mathcal{G}$ (isomorphism-closed) and $(G, *)$ is $\epsilon$-far from $\mathcal{G}$; Lean takes `IsIsoClosed 𝒞`, `Ψt : Γ ≃ Fin n`, `InClassGroup 𝒞 Γ`, `IsFarFromClass 𝒞 op ε`. | $(G, \bullet)$ is an abelian group isomorphic to $\Gamma$ and $(G, *)$ is $\epsilon$-far from $(G, \bullet)$. | `IsAbelianGroupOp`, `IsFarFromOp`, `IsFarFromClass`, `transportOp`. | Wired directly into `disagreement_card_case_two`. | `FAITHFUL` |
| Lemma 7.1 (`main.tex:548-550`) | `lemma_isoKnown_fs` (`LowerBoundsFS.lean`) | Source takes any FS-model algorithm distinguishing relabelings of $H_1 = \mathbb{Z}_4^m$ and $H_2 = \mathbb{Z}_4^{m-1} \times \mathbb{Z}_2^2$ with probability $\ge 2/3$; Lean takes `hm : 1 ≤ m`, `T : FSTester (4 ^ m)`, `hQ : IsQueryBounded T Q`, `hH1`, `hH2`. | $2^m \le 81 Q^2$ (hence $4^m \le 6561 Q^4$, i.e. $Q = \Omega(\lvert G\rvert^{1/4})$). | `Z4Pow`, `Z4Z2`, `FSTester`, `fsAcceptProb`, `transportOp`. | Self-contained proof via lazy bijection (`LowerBoundsFSLazy.lean`) and ideal $\mathbb{Z}_4$-linear-code coupling (`LowerBoundsFS.lean`) with zero external axioms. | `FAITHFUL` |
| Lemma 7.2 (`main.tex:553-555`) | `lemma_isunKnown_ps`, `lemma_isunKnown_psAlgo` (`LowerBoundsPS.lean`) | Source takes any PS-model algorithm distinguishing $\mathbb{Z}_2^{m-1}$ and $\mathbb{Z}_2^m$ of unknown size with probability $\ge 2/3$; Lean takes `hm : 1 ≤ m`, `T : PSTester` (resp. `A : PSAlgo Bool`) with query bound `Q` on $\mathbb{Z}_2^m$ and separation $\ge 1/3$. | $2^m \le 9 Q^2$ (i.e. $Q \ge \sqrt{2^m} / 3 = \Omega(\sqrt{\lvert G\rvert})$). | `F2Pow`, `PSTester`, `PSAlgo`, `psAcceptProb`, `psAlgoAcceptProb`. | Self-contained proof via ideal $\mathbb{F}_2$-linear-code coupling; handles both fixed-tree `PSTester` and adaptive `PSAlgo Bool`. | `FAITHFUL` |
| Lemma 7.3 (`main.tex:557-559`) | `nonIso_groups_sixth_far`, `nonIso_groups_far` (`GroupDistance.lean`); `z4Pow_vs_z4Pow_mul_z2Sq_quarter_far` (`QuarterFarZ4.lean`); `z2Odd_vs_evenRank_quarter_far` (`QuarterFarZ2.lean`) | Source takes any two non-isomorphic finite groups $G$ and $H$ (on the same carrier); Lean takes `[Fintype α] [DecidableEq α]`, `g₁ g₂ : Group α`, `IsEmpty (GroupWrapper g₁ ≃* GroupWrapper g₂)`. | `nonIso_groups_sixth_far` proves $6 \cdot \mathrm{hammingDist}(g_1, g_2) \ge \lvert\alpha\rvert^2$ ($1/6$-farness), immediately implying `nonIso_groups_far` ($1/23$-farness); `QuarterFarZ4` and `QuarterFarZ2` prove $1/4$-farness for the lower-bound families. | `hammingDist`, `IsFarFromOp`, `exists_hom_of_almost_hom`. | Proved completely from scratch via BLR majority-vote almost-homomorphism correction (`exists_hom_of_almost_hom`) with zero megatheorems. | `GENERALIZES` |
| Theorem 7.4 (`main.tex:562-570`) | `theorem_lb03_fs` (`LowerBoundsFS.lean`) | Source takes $\mathcal{G}$ = groups isomorphic to $\mathbb{Z}_4^m$ and any FS-model tester with $\epsilon < 1/23$; Lean takes `0 < ε`, `ε ≤ 1 / 4`, `1 ≤ m`, `T : FSTester (4 ^ m)`, `Q : ℕ`, `IsFSTester T isoZ4PowClass ε Q`. | $2^m \le 81 Q^2 \land 4^m \le 6561 Q^4$ ($\Omega(\lvert G\rvert^{1/4})$ queries, hence time). | `isoZ4PowClass`, `IsFSTester`, `z4Z2_quarter_far_from_isoZ4PowClass`. | Covers both $\epsilon < 1/23$ and Intro Thm 1.3's $\epsilon < 1/4$; non-vacuity verified by `witness_lowerBoundsFS_nonvacuous`. | `GENERALIZES` |
| Theorem 7.5 (`main.tex:574-585`) | `theorem_lb04_ps`, `theorem_lb04_psAlgo` (`LowerBoundsPS.lean`) | Source takes $\mathcal{G}$ = abelian groups of even rank and any PS-model tester with $\epsilon < 1/23$; Lean takes `0 < ε`, `ε ≤ 1 / 4`, `m ≥ 1`, and any `PSTester` (resp. halting monotone `PSAlgo Bool`) even promised to run only on abelian groups. | $2^{2m} \le 9 (q(2^{2m}))^2$ ($\Omega(\sqrt{\lvert G\rvert})$ queries, hence time). | `evenRankClass`, `IsAbelianGroupOp`, `IsFarFromClass`, `psAcceptProb`, `psAlgoAcceptProb`. | Holds even under the abelian-group promise (hence tighter than unpromised PS-model testing), for all $\epsilon \le 1/4$. | `GENERALIZES` |
| Closing $\Omega(1/\epsilon)$ bound (`main.tex:587-589`) | `fs_tester_omega_inv_eps`, `witness_lowerBoundsFS_nonvacuous` (`LowerBoundsFSEps.lean`) | Source states any tester for abelian groups or subclasses with $\epsilon < 1/46$ makes $\Omega(1/\epsilon)$ queries; Lean takes any `𝒞 : AbelianClass`, `0 < ε < 1 / 46`, `n` with `1 ≤ ε * n` and `op` in `𝒞`, and `IsFSTester T 𝒞 ε Q`. | $1 \le 15 \epsilon Q$ (i.e. $Q \ge 1 / (15 \epsilon) = \Omega(1/\epsilon)$). | `AbelianClass`, `InClass`, `IsFSTester`, `exists_hom_of_almost_hom`. | Proved via deterministic $r$-column block modification (`colBlockMod_far_from_all_groups`) + hit-probability union bound; non-vacuity proved by `witness_lowerBoundsFS_nonvacuous`. | `FAITHFUL` |
