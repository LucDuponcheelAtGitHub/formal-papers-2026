# Formalization of *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hamidreza Abin and Amin Gohari, *On the Subadditivity of Mutual
$f$-Information* (`arXiv:2610.21231v1`, `cs.IT`, 2026), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers inside `namespace Papers.arxiv_2610_21231`.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Hamidreza Abin
and Amin Gohari, *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`), in
`For_ITW2_cleanedup.tex`. Each discrepancy is repairable by adding
a sharp boundary, integrability, or finiteness hypothesis; no core conclusions require omission, and
all repairs and counterexample witnesses compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Corollary 1: Continuity of $f$ at $0$ Requires $\int_0^1 \frac{s(t)}{t}\,dt < \infty$

* **Source location**: `For_ITW2_cleanedup.tex:225–245`
  (Corollary 1, Eq. (4)) and Appendix B (`For_ITW2_cleanedup.tex:579–594`, Proof of Corollary 1).
* **Note**: Corollary 1 defines
  $f(x) = \alpha x \log x + \int_1^x (x - t)\frac{s(t)}{t^2}\,dt$ assuming only that $s$ is
  positive and concave on $(0, \infty)$ with $s''(x) < 0$, concave $\mathtt{K}_s$, and
  $\alpha \ge \mathtt{K}_s(1)$, and concludes via Theorem 1
  that $\widetilde{I}_f$ is subadditive. However, Theorem 1 states that $f$ is continuous on
  $[0, \infty)$. When $s(t)$ does not vanish fast enough as $t \downarrow 0$ (specifically when
  $\int_0^1 \frac{s(t)}{t}\,dt = +\infty$), $f(x) \to +\infty$ as $x \downarrow 0$, so $f$ admits
  no finite continuous extension to $x = 0$.
* **Counterexample witness**: `Papers.arxiv_2610_21231.corollary1_counterexample_unbounded_at_zero`
  (`Papers/arxiv_2610_21231/MutualMixtures.lean`) takes $s(t) = 1 + \sqrt{t}$ and $\alpha = 4$. It
  verifies all stated hypotheses of Corollary 1 ($s \in C^2((0, \infty))$, $s > 0$, $s'' < 0$,
  $\mathtt{K}_s(x) = 1 + 3\sqrt{x}$ concave, $\mathtt{K}_s(1) = 4 \le \alpha$), proves that
  $\widetilde{I}_f$ is nevertheless subadditive via the $(0, \infty)$ version of Theorem 1, and
  proves $\lim_{x \to 0^+} f(x) = +\infty$ so that no continuous extension of $f$ to $[0, \infty)$
  exists.
* **Repair in Lean**:
  1. `Papers.arxiv_2610_21231.isSubadditiveFGenerator_corollary1`
     (`Papers/arxiv_2610_21231/MutualMixtures.lean`) routes through the $(0, \infty)$ version of
     Theorem 1 (`Papers.arxiv_2610_21231.isSubadditiveFGenerator_of_diff_cond_Ioi`), showing
     `IsSubadditiveFGenerator` holds directly from $f$ on $(0, \infty)$ without requiring continuity
     at $0$.
  2. `Papers.arxiv_2610_21231.corollary1_continuousOn`
     (`Papers/arxiv_2610_21231/MutualMixtures.lean`) supplies the sharp sufficient condition
     `IntervalIntegrable (fun t ↦ s t / t) volume 0 1`, proving continuity of `corollary1F α s`
     on $[0, \infty)$.

---

### 2. Lemma 3: Range Surjectivity on $[0, \nu)$ When $\nu < \infty$

* **Source location**: `For_ITW2_cleanedup.tex:339–345` (Lemma 3).
* **Note**: Lemma 3 asserts that for any positive concave $u$ on $[0, \nu)$,
  $G(x) = \int_0^x u(t)^{-1}\,dt$ satisfies the assumptions of Lemma 2,
  which require $G([0, \nu)) = [0, \infty)$. When $\nu = \infty$, positivity and concavity of $u$ on
  $(0, \infty)$ force at most linear growth and hence $\lim_{x \to \infty} G(x) = \infty$. When
  $\nu < \infty$, however, a positive concave function bounded away from zero on $[0, \nu)$ has
  finite total integral $\int_0^\nu u(t)^{-1}\,dt < \infty$, so $G([0, \nu))$ is a bounded
  half-open interval rather than $[0, \infty)$.
* **Counterexample witness**: `Papers.arxiv_2610_21231.lemma3_counterexample_unit_interval`
  (`Papers/arxiv_2610_21231/VariationalEquivalence.lean`) takes $\nu = 1$ and $u(t) = 1$ on
  $[0, 1)$, verifying that $u$ is positive and concave on $[0, 1)$ while
  $G([0, 1)) = [0, 1) \neq [0, \infty)$.
* **Repair in Lean**:
  * For $\nu = \infty$, `Papers.arxiv_2610_21231.tendsto_integralInvTransform_atTop` and
    `Papers.arxiv_2610_21231.image_integralInvTransform_Ici_eq`
    (`Papers/arxiv_2610_21231/VariationalSubadditivity.lean`) prove surjectivity onto $[0, \infty)$
    unconditionally from concavity and positivity of $u$ on $(0, \infty)$ (plus local reciprocal
    integrability).
  * For $\nu < \infty$, `Papers.arxiv_2610_21231.image_integralInvTransform_Ico_eq_Ici_iff`
    characterizes $G([0, \nu)) = [0, \infty)$ as equivalent to
    $\lim_{x \to \nu^-} G(x) = +\infty$, and
    `Papers.arxiv_2610_21231.concaveOn_inv_add_integralInvTransform_Ico_of_tendsto` and
    `Papers.arxiv_2610_21231.isDivergenceSubadditive_integralInvTransform_Ico_of_binary` include
    this sharp blow-up hypothesis.

---

### 3. Theorem 3: Finiteness Requirement $\mathsf{D_m}(f) < +\infty$

* **Source location**: `For_ITW2_cleanedup.tex:350–363`
  (Theorem 3) and Appendix D (`For_ITW2_cleanedup.tex:648–743`, Proof of Theorem 3).
* **Note**: Theorem 3 assumes $x^2 f''(x) \in \mathcal{T}_\gamma$ for
  $0 < \gamma \le (G^{-1}(2G(\mathsf{D_m}(f))) - 2\mathsf{D_m}(f)) / \mathsf{D_m}(f)^2$, without
  explicitly requiring $\mathsf{D_m}(f) < +\infty$ (and $\mathsf{D_m}(f) > 0$). When
  $\mathsf{D_m}(f) = +\infty$, the upper threshold expression is indeterminate (and approaches $0$ as
  $m \to +\infty$ for sublinear $G$, e.g., $G(x) = \sqrt{x + 1} - 1$), whereas the conclusion fails
  when $\gamma > 0$ and $\mathsf{D_m}(f) = +\infty$. (Additionally, the proof in
  `For_ITW2_cleanedup.tex:733–736` requires $\mathsf{D_m}(f) \in (0, \infty)$ to apply
  Lemma 5 with $m = \mathsf{D_m}(f)$.)
* **Counterexample witness**: `Papers.arxiv_2610_21231.theorem3_counterexample_infinite_fDivMax`
  (`Papers/arxiv_2610_21231/VariationalCriteria.lean`) takes $u(t) = 2\sqrt{t + 1}$ on $[0, \infty)$
  (giving $G(x) = \sqrt{x + 1} - 1$ on $[0, \infty)$) and $f(x) = x^{3/2} - \frac{3}{2}(x - 1) - 1$.
  It verifies all stated hypotheses of Theorem 3 ($u$ is positive, increasing, and concave on
  $[0, \infty)$ with interval-integrable reciprocal; $f$ is $C^4$ on $(0, \infty)$ and convex on
  $[0, \infty)$ with $f(1) = 0$; $x^2 f''(x) = \frac{3}{4} x^{3/2} \in \mathcal{T}_1$) alongside
  $\mathsf{D_m}(f) = +\infty$, yet $(G, f)$ is not divergence-subadditive (tested on Dirac/Bernoulli
  pairs on `Bool` with $D_f(q \Vert r) = 99$ and $D_f(q^2 \Vert r^2) = 9999$, where
  $G(9999) = 99 > 18 = 2G(99)$).
* **Repair in Lean**: `Papers.arxiv_2610_21231.isDivergenceSubadditive_concave_of_TClass` and
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_concave_of_TClass_Ici`
  (`Papers/arxiv_2610_21231/VariationalCriteria.lean`) include the sharp hypotheses
  `0 < InformationTheory.fDivMax f` and `InformationTheory.fDivMax f ≠ ⊤` (noting that when
  $\mathsf{D_m}(f) < +\infty$ and $f$ is convex on $[0, \infty)$, $f(0^+)$ is automatically finite).

---

### 4. Theorem 4: Blow-Up $\lim_{x \to \nu^-} G(x) = +\infty$ and Domain Bound $\mathsf{D_m}(f) < \nu$

* **Source location**: `For_ITW2_cleanedup.tex:388–401`
  (Theorem 4) and Appendix F (`For_ITW2_cleanedup.tex:790–860`, Proof of Theorem 4).
* **Note**: Theorem 4 takes $u$ positive, decreasing, and concave on $[0, \nu)$
  ($\nu > 0$), defines $G(x) = \int_0^x u(t)^{-1}\,dt$, and states the threshold condition on
  $2\mathsf{D_m}(f) - G^{-1}(2G(\mathsf{D_m}(f)))$, omitting both:
  1. the blow-up condition $\lim_{x \to \nu^-} G(x) = +\infty$ needed for
     $G([0, \nu)) = [0, \infty)$ so that $G^{-1}(2G(\mathsf{D_m}(f)))$ is defined in $[0, \nu)$;
     and
  2. the admissibility/domain bound $\mathsf{D_m}(f) < \nu$ (with $\mathsf{D_m}(f) > 0$) needed so
     that $G$ is defined on $[0, \mathsf{D_m}(f))$ and $G(\mathsf{D_m}(f))$ is evaluated within
     the domain of $G$.
* **Counterexample witnesses**:
  1. `Papers.arxiv_2610_21231.theorem4_counterexample_not_surjective`
     (`Papers/arxiv_2610_21231/VariationalCriteria.lean`) takes $u(t) = 2 - t$ on $[0, 1)$, which is
     positive, decreasing, and concave on $[0, 1)$, yet $G([0, 1)) = [0, \log 2)$ and
     $2G(3/4) \notin G([0, 1))$.
  2. `Papers.arxiv_2610_21231.theorem4_counterexample_domain_exceeded`
     (`Papers/arxiv_2610_21231/VariationalCriteria.lean`) takes $u(t) = 1 - t^2$ on $[0, 1)$
     (satisfying $\lim_{x \to 1^-} G(x) = +\infty$) and $f(x) = 2(\sqrt{x} - 1)^2$, which is $C^4$ on
     $(0, \infty)$ and convex on $[0, \infty)$ with $f(1) = 0$ and
     $x^2 f''(x) = \sqrt{x} \in \mathcal{T}_{1/4}^-$, yet $\mathsf{D_m}(f) = 4 > 1 = \nu$, so no
     extension of $G$ from $[0, 1)$ can form an admissible pair `(GExt, f)`.
* **Repair in Lean**: `Papers.arxiv_2610_21231.isDivergenceSubadditive_convex_of_TClassNeg` and
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_convex_of_TClassNeg_Ico`
  (`Papers/arxiv_2610_21231/VariationalCriteria.lean`) include
  `Tendsto (integralInvTransform u) (𝓝[<] r) atTop`, `0 < InformationTheory.fDivMax f`, and
  `InformationTheory.fDivMax f < ENNReal.ofReal r`.

---

### 5. Example 2: Parameter Boundary $p = 1$ and Removable Singularity at $\widetilde{a}_p = 5$

* **Source location**: `For_ITW2_cleanedup.tex:371–384`
  (Example 2) and Appendix E (`For_ITW2_cleanedup.tex:744–787`, Details of Example 2).
* **Note**: Example 2 writes $0 < p \le 1$, sets
  $\widetilde{a}_p = 5(2^{1/p} - 2)$ and
  $\Theta_p = (-12 - \widetilde{a}_p + \sqrt{24\widetilde{a}_p + 169}) / (5 - \widetilde{a}_p)$,
  and chooses $\epsilon \in (\frac{1}{5}, \Theta_p]$. Two edge cases occur:
  1. At $p = 1$, $\widetilde{a}_1 = 0$ and $\Theta_1 = \frac{1}{5}$, so the interval
     $(\frac{1}{5}, \Theta_1]$ is empty (and $\gamma = 0$ fails the $\gamma > 0$ requirement of
     Theorem 3).
  2. At $p_0 = 1/\log_2 3 \in (0, 1)$, $\widetilde{a}_{p_0} = 5$, so the raw quotient for
     $\Theta_{p_0}$ has a removable $0/0$ singularity (denominator $5 - \widetilde{a}_{p_0} = 0$)
     even though the continuous extension equals $\frac{5}{17}$.
* **Counterexample witnesses**:
  1. `Papers.arxiv_2610_21231.ex2_p_eq_one_empty`
     (`Papers/arxiv_2610_21231/VariationalExamples.lean`) proves `ex2ATilde 1 = 0`,
     `ex2Theta 1 = 1 / 5`, and `Set.Ioc (1 / 5 : ℝ) (ex2Theta 1) = ∅`.
  2. `Papers.arxiv_2610_21231.ex2_atilde_eq_five_witness`
     (`Papers/arxiv_2610_21231/VariationalExamples.lean`) proves
     `1 / Real.logb 2 3 ∈ Set.Ioo (0 : ℝ) 1`, `ex2ATilde p₀ = 5`, and `ex2Theta p₀ = 5 / 17`
     in $(\frac{1}{5}, 1)$.
* **Repair in Lean**: `Papers.arxiv_2610_21231.ex2Theta` uses the algebraically rationalized
  form `(5 + ex2ATilde p) / (12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169))`, proved equal
  to the source expression whenever `ex2ATilde p ≠ 5` in
  `Papers.arxiv_2610_21231.ex2Theta_eq_paper`, and
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_ex2` states Example 2 cleanly for
  `p ∈ Set.Ioo (0 : ℝ) 1` and `ε ∈ Set.Ioc (1 / 5 : ℝ) (ex2Theta p)`.

## Source & Attribution

- **Title**: *On the Subadditivity of Mutual f-Information*
- **Author(s)**: Hamidreza Abin, Amin Gohari
- **Copyright**: Copyright © 2026 Hamidreza Abin, Amin Gohari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21231 (`arXiv:2610.21231v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Axiom hygiene**: All definitions, theorems, lemmas, corollaries, remarks, explicit examples, and
  formalization notes counterexamples compile with zero `sorry`s strictly **under standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`). Zero custom axioms, zero megatheorems, and zero
  conditional `RH`/`GRH` or open-conjecture axioms are used.
* **Source coverage**: Every compiled definition, lemma, theorem, corollary, structural remark, and
  explicit example in `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`,
  Sections I–III and Appendices) is formalized faithfully under standard Lean axioms. Five minor
  boundary/integrability/finiteness discrepancies in the source statements (Corollary 1, Lemma 3,
  Theorem 3, Theorem 4, and Example 2) are repaired with sharp hypotheses and accompanied by
  compiling counterexample witnesses under standard Lean axioms in `## Formalization Notes`.
* **Canonical carrier reuse**:
  * `InformationTheory.fDiv`, `fDivAtZero`, `fDivSubgrad`, `fDiv_mul_log`, and related measure
    identities from `PaperLib.InformationTheory.FDivergence.Basic`;
  * `InformationTheory.fDivAsymptoticSlope`, `fDivMaxEReal`, `fDivMax`, `fDiv_le_fDivMax`,
    `fDiv_PMF_eq_ofReal_sum`, and `fDiv_lt_fDivMax_of_pos` from
    [`PaperLib/InformationTheory/FDivergence/FiniteExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/FDivergence/Finite.lean);
  * `InformationTheory.mutualInfo`, `mutualInfoRV`, `klDiv`, and
    `klDiv_fst_prod_eq_mutualInfo_add` from
    `PaperLib.InformationTheory.KullbackLeibler.MutualInformation`;
  * `PMF.prod`, `InformationTheory.renyiDiv`, `renyiDiv_ofReal`, and
    `hellingerIntegral_fintype_of_ac` from `PaperLib.InformationTheory.Renyi.{Entropy,Divergence}`;
  * `ProbabilityTheory.CondIndepFun` from `Mathlib.Probability.Independence.Conditional`;
  * `PMF.sum_toReal_eq_one` from `TauCeti.Probability.ProbabilityMassFunction.{Finite,Marginal}`.

## Module Map

| File | Mathematical Contents |
|:--- |:--- |
| [`Papers/arxiv_2610_21231.lean`](Papers/arxiv_2610_21231/) | Root umbrella importing and exporting all 13 paper modules |
| [`PaperLib/InformationTheory/FDivergence/FiniteExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/FDivergence/Finite.lean) | Reusable finite-alphabet $f$-divergence summation formulas and asymptotic range bound $\mathsf{D}_m(f)$ |
| [`Defs.lean`](Papers/arxiv_2610_21231/Defs.lean) | `mutualFInfo`, `mutualFInfoRV`, `IsMarkovChain` (`CondIndepFun` equivalence), `IsSubadditiveFGenerator`, `TClassGamma`, `TClassGammaNeg`, `fDivDomain`, `IsAdmissiblePair`, `variationalGFDiv`, `variationalGFInfo`, `IsDivergenceSubadditive`, `IsInfoSubadditive` |
| [`GenVariance.lean`](Papers/arxiv_2610_21231/GenVariance.lean) | Generalized variance functional $\mathcal{L}_{u, p}$ and concavity in the Theorem 1 and affine regimes |
| [`ThetaFunctional.lean`](Papers/arxiv_2610_21231/ThetaFunctional.lean) | Positive-PMF divergence summation, posterior PMFs, $\Theta_{p, W}$, and Lemma 4 |
| [`MutualFInfo.lean`](Papers/arxiv_2610_21231/MutualFInfo.lean) | Support-restriction & perturbation bridge and Theorem 1 |
| [`MutualMixtures.lean`](Papers/arxiv_2610_21231/MutualMixtures.lean) | Product-channel subadditivity, $x \log x$ & $(x - 1)\log x$ recoveries, conic/integral mixtures, Corollary 1, continuity on $[0, \infty)$, and formalization note witness |
| [`MutualExamples.lean`](Papers/arxiv_2610_21231/MutualExamples.lean) | Explicit verification of all four generators in Example 1 |
| [`VariationalBasics.lean`](Papers/arxiv_2610_21231/VariationalBasics.lean) | Lemma 1, Shannon and Rényi specializations, and Z-channel asymmetry witness |
| [`VariationalSubadditivity.lean`](Papers/arxiv_2610_21231/VariationalSubadditivity.lean) | Integral inverse transforms $G(x) = \int_0^x u(t)^{-1}\,dt$, range criteria, concavity of $x \mapsto G^{-1}(G(x) + G(c))$, doubling inequalities, and Lemma 5 |
| [`VariationalEquivalence.lean`](Papers/arxiv_2610_21231/VariationalEquivalence.lean) | Theorem 2, Lemma 2, Lemma 3 bridge, and formalization note witness |
| [`VariationalLogSubadditivity.lean`](Papers/arxiv_2610_21231/VariationalLogSubadditivity.lean) | Quadratic divergence bounds for $\mathcal{T}_\gamma$ / $\mathcal{T}_\gamma^-$, direct proofs of Theorems 3–4 of `[abin2026class:isit]`, and Lemmas 6–7 |
| [`VariationalCriteria.lean`](Papers/arxiv_2610_21231/VariationalCriteria.lean) | Non-monotone $u$ criterion, Theorems 3–4, parametric integral generator construction, and formalization notes witnesses |
| [`VariationalExamples.lean`](Papers/arxiv_2610_21231/VariationalExamples.lean) | Shared congruence/oscillatory calculus API and Example 2 with parameter-edge witnesses |
| [`VariationalLogExamples.lean`](Papers/arxiv_2610_21231/VariationalLogExamples.lean) | Example 3 and non-convex, non-concave Example 4 |

## Source Correspondence

Every formalizable compiled result in `For_ITW2_cleanedup.tex`
(`arXiv:2610.21231v1`) corresponds as follows inside `namespace Papers.arxiv_2610_21231`:

* **Section I (Introduction & Notation)**:
  * Mutual $f$-information (`L80–84`) and Shannon specialization (`L78`, `L92`): `mutualFInfo`,
    `mutualFInfoRV`, `mutualFInfo_mul_log`, `mutualFInfoRV_mul_log`.
  * Product-channel subadditivity under Markov chains (`L108–115`, Eq. (1)):
    `mutualFInfoRV_prodChannel_le`.
  * Classical Markov chain factorization and conditional independence (`L191`):
    `IsMarkovChain`, `isMarkovChain_iff`, `isMarkovChain_iff_condIndepFun`.
* **Section II (Mutual $f$-Information)**:
  * Definition 1 (`L201–207`, Eq. (2)): `IsSubadditiveFGenerator`.
  * Theorem 1 (`L209–215`) and Appendix A (`L468–570`, Proof of Theorem 1):
    * Generalized variance functional (`L515–569`, Proof of Lemma 4): `genVarianceFunctional`,
      `concaveOn_genVarianceFunctional_of_diff_cond`,
      `concaveOn_genVarianceFunctional_of_eqOn_affine`.
    * Lemma 4 (`L491–500`, Appendix A): `thetaFunctional`,
      `thetaFunctional_eq_fDiv`, `concaveOn_thetaFunctional`, `concaveOn_thetaFunctional_of_thm1`.
    * Full-support bridge & Theorem 1: `isSubadditiveFGenerator_of_concaveOn_thetaFunctional`,
      `isSubadditiveFGenerator_of_diff_cond_Ioi`, `mutualFInfo_subadditive_of_diff_cond`.
  * Recovery of classical generators (`L141`, `L249`): `isSubadditiveFGenerator_mul_log`,
    `isSubadditiveFGenerator_sub_one_mul_log`.
  * Corollary 1 (`L225–245`, Eq. (4), Appendix B `L579–594`): `corollary1K`, `corollary1F`,
    `isSubadditiveFGenerator_corollary1`, `corollary1_continuousOn`, and
    `corollary1_counterexample_unbounded_at_zero` (Note 1).
  * Conic & integral mixtures (`L249`, `L612–616`): `isSubadditiveFGenerator_smul`,
    `isSubadditiveFGenerator_add`, `isSubadditiveFGenerator_integral`.
  * Example 1 (`L251–259`, Appendix C `L595–647`):
    * Case 1 ($x \log x + \frac{2\alpha}{3}(\sqrt{x} - 1)^2$, $\alpha \in [0, 1]$):
      `ex1Case1F`, `ex1Case1_continuousOn`, `isSubadditiveFGenerator_ex1_base`,
      `isSubadditiveFGenerator_ex1Case1`.
    * Case 2 ($\frac{5}{6} x \log x + 1 - \frac{x - 1}{\log x}$): `ex1Case2F`,
      `ex1Case2F_eq_integral`, `ex1Case2_continuousOn`, `isSubadditiveFGenerator_ex1Case2`.
    * Case 3 ($2x\log x - (x + 1)\log(\frac{x + 1}{2})$): `ex1Case3F`, `ex1Case3_continuousOn`,
      `isSubadditiveFGenerator_ex1Case3_family`, `isSubadditiveFGenerator_ex1Case3`.
    * Case 4 ($x\log x + \frac{1}{4}\int_1^x (x - t)\frac{\log(1 + t)}{t^2}\,dt$): `ex1Case4F`,
      `isSubadditiveFGenerator_ex1Case4_family`, `isSubadditiveFGenerator_ex1Case4`,
      `ex1Case4_continuousOn`.
* **Section III (Variational Mutual $f$-Information)**:
  * Lemma 1 (`L269–274`, Eq. (5)): `InformationTheory.fDivMax`,
    `InformationTheory.fDiv_le_fDivMax`, `fDiv_measure_le_fDivMax`, `fDiv_PMF_le_fDivMax`,
    `fDivMax_eq_of_continuousWithinAt_zero`, `fDiv_PMF_le_ofReal_add`.
  * Definitions 2–5 (`L276–295`, `L310–324`, Eqs. (6)–(8)): `fDivDomain`, `IsAdmissiblePair`,
    `variationalGFDiv`, `condLawPMF`, `variationalGFInfo`, `IsDivergenceSubadditive`,
    `IsInfoSubadditive`.
  * Shannon, Rényi, and asymmetry remark (`L296–309`): `isAdmissiblePair_id_mul_log`,
    `variationalGFInfo_id_mul_log`, `renyiG`, `renyiF`, `fDivMax_renyiF`, `isAdmissiblePair_renyi`,
    `variationalGFDiv_renyi`, `variationalGFInfo_renyi`, `exists_variationalGFInfo_ne_symm`.
  * Theorem 2 (`L326–328`): `StrictConvexAtOne`,
    `strictConvexAtOne_of_strictConvexOn`, `infoSubadditive_of_divergenceSubadditive`,
    `divergenceSubadditive_of_infoSubadditive`, `divergenceSubadditive_iff_infoSubadditive`.
  * Lemma 2 (`L330–338`): `isDivergenceSubadditive_of_binary`.
  * Lemma 3 (`L339–345`): `integralInvTransform`,
    `image_integralInvTransform_Ici_eq`, `concaveOn_inv_add_integralInvTransform_Ici`,
    `image_integralInvTransform_Ico_eq_Ici_iff`,
    `concaveOn_inv_add_integralInvTransform_Ico_of_tendsto`,
    `isDivergenceSubadditive_integralInvTransform_Ici_of_binary`,
    `isDivergenceSubadditive_integralInvTransform_Ico_of_binary`, and
    `lemma3_counterexample_unit_interval` (Note 2).
  * Lemma 5 (`L652–678`, Appendix D): `inv_add_ge_quad`.
  * Lemma 6 (`L679–715`, Appendix D) and Lemma 7 (`L792–828`, Appendix F):
    `fDiv_prod_le_quad_add_one`, `isDivergenceSubadditive_logAddOne_of_TClass`,
    `fDiv_prod_le_quad_add`, `isDivergenceSubadditive_logMul_of_TClass`,
    `fDiv_prod_le_quad_sub_one`, `isDivergenceSubadditive_negLogSubOne_of_TClassNeg`,
    `fDiv_prod_le_quad_sub`, `isDivergenceSubadditive_negLogMul_of_TClassNeg`.
  * Theorem 3 (`L350–363`, Appendix D `L648–743`):
    `TClassGamma`, `isDivergenceSubadditive_concave_of_TClass`,
    `isDivergenceSubadditive_concave_of_TClass_Ici`, and
    `theorem3_counterexample_infinite_fDivMax` (Note 3).
  * Example 2 (`L371–384`, Appendix E `L744–787`):
    `ex2ATilde`, `ex2Theta`, `ex2Gamma`, `ex2Ell`, `ex2F`, `ex2Theta_eq_paper`,
    `ex2Ell_mem_tClassGamma`, `ex2Ell_neither_concave_nor_convex`, `ex2F_fDivMax_eq`,
    `integralInvTransform_ex2U`, `isDivergenceSubadditive_ex2`, `ex2_p_eq_one_empty`, and
    `ex2_atilde_eq_five_witness` (Note 5).
  * Theorem 4 (`L388–401`, Appendix F `L790–860`):
    `TClassGammaNeg`, `isDivergenceSubadditive_convex_of_TClassNeg`,
    `isDivergenceSubadditive_convex_of_TClassNeg_Ico`, `theorem4_counterexample_not_surjective`, and
    `theorem4_counterexample_domain_exceeded` (Note 4).
  * Parametric integral construction remark (`L405–415`): `variationalParamF`,
    `variationalParamF_one`, `hasDerivAt_variationalParamF`, `variationalParamF_spec`,
    `convexOn_variationalParamF`.
  * Example 3 (`L420–436`, Appendix G `L861–908`):
    `ex3G`, `ex3M`, `ex3Gamma`, `ex3Ell`, `ex3F`, `integralInvTransform_ex3U`,
    `tendsto_ex3G_atTop`, `ex3M_pos_lt_one`, `ex3Ell_mem_tClassGammaNeg`, `ex3F_spec`,
    `isDivergenceSubadditive_ex3`.
  * Non-monotone $u$ remark (`L441–443`) & Example 4 (`L444–460`, Appendix H `L909–936`):
    `isDivergenceSubadditive_of_TClass_Ici`,
    `isDivergenceSubadditive_of_TClassNeg_Ico`, `ex4U`, `ex4G`, `integralInvTransform_ex4U`,
    `tendsto_ex4G_atTop`, `ex4G_neither_convex_nor_concave`, `ex4_inv_two_mul_formula`,
    `isDivergenceSubadditive_ex4`.

## Statement Clarifications

Five minor source statement discrepancies are documented in detail in `## Formalization Notes`,
each paired with an amended theorem and a compiling witness under standard Lean axioms:

1. **Corollary 1**: continuity at $0$ requires $\int_0^1 (s(t)/t)\,dt < \infty$
   (`corollary1_counterexample_unbounded_at_zero`, `corollary1_continuousOn`).
2. **Lemma 3**: when $\nu < \infty$, surjectivity $G([0, \nu)) = [0, \infty)$
   requires $\lim_{x \to \nu^-} G(x) = +\infty$ (`lemma3_counterexample_unit_interval`).
3. **Theorem 3**: requires $0 < \mathsf{D_m}(f) < +\infty$
   (`theorem3_counterexample_infinite_fDivMax`).
4. **Theorem 4**: requires $\lim_{x \to \nu^-} G(x) = +\infty$ and
   $0 < \mathsf{D_m}(f) < \nu$ (`theorem4_counterexample_not_surjective`,
   `theorem4_counterexample_domain_exceeded`).
5. **Example 2**: requires $p \in (0, 1)$ since $(\frac{1}{5}, \Theta_1] =
   \emptyset$ at $p = 1$, and rationalizes the removable singularity at $\widetilde{a}_p = 5$
   (`ex2_p_eq_one_empty`, `ex2_atilde_eq_five_witness`).
