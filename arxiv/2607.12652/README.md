# Barbed Similarity for the $\pi$-Calculus (`arXiv:2607.12652v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the $\pi$-calculus operational semantics, Harmony Lemma, strong barbed
similarity, up-to technique, strong barbed precongruence, and Context Lemma from
*Barbed Similarity for the $\pi$-Calculus in Beluga: A Case Study in Coinductive Reasoning*
(`arXiv:2607.12652v1`).

## Formalization Notes

The notes below record minor statement discrepancies noted while formalizing Lea Trogni, Gabriele
Cecilia, and Alberto Momigliano, *Barbed Similarity for the $\pi$-Calculus in Beluga: A Case
Study in Coinductive Reasoning*, `arXiv:2607.12652v1` (EPTCS 448, 2026, pp. 1–17, DOI:
`10.4204/EPTCS.448.1`). All four items arise when translating invariants that are enforced
implicitly by Beluga's contextual LF variable scoping into explicit named $\pi$-calculus
statements; none affects the validity of the main theorems (Harmony Lemma, properties of barbed
similarity and precongruence, or the Context Lemma).

### 1. Lemma 2.1.1 (label `lts:one`, `sections/pi.tex`, lines 365–368, `arXiv:2607.12652v1`)

- **Compiled statement**:
  *"If $P \xrightarrow{\overline{x}y} P'$ and $z$ is a name, then either $z = y$ and
  $\nu z\, P \xrightarrow{\overline{x}(z)} P'$ or $\nu z\, P \xrightarrow{\overline{x}y}
  \nu z\, P'$."*
- **Note**: The side condition $z \neq x$ is omitted. In Beluga, $x$ lives in the ambient
  context $g$ while $z$ is freshly bound in $g, z:\mathsf{names}$, so $z \neq x$ holds
  automatically. In the named $\pi$-calculus LTS of Figure 2, however, rule `S-Open` requires
  $z \neq x$ and rule `S-Res` requires $z \notin \mathrm{n}(\overline{x}y) = \{x, y\}$. When
  $z = x$, the restricted process $(\nu x)P$ cannot emit on $x$ at all.
- **Formal counterexamples**:
  - `PiCalculus.step_res_out_counterexample` (`LTS.lean`): $P = \bar{0}1.\mathbf{0}$,
    $P' = \mathbf{0}$, $x = 0$, $y = 1$, $z = 0$. Here $P \xrightarrow{\bar{0}1} \mathbf{0}$,
    while neither $(0 = 1 \land (\nu 0)P \xrightarrow{\bar{0}(0)} \mathbf{0})$ nor
    $(\nu 0)P \xrightarrow{\bar{0}1} (\nu 0)\mathbf{0}$ holds.
  - `PiCalculus.step_res_out_counterexample_self` (`LTS.lean`): $P = \bar{0}0.\mathbf{0}$,
    $x = y = z = 0$. Even with $z = y$, $(\nu 0)P$ performs neither $\bar{0}(0)$ nor $\bar{0}0$.
- **Amended sharp statement**: `PiCalculus.step_res_of_out` (`LTS.lean`), adding the hypothesis
  $z \neq x$ to yield
  $(z = y \land (\nu z)P \xrightarrow{\bar{x}(z)} P') \lor
  (z \neq y \land (\nu z)P \xrightarrow{\bar{x}y} (\nu z)P')$.

### 2. Lemma 2.1.3 (label `lts:three`, `sections/pi.tex`, lines 370–371, `arXiv:2607.12652v1`)

- **Compiled statement**:
  *"If $x \notin \mathrm{fn}(P)$ and $P \xrightarrow{\alpha} P'$, then
  $x \notin (\mathrm{fn}(\alpha) \cup \mathrm{fn}(P'))$."*
- **Note**: In Beluga's weak HOAS encoding of bound transitions, the continuation is a
  function $\lambda z.\, P'\,z$ in which the bound name $z$ remains bound, so its free names are
  $\mathrm{fn}(P') \setminus \mathrm{bn}(\alpha)$. Under the named $\pi$-calculus LTS of Figure 2
  (where no Barendregt variable convention is stated in the compiled text), a bound input or bound
  output exposes the bound name $z$ freely in $P'$, so $x \in \mathrm{fn}(P')$ is possible when
  $x \in \mathrm{bn}(\alpha)$.
- **Formal counterexample**: `PiCalculus.step_notMem_freeNames_counterexample` (`LTS.lean`):
  $P = 0(1).\bar{1}1.\mathbf{0}$, $P' = \bar{1}1.\mathbf{0}$, $\alpha = 0(1)$, $x = 1$. Here
  $1 \notin \mathrm{fn}(P) = \{0\}$ and $P \xrightarrow{0(1)} \bar{1}1.\mathbf{0}$, yet
  $1 \in \mathrm{fn}(\bar{1}1.\mathbf{0}) = \{1\}$.
- **Amended sharp statements**:
  - `PiCalculus.step_notMem_freeNames_sdiff` (`LTS.lean`): with no extra hypotheses,
    $x \notin \mathrm{fn}(P) \land P \xrightarrow{\alpha} P' \implies
    x \notin \mathrm{fn}(\alpha) \cup (\mathrm{fn}(P') \setminus \mathrm{bn}(\alpha))$.
  - `PiCalculus.step_notMem_freeNames` (`LTS.lean`): adding $x \notin \mathrm{bn}(\alpha)$ gives
    $x \notin \mathrm{fn}(\alpha) \cup \mathrm{fn}(P')$ (with
    `PiCalculus.step_notMem_freeNames_of_free` specializing to free actions
    $\mathrm{bn}(\alpha) = \emptyset$).

### 3. Lemma 4.1 (label `le:auxsubst`, `sections/context_lemma.tex`, `arXiv:2607.12652v1`)

- **Compiled statement** (lines 35–36):
  *"If $P\sigma \xrightarrow{\alpha} P'$ and $\alpha \neq \tau$, then there are $\beta, P''$ such
  that $P \xrightarrow{\beta} P''$ and $\alpha = \beta\sigma$."*
- **Note**: In Beluga, bound action labels carry only the subject channel name ($x$), while
  the bound object name is represented by a $\lambda$-binder in the continuation, so $\alpha =
  \beta\sigma$ compares only free names. In the named $\pi$-calculus, bound actions $x(z)$ and
  $\bar{x}(z)$ include the concrete bound name $z$ (which action substitution $\beta\sigma$ leaves
  unchanged). If $\sigma$ eliminates a free name $z \in \mathrm{fn}(P)$ so that
  $z \notin \mathrm{fn}(P\sigma)$, then $P\sigma$ can $\alpha$-convert its binder to $z$ and emit a
  bound transition with bound name $z$, whereas $P$ itself cannot perform a transition with bound
  name $z$ because $z \in \mathrm{fn}(P)$ (by `Step.disjoint_boundNames_freeNames`).
- **Formal counterexample**: `PiCalculus.step_subst_inv_counterexample` (`ContextLemma.lean`):
  $P = 0(2).\bar{3}3.\mathbf{0}$ and $\sigma = \{4/3\}$. Then
  $P\sigma = 0(2).\bar{4}4.\mathbf{0} = 0(3).\bar{4}4.\mathbf{0}$ performs
  $P\sigma \xrightarrow{0(3)} \bar{4}4.\mathbf{0}$, yet no $\beta, P''$ satisfy
  $P \xrightarrow{\beta} P''$ and $0(3) = \beta\sigma$, because $3 \in \mathrm{fn}(P)$.
- **Amended sharp statements**:
  - `PiCalculus.step_subst_inv_out`, `PiCalculus.step_subst_inv_inp`, and
    `PiCalculus.step_subst_inv_bout` (`ContextLemma.lean`): unconditional case-by-case inversions
    matching the three-case Beluga proof sketch (matching subject and free object under $\sigma$
    with no extra hypotheses).
  - `PiCalculus.step_subst_inv` (`ContextLemma.lean`): combined exact-action statement
    $\alpha = \beta\sigma$ under the freshness condition
    $\mathrm{bn}(\alpha) \cap \mathrm{fn}(P) = \emptyset$.

### 4. Figure 2, rule `S-In` (`sections/pi.tex`, line 156, `arXiv:2607.12652v1`)

- **Compiled rule**:
  $$x(z).P \xrightarrow{x(z)} P$$
  with no explicit side condition on $z$ and $x$, relying on Sangiorgi and Walker's standing
  bound-name freshness convention (`sections/pi.tex`, line 16) and Beluga's weak HOAS `bstep`
  encoding (`sections/pi.tex`, lines 198–199), where the bound name $z$ is an LF variable distinct
  from ambient free names.
- **Note**: Under the named $\pi$-calculus LTS of Figure 2, rules `S-Par-L` and `S-Par-R` require
  $\mathrm{bn}(\alpha) \cap \mathrm{fn}(Q) = \emptyset$ (`sections/pi.tex`, lines 158–159), while
  `S-Rep` has no freshness guard (`sections/pi.tex`, line 169). Without $z \neq x$ in `S-In`,
  $P = 0(0).\mathbf{0}$ could perform $0(0)$ via `S-In` and hence $!P \xrightarrow{0(0)}
  \mathbf{0} \mid !P$ via `S-Rep`, whereas $P \mid !P$ (which is structurally congruent to $!P$ by
  `Rep-Unfold`) cannot perform $0(0)$ because $\mathrm{bn}(0(0)) \cap \mathrm{fn}(P) = \{0\} \neq
  \emptyset$, breaking the Harmony Lemma (Lemma 2.1.4).
- **Formalization**: `PiCalculus.Step.inp` (`LTS.lean`) includes the standard Sangiorgi–Walker
  proviso $z \neq x$. Modulo $\alpha$-equivalence on `Proc`, every input prefix still performs its
  input transitions (`PiCalculus.Step.inp_alpha_step`, `PiCalculus.Step.exists_inp`), and
  $\mathrm{bn}(\alpha) \cap \mathrm{fn}(P) = \emptyset$ holds inductively across all 13 rules
  (`PiCalculus.Step.disjoint_boundNames_freeNames`).

## Source & Attribution

- **Title**: *Barbed Similarity for the $\pi$-Calculus in Beluga: A Case Study in Coinductive
  Reasoning*
- **Authors**: Lea Trogni, Gabriele Cecilia, and Alberto Momigliano
- **Copyright**: `© Trogni, Cecilia & Momigliano` (Copyright © 2026 Lea Trogni, Gabriele Cecilia,
  and Alberto Momigliano, retained under the license below)
- **Source**: https://arxiv.org/abs/2607.12652v1 (`arXiv:2607.12652v1`; published in *EPTCS* 448,
  2026, pp. 1–17, DOI: `10.4204/EPTCS.448.1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (full legal text:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties, as stated in
  Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0.
- **Modifications / Adaptation Notice**: This package (`Papers/arxiv_2607_12652/`), including
  `README.md`, is an AI-generated Lean 4 formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or licensors is implied.

## Scope & Foundations

This formalization covers all definitions, lemmas, counterexamples, and theorems in Sections 2, 3,
and 4 of `arXiv:2607.12652v1` (the complete mathematical content of the paper; Sections 1, 5, 6,
and 7 are introduction, evaluation, related work, and conclusions). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open
conjectures.

Rather than Beluga's weak HOAS encoding, processes are formalized directly in Lean via nominal
syntax over a countably infinite set of channel names (`PiCalculus.Name := ℕ`), raw terms
(`PiCalculus.RawProc`), name permutations, nominal $\alpha$-equivalence
(`PiCalculus.RawProc.AlphaEq`), and the $\alpha$-quotient (`PiCalculus.Proc`), together with
finite-support simultaneous substitutions (`PiCalculus.Subst`), explicit variable-capturing
one-hole process contexts (`PiCalculus.ProcCtx`), and the full 13-rule late labelled transition
system (`PiCalculus.Step`, with `Step.inp` incorporating Sangiorgi and Walker's standard bound-name
freshness convention $z \neq x$ so $\mathrm{bn}(\alpha) \cap \mathrm{fn}(P) = \emptyset$ holds
across all transitions as in Beluga's `bstep`). Four minor named-calculus statement side
conditions that were implicit in Beluga's LF context scoping (Figure 2 `S-In`, plus Lemmas 2.1.1,
2.1.3, and 4.1) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.12652v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Raw syntax, names, $\alpha$-equivalence; §4 substitutions | [`RawSyntax.lean`](Papers/arxiv_2607_12652/RawSyntax.lean) | `Name`, `freshName`, `RawProc`, `RawProc.AlphaEq`, `Subst` |
| §2.1, §4 Capture-avoiding substitution on raw processes | [`RawSubst.lean`](Papers/arxiv_2607_12652/RawSubst.lean) | `RawProc.subst`, `RawProc.AlphaEq.subst`, `subst_id`, `subst_comp` |
| §2.1–2.2 Processes modulo $\alpha$-equivalence and actions | [`Syntax.lean`](Papers/arxiv_2607_12652/Syntax.lean) | `Proc`, `Proc.subst`, `Proc.ind_avoiding`, `Action` |
| §2.3–2.4 Contexts, compatibility, structural congruence, Lemmas 2.2–2.3 | [`Contexts.lean`](Papers/arxiv_2607_12652/Contexts.lean) | `ProcCtx`, `PCtx` (`.symm`/`.trans`/`.func`/`.comp`), `StructCong`, `Cong`, `structCong_iff_cong` |
| §2.2, §2.4 Late LTS (Fig. 2), Lemmas 2.1.1 and 2.1.3 | [`LTS.lean`](Papers/arxiv_2607_12652/LTS.lean) | `Step`, `Step.swap`, `step_res_of_out`, `step_notMem_freeNames_sdiff`, `step_notMem_freeNames` |
| §2.4 Replication unfolding & Harmony Lemma (Lemmas 2.1.2 and 2.1.4) | [`Harmony.lean`](Papers/arxiv_2607_12652/Harmony.lean) | `step_par_rep_tau`, `structCong_step_left`, `structCong_step_right` |
| §3 Barbs, strong barbed similarity, up-to technique, precongruence (Lemmas 3.1–3.4) | [`BarbedSim.lean`](Papers/arxiv_2607_12652/BarbedSim.lean) | `StructBarbIn`/`Out`, `BarbIn`/`Out`, `structBarbIn_iff_barbIn`, `barbIn_ctx`, `BarbSim`, `barbSim_eq_gfp`, `BarbSim.res`, `BarbSim.of_structCong`, `barbSimUpTo_iff_barbSim`, `barbSim_not_contextual`, `BarbPrecong`, `barbPrecong_iff_largestPrecong` |
| §4 Context Lemma (Lemmas 4.1–4.5, Theorem 4.1) | [`ContextLemma.lean`](Papers/arxiv_2607_12652/ContextLemma.lean) | `BarbPre'`, `step_subst_inv_out`/`inp`/`bout`, `step_subst_inv`, `BarbPre'.to_barbSim`, `barbSim_inp`/`out`/`rep_subst_par`, `BarbPre'.isPrecongruence`, `BarbPre'.to_largestPrecong`, `context_lemma` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2607_12652.ContextLemma'
```

## Related formalizations

- **Companion Rocq/Coq/Agda formalization (Lea Trogni, Gabriele Cecilia, Alberto Momigliano)** ([https://github.com/LeaTrogni/formalizing-barbed-similarity-for-the-pi-calculus-in-beluga](https://github.com/LeaTrogni/formalizing-barbed-similarity-for-the-pi-calculus-in-beluga)) — Original Rocq/Coq/Agda formalization referenced in arXiv:2607.12652; this Lean 4 package is an independent AI-generated formalization from the paper.
