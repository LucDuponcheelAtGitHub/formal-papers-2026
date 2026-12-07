# An Infinitary Lambda Calculus with Global Trace Condition (Extended Abstract)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Infinitary Lambda Calculus with Global Trace Condition (Extended
Abstract)* (`arXiv:2606.23573`) by Stefano Berardi, Ugo de' Liguoro, Daisuke Kimura, and
Daniel Osorio-Valencia. Every compiled definition, proposition, figure construction, counterexample,
and theorem in `main.tex` is formalized in `namespace
Papers.arxiv_2606_23573` and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *An Infinitary Lambda Calculus with Global Trace Condition (Extended Abstract)*
- **Author(s)**: Stefano Berardi, Ugo de' Liguoro, Daisuke Kimura, Daniel Osorio-Valencia
- **Copyright**: \Copyright{Stefano\,Berardi and Ugo\,de'\,Liguoro and Daisuke\,Kimura and Daniel Osorio}
- **Source**: https://arxiv.org/abs/2606.23573 (`arXiv:2606.23573`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2606_23573` and are re-exported by
`Papers/arxiv_2606_23573.lean`.

| Module | Contents |
| :--- | :--- |
| `Syntax.lean` | Simple types `SimpleType`, finite truncations `BotTerm` / `LNBotTerm`, finite `α`-equivalence, coinductive `RowTerm` (`PFunctor.M`), `RowTerm.fv`, and regularity `RowTerm.IsRegular` (Definition 1). |
| `MetricAlpha.lean` | `RowTermBot`, `FinVarTerm`, `FinVarTermBot`, `2^{-m}` ultrametric `MetricSpace` (Definition 2), infinitary `α`-equivalence `FinVarTerm.AlphaEquivInf` with `Cslib.HasAlphaEquiv` and `Cslib.LawfulCongruence` (Definition 3, Proposition 1), coinductive locally nameless `LNRowTerm`, and non-regular term witness `exists_finVar_not_regular`. |
| `LNCore.lean` | Locally nameless opening `openRec`, closing `closeRec`, simultaneous substitution `substEnv`, concrete representative extraction `toRowTerm`, and round-trip identities. |
| `Substitution.lean` | Quotient carrier `Term` (`alphaTermEquiv : Quotient alphaEquivInfSetoid ≃ Term`), `MetricSpace Term`, completeness `exists_limit_of_eventually_trunc_eq`, simultaneous/single capture-avoiding substitution with `Cslib.HasSubstitution` (Definition 4), and `def_substitution_clause3_capture_witness`. |
| `Reduction.lean` | Positions `Pos`, `Term.IsPos`, `Term.condDepth`, `β`- and `cond`-reduction (`BetaReduces`, `CondReduces`, `RootReduces`, `ReducesAt`, `Reduces`, `ReducesStar`), `IsNormalForm` via `Cslib` `Relation.Normal`, and `IsMinCondDepthRedex` (Definition 5). |
| `Typing.lean` | Typing contexts `Ctx`, coinductive pre-derivations `PreDeriv` (`PFunctor.M`), rule validity and no-infinite-weakening (`Derivation`, `Derivable`, `WTyped`, Figure 1, Definition 6), stationary/progressing trace steps, infinite branches, and the Global Trace Condition (`Proof`, `Provable`, `InGTC`, Definition 7). |
| `TypingOps.lean` | Rule constructors `Proof.mk*`, variable renaming `renameMap`, weakening `weaken`, variable substitution `substVar`, and free-variable context restriction `restrictFV`. |
| `Uniqueness.lean` | **Theorem 1.1** (`uniqueness_of_types`, `uniqueness_of_types_same_ctx`, `existsUnique_type_of_closed`), open-term counterexamples (`uniqueness_open_empty_ctx_counterexample`, `uniqueness_open_typed_ctx_counterexample`), Figure 2's summation term and cyclic proof (`sumRaw`, `sumTerm`, `sumProof`, `sumTerm_inGTC`, `sumTerm_eval_numeral`), and `WTyped \ GTC` examples (`omegaApp`, `infSucc`). |
| `SubjectReduction.lean` | Leading-`wk` stripping `Proof.stripWk`, child extraction `Proof.child`, non-variable substitution `Proof.substNonVar`, derived application `Provable.mkApp`, and **Theorem 1.2** (`subject_reduction_at`, `subject_reduction`, `subject_reduction_star`). |
| `DeepRed.lean` | Transfinite reduction sequences `TransfReduction (α : Ordinal.{u})`, `IsCondConvergent`, `IsStronglyConvergent` (Definition 8), `isCondConvergent_imp_isStronglyConvergent`, separation `exists_stronglyConvergent_not_condConvergent`, inductive `DeepRed`, cofinality-`ω` lifting `DeepRed.of_transfReduction`, inversions, and `deepRed0_iff_fin0Red`. |
| `FinBranching.lean` | `Term.depthLeSet`, `FinCondBranching`, preservation under substitution and `DeepRed`, and `DeepRed.subst_right`. |
| `KripkeRed.lean` | `CC d`, `isCondConvergent_of_forall_cc`, Kripke logical relation `KripkeRed d A`, reducibility candidate properties `cr1_cr3`/`red_closed`, `zero`/`succ`/`of_succ`, and head-expansion lemmas `headBeta` and `headCond`. |
| `Convergence.lean` | `Proof.trunk_acc`, `Proof.finCondBranching`, `closed_nat_no_depth0_redex_is_numeral`, `fundamental_lemma`, **Theorem 2.1** (`cond_convergent_of_inGTC`, `strong_convergence_of_inGTC`), **Theorem 2.2** (`min_cond_depth_le_omega`, `min_cond_depth_limit_isNormalForm`, `min_cond_depth_term_omega_isNormalForm`, `exists_min_cond_depth_normalForm`, `closed_nat_min_cond_depth_finite`, `closed_nat_min_cond_depth_numeral`, `exists_closed_nat_min_cond_depth_numeral`), and intended-domain instantiations on `sumTerm`. |

## Upstream Library Reuse

- **Mathlib**: `PFunctor.M` for coinductive trees (`RowTerm`, `RowTermBot`, `LNRowTerm`,
  `PreDeriv`); `MetricSpace` and `Filter.Tendsto` / `nhds` for the `2^{-m}` ultrametric and
  transfinite limit continuity; `Ordinal` and `Order.IsSuccLimit` / `Ordinal.omega0` for
  transfinite reduction sequences; `Relation.ReflTransGen` / `Relation.TransGen` / `Acc` for
  reduction closures and well-foundedness.
- **Cslib**: `Cslib.HasAlphaEquiv`, `Cslib.HasHContext`, `Cslib.LawfulCongruence`
  (`MetricAlpha.lean`), `Cslib.HasSubstitution` (`Substitution.lean`), and `Relation.Normal`
  (`Reduction.lean`).

## Formalization Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`def:Types-RowTerms`, `main.tex:1547–1553`) | `SimpleType`, `RowTerm`, `RowTerm.fv` | No extra binders; `Var := ℕ` models a denumerable variable set. | Inductive simple types `N` and `A → B` and coinductive row-terms `x`, `λx:A.t`, `t s`, `0`, `succ(t)`, `cond(t,s)` via `PFunctor.M`. | Mathlib `PFunctor.M`, `Set Var`. | Canonical coinductive carrier; inhabited by finite and infinite terms (`sumRaw`, `omegaApp`, `infSucc`). | FAITHFUL |
| `FFVTerm` & Regular terms (`main.tex:1558`, `1605`) | `FinVarTerm`, `RowTerm.IsRegular`, `RowTerm.isRegular_fv_finite`, `exists_finVar_not_regular` | `FinVarTerm` bundles `raw : RowTerm` with `raw.fv.Finite`; `IsRegular` asks for finitely many reachable subtrees. | Regular terms have finite free-variable sets and form a proper subset of `FinVarTerm`. | `RowTerm`, `RowTerm.subterm`, `Set.Finite`. | Non-regular witness explicitly constructed with finitely many free variables (`0` free variables). | FAITHFUL |
| Definition 2 (`def:cut-metric`, `main.tex:1560–1573`) | `BotTerm`, `RowTerm.trunc`, `FinVarTermBot.instMetricSpaceFinVarTermBot`, `FinVarTerm.instMetricSpaceFinVarTerm`, `Term.instMetricSpaceTerm` | No extra binders; uses Mathlib `MetricSpace` typeclass. | Truncation `t^[n]` with `t^[0] = ⊥` and ultrametric `d(t,s) = 2^{-m}` where `m` is the last index with `t^[m] = s^[m]` (`0` if equal). | Mathlib `MetricSpace`, `approxDist`, `BotTerm`, `LNBotTerm`. | Ultrametric triangle inequality, symmetry, and zero-distance iff equality proved unconditionally; convergence matches eventual truncation agreement. | FAITHFUL |
| Definition 3 (`def:alpha-equivalence`, `main.tex:1577–1580`) | `BotTerm.AlphaEquiv`, `FinVarTerm.AlphaEquivInf`, `FinVarTerm.instHasAlphaEquivFinVarTerm` | Two `FinVarTerm` terms `t u`; no extra binders. | `t =^∞_α u` iff `∀ n, t^[n] =_α u^[n]`, matching finite `α`-equivalence on `BotTerm` at every truncation depth. | `BotTerm.AlphaEquiv`, `FinVarTerm.trunc`, `Cslib.HasAlphaEquiv`. | `AlphaEquiv` proved equivalent to equality of locally nameless encodings (`alphaEquiv_iff_toLN_eq`). | FAITHFUL |
| Proposition 1 (`prop:alpha-equivalence-FFVTerm`, `main.tex:1582–1584`) | `FinVarTerm.alphaEquivInf_equivalence`, `FinVarTerm.alphaEquivInf_context_compat`, `FinVarTerm.instLawfulCongruenceAlphaEquivInf` | Any `FinVarTerm` context `c` and `t =^∞_α u`. | `=^∞_α` is an equivalence relation and a congruence for every term constructor and arbitrary one-hole context `Context`. | `FinVarTerm.AlphaEquivInf`, `FinVarTerm.Context`, `Cslib.HasHContext`, `Cslib.LawfulCongruence`. | Both constructor-by-constructor congruence and `Cslib.LawfulCongruence` instance verified without extra assumptions. | FAITHFUL |
| Definition 4 (`def:substitution`, `main.tex:1589–1599`) | `Term`, `Term.alphaTermEquiv`, `Term.simulSubst`, `Term.subst`, `Term.instHasSubstitutionTerm`, `Term.subst_abs`, `Term.def_substitution_clause3_capture_witness` | `t s : Term`, `x : Var` (for `subst_abs`: `z ∉ {x, y} ∪ t.fv ∪ s.fv`, repairing omission of `x` in literal Clause 3). | Quotient `FinVarTerm / =^∞_α ≃ Term` with corecursive capture-avoiding substitution satisfying all five defining equations. | `LNRowTerm.substEnv`, `Term.alphaTermEquiv`, `Cslib.HasSubstitution`. | Literal Clause 3 variable-capture counterexample proved in `Term.def_substitution_clause3_capture_witness`; repaired clause proved in `Term.subst_abs`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Definition 5 (Reduction rules, `main.tex:1610–1619`) | `Pos`, `BetaReduces`, `CondReduces`, `RootReduces`, `ReducesAt`, `Reduces`, `ReducesStar`, `IsNormalForm` | `t t' : Term`, `p : Pos`; no extra binders. | Root `β`- and `cond`-rules (`(λx:A.t) u → t[x:=u]`, `cond(u,f) 0 → u`, `cond(u,f) (succ t) → f t`), position-tracked compatible closure `ReducesAt`, one-step `Reduces`, reflexive-transitive `ReducesStar`, and normal forms via `Relation.Normal`. | `Term.subst`, Mathlib `Relation.ReflTransGen`, `Cslib` `Relation.Normal`. | Compatible closure verified under all constructors; substitution invariance and truncation stability proved unconditionally. | FAITHFUL |
| Figure 1 (`fig:WST-rulesTraces`, `main.tex:1630–1783`) & Definition 6 (`main.tex:1791–1800`) | `Ctx`, `PreDeriv`, `PreDeriv.ValidRoot`, `PreDeriv.Valid`, `PreDeriv.NoInfWk`, `Derivation`, `Derivable`, `WTyped` | Contexts are duplicate-free sequences `List (Var × SimpleType)` with sequence-injection `Subset`; derivations are coinductive trees (`PFunctor.M`) without infinite consecutive `wk`. | Exact match to all 8 rules (`wk`, `var`, `abs`, `apVar`, `apNotVar`, `zero`, `succ`, `cond`), including `¬ s.isVar` on `apNotVar` and accessibility `NoInfWk`. | Mathlib `PFunctor.M`, `Acc`, `Term`. | Verified by constructing derivations for `sumTerm`, `omegaApp`, and `infSucc`. | FAITHFUL |
| `WTyped \ GTC` examples (`main.tex:1803–1806`) | `omegaApp`, `omegaApp_derivable`, `omegaApp_wTyped`, `omegaApp_not_inGTC`, `infSucc`, `infSucc_wTyped`, `infSucc_not_inGTC` | `n : ℕ`, `A : SimpleType` for `omegaApp n`; no extra binders. | `omegaApp n = omegaApp (n + 1) 0` derives `[] ⊢ omegaApp n : N^n → A` for every `A` and lies in `WTyped \ GTC`; `infSucc = succ(infSucc)` also lies in `WTyped \ GTC`. | `Derivation`, `WTyped`, `InGTC`. | Concrete coinductive terms and derivations prove strict inclusion `GTC ⊊ WTyped` and non-uniqueness of types in `WTyped`. | FAITHFUL |
| Definition 7 (Traces and GTC, `main.tex:1809–1825`) | `PreDeriv.TracePos`, `PreDeriv.TraceColor`, `PreDeriv.TraceStep`, `PreDeriv.InfBranch`, `PreDeriv.IsInfProgressingTrace`, `PreDeriv.SatisfiesGTC`, `Proof`, `Provable`, `InGTC` | `d : PreDeriv`, infinite branches `π : InfBranch d`. | Blue (stationary) and red (progressing) arrows match Figure 1 edge-for-edge; red progress occurs exclusively on the right premise of `cond` at `arg 0 → arg 0`; `Proof` requires an infinitely progressing trace tail along every infinite branch. | `PreDeriv`, `Derivation`. | Non-vacuously inhabited by `sumProof` (a genuine infinite cyclic proof with a red cycle) as well as all finite proofs. | FAITHFUL |
| Figure 2 (`fig:sum-proof`, `main.tex:1827–1860`) | `sumRaw`, `sumRaw_isRegular`, `sumTerm`, `sumProof`, `sumProof_judgement`, `sumTerm_inGTC`, `sumTerm_eval_numeral` | No extra binders (`m n : ℕ` for evaluation). | Regular term `Sum = λx:N. cond(x, λy:N. succ(Sum x y))` has cyclic `GTC` proof `[] ⊢ Sum : N → N → N` and evaluates `Sum m n →* m + n`. | `RowTerm.IsRegular`, `Proof`, `InGTC`, `ReducesStar`. | Non-degenerate cyclic `GTC` witness used to instantiate Theorems 1.1, 1.2, 2.1, and 2.2. | FAITHFUL |
| Theorem 1.1 (`thr:Uniqueness-SR` part 1 / `theorem-uniqueness-typing`, `main.tex:1863–1868`) | `uniqueness_of_types`, `uniqueness_of_types_same_ctx`, `existsUnique_type_of_closed`, `uniqueness_open_empty_ctx_counterexample`, `uniqueness_open_typed_ctx_counterexample` | For uniqueness: `Provable Γ₁ t A₁`, `Derivable Γ₂ t A₂`, and `Γ₁.Compatible Γ₂` (or `Γ₁ = Γ₂`). For existence + uniqueness across all `Γ`: `InGTC t` and `t.fv = ∅`. | Provable terms have unique types across any derivation whose context is compatible with `Γ₁` (hence agrees on `FV(t)`); closed `t ∈ GTC` has a unique provable type in every context `Γ`. | `Provable`, `Derivable`, `InGTC`, `Ctx`. | Open-term literal-statement counterexamples proved in both empty and typed-mismatch contexts; sharp repaired forms proved in full generality. | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Theorem 1.2 (`thr:SR`, `main.tex:1869–1871`) | `subject_reduction_at`, `subject_reduction`, `subject_reduction_star` | `Provable Γ t A` and `ReducesAt t p t'` (or `Reduces t t'` / `ReducesStar t t'`); no extra binders. | `Provable Γ t' A` (preserves context, type, validity, `NoInfWk`, and `GTC`). | `Provable`, `ReducesAt`, `Reduces`, `ReducesStar`, `Proof.substNonVar`, `Proof.substVar`. | Handles both `apVar` (variable substitution) and `apNotVar` (non-variable substitution) without collapsing proofs or narrowing contexts. | FAITHFUL |
| Definition 8 (`def:cond-convergence`, `main.tex:1886–1900`) | `TransfReduction`, `Term.condDepth`, `IsCondConvergent`, `IsStronglyConvergent`, `isCondConvergent_imp_isStronglyConvergent`, `exists_stronglyConvergent_not_condConvergent` | Universe-polymorphic ordinal `α : Ordinal.{u}` and `R : TransfReduction α`. | `cond`-depth counts right-branch steps through `cond`; `cond`-convergence requires `condDepth → ∞` at every limit `λ ≤ α`; implies strong convergence, while the converse fails. | Mathlib `Ordinal`, `Order.IsSuccLimit`, `Filter.Tendsto`, `MetricSpace Term`. | Both implication and strict separation (`exists_stronglyConvergent_not_condConvergent`) proved unconditionally. | FAITHFUL |
| Theorem 2.1 (`thr:main` part 1 / `thr:main-2`, `main.tex:1902–1909`) | `cond_convergent_of_inGTC`, `strong_convergence_of_inGTC`, `sumTerm_strong_convergence` | `ht : InGTC t`, arbitrary universe-polymorphic `α : Ordinal.{u}`, `R : TransfReduction α`, `h0 : 0 < α`, `hstart : R.term 0 h0 = t`. | `IsCondConvergent R` and `IsStronglyConvergent R`. | `InGTC`, `TransfReduction`, `IsCondConvergent`, `IsStronglyConvergent`, `KripkeRed`, `fundamental_lemma`. | Proved via Kripke logical relations and GTC infinite-branch contradiction; instantiated on `sumTerm`. | FAITHFUL |
| Theorem 2.2 (`thr:main` part 2 / `thr:main-3`, `main.tex:1910–1916`) | `min_cond_depth_le_omega`, `min_cond_depth_limit_isNormalForm`, `min_cond_depth_term_omega_isNormalForm`, `exists_min_cond_depth_normalForm`, `closed_nat_min_cond_depth_finite`, `closed_nat_min_cond_depth_numeral`, `exists_closed_nat_min_cond_depth_numeral`, `sumTerm_two_three_min_cond_depth_finite` | `ht : InGTC t` (or `hp : Provable Ctx.empty t .nat`), `α : Ordinal.{u}`, `R : TransfReduction α`, `h0 : 0 < α`, `hstart : R.term 0 h0 = t`, `hmin : R.IsMinCondDepth`. | Any min-`cond`-depth reduction out of `t ∈ GTC` has length `α ≤ ω + 1` and converges at `ω` to a normal form (and such a terminating reduction exists); for closed `[] ⊢ t : N`, every min-`cond`-depth reduction is strictly finite (`α < ω`) and terminates in a numeral `succ^m(0)`. | `InGTC`, `Provable`, `TransfReduction.IsMinCondDepth`, `IsNormalForm`, `Term.numeral`, `Ordinal.omega0`. | Covers both universal bounds for arbitrary min-`cond`-depth reductions and existence of maximal terminating reductions; instantiated on `sumTerm 2 3` yielding numeral `5`. | FAITHFUL |

## Formalization Notes

Two minor edge-case slips in the literal wording of `main.tex`
(`arXiv:2606.23573`) are documented and sharply repaired below, together with compiling
counterexample witnesses proved under standard Lean axioms.

1. **Definition 4, Clause 3 (`def:substitution`, `main.tex:1595`)**: The literal freshness side
   condition reads *"for the first $z \notin \{y\} \cup \mathrm{FV}(t) \cup \mathrm{FV}(s)$"*,
   omitting the substituted variable $x$. When $x$ is not free in $t$ or $s$ and $x \neq y$,
   choosing $z = x$ causes the outer substitution $[x := s]$ to capture the freshly renamed binder
   variable $z$.
   - **Witness**: `Papers.arxiv_2606_23573.Term.def_substitution_clause3_capture_witness`
     (`Substitution.lean`) exhibits `x = 0`, `y = 1`, `t = var 1`, `s = zero`, where `z = 0`
     satisfies `z ∉ {y} ∪ t.fv ∪ s.fv`, yet `λz:N. (t[y:=z])[x:=s]` evaluates to `λ0:N. 0` instead
     of the capture-avoiding result `(λ1:N. 1)[0:=0] = λ1:N. 1`.
   - **Repair**: Require `z ∉ {x, y} ∪ t.fv ∪ s.fv` (`Papers.arxiv_2606_23573.Term.subst_abs`),
     matching standard capture-avoiding substitution on `FinVarTerm / =^∞_α`.

2. **Theorem 1.1 (`thr:Uniqueness-SR` part 1 / `theorem-uniqueness-typing`, `main.tex:1865–1868`)**:
   The literal wording states *"Let $t \in \mathrm{GTC}$, then: (1) For all $\Gamma$, there exists
   a unique type $A$ such that some $\Gamma \vdash t : A$ is provable."* This quantifies over an
   arbitrary context $\Gamma$ even when $t$ is open: if $\mathrm{FV}(t) \not\subseteq
   \mathrm{dom}(\Gamma)$, or if $\Gamma$ assigns an incompatible type to a free variable of $t$,
   then no type $A$ is provable in $\Gamma$.
   - **Witnesses**:
     - `Papers.arxiv_2606_23573.uniqueness_open_empty_ctx_counterexample` (`Uniqueness.lean`)
       shows `Term.var 0 ∈ GTC` (provable in `[0 : N]`) has no provable type in `Ctx.empty`.
     - `Papers.arxiv_2606_23573.uniqueness_open_typed_ctx_counterexample` (`Uniqueness.lean`)
       shows `Term.succ (Term.var 0) ∈ GTC` (provable in `[0 : N]`) has no provable type in the
       context `[0 : N → N]`.
   - **Repair**: Both sharp statements are proved in `Uniqueness.lean`:
     - **Uniqueness across compatible contexts** (`Papers.arxiv_2606_23573.uniqueness_of_types`,
       and `uniqueness_of_types_same_ctx`): if `Γ₁ ⊢ t : A₁` is provable in `GTC`, `Γ₂ ⊢ t : A₂`
       is any derivation in `WTyped`, and `Γ₁.Compatible Γ₂` (no variable is assigned conflicting
       types in `Γ₁` and `Γ₂`), then `A₁ = A₂`.
     - **Existence and uniqueness for all contexts when $t$ is closed**
       (`Papers.arxiv_2606_23573.existsUnique_type_of_closed`): if `t ∈ GTC` and `t.fv = ∅`,
       then for every context `Γ`, there exists a unique type `A` such that `Γ ⊢ t : A` is
       provable.
