# Normalization by Evaluation with Substitutions as Operations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jason Z. S. Hu**, *"Normalization by Evaluation with Substitutions as
Operations"*, `arXiv:2610.21131v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor statement discrepancies encountered while formalizing Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"*, `arXiv:2610.21131v1`, together
with their compiling counterexamples and amended formulations in `namespace Papers.arxiv_2610_21131`.
In each case, the paper's surrounding proofs indicate the intended condition or premise.

---

### 1. Missing `x = n` Boundary Condition in `\label{lem:qn-index}` (`sec_syn.tex:418, 424`)

- **Compiled source location (`arXiv:2610.21131v1`)**: Section 2.5, Lemma `\label{lem:qn-index}`
  (*Action of $q^n$ on Indices*), items (2) (`sec_syn.tex:418`) and (b) (`sec_syn.tex:424`).
- **Note**: Item (2) displays $q^n(\phi)(x) = \phi(0) + x$ and item (b) displays
  $q^n(\Uparrow)(x) = x + 1$ without stating the index hypothesis $x = n$ (between item (1) for
  $x < n$ and item (3) for $x > n$). Both the proof of Lemma `\label{lem:qn-index}`
  (`sec_syn.tex:431, 438`) and the companion substitution statement Lemma
  `\label{lem:qn-subst-index}`(2) (`sec_syn.tex:451`) treat the boundary case $x = n$.
- **Lean counterexample**: `Papers.arxiv_2610_21131.wkQN_eq_printed_counterexample` in
  `Papers/arxiv_2610_21131/SyntaxOps.lean` shows at $n = 1, x = 0, \phi = \Uparrow$ that
  `wkQN 1 wkShift 0 = 0`, whereas `wkShift 0 + 0 = 1` and `0 + 1 = 1`.
- **Amended Lean statements**: `Papers.arxiv_2610_21131.wkQN_eq` and
  `Papers.arxiv_2610_21131.wkQN_shift_eq` (at $x = n$), alongside general $n \le x$ forms
  `wkQN_ge` and `wkQN_shift_ge` in `Papers/arxiv_2610_21131/SyntaxOps.lean`.

---

### 2. Same-Motive Restriction in Displayed `Rec-Cong` (`sec_rules.tex:322–329`) and `\label{lem:fund-rec}` (`sec_comp.tex:4635–4641`)

- **Compiled source location (`arXiv:2610.21131v1`)**: Section 3.7, inference rule `\textsc{Rec-Cong}`
  (`sec_rules.tex:322–329`), and Section 6.15, Lemma `\label{lem:fund-rec}`
  (`sec_comp.tex:4635–4641`).
- **Note**: In `\textsc{Rec-Cong}`, the displayed premise is $\Gamma, x : \mathsf{Nat} \vdash T : \mathsf{Ty}_i$
  and both sides of the conclusion share the identical syntactic motive $T$:
  $$\Gamma \vdash \mathsf{elim}_{\mathsf{Nat}}\;(x.\,T)\;z\;(x, y.\,s)\;t \approx \mathsf{elim}_{\mathsf{Nat}}\;(x.\,T)\;z'\;(x, y.\,s')\;t' : T[t/x].$$
  However, substitution equivalence preservation (`\label{lem:subst-equiv-preserves}`,
  `sec_props.tex:969, 1003` — where $T[q(\sigma)]$ and $T[q(\sigma')]$ differ syntactically),
  one-sided substituted semantic recursion (`\label{lem:sem-rec-subst}`, `sec_comp.tex:4096`),
  and neutral recursor readback soundness (`\label{lem:fund-sound-rec-helper}`,
  `sec_sound.tex:3717, 3767` — where $T[q(\sigma)]$ reduces during motive readback to $W_T$)
  all require congruence across judgmentally equal motives $\Gamma, x : \mathsf{Nat} \vdash T \approx T' : \mathsf{Ty}_i$.
  Similarly, `\label{lem:fund-rec}` (`sec_comp.tex:4635–4641`) assumes heterogeneous
  $\Gamma, x : \mathsf{Nat} \vDash T \approx T' : \mathsf{Ty}_i$ in its hypothesis while writing $T$
  on both sides of the displayed conclusion.
- **Lean counterexample**: `Papers.arxiv_2610_21131.sameMotive_soundness_counterexample` in
  `Papers/arxiv_2610_21131/SameMotiveCounterexample.lean` (over the literal judgment system
  `(CtxWfSameMotive, TypingSameMotive, SubtypingSameMotive, TermEqSameMotive)` defined in
  `Papers/arxiv_2610_21131/SameMotiveReduction.lean`) proves on
  $\Gamma = [\mathsf{Nat}]$, $t = \mathsf{elim}_{\mathsf{Nat}}\;(x.\,(\lambda y.\,\mathsf{Nat})\;x)\;\mathsf{zero}\;(x, y.\,\mathsf{zero})\;x_0$,
  and $T = \mathsf{Nat}$ that $\Gamma \vdash t : \mathsf{Nat}$ holds and $\mathsf{nbe}^{\mathsf{Nat}}_\Gamma(t)$
  evaluates to $\mathsf{elim}_{\mathsf{Nat}}\;(x.\,\mathsf{Nat})\;\mathsf{zero}\;(x, y.\,\mathsf{zero})\;x_0$,
  yet no normal form $w$ satisfies both $\mathsf{nbe}^{\mathsf{Nat}}_\Gamma(t) \searrow w$ and
  `TermEqSameMotive Γ t w .nat`, giving a counterexample to Theorem `\label{thm:soundness}` under same-motive `Rec-Cong`.
- **Amended Lean statements**: `Papers.arxiv_2610_21131.TermEq.recCong` (with same-motive
  corollary `TermEq.recCongSame`) in `Papers/arxiv_2610_21131/Rules.lean`, and
  `Papers.arxiv_2610_21131.semTermEq_rec` (with `semTermEq_rec_same`) in
  `Papers/arxiv_2610_21131/CompletenessRecRule.lean`.

---

### 3. Omitted Motive-Evaluation and Type-Readback Premises in Figure `\label{fig:readback}` Rule `Re-rec` (`sec_sem.tex:341–348`)

- **Compiled source location (`arXiv:2610.21131v1`)**: Section 5.6, Figure `\label{fig:readback}`,
  inference rule `\textsc{Re-rec}` (`sec_sem.tex:341–348`).
- **Note**: The displayed rule in Figure `\label{fig:readback}` lists four premises:
  `R^nf_n(↓^{A_z}(a_z)) ↘ w_z`, `⟦s⟧(ρ, ↑^N(ℓ_n)/x, ↑^A(ℓ_{n+1})/y) ↘ b_s`,
  `R^nf_{n+2}(↓^A(b_s)) ↘ w_s`, and `R^ne_n(e) ↘ u`, leaving `W_T` and `A_z` unbound in the
  conclusion `elim_Nat (x. W_T) w_z (x, y. w_s) u` and conflating `A_x = ⟦T⟧(ρ, ↑^N(ℓ_n)/x)` with
  `A_s = ⟦T⟧(ρ, su(↑^N(ℓ_n))/x)`. Later sections (`sec_comp.tex:3997–4006` and
  `sec_sound.tex:3716–3766`) spell out all eight premises explicitly.
- **Lean counterexample**: `Papers.arxiv_2610_21131.readNePrinted_not_det` in
  `Papers/arxiv_2610_21131/DomainAndEval.lean` shows that under the literal four-premise rule
  `ReadNePrinted`, a single neutral recursor `Dn.recN` reads back to distinct syntactic expressions
  (`WT = .nat` vs `WT = .ty 0`), giving a counterexample to neutral readback determinism (`\label{lem:det}`(6)).
- **Amended Lean statements**: Eight-premise `Papers.arxiv_2610_21131.ReadNe.recN` and determinism
  `Papers.arxiv_2610_21131.ReadNe.det` in `Papers/arxiv_2610_21131/DomainAndEval.lean`.

---

### 4. Implicit Neutral PER Self-Relatedness `e ≈ e ∈ Ne` in `\label{def:gluing-univ}` Rule `G-Ne` (`sec_sound.tex:104–108`)

- **Compiled source location (`arXiv:2610.21131v1`)**: Section 7.2, Definition `\label{def:gluing-univ}`
  (*Type Gluing Model $\mathcal{U}_i^\ast$*), rule `\textsc{G-Ne}` (`sec_sound.tex:104–108`).
- **Note**: The displayed premises of `\textsc{G-Ne}` write only `${\uparrow}^A(e) \in \mathrm{D}$,
  $P \Leftrightarrow \mathsf{Neu}_i^e$, and $\mathbf{El} \Leftrightarrow \mathsf{Neu}_i^e$, omitting
  $e \approx e \in \mathsf{Ne}$. In the proof of Lemma `\label{lem:gluing-implies-per}`
  (`sec_sound.tex:792–793`), the `\textsc{G-Ne}` case explicitly relies on "$e \approx e \in \mathsf{Ne}$
  from $\mathcal{U}_i^\ast$'s implicit assumption" to construct `${\uparrow}^A(e) \approx {\uparrow}^A(e) \in \mathcal{U}_i$.
- **Lean counterexample**: `Papers.arxiv_2610_21131.gNeWithoutPerNe_not_implies_per` in
  `Papers/arxiv_2610_21131/SoundnessGluingProps.lean` constructs a neutral recursor `e : Dn` with a
  stuck motive evaluation so that `.up .n e` satisfies `UnivGluingWithoutPerNe 0` while no relation
  `R` satisfies `UnivPer 0 (.up .n e) (.up .n e) R`.
- **Amended Lean statements**: `Papers.arxiv_2610_21131.UnivGluingAt.gNe` and
  `Papers.arxiv_2610_21131.UnivGluing.gNe` (requiring `PerNe e e`) in
  `Papers/arxiv_2610_21131/SoundnessGluing.lean`, together with
  `Papers.arxiv_2610_21131.UnivGluing.implies_per` in
  `Papers/arxiv_2610_21131/SoundnessGluingProps.lean`.

---

### 5. Typo `\textsf{Neu}_i^e` for `\Ne_i^N` in `\label{def:nat-term-pred}` Rule `GN-Ne` (`sec_sound.tex:183–185`)

- **Compiled source location (`arXiv:2610.21131v1`)**: Section 7.3, Definition
  `\label{def:nat-term-pred}` (*Natural Number Term Predicate $\mathsf{Nat}_i$*), rule
  `\textsc{GN-Ne}` (`sec_sound.tex:183–185`).
- **Note**: The displayed premise of `\textsc{GN-Ne}` writes
  $\Gamma \vdash t : S \;\circledR\; {\uparrow}^N(w) \in \mathsf{Neu}_i^e$ with an unbound neutral
  type $e$, which by Definition `\label{def:neu-term-pred}` (`sec_sound.tex:155`) would require
  $\Gamma \vdash S : \mathsf{Ty}_i \;\circledR\; \mathsf{Neu}_i^e$ even though $S$ is judgmentally
  equal to $\mathsf{Nat}$ rather than a neutral type. In all downstream proofs
  (`sec_sound.tex:1500, 1868, 2327`), `\textsc{GN-Ne}` is used with the neutral predicate
  $\Gamma \vdash t : S \;\circledR\; w \in \mathsf{Ne}_i^N$.
- **Lean counterexample**: `Papers.arxiv_2610_21131.gnNe_neuTermPred_counterexample` in
  `Papers/arxiv_2610_21131/SoundnessNbe.lean` proves that in $\Gamma = [\mathsf{Nat}]$, the fresh
  variable $x_0 : \mathsf{Nat}$ with semantic reflection ${\uparrow}^N(\ell_0)$ satisfies
  `NatTermPred 0 [.nat] (.var 0) .nat (.up .n (.var 0))`, whereas for every universe level $i$ and
  every semantic neutral $e \in \mathrm{D}_n$, `NeuTermPred i e [.nat] (.var 0) .nat (.up .n (.var 0))`
  is false.
- **Amended Lean statements**: `Papers.arxiv_2610_21131.NatValPred.ne` (using `NePred Γ t S w`)
  and `Papers.arxiv_2610_21131.NatTermPred` in `Papers/arxiv_2610_21131/SoundnessGluing.lean`.

## Source & Attribution

- **Title**: *Normalization by Evaluation with Substitutions as Operations*
- **Author(s)**: Jason Z. S. Hu
- **Copyright**: Copyright © 2026 Jason Z. S. Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21131 (`arXiv:2610.21131v1`); arXiv cs.PL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2–7 of `arXiv:2610.21131v1` inside `namespace Papers.arxiv_2610_21131`
under standard Lean axioms, with no external axioms or conditional assumptions:

- **Operational de Bruijn syntax (Section 2)**: raw expressions `Exp` for Martin-Löf Type Theory
  with natural numbers `Nat`, dependent function types `Π(x : S). T`, and a cumulative hierarchy of
  Russell universes `Ty_i`; weakenings `Wk : ℕ → ℕ` and substitutions `Subst : ℕ → Exp` as
  meta-level operations rather than explicit-substitution syntax; lifting `q^n`, embedding
  `wkToSubst`, and all functorial, categorical, and commutation identities.
- **Typing, subtyping, equational theory, and syntactic metatheory (Sections 3–4)**: mutually
  inductive judgments `(CtxWf, Typing, Subtyping, TermEq)`, weakening preservation, substitution
  typing `SubstTyping` and preservation, presupposition (`Typing.presup`, `TermEq.presup`,
  `Subtyping.presup`), `Π`-inversion, substitution equivalence `SubstEquiv`, and the domain-annotated
  induction bridge `judge_mutual_ind_with_app_wf` for two-premise `TermEq.appCong`. Because
  `Subst := ℕ → Exp` is total on `ℕ`, semantic lifting of general syntactic substitutions
  (`SubstTyping.semSubstEq`, `SubstEquiv.semSubstEq`) tracks variable behavior on out-of-domain
  indices `x ≥ |Δ|` (witnessed sharp by `substTyping_unconstrained_not_semSubstEq`), while concrete
  substitution constructors (`substSingle`, `substDouble`, `recStepMotiveSubst`) discharge this
  condition unconditionally.
- **Semantic domain, big-step evaluation, readback, and computable NbE (Section 5)**: domain values
  `D`, neutrals `Dn`, normal forms `Df`, big-step relations `(Eval, EvalApp, EvalRec)` and readback
  `(ReadNf, ReadTy, ReadNe)`, determinism, `InitEnv`, relational `Nbe`, and fuel-bounded computable
  interpreters (`evalFuel`, `readNfFuel`, `initEnvFuel`, `nbeFuel`, `computeNbe`).
- **Completeness via Partial Equivalence Relations (Section 6)**: readback base PERs, `PerNat`,
  well-founded universe PER hierarchy `UnivPer` (`𝒰_i`) with cumulativity and semantic subtyping
  `SemSubty` (`<:_i`), PER realizability, context PER `CtxPer`, four-value semantic judgments
  (`RelFour`, `SemWk`, `SemSubstEq`, `SemTermEq`, `SemSubtyJudge`, `SemCtxWf`), all semantic typing,
  recursion, `β`/`η`, and subtyping lemmas, the Fundamental Theorem of Completeness
  (`fundamental_completeness`), and Completeness of NbE (`completeness_of_nbe`, `TermEq.nbe_eq`).
- **Soundness via Kripke Gluing and Decidability of Equality (Section 7)**: Kripke weakenings
  `KripkeWk` (compositions of `⇑`), stratified unary Kripke type gluing `UnivGluing` (`𝒰_i^*`),
  context gluing `CtxGluing`, Kripke monotonicity, PER projection, syntactic escape, functionality,
  cumulativity, judgmental-equality and subtyping transfer, gluing realizability
  (`UnivGluing.realizability`), initial environment validity (`CtxGluing.initEnv_valid`), all
  semantic typing rules (`SemTyping`), the Fundamental Theorem of Soundness
  (`fundamental_soundness`), Soundness of NbE (`soundness_of_nbe`), computable total normalizer
  `nbeCompute`, and computable decidability of judgmental equality (`decideTermEq`,
  `termEq_iff_nbeCompute_eq`).

Five minor statement discrepancies in `arXiv:2610.21131v1` and their compiling counterexamples are
recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2610.21131v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1–§2.5 (`sec_syn.tex`) | `Papers/arxiv_2610_21131/Syntax.lean` | `Exp`, `Ctx`, `Wk`, `Subst`, `wkToSubst`, `Exp.wk_wk`, `Exp.wk_eq_subst_wkToSubst`, `Exp.subst_id` |
| §2.5–§2.6 (`sec_syn.tex`) | `Papers/arxiv_2610_21131/SyntaxOps.lean` | `wkQN_lt`, `wkQN_eq`, `wkQN_gt`, `wkQN_eq_printed_counterexample`, `Exp.subst_subst`, `Exp.subst_substQ_substSingle`, `recStepMotiveSubst` |
| §3 (`sec_rules.tex`) | `Papers/arxiv_2610_21131/Rules.lean` | `CtxLookup`, `CtxWf`, `Typing`, `Subtyping`, `TermEq`, `judge_mutual_ind`, `Typing.pi_inv`, `TermEq.recCong` |
| §4.1 (`sec_props.tex:1–182`) | `Papers/arxiv_2610_21131/RulesWk.lean` | `WkTyping`, `wkTyping_id`, `wkTyping_shift`, `wkTyping_q`, `wkTyping_comp`, `Typing.wk`, `TermEq.wk` |
| §4.2–§4.3 (`sec_props.tex:183–620`) | `Papers/arxiv_2610_21131/SyntacticProps.lean` | `SubstTyping`, `substTyping_ext`, `substTyping_q`, `substTyping_comp`, `Typing.subst`, `TermEq.subst` |
| §4.4–§4.6 (`sec_props.tex:621–1240`) | `Papers/arxiv_2610_21131/SubstEquiv.lean` | `SubstEquiv`, `Typing.presup`, `TermEq.presup`, `Subtyping.presup`, `Typing.substEquiv`, `TermEq.substEquiv` |
| §3.7 / §4.5 (`App-Cong` bridge) | `Papers/arxiv_2610_21131/AnnotatedEquiv.lean` | `judge_mutual_ind_with_app_wf` |
| §5 (`sec_sem.tex`) | `Papers/arxiv_2610_21131/DomainAndEval.lean` | `D`, `Dn`, `Df`, `Eval`, `EvalApp`, `EvalRec`, `ReadNf`, `ReadTy`, `ReadNe`, `Eval.det`, `ReadNf.det`, `InitEnv`, `Nbe`, `readNePrinted_not_det` |
| §5, §7.10 (computable fuel execution) | `Papers/arxiv_2610_21131/NbeCompute.lean` | `evalFuel`, `readNfFuel`, `initEnvFuel`, `nbeFuel`, `evalFuel_mono`, `nbeFuel_mono` |
| §5, §7.10 (fuel soundness & completeness) | `Papers/arxiv_2610_21131/NbeComputeBridge.lean` | `evalFuel_sound`, `nbeFuel_sound`, `Nbe.exists_nbeFuel`, `nbe_iff_exists_nbeFuel`, `computeNbe` |
| §6.1–§6.5 (`sec_comp.tex:1–482`) | `Papers/arxiv_2610_21131/CompletenessPer.lean` | `PerNf`, `PerNe`, `PerTy`, `PerNat`, `UnivPer`, `SemSubty`, `UnivPer.cumul`, `SemSubty.cumul` |
| §6.6–§6.7 (`sec_comp.tex:483–1192`) | `Papers/arxiv_2610_21131/CompletenessUnivPer.lean` | `UnivPer.functional`, `UnivPer.symm`, `UnivPer.trans`, `SemSubty.respects`, `UnivPer.realizability`, `UnivPer.readback_nf`, `UnivPer.readback_ty` |
| §6.8 (`sec_comp.tex:1195–1614`) | `Papers/arxiv_2610_21131/CompletenessCtxPer.lean` | `CtxExtPer`, `CtxPer`, `CtxSubty`, `CtxPer.functional`, `CtxPer.symm`, `CtxPer.trans`, `CtxSubty.respects`, `CtxPer.init_in_per` |
| §6.9 (`sec_comp.tex:1615–1794`) | `Papers/arxiv_2610_21131/CompletenessJudgments.lean` | `RelFour`, `SemWk`, `SemSubstEq`, `SemTermEq`, `SemSubtyJudge`, `SemCtxWf`, `SemCtxWf.ctxPer` |
| §6.10–§6.12 (`sec_comp.tex:1795–2650`) | `Papers/arxiv_2610_21131/CompletenessSubst.lean` | `semSubstEq_of_semWk`, `semSubstEq_id`, `semSubstEq_shift`, `semSubstEq_ext`, `semSubstEq_q`, `SemTermEq.symm`, `SemTermEq.trans` |
| §6.13–§6.14 (`sec_comp.tex:2651–3267`) | `Papers/arxiv_2610_21131/CompletenessRules.lean` | `semTermEq_ty_wf`, `semTermEq_nat_wf`, `semTermEq_pi_wf`, `semTermEq_var_lookup`, `semTermEq_var` |
| §6.15 (`sec_comp.tex:3268–3782, 4849–4914`) | `Papers/arxiv_2610_21131/CompletenessIntroElim.lean` | `semTermEq_ze`, `semTermEq_su`, `semTermEq_lam`, `semTermEq_app`, `semTermEq_subsump` |
| §6.15 (`sec_comp.tex:3783–4633`) | `Papers/arxiv_2610_21131/CompletenessRec.lean` | `SemTermEq.conv_ty`, `semRec`, `semRecSubst` |
| §6.15 (`sec_comp.tex:4635–4848`) | `Papers/arxiv_2610_21131/CompletenessRecRule.lean` | `semTermEq_rec`, `semTermEq_rec_same` |
| §6.16–§6.17 (`sec_comp.tex:4915–5252, 5506–5855`) | `Papers/arxiv_2610_21131/CompletenessBetaSub.lean` | `semTermEq_beta`, `semTermEq_eta`, `semTermEq_rec_ze`, `semSubtyJudge_univ`, `semSubtyJudge_pi`, `semSubtyJudge_trans`, `semSubtyJudge_eq` |
| §6.16, §6.18–§6.19 (`sec_comp.tex:5253–5504, 5856–5930`) | `Papers/arxiv_2610_21131/CompletenessComp.lean` | `semTermEq_rec_su`, `fundamental_completeness`, `SubstTyping.semSubstEq`, `substTyping_unconstrained_not_semSubstEq`, `TermEq.exists_common_nbe`, `TermEq.nbe_eq`, `completeness_of_nbe` |
| §3.7 (`Rec-Cong` literal variant) | `Papers/arxiv_2610_21131/SameMotiveReduction.lean` | `CtxWfSameMotive`, `TypingSameMotive`, `TermEqSameMotive`, `eraseMotives`, `ParBeta` |
| §3.7 / §7.9 (`Rec-Cong` refutation) | `Papers/arxiv_2610_21131/SameMotiveCounterexample.lean` | `sameMotive_soundness_counterexample` |
| §7.1–§7.3 (`sec_sound.tex:1–293`) | `Papers/arxiv_2610_21131/SoundnessGluing.lean` | `KripkeWk`, `UnivGluing`, `NeuTypePred`, `NatTypePred`, `NatTermPred`, `PiTypePred`, `PiTermPred`, `UnivTypePred`, `UnivTermPred`, `NfPred`, `NePred`, `GluBotTm`, `GluTopTy`, `GluTopTm` |
| §7.4–§7.5 (`sec_sound.tex:294–1120`) | `Papers/arxiv_2610_21131/SoundnessGluingProps.lean` | `CtxGluing`, `SemCtxGluing`, `UnivGluing.mono_ty`, `UnivGluing.mono_tm`, `CtxGluing.mono`, `UnivGluing.implies_per`, `gNeWithoutPerNe_not_implies_per`, `UnivGluing.typ_escape`, `UnivGluing.functional` |
| §7.5 (`sec_sound.tex:1120–1600, 2230–2580`) | `Papers/arxiv_2610_21131/SoundnessCumul.lean` | `UnivGluing.respects_eq`, `UnivGluing.ne_enters_el`, `UnivGluing.el_enters_nf`, `UnivGluing.ty_readback`, `UnivGluing.exists_cumul`, `UnivGluing.cumul`, `CtxGluing.functional` |
| §7.5–§7.7 (`sec_sound.tex:1600–2675`) | `Papers/arxiv_2610_21131/SoundnessRealizability.lean` | `UnivGluing.transfer_level`, `UnivGluing.of_univPer`, `UnivPer.exists_gluing`, `UnivGluing.subty_tm_transfer`, `UnivGluing.realizability`, `CtxGluing.initEnv_valid`, `SemTyping` |
| §7.7 (`sec_sound.tex:2676–3500`) | `Papers/arxiv_2610_21131/SoundnessRules.lean` | `semCtxGluing_emp`, `semCtxGluing_ext`, `semTyping_var`, `semTyping_u_wf`, `semTyping_n_wf`, `semTyping_pi_wf`, `semTyping_ze`, `semTyping_su`, `semTyping_lam`, `semTyping_app` |
| §7.7 (`sec_sound.tex:3501–3912`) | `Papers/arxiv_2610_21131/SoundnessElim.lean` | `semTyping_rec_helper`, `semTyping_rec`, `semTyping_subsump` |
| §7.8–§7.10 (`sec_sound.tex:3913–4016`) | `Papers/arxiv_2610_21131/SoundnessNbe.lean` | `fundamental_soundness`, `soundness_of_nbe`, `nbeCompute`, `termEq_iff_nbeCompute_eq`, `decideTermEq`, `decidable_termEq`, `gnNe_neuTermPred_counterexample` |
| Umbrella export | `Papers/arxiv_2610_21131.lean` | Public re-export of the complete `Papers.arxiv_2610_21131` development |
