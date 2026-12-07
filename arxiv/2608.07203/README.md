# `arXiv:2608.07203` — Embedding Modal Logics into Logics of Bunched Implications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main_archive_version.tex` (`arXiv:2608.07203v1`, lines 1–1468). Every mathematical discrepancy below is accompanied by compiling Lean refutations and amended theorems inside `namespace Papers.arxiv_2608_07203`, summarized by `compiled_errata_counterexamples_summary` in [ErrataCounterexamples.lean](Papers/arxiv_2608_07203/ErrataCounterexamples.lean).

---

### 1. Section 3 — Reverse Translation Cancellation (`Proposition 3.4` and `Theorem 3.2`)

#### 1.1 Cancellation claim (`Proposition 3.4`, L334–337, proof L414–436)
- **Source statement**: `Proposition 3.4` asserts that $\vdash_{\mathbf{S4}} \alpha \leftrightarrow [t(\alpha)]'$ for every $\mathbf{S4}$-formula $\alpha$. In the proof (`L431`), after showing $[t(\Box\beta)]' = \top \to (\Box\beta \lor \beta)$ under the induction hypothesis, the text invokes the $\mathbf{S4}$ axiom $\Box\beta \to \beta$ to deduce $\vdash_{\mathbf{S4}} (\Box\beta \lor \beta) \leftrightarrow \Box\beta$.
- **Note**: In classical propositional logic combined with $\Box\beta \to \beta$, one obtains $\vdash_{\mathbf{S4}} (\Box\beta \lor \beta) \leftrightarrow \beta$, not $\Box\beta$. Consequently `[t(\alpha)]'` erases all modal operators rather than reconstructing $\alpha$, and similarly $\vdash_{\mathbf{S4}} [t(Ax)]' \psi$ does not in general imply $\vdash_{\mathbf{S4}} Ax \mid \psi$.
- **Lean counterexamples** ([Embedding.lean](Papers/arxiv_2608_07203/Embedding.lean)):
  - `not_s4_toModal_toBBI_iff`: $\not\vdash_{\mathbf{S4}} \Box p_0 \leftrightarrow [t(\Box p_0)]'$ on the 2-world reflexive-transitive frame `(Bool, Set.univ)` with $V(p_0) = \{\mathrm{false}\}$ (and `not_s4_toModal_toBBI_iff_of_nonempty` for every `[Nonempty K]`).
  - `not_s4_box_or_self_iff_box`: $\not\vdash_{\mathbf{S4}} (\Box p_0 \lor p_0) \leftrightarrow \Box p_0$.
  - `not_modal_toModal_toBBI_Ax_elim`: taking $Ax = \{\neg \Box p_0\}$ gives $\vdash_{\mathbf{S4} + [t(Ax)]'} \neg p_0$ while $\not\vdash_{\mathbf{S4} + Ax} \neg p_0$.
- **Amended theorems** ([Embedding.lean](Papers/arxiv_2608_07203/Embedding.lean)):
  - `stripModal` erases $\Box$ and $\Diamond$; `toModal_toBBI_iff_stripModal` proves $\vdash_{\mathbf{S4}} [t(\alpha)]' \leftrightarrow \mathrm{stripModal}(\alpha)$ for all $\alpha$, `toModal_toBBI_iff_of_modalFree` recovers $\vdash_{\mathbf{S4}} \alpha \leftrightarrow [t(\alpha)]'$ for modal-free formulas, and `toBBI_faithful_ext` / `toBBI_iff_ext` establish full faithfulness via canonical-model completeness (`s4_complete`) and rooted preorder resource frames (`ResourceFrame.ofRootedPreorder`).

#### 1.2 Typographical slip in `Theorem 3.2` (L315–318)
- **Note**: Line 317 prints "If $\vdash_{\mathbf{S4}} \alpha$ then $\vdash_{\mathbf{S4}} t(\alpha)$" instead of $\vdash_{\mathbf{BBI}} t(\alpha)$. Formalized with the intended **BBI** conclusion as `toBBI_sound` and `toBBI_sound_ext` in [Embedding.lean](Papers/arxiv_2608_07203/Embedding.lean).

---

### 2. Section 4 & Appendix A.1 — `HBBI` and `HBBI*` Assumption Calculi

#### 2.1 Unrestricted premises in `HBBI` magic-wand rules (`Definition 4.6`, L535–587; `Lemma 4.10`, `Theorems 4.11(a), 4.15`, App. A.1 L1104–1132)
- **Source statement**: Rules 5 and 6 of `HBBI` (`L569–578`) allow an arbitrary premise multiset $\Gamma$ in $[\mathrel{-\mkern-6mu*} 1]$ and $[\mathrel{-\mkern-6mu*} 2]$ (unlike Rule 4 at `L561–564`, whose premises require empty context). In Appendix A.1 (`L1123`), the proof invokes an object-level equivalence $\vdash_{\mathbf{BBI}} ((\alpha_1 * \alpha_2) \to \alpha_3) \leftrightarrow (\alpha_1 \to (\alpha_2 \mathrel{-\mkern-6mu*} \alpha_3))$.
- **Note**: With unrestricted $\Gamma$ in Rule 6 (`HBBIRawDerives`), $p_0 \vdash \top \mathrel{-\mkern-6mu*} p_0$ follows from $p_0 \vdash (\top * \top) \to p_0$ (`hbbiRawDerives_box_var_of_var`), even though $\not\vdash_{\mathbf{BBI}} (p_0 \land \top) \to (\top \mathrel{-\mkern-6mu*} p_0)$ and $\not\vdash_{\mathbf{S4}} p_0 \to \Box p_0$. Moreover, the object-level equivalence cited at `L1123` fails in **BBI**.
- **Lean counterexamples** ([HS4AndHBBI.lean](Papers/arxiv_2608_07203/HS4AndHBBI.lean)):
  - `not_bbiDerives_sep_imp_iff_imp_wand`: $\not\vdash_{\mathbf{BBI}} ((\top * \top) \to p_0) \leftrightarrow (\top \to (\top \mathrel{-\mkern-6mu*} p_0))$.
  - `not_hbbiRawDerives_completes_b1`: refutes `Lemma 4.10` at $\Gamma = [p_0]$, $\alpha = \top \mathrel{-\mkern-6mu*} p_0$.
  - `not_hbbiRawDerives_deduction`: refutes `Theorem 4.11(a)` at $\Gamma = []$, $\alpha = p_0$, $\beta = \top \mathrel{-\mkern-6mu*} p_0$.
  - `not_hs4_iff_hbbiRaw`: refutes `Theorem 4.15` at $\Gamma = [p_0]$, $\alpha = \Box p_0$.
- **Amended theorems** ([HS4AndHBBI.lean](Papers/arxiv_2608_07203/HS4AndHBBI.lean)): Restricting Rules 5 and 6 to empty-context premises (`HBBIDerives`, matching Rule 4) proves `lemma_HBBI_a`, `HBBI_Completeness_b1`, `deduction_theorem_hbbi`, `detachment_hbbi`, `HBBI_Completeness_b2`, `hbbi_complete`, and `hs4_iff_hbbi`, while separating `HBBIDerives` from `HBBIRawDerives` (`not_hbbiDerives_box_var_of_var`).

#### 2.2 Unrestricted rules and missing $\varnothing_{Mult}$ axiom in `HBBI*` (`Definition 4.7`, L589–660; `Theorem 4.11(c)`, `Lemma 4.13`)
- **Source statement**: `Definition 4.7` leaves $\Gamma$ unrestricted in Rules 7–8 (`L636–645`) and omits an axiom rule for $\varnothing_{Mult}$ (whose translation under `Definition 4.9`, `L677`, is $\mathcal{T}(\varnothing_{Mult}) = I$).
- **Note**: In the verbatim system (`HBBIBunchRawDerives`), Rule 8 again derives $p_0 \vdash t(\Box p_0)$ despite $\not\vdash_{\mathbf{BBI}} p_0 \to t(\Box p_0)$, while every raw derivation from a formula-leaf-free bunch is already a theorem of **BBI** (`hbbiBunchRawDerives_bbiDerives_of_hasFormulaLeaf_false`), so neither $\varnothing_{Mult} \vdash I$ nor $\varnothing_{Mult} \vdash p_0 \mathrel{-\mkern-6mu*} p_0$ is derivable.
- **Lean counterexamples** ([Bunches.lean](Papers/arxiv_2608_07203/Bunches.lean)):
  - `not_hbbiBunchRawDerives_wand2_sound`: $p_0 \vdash t(\Box p_0)$ in `HBBIBunchRawDerives` while $\not\vdash_{\mathbf{BBI}} \mathcal{T}(p_0) \to t(\Box p_0)$.
  - `not_hbbiBunchRawDerives_emptyMult_unitI`: $\varnothing_{Mult} \not\vdash I$ in `HBBIBunchRawDerives` (counterexample to `Lemma 4.13` on the 2-element XOR frame `twoElemXorFrame`).
  - `not_hbbiBunchRawDerives_deduction_mult`: $(p_0, \varnothing_{Mult}) \vdash p_0$ holds whereas $\varnothing_{Mult} \not\vdash p_0 \mathrel{-\mkern-6mu*} p_0$ (counterexample to `Theorem 4.11(c)`).
- **Amended theorems** ([Bunches.lean](Papers/arxiv_2608_07203/Bunches.lean)): Restricting Rules 7–8 to premise context $\varnothing_{Add}$ and adding $\varnothing_{Mult} \vdash I$ (`HBBIBunchDerives`) yields `lemma_HBBI_star_a`, `HBBI_Weakening_lemma`, `HBBI_Contraction_lemma`, `HBBI_star_Completeness_b1`, `deduction_theorem_hbbi_star_add`, `deduction_theorem_hbbi_star_mult`, `detachment_hbbi_star_{add,mp_mult,mult}`, `HBBI_star_Completeness_b2`, and `hbbi_star_complete`.

#### 2.3 Minor typographical slips in Section 4 & Appendix A.1
- `Observation 4.4` (`L502`): writes $\mathbf{T}(\Gamma)$ for $\bigwedge \Gamma$ (`hs4_complete`).
- `Appendix A.1` (`L1060`): prints "rule 5 of HBBI" (meaning rule 3) and writes $\vdash_{\mathbf{HBBI}} \beta$ instead of $\vdash_{\mathbf{HBBI}} \alpha$.
- `Appendix A.1` (`L1066`): writes $\beta \to \gamma$ and $\delta \to \epsilon$ instead of $\beta \to \delta$ and $\gamma \to \epsilon$ in the premise formulas.
- `Appendix A.1` (`L1104`): labels the proof "Proof of Lemma 4.3" instead of "Proof of Lemma 4.10".
- `Appendix A.1` (`L1213`): omits $\alpha$ in $\alpha \to ((\alpha * \alpha') \to \alpha)$ and writes rule 5 instead of rules 7/8/3 in one step; `L1240` prints $\to$ for $\mathrel{-\mkern-6mu*}$ in the conclusion; `L1247` refers to rule 2 (weakening) rather than rule 3 (contraction).

---

### 3. Section 5 — Generalised Embedding and Table 1 Frame Correspondences

#### 3.1 Generalised Embedding (`Proposition 5.1`, `L762`, and `Observation 5.2`, `L768–781`)
- **Source statement**: `Proposition 5.1` states that if $\vdash_{\mathbf{S4} + \alpha} [\beta]'$, then $\Gamma \vdash_{\mathbf{S4} + Ax + [\beta]'} \alpha$ iff $t(\Gamma) \vdash_{\mathbf{BBI} + t(Ax) + \beta} t(\alpha)$.
- **Note**:
  1. Allowing the side condition $\vdash_{\mathbf{S4} + \alpha} [\beta]'$ to depend on $\alpha$ permits inconsistent axioms $\beta$ whenever $\alpha = \bot$, violating forward soundness.
  2. Even strengthening the side condition to $\vdash_{\mathbf{S4}} [\beta]'$, forward soundness holds unconditionally, but converse faithfulness fails whenever $\beta$ is not $t$-conservative over $\mathbf{BBI} + t(Ax)$ (for example, `*-elimination` and `BBI.Tot` from `Observation 5.2`).
- **Lean counterexamples** ([GeneralisedEmbedding.lean](Papers/arxiv_2608_07203/GeneralisedEmbedding.lean)):
  - `not_generalised_embedding_literal_precond`: at $\alpha = \bot$, $\beta = p_0 * \neg p_0$, both $\vdash_{\mathbf{S4}+\alpha}[\beta]'$ and $\vdash_{\mathbf{S4}+[\beta]'} \alpha$ hold, whereas $\nvdash_{\mathbf{BBI}+\beta} t(\alpha)$ (witnessed on `threeElemNonDetFrame`).
  - `not_generalised_embedding_starElim`: for `Observation 5.2`'s `*-elimination` instance $\beta = (p_0 * \top) \to p_0$ and $\alpha = p_0 \to \Box p_0$, $\vdash_{\mathbf{S4}} [\beta]'$ and $\vdash_{\mathbf{BBI}+\beta} t(\alpha)$ hold while $\nvdash_{\mathbf{S4}+[\beta]'} \alpha$.
  - `not_generalised_embedding_imp_wand`: $\beta = p_0 \to (\top \mathrel{-\mkern-6mu*} p_0)$, $\alpha = p_0 \to \Box p_0$.
  - `not_generalised_embedding_bbiTot`: for `Observation 5.2`'s `BBI.Tot` instance $\beta = \mathrm{bbiTot}\ t(\Box p_0)\ t(\Box \neg p_0)$ and $\alpha = \Diamond\Box p_0 \to \Box\Diamond p_0$, $\vdash_{\mathbf{S4}} [\beta]'$ and $\vdash_{\mathbf{BBI}+\beta} t(\alpha)$ hold while $\nvdash_{\mathbf{S4}+[\beta]'} \alpha$ (`not_s4Derives_s4_2_var`).
- **Amended theorems** ([GeneralisedEmbedding.lean](Papers/arxiv_2608_07203/GeneralisedEmbedding.lean)):
  - `generalised_embedding_sound` and `generalised_embedding_sound_of_s4` establish forward soundness under $\vdash_{\mathbf{S4} + Ax} [\beta]'$ and $\vdash_{\mathbf{S4}} [\beta]'$.
  - `generalised_embedding_iff_of_conservative` characterizes exact biconditional equivalence via $t$-conservativity of $\beta$ over $\mathbf{BBI} + t(Ax)$.
  - `iu_d_tConservative`, `generalised_embedding_iff_bbiIndivUnit`, and `generalised_embedding_iff_bbiDiv` prove unconditional equivalence for `BBI.iu` and `BBI.d` via `ResourceFrame.ofStrictRootedPreorder`.
- **Minor typographical note**: `Observation 5.2` (`L774`) omits `[-]'` around $\alpha$ and $\beta$ inside the right-hand side of `[BBI.Tot]'` (`obs_5_2_bbiTot`), and `Corollary 5.1` (`L803`) prints $\mathcal{F} \vDash \phi$ instead of $\mathcal{G} \vDash \phi$ (`inducedS4Rel_mem_class_iff`).

#### 3.2 `Table 1` `Symmetry` quantifier scope (L840)
- **Source statement**: For $\mathbf{S5}$, `Table 1` gives `Symmetry` as $\forall a, b.\; \exists m', m''.\; (a, m' \triangleright b) \Leftrightarrow (b, m'' \triangleright a)$.
- **Note**: Placing $\exists m', m''$ outside the biconditional allows setting $m' = m'' = e$, under which $(a, e \triangleright b) \iff a = b \iff (b, e \triangleright a)$ holds identically on every `ResourceFrame`.
- **Lean counterexamples** ([GeneralisedEmbedding.lean](Papers/arxiv_2608_07203/GeneralisedEmbedding.lean)):
  - `isSourceSymmetricRaw_always`: every `ResourceFrame M` satisfies `IsSourceSymmetricRaw`.
  - `exists_isSourceSymmetricRaw_not_s5`: the additive frame $(\mathbb{N}, +, 0)$ satisfies `IsSourceSymmetricRaw` and `IsTransitive` while falsifying $t(\alpha \to \Box\Diamond\alpha)$.
- **Formalized statement**: Distributing the existential quantifiers inside each side (`ResourceFrame.IsSymmetric`: $\forall a, b.\; (\exists m'.\; a, m' \triangleright b) \iff (\exists m''.\; b, m'' \triangleright a)$) yields the exact correspondence `isSymmetric_iff_validOnFrame_toBBI_s5`.

---

### 4. Section 6.1 & Appendix A.2 — Hybrid Embedding, Separation Theories, and `HyBBI` Rules

#### 4.1 Hybrid Generalised Embedding (`Theorem 6.1`, L865–875)
- **Source statement**: States that if $\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + \alpha} [\beta]'$, then $\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + Ax + [\beta]'} \alpha$ iff $\vdash_{\mathbf{HyBBI} + t(Ax) + \beta} t(\alpha)$.
- **Note**: Alongside the two failure modes already present in `Proposition 5.1`, the hybrid setting introduces a third failure mode even when $\beta = \top$ and $Ax$ consists solely of pure nominal axioms, because every `ResourceFrame` forces its unit $e$ to precede every element in $\mathcal{U}(\mathcal{F})$, which makes weak connectedness hold on 3-world cospan models where it fails for arbitrary Kripke frames.
- **Lean counterexamples** ([HybridEmbedding.lean](Papers/arxiv_2608_07203/HybridEmbedding.lean)):
  - `not_hy_embedding_literal_precond`: $\alpha = \bot$, $\beta = @_0 (p_0 * \neg p_0)$.
  - `not_hy_embedding_nonconservative`: $\beta = (p_0 * \top) \to p_0$, $\alpha = p_0 \to \Box p_0$.
  - `not_hyBBIExt_faithful_pure`: $\beta = \top$, $Ax = \{(@_0 \Diamond 1 \land @_0 \Diamond 2) \to (@_1 \Diamond 2 \lor @_2 \Diamond 1)\}$, and $\varphi = (@_0 \Diamond 2 \land @_1 \Diamond 2) \to (@_0 \Diamond 1 \lor @_1 \Diamond 0)$; `HyBBI + t(Ax)` derives `t(φ)` while `HyS4 + Ax` does not (3-world cospan frame).
- **Amended theorems** ([HybridEmbedding.lean](Papers/arxiv_2608_07203/HybridEmbedding.lean), [HybridSeparationTheories.lean](Papers/arxiv_2608_07203/HybridSeparationTheories.lean)): `hy_embedding_sound`, `hy_embedding_sound_of_hyS4`, `hy_embedding_iff_of_conservative`, `hy_embedding_iff_of_validOnStrictRootedPreorder`, plus unconditional instances `hybrid_embedding_iff_sepDiv`, `hybrid_embedding_iff_sepIndivUnit`, and `hybrid_embedding_iff_sepIndivUnitNom` (assuming `[Infinite N]`).

#### 4.2 `Observation 6.2` and `Table 2` `Single Unit` (`L878–880`, `L910`)
- **Source statement**: `Observation 6.2` states that every `HyBBI` axiom in `Table 2` maps under $[-]'$ into a theorem of $\mathbf{S4}_{\mathcal{H}(@)}$, and `Table 2` lists `Single Unit` as $|E| = 1$ with axiom $@_{l_1} I \land @_{l_2} I \to @_{l_1} l_2$.
- **Note**:
  1. Because $[I]' = \top$, the reverse translation of `Single Unit` is $(@_{l_1} \top \land @_{l_2} \top) \to @_{l_1} l_2$, which asserts that every two nominal valuations coincide and fails on 2-world Kripke frames. Moreover, for $\beta = \mathrm{sepSingleUnit}\ 0\ 1$ and $\alpha = @_0 1$, both $\vdash_{\mathbf{S4}_{\mathcal{H}(@)}+\alpha} [\beta]'$ and $\vdash_{\mathbf{S4}_{\mathcal{H}(@)}+[\beta]'} \alpha$ hold while $\nvdash_{\mathbf{HyBBI}+\beta} t(\alpha)$ on `twoElemXorFrame`.
  2. Modeling $|E| = 1$ non-vacuously requires multi-unit resource frames (`MultiUnitResourceFrame` in [MultiUnitFrame.lean](Papers/arxiv_2608_07203/MultiUnitFrame.lean)) rather than single-unit `ResourceFrame`s (on which $|E| = 1$ holds identically).
- **Lean counterexamples** ([HybridSeparationTheories.lean](Papers/arxiv_2608_07203/HybridSeparationTheories.lean)):
  - `not_hyS4_toModal_sepSingleUnit`: $\not\vdash_{\mathbf{S4}_{\mathcal{H}(@)}} [\mathrm{sepSingleUnit}\ 0\ 1]'$.
  - `not_hy_embedding_sepSingleUnit`: failure of `Theorem 6.1` forward soundness for `sepSingleUnit 0 1`.
  - `not_hyBBIDerives_sepSingleUnit`: `twoUnitFrame` provides a countermodel to `sepSingleUnit 0 1`.
- **Amended theorems**: `validOnMultiUnitFrame_sepSingleUnit_iff` establishes the exact multi-unit correspondence for `Single Unit`; `obs_6_2_sepDiv`, `obs_6_2_sepIndivUnit`, `obs_6_2_sepIndivUnitNom`, `obs_6_2_sepFunc`, `obs_6_2_sepCancel`, `obs_6_2_sepDisjoint`, and `obs_6_2_crossSplit_validOnFrame` verify `Observation 6.2` for the remaining six rows.

#### 4.3 `Table 2` `Divisibility` (`L896`) and `Cross-split` (`L917–918`)
- **Divisibility (`L896`)**: The printed semantic condition $\forall w \notin E,\; \exists w_1, w_2.\; w \in w_1 \circ w_2$ omits $w_1 \notin E \land w_2 \notin E$. Since $w \in w \circ e$, the printed formula holds on every `ResourceFrame` (`isDivisibleRaw_always`), including `twoElemXorFrame` where $\neg I \to (\neg I * \neg I)$ fails (`exists_isDivisibleRaw_not_sepDiv` in [HybridSeparationTheories.lean](Papers/arxiv_2608_07203/HybridSeparationTheories.lean)). Adding $w_1 \neq e \land w_2 \neq e$ defines `ResourceFrame.IsDivisible`, yielding `validOnFrame_sepDiv_iff`.
- **Cross-split (`L917–918`)**: Prints `@a` and `@b` instead of `@_a` and `@_b`; formalized with `@_a` and `@_b` in `sepCrossSplit`, proving `validOnFrame_sepCrossSplit_iff` for distinct tuples `[a, b, c, d, ac, ad, bc, bd].Nodup`.

#### 4.4 Appendix A.2 `HyBBI` rules `R1–R5` and `SR1`/`SR2` (`Definition A.5`, L1368–1375)
- **Source statement**: `L1368` states "In addition to R1-R5 of $\mathbf{S4}_{\mathcal{H}(@)}$, we have the following substructural deduction rules", and `SR1` (`Paste *`) and `SR2` (`Paste -⊛`) at `L1373–1375` require $k, k'$ not to occur in $\alpha, \beta, \gamma$ or $\{i\}$, omitting the distinctness condition $k \neq k'$.
- **Discrepancies**:
  1. `R3` of $\mathbf{S4}_{\mathcal{H}(@)}$ (`L1332`) is modal `Generalization-□`, whereas $\Box$ is absent in `HyBBI`; the intended shared rules are `R1`, `R2`, `R4`, and `R5` alongside **BBI**'s `wand1`, `wand2`, and `sep_mono`.
  2. Choosing $k = k' = 1$ with $i = 0$ in `HyBBIRawDerives` allows deriving $\neg @_0(p_0 * \neg p_0)$ and $\neg @_0(p_0 \mathrel{-\!\!\circledast} \neg p_0)$ with empty axiom set.
- **Lean counterexample** ([HybridBBI.lean](Papers/arxiv_2608_07203/HybridBBI.lean)): `not_hyBBIRawDerives_sound` derives both formulas in `HyBBIRawDerives ∅`, shows that neither holds on the 2-element XOR group frame `twoElemXorFrame`, and proves neither is derivable in `HyBBIDerives`. Adding $k \neq k'$ and using `R1, R2, R4, R5` in `HyBBIExtDerives` restores soundness (`HyBBIExtDerives.validInModel`).

#### 4.5 Appendix A.2 `Lemma A.10` (L1457–1463) and `Lemma A.9` proof typo (`L1447`)
- **Cancellation (`Lemma A.10`, `L1457–1463`)**: Asserts $\vdash_{\mathbf{S4}_{\mathcal{H}(@)}} \alpha \leftrightarrow [t(\alpha)]'$ for every hybrid formula $\alpha$. As in Section 3, both $[t(\Box p_0)]'$ and $[t(\Diamond p_0)]'$ erase modalities; `not_hyS4_toModal_toBBI_iff_box` and `not_hyS4_toModal_toBBI_iff_dia` in [HybridTranslations.lean](Papers/arxiv_2608_07203/HybridTranslations.lean) refute both on 2-world reflexive-transitive Kripke frames, while `hyToModal_hyToBBI_iff_hyStripModal` proves the exact equivalence to `hyStripModal α` (`[Infinite N]`). Faithfulness (`hyToBBI_faithful`, `hyS4Derives_iff_hyBBIDerives` in [HybridCompleteness.lean](Papers/arxiv_2608_07203/HybridCompleteness.lean)) is instead proved via Henkin canonical completeness `hyS4Derives_complete` and `ResourceFrame.ofStrictRootedPreorder`.
- **Minor typo in `Lemma A.9` (`L1447`)**: omits $\beta$ in `@_{k'}\beta \to \gamma` in the statement of translated `SR1`; the full rule is proved syntactically in `hyToModal_sound_ext`.

---

### 5. Section 6.2 — `BiBBI` Embedding (`Theorem 6.4`, L970–989)

- **Source statement**: `Theorem 6.4` asserts that if $\vdash_{\mathbf{S4}+\alpha} [\beta]'$, then $\vdash_{\mathbf{S4}+Ax+[\beta]'} \alpha$ iff $\vdash_{\mathbf{BiBBI.b}+t(Ax)+\beta} t(\alpha)$, relying at `L988` on cancellation of $[-]'$.
- **Note**: The unrestricted biconditional shares the cancellation, literal-precondition, and non-$t$-conservativity failures of `Proposition 3.4` and `Proposition 5.1`.
- **Lean counterexamples** ([BiBBIExtension.lean](Papers/arxiv_2608_07203/BiBBIExtension.lean)):
  - `not_s4_biBBIToModal_toBiBBI_iff`: $\not\vdash_{\mathbf{S4}} \Box p_0 \leftrightarrow [t(\Box p_0)]'_{\mathbf{BiBBI}}$.
  - `not_embedding_biBBI_of_modalDerives_singleton`: $\alpha = \bot$, $\beta = p_0 * \neg p_0$.
  - `not_embedding_biBBI_faithful_of_s4Derives`: $\alpha = p_0 \to \Box p_0$, $\beta = p_0 \to (\top \mathrel{-\mkern-6mu*} p_0)$ satisfies $\vdash_{\mathbf{S4}} [\beta]'$ and $\vdash_{\mathbf{BiBBI.b}+\beta} t(\alpha)$ while $\nvdash_{\mathbf{S4}+[\beta]'} \alpha$.
- **Amended theorems** ([BiBBIExtension.lean](Papers/arxiv_2608_07203/BiBBIExtension.lean)): `biBBIToModal_toBiBBI_iff_stripModal`, `toBiBBI_iff_ext` (unconditional for arbitrary modal $Ax$), `toBiBBI_sound_insert_of_s4Derives`, and `embedding_biBBI_iff_of_validOnRootedPreorder` (instantiated for $\lor^*$-associativity and $\bot^*$-unit axioms in `embedding_biBBI_iff_sepDisj_assoc` and `embedding_biBBI_iff_unitBot_sepDisj`).

## Source & Attribution

- **Title**: *Embedding Modal Logics into Logics of Bunched Implications*
- **Authors**: Daniele Sansoni, Ranald Clouston (Australian National University)
- **Copyright**: Copyright © 2026 Daniele Sansoni, Ranald Clouston (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2608.07203> (`arXiv:2608.07203v1`, submitted 2026-08-07, updated 2026-08-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Both the original preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_07203/*.lean`) and companion documentation (`README.md`) are an AI-generated adapted work derived from `arXiv:2608.07203v1`. All definitions, calculi, embeddings, soundness/completeness theorems, semantic correspondences, and accompanying counterexamples and repairs have been translated and machine-checked in Lean 4 (`v4.36.0`).
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is checked completely in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars. Every declaration resides strictly inside `namespace Papers.arxiv_2608_07203`.

It formalizes every formalizable definition, Hilbert calculus, translation, metatheorem, semantic frame correspondence, observation, and proof argument across Sections 2–6 and Appendices A.1–A.2 of `main_archive_version.tex` (stopping at `\end{document}`, line 1468):

- **Narrative-only sections**: Section 1 (`Figure 1` overview network diagram) and Section 7 (`Conclusions: Related and Future Work`) are prose discussion with no formal theorems.
- **Downarrow binder extension $\mathcal{H}(@, \downarrow)$**: Section 6.1 and Table 2 specify the forcing semantics of $\downarrow$ (used in `Cross-split`) and state Observation 6.2 semantically without specifying a proof calculus for `HyBBI(↓)` or `S4_H(@, ↓)`. Consequently `HyBindModalFormula`, `HyBindBBIFormula`, `hyBindToBBI`, `hyBindToModal`, `forces_hyBindToBBI_iff_satisfies_inducedS4Rel`, `validOnFrame_sepCrossSplit_iff`, and `obs_6_2_crossSplit_validOnFrame` are formalized semantically.
- **Discrepancies and repairs**: Where compiled statements or proof steps in `arXiv:2608.07203v1` fail literally (such as `Proposition 3.4` cancellation, `HBBI`/`HBBI*` assumption rules, `Proposition 5.1`, `Table 1 Symmetry`, `Theorem 6.1`, `Observation 6.2` on `Single Unit`, `Table 2 Divisibility` and `Cross-split`, `Theorem 6.4`, Appendix A.2 `SR1`/`SR2`, and `Lemma A.10`), the repository proves both compiling counterexamples on genuine carriers and sharp amended theorems; see `## Formalization Notes`.

## Reused Shared Carriers

Rather than duplicating standard modal or propositional logic infrastructure, this formalization builds directly on:

- `PaperLib.Logic.Modal.Defs`: `ModalFormula`, `ModalFormula.Satisfies`, `ModalFormula.conjList`, `ModalFormula.disjList`.
- `PaperLib.Logic.Modal.Correspondence`: `ModalFormula.imp`, `ModalFormula.ValidInModel`, `ModalFormula.ValidOnFrame`, `SetRel.IsRefl`, `SetRel.IsTrans`, `SetRel.IsSymm`, `SetRel.isSymm_iff_forall_validOnFrame_axiomB`, `SetRel.isSymm_iff_validOnFrame_axiomB_var`.
- `PaperLib.Logic.ProofTheory.HilbertCompleteness`: `PropForm`, `PropForm.HilbertProves`, `PropForm.hilbertProves_iff_semanticEntails`.

## Module Architecture & Source Correspondence

The formalization is organized into 18 focused modules under [Papers/arxiv_2608_07203/](Papers/arxiv_2608_07203/):

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [ClassicalCPC.lean](Papers/arxiv_2608_07203/ClassicalCPC.lean) | Sec. 2 (CPC basis) | `ClassicalAxiom`, `CPCProof`, `CPCAssump`, completeness bridge `CPCProof.of_propForm_equiv` |
| [Defs.lean](Papers/arxiv_2608_07203/Defs.lean) | Sec. 2, Sec. 3 (Defs. 3.1, 3.6) | `BBIFormula`, `ResourceFrame`, `inducedS4Rel` ($\mathcal{U}(\mathcal{F})$), `ModalDerives`, `S4Derives`, `BBIExtDerives`, `BBIDerives`, `toBBI`, `toModal` |
| [S4Completeness.lean](Papers/arxiv_2608_07203/S4Completeness.lean) | Sec. 2 (Def. 2.5), Sec. 4 (Obs. 4.4) | `S4Derives.validInModel`, `ModalDerives.lindenbaum`, canonical Kripke completeness `s4_complete`, `s4_semEntails_list_iff` |
| [BBICompleteness.lean](Papers/arxiv_2608_07203/BBICompleteness.lean) | Sec. 2 (Defs. 2.1–2.3), Sec. 4 (Obs. 4.14) | `BBIExtDerives.validInModel`, `canonFrame`, `twoElemXorFrame`, `bbi_complete`, `bbi_semEntails_list_iff` |
| [Embedding.lean](Papers/arxiv_2608_07203/Embedding.lean) | Sec. 3 (Thm. 3.2, Props. 3.3–3.4, Thm. 3.5) | `toBBI_sound_ext`, `toModal_sound_ext`, `stripModal`, `toModal_toBBI_iff_stripModal`, `not_s4_toModal_toBBI_iff`, `ResourceFrame.ofRootedPreorder`, `toBBI_faithful_ext`, `toBBI_iff_ext` |
| [HS4AndHBBI.lean](Papers/arxiv_2608_07203/HS4AndHBBI.lean) | Sec. 4 (Defs. 4.1–4.6, Lemmas 4.2–4.3, 4.8, 4.10, Thms. 4.11(a), 4.12(a), 4.13, 4.15), App. A.1 | `HS4Derives`, `hs4_complete`, `HBBIRawDerives` (+ refutations), repaired `HBBIDerives`, `deduction_theorem_hbbi`, `detachment_hbbi`, `hbbi_complete`, `hs4_iff_hbbi` |
| [Bunches.lean](Papers/arxiv_2608_07203/Bunches.lean) | Sec. 4 (Defs. 4.5, 4.7, 4.9, Thms. 4.11(b)–(c), 4.12(b)–(c), Obs. 4.14), App. A.1 (Lemmas A.1–A.2) | `Bunch`, `BunchContext`, `BunchEquiv`, `bunchTranslate`, `HBBIBunchRawDerives` (+ refutations), repaired `HBBIBunchDerives`, `HBBI_Weakening_lemma`, `HBBI_Contraction_lemma`, deduction/detachment on `;` and `,`, `hbbi_star_complete` |
| [GeneralisedEmbedding.lean](Papers/arxiv_2608_07203/GeneralisedEmbedding.lean) | Sec. 5 (Prop. 5.1, Obs. 5.2, Thm. 5.3, Cor. 5.1, Table 1) | `HS4ExtDerives`, `HBBIExtDerives`, `generalised_embedding_sound_of_s4`, `generalised_embedding_iff_of_conservative`, `iu_d_tConservative`, `obs_5_2_*`, `ResourceFrame.ofStrictRootedPreorder`, `validOnFrame_iff_validOnInducedS4Rel`, Table 1 correspondences & counterexamples |
| [BiBBIExtension.lean](Papers/arxiv_2608_07203/BiBBIExtension.lean) | Sec. 6.2 (Def. 6.3, Thm. 6.4) | `BiBBIFormula`, `BiBBIFrame`, `ResourceFrame.toBiBBIFrame`, `BiBBIExtDerives`, `toBiBBI`, `biBBIToModal`, `toBiBBI_iff_ext`, `embedding_biBBI_iff_of_validOnRootedPreorder`, `not_embedding_biBBI_*` |
| [HybridExtension.lean](Papers/arxiv_2608_07203/HybridExtension.lean) | Sec. 6.1, App. A.2 (Defs. A.3–A.4) | `HyModalFormula`, `HyBBIFormula`, `HyBindModalFormula`, `HyBindBBIFormula`, `HyS4ExtDerives`, `HyS4Derives`, soundness |
| [HybridBBI.lean](Papers/arxiv_2608_07203/HybridBBI.lean) | App. A.2 (Def. A.5) | `HyBBIExtDerives`, `HyBBIDerives`, `HyBBIExtDerives.of_bbiValid`, `HyBBIRawDerives`, `not_hyBBIRawDerives_sound` |
| [HybridTranslations.lean](Papers/arxiv_2608_07203/HybridTranslations.lean) | App. A.2 (Defs. A.6–A.7, Thm. A.8, Lemmas A.9–A.10) | `hyToBBI`, `hyToModal`, syntactic proofs of `hyToBBI_sound_ext` and `hyToModal_sound_ext`, `hyToModal_hyToBBI_iff_hyStripModal`, Lemma A.10 refutations |
| [HybridS4MCS.lean](Papers/arxiv_2608_07203/HybridS4MCS.lean) | Sec. 6.1 / App. A.2 | `HyModalFormula.mapNom`, `HyS4Derives.mapNom_elim`, `HyS4Derives.lindenbaum` |
| [HybridCompleteness.lean](Papers/arxiv_2608_07203/HybridCompleteness.lean) | Sec. 6.1 / App. A.2 | Henkin tower completeness `hyS4Derives_complete`, `hyToBBI_faithful`, `hyS4Derives_iff_hyBBIDerives` |
| [HybridEmbedding.lean](Papers/arxiv_2608_07203/HybridEmbedding.lean) | Sec. 6.1 (Thm. 6.1) | `hy_embedding_sound_of_hyS4`, `hy_embedding_iff_of_conservative`, `hy_embedding_iff_of_validOnStrictRootedPreorder`, 3 counterexamples |
| [MultiUnitFrame.lean](Papers/arxiv_2608_07203/MultiUnitFrame.lean) | Sec. 6.1 (Table 2 `Single Unit`) | `MultiUnitResourceFrame`, `ResourceFrame.toMultiUnit`, `HyBBIExtDerives.validOnMultiUnitFrame`, `twoUnitFrame` |
| [HybridSeparationTheories.lean](Papers/arxiv_2608_07203/HybridSeparationTheories.lean) | Sec. 6.1 (Obs. 6.2, Table 2) | All 7 Table 2 separation axioms & correspondences, `obs_6_2_*`, `forces_hyBindToBBI_iff_satisfies_inducedS4Rel`, `obs_6_2_crossSplit_validOnFrame`, `Divisibility` & `Single Unit` counterexamples |
| [ErrataCounterexamples.lean](Papers/arxiv_2608_07203/ErrataCounterexamples.lean) | Secs. 3–6 & App. A | Non-degenerate intended models (`natAddFrame`, `nnratAddFrame`, `heapResourceFrame`, `cbiHeapBiBBIFrame`), `compiled_errata_counterexamples_summary` |

## Intended-Domain Semantic Witnesses

To demonstrate joint consistency of the formalized semantic classes and axioms on non-degenerate resource frames rather than trivial instances, [ErrataCounterexamples.lean](Papers/arxiv_2608_07203/ErrataCounterexamples.lean) constructs four concrete models:

1. `natAddFrame` ($(\mathbb{N}, +, 0)$): proves simultaneous satisfaction of Table 1 linearity, confluence, weak connectedness, and transitivity and Table 2 indivisible units, functionality, cancellativity, and cross-split while giving a counterexample to symmetry, divisibility, and disjointness (`natAddFrame_table1_properties`, `natAddFrame_table2_properties`).
2. `nnratAddFrame` ($(\mathbb{Q}_{\ge 0}, +, 0)$): proves simultaneous joint validity of `s42Axiom`, `s43Axiom`, `sepDiv`, `sepIndivUnit`, `sepIndivUnitNom`, `sepFunc`, `sepCancel`, and `sepCrossSplit` (`nnratAddFrame_joint_axioms`).
3. `heapResourceFrame` (finite address heaps `Finset ℕ` under disjoint union): proves simultaneous validity of `s42Axiom`, `sepIndivUnit`, `sepIndivUnitNom`, `sepFunc`, `sepCancel`, `sepSingleUnit` (via `toMultiUnit`), `sepDisjoint`, and `sepCrossSplit` while giving a counterexample to linearity, divisibility, and symmetry (`heapResourceFrame_table1_table2_properties`, `heapResourceFrame_joint_separation_axioms`).
4. `cbiHeapBiBBIFrame` (`BiBBIFrame (Finset ℕ)` with `coRel = rel` and `unitBotSet = {∅}ᶜ`): proves validity of Brotherston–Villard $\lor^*$-associativity, $\bot^*$-unit, and all three `CBI` De Morgan dualities while separating full `CBI` frames from diagonal `ResourceFrame.toBiBBIFrame` (`cbiHeapBiBBIFrame_valid_laws`).

## Verification

Run the scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build Papers_arxiv_2608_07203
lake exe module-system Papers
lake exe axioms --module Papers.arxiv_2608_07203.ErrataCounterexamples
```
