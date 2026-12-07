# On the Existence of Markovian Measures on Continuous Paths (`arXiv:2605.29036v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jules Pitcho**, *"On the existence of Markovian measures on continuous paths"* (`arXiv:2605.29036v2`), inside `namespace Papers.arxiv_2605_29036`.

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing Jules Pitcho, *"On the existence of Markovian measures on continuous paths"* (`arXiv:2605.29036v2`, `markov_measure_v5.tex`) in Lean 4 under standard Lean axioms. Eight statement discrepancies (Sections 1–5 and 7–9 below) are each paired with a compiling counterexample on concrete spaces satisfying the standing assumptions of the preprint together with the amended theorem used in the formalization; Section 6 records the reconciliation between the two formulations of Markov regularity in Section 1.3.8 and Definition 6.9.

---

### 1. Compact-Exhaustion Vague Compactness (Corollary 3.5)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 3.2, Corollary 3.5.
- **Source statement**: For a locally compact Polish space $X$, a countable exhaustion $(A_k)_{k \in \mathbb{N}}$ of $X$ by compact sets, and a sequence $(M_k)_{k \in \mathbb{N}}$ of nonnegative real numbers, the set $B := \bigcap_{k \in \mathbb{N}} \{\nu \in \mathcal{M}(X) : \nu(A_k) = M_k\}$ is vaguely compact, argued by claiming that $\nu \mapsto \nu\lfloor_{A_k}$ is vaguely continuous.
- **Mathematical note**: On a non-compact space $X$, restriction $\nu \mapsto \nu\lfloor_{A_k}$ to a compact set $A_k$ with non-empty boundary is not vaguely continuous: mass placed just outside $A_0$ can converge to $\partial A_0 \subseteq A_0$, strictly increasing the mass of $A_0$ in the vague limit while preserving the mass of $A_k$ for all $k \ge 1$.
- **Compiling counterexamples** (`RadonDisintegration.lean`):
  - `not_isClosed_vagueRadon_exhaustion_eq` and `not_isCompact_vagueRadon_exhaustion_eq`: on $X = \mathbb{R}$ with $A_k = [-(k + 1), k + 1]$ (`realSymmetricExhaustion`), Dirac masses $\delta_{1 + 1/(n + 2)}$ assign mass $0$ to $A_0 = [-1, 1]$ and mass $1$ to $A_k$ ($k \ge 1$), yet converge vaguely to $\delta_1$, which assigns mass $1$ to $A_0$.
  - `not_isCompact_vagueProb_exhaustion_eq`: `(1 / 2) • (δ_0 + δ_{1 + 1/(n + 2)})` refutes vague compactness inside `VagueProb ℝ` with strictly positive prescribed masses $M_0 = 1/2$ and $M_k = 1$ ($k \ge 1$).
- **Amended theorems** (`RadonDisintegration.lean` and `PathSpace.lean`):
  - `isClosed_vagueRadon_exhaustion_interior_le` and `isCompact_vagueRadon_exhaustion_interior_le`: replacing exact equality on $A_k$ with upper bounds $\nu(\mathrm{int}(A_k)) \le M_k$ (or uniform bounds on each $A_k$ for a vaguely closed family, `isCompact_vagueRadon_of_isClosed_of_bdd`) yields vague compactness.
  - `instCompactSpaceMuInvariantMeasure` (`PathSpace.lean`): proves Lemma 3.7 unconditionally because `MuInvariantMeasure Γ μ` is vaguely closed (`isClosed_muInvariantMeasure`) and uniformly bounded on every compact set via `(e_0)_# η = μ`.

---

### 2. Piecewise Gluing Closure and Complement-Product Coverage (Section 3.4.1, Proposition 4.1, Section 5.1)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 3.4.1, Section 4.2 (Proposition 4.1), and Section 5.1.
- **Source statement**:
  1. Section 3.4.1 specifies an admissible path space $\Gamma \subseteq \mathcal{C}_c(\mathbb{R}; Y)$ solely by `(Comp-Γ)` and time-shift invariance `(t-trans-Γ)`, and Section 5.1 applies Proposition 4.1 to the splitting map $f = r^{I_1} \times r^{I_2} : \Gamma\lfloor_I \to \Gamma\lfloor_{I_1} \times \Gamma\lfloor_{I_2}$ with $S_i = \{\gamma \in \Gamma\lfloor_{I_i} : \gamma(t) \ne x\}$.
  2. Proposition 4.1 writes $(S_1 \times S_2)^c \subseteq f(X)$, whereas the proof of Proposition 4.1 uses $(X_1 \setminus S_1) \times (X_2 \setminus S_2) \subseteq f(X)$.
- **Mathematical note**:
  1. Conditions `(Comp-Γ)` and `(t-trans-Γ)` alone do not guarantee that two paths $\gamma_1, \gamma_2 \in \Gamma$ with $\gamma_1(t) = \gamma_2(t) = x$ concatenate at $t$ to a path in $\Gamma$.
  2. Moreover, $(S_1 \times S_2)^c = (S_1^c \times X_2) \cup (X_1 \times S_2^c)$ contains pairs $(\gamma_1, \gamma_2)$ where $\gamma_1(t) = x \ne \gamma_2(t)$, which cannot lie in the image of $r^{I_1} \times r^{I_2}$ for continuous paths; the condition satisfied by matching evaluation fibers (and used in the proof of Proposition 4.1) is $S_1^c \times S_2^c \subseteq \mathrm{range}(f)$ (which follows a fortiori when $(S_1 \times S_2)^c \subseteq \mathrm{range}(f)$).
- **Compiling counterexamples** (`PathSpace.lean` and `RestrictedPaths.lean`):
  - `not_isGluingClosed_affinePathSpace` (`PathSpace.lean`): the space `affinePathSpace` of affine paths $\gamma(s) = a + v s$ with $|v| \le 1$ satisfies `(Comp-Γ)` and `(t-trans-Γ)` (`affinePathSpace : AdmissiblePathSpace ℝ`) but is not closed under piecewise concatenation at $t = 0$.
  - `not_compl_prod_subset_range_splitAt_lipschitz` (`RestrictedPaths.lean`): for `lipschitzPathSpace L`, $(S_1 \times S_2)^c \subseteq \mathrm{range}(\mathrm{splitAt}\;t)$ fails at the pair of constant paths $(0, 1)$ when $x = 0$.
- **Amended definitions and theorems** (`PathSpace.lean`, `TensorProduct.lean`, `RestrictedPaths.lean`):
  - `AdmissiblePathSpace.IsGluingClosed` makes fiberwise concatenation explicit where Markovianisation is invoked, and is proved unconditionally for `lipschitzPathSpace L` (`isGluingClosed_lipschitzPathSpace`), `lipschitzPathSpaceMetric Y L` (`isGluingClosed_lipschitzPathSpaceMetric`), and `euclideanLipschitzPathSpace d L` (`isGluingClosed_euclideanLipschitzPathSpace`).
  - `existsUnique_map_eq_prod` (`TensorProduct.lean`) proves Proposition 4.1 under $S_1^c \times S_2^c \subseteq \mathrm{range}(f)$ (with `existsUnique_map_eq_prod_of_compl_prod_subset` as the immediate specialization under $(S_1 \times S_2)^c \subseteq \mathrm{range}(f)$), and `compl_eval_prod_subset_range_splitAt` (`RestrictedPaths.lean`) establishes $S_1^c \times S_2^c \subseteq \mathrm{range}(\mathrm{splitAt}\;\Gamma\;t)$ under `Γ.IsGluingClosed`.

---

### 3. Equicontinuity Over Non-Compactly Supported Test Families (Lemma 6.3)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 6.3.2, Lemma 6.3.
- **Source statement**: For an $L^1(\mu)$-dense subset $\mathscr{T}$ of compactly supported continuous probability densities on $\mathrm{supp}\,\mu$, the family $\{\mathcal{I}_\phi \circ \iota : \mathcal{X}_\mu \to \mathcal{P}(\Gamma)\}_{\phi \in \mathscr{T}}$ is uniformly equicontinuous.
- **Mathematical note**: The proof fixes a single compact subset $K \subseteq \mathrm{supp}\,\mu$ independently of $\phi \in \mathscr{T}$ and integrates over $K$. When $\mathrm{supp}\,\mu$ is non-compact, no single compact set $K$ contains the supports of an $L^1(\mu)$-dense family $\mathscr{T}$: for any compact $K$, an $L^1(\mu)$-dense family contains densities concentrating outside $K$, allowing perturbations of $\boldsymbol{\nu} \in \mathcal{X}_\mu$ supported outside $K$ to change $\mathcal{I}_\phi(\boldsymbol{\nu})$ by a fixed positive amount while remaining arbitrarily close to $\boldsymbol{\nu}^0$ on $K$.
- **Compiling counterexamples** (`DisintegrationMap.lean`):
  - `not_equicontinuous_testIntegral_comp_canonicalInjection_lipschitz` and `not_uniformEquicontinuous_testIntegral_comp_canonicalInjection_lipschitz`: on $(Y, \mu, \Gamma) = (\mathbb{R}, \mathrm{volume}, \mathrm{lipschitzPathSpace}\;1)$, for every $L^1(\mathrm{volume})$-dense family $\mathscr{T}$, $\{\mathcal{I}_\phi \circ \iota\}_{\phi \in \mathscr{T}}$ is neither pointwise equicontinuous nor uniformly equicontinuous on $\mathcal{X}_\mu$.
- **Amended theorems** (`DisintegrationMap.lean`):
  - `uniformEquicontinuous_testIntegral_of_common_compact_support`: uniform equicontinuity holds for any subfamily of `TestDensity μ` supported inside a common compact set $K \subseteq Y$.
  - `uniformContinuous_testIntegral_comp_canonicalInjection` and `uniformContinuous_canonicalInjection`: each individual map $\mathcal{I}_\phi \circ \iota$ is uniformly continuous (using $K = \mathrm{tsupport}\,\phi$), which by the universal property of the initial uniformity on $\mathcal{Z}_\mu$ proves Lemma 6.4 (uniform continuity of $\iota : \mathcal{X}_\mu \hookrightarrow \mathcal{Z}_\mu$) unconditionally.

---

### 4. Converse Direction in Fiber Markov Operator Continuity (Lemma 6.5)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 6.4, Lemma 6.5.
- **Source statement**: For $\nu_n, \nu \in \mathcal{P}(\Gamma_{t, x})$, $M_{t, x}\nu_n \to M_{t, x}\nu$ vaguely as $n \to \infty$ if and only if $\nu_n \to \nu$ vaguely as $n \to \infty$.
- **Mathematical note**: The proof identifies convergence of $(f_t)_\# \nu_n$ with convergence of the product of marginals $\nu_n^{(-\infty, t]} \times \nu_n^{[t, +\infty)} = (f_t)_\#(M_{t, x}\nu_n)$. Because $M_{t, x}$ is an idempotent projection that forgets correlations between $(-\infty, t]$ and $[t, +\infty)$ at $\gamma(t) = x$, two distinct probability measures $\nu_{\mathrm{corr}} \ne \nu_{\mathrm{anti}}$ on $\Gamma_{t, x}$ can share identical past and future marginals so that $M_{t, x}\nu_{\mathrm{corr}} = M_{t, x}\nu_{\mathrm{anti}}$, violating the converse direction.
- **Compiling counterexample** (`FiberMarkovLimit.lean`):
  - `exists_not_tendsto_of_tendsto_fiberMarkovOp_lipschitz`: on `lipschitzPathSpace 1` at $t = 0$, $x = 0$, the constant sequence $\nu_n = (1/2)(\delta_{\gamma_+} + \delta_{\gamma_-})$ and $\nu = (1/2)(\delta_{\gamma_{|s|}} + \delta_{\gamma_{-|s|}})$ satisfy $M_{0, 0}\nu_n = M_{0, 0}\nu$ for all $n$ while $\nu_n \not\to \nu$.
- **Amended theorems** (`FiberMarkovLimit.lean`):
  - `tendsto_fiberMarkovOp` and `tendsto_fiberMarkovOp_of_tendsto_point`: the forward implication $\nu_n \to \nu \implies M_{t, x}\nu_n \to M_{t, x}\nu$ holds unconditionally (including along converging fiber basepoints $x_n \to x$), which is the sole direction needed in Lemma 6.6 (`fiberMarkovOp_eq_self_of_tendsto`).
  - `tendsto_fiberMarkovOp_iff_of_fixed`: the bidirectional equivalence holds when $\nu_n$ and $\nu$ are fixed points of $M_{t, x}$.

---

### 5. Continuity of the Continuous-Disintegration Map $\delta'$ (Lemma 6.8)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 6.5, Lemma 6.8.
- **Source statement**: The map $\delta' : \mathcal{Y}_\mu \to \mathcal{C}_c(\mathbb{R}; \mathcal{X}_\mu)$ sending $\boldsymbol{\eta} \in \mathcal{Y}_\mu$ to $t \mapsto \boldsymbol{\eta}_t \in \mathcal{X}_\mu$ is uniformly continuous and injective, argued by writing $\delta' = \delta \circ \iota$ for $\iota : \mathcal{Y}_\mu \hookrightarrow \mathcal{M}_\mu(\Gamma)$.
- **Mathematical note**: The map $\delta : \mathcal{M}_\mu(\Gamma) \to \mathcal{C}_c(\mathbb{R}; \mathcal{Z}_\mu)$ takes values in the coarse test-integral uniformity $\mathcal{Z}_\mu$ rather than $\mathcal{X}_\mu$ ($\iota^* \circ \delta' = \delta\lfloor_{\mathcal{Y}_\mu}$, Lemma 6.14). Rapid spatial oscillations in $x \mapsto \eta_{t, x}$ average out against test functions in $C_c(\Gamma)$ and $L^1(\mu)$, yielding vague convergence in $\mathcal{Y}_\mu$ without pointwise or compact convergence in $\mathcal{X}_\mu$.
- **Compiling counterexamples** (`DisintegrationContinuity.lean`):
  - `exists_tendsto_not_tendsto_continuousDisintegrationMap`, `not_continuous_continuousDisintegrationMap_lipschitz_prod`, and `not_uniformContinuous_continuousDisintegrationMap_lipschitz_prod`: on $Y = \mathbb{R} \times \mathbb{R}$ with $\mu = \mathrm{volume}$ and $\Gamma = \mathrm{lipschitzPathSpaceMetric}\;(\mathbb{R} \times \mathbb{R})\;1$, pushing Lebesgue measure forward along the incompressible shear flows $s \mapsto (x_1 + \sin(2\pi(n + 1)x_2)s, x_2)$ defines a sequence in $\mathcal{Y}_\mu$ converging vaguely to the phase-averaged shear measure in $\mathcal{Y}_\mu$, whereas at $t = 0$ and $(x_1, x_2) = (0, 0)$ every term's continuous disintegration equals $\delta_{\mathrm{const}(0, 0)}$ while the limit's continuous disintegration is spread over velocities $\sin(2\pi\theta)$ for $\theta \in [0, 1]$.
- **Amended theorems** (`ContinuousDisintegrationMap.lean` and `StrongMarkovHull.lean`):
  - `injective_continuousDisintegrationMap`: injectivity of $\delta'$ holds unconditionally on all of $\mathcal{Y}_\mu$.
  - `uniformContinuousOn_continuousDisintegrationMap_of_compact_valued`: $\delta'$ is uniformly continuous on any subset of $\mathcal{Y}_\mu$ whose disintegrations over each compact time interval $I \subseteq \mathbb{R}$ lie in a compact subset $K_I \subseteq \mathcal{X}_\mu$, which suffices for `tendsto_continuousDisintegrationMap_of_isMarkovRegular` and Step 1 of Lemma 6.15.

---

### 6. Ambient Domain and Time Quantifier in Markov Regularity (Definition 6.9)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 1.3.8, Section 1.3.9 (Theorem 1.2), and Section 6.5 (Definition 6.9).
- **Mathematical note**: Section 1.3.8 defines Markov regularity for $\boldsymbol{\eta} \in \mathcal{M}_\mu(\Gamma)$ by requiring that for every compact $I \subseteq \mathbb{R}$ there exists a compact $K \subseteq \mathcal{X}_\mu$ such that for every finite $F \subseteq \mathbb{R}$ and every $t \in I$, $(M_F(\boldsymbol{\eta}))_t$ admits a representative in $K$. In Section 6.5, Definition 6.9 phrases this for $\boldsymbol{\eta} \in \mathcal{Y}_\mu$ and omits $t \in I$ in the displayed formula $(M_F(\boldsymbol{\eta}))_t \in K$ (while Lemma 6.10 and the proof of Theorem 1.4 in Section 7.3 restore $t \in I$).
- **Formalization resolution** (`ContinuousDisintegrationMap.lean` and `StrongMarkovHull.lean`):
  - `IsMarkovRegular` is defined directly on `MuInvariantMeasure Γ μ` with the explicit `∀ t ∈ I` quantifier matching Section 1.3.8.
  - `IsMarkovRegular.hasContinuousDisintegration_markovOpFinset` and `IsMarkovRegular.hasContinuousDisintegration` prove via compact uniform embedding (Lemma 6.10) that `IsMarkovRegular Γ hΓ μ η` automatically implies $M_F(\boldsymbol{\eta}) \in \mathcal{Y}_\mu$ for every finite $F \subseteq \mathbb{R}$ (and in particular $\boldsymbol{\eta} = M_\emptyset(\boldsymbol{\eta}) \in \mathcal{Y}_\mu$).

---

### 7. Exhaustion in Subset Orderings of Countable Dense Sets (Definition 6.12, Lemma 6.15)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 1.3.6 and Section 6.5 (Definition 6.12 and Lemma 6.15).
- **Source statement**: Section 6.5 defines a subset ordering of a countable infinite set $D$ as a map $N \mapsto D_N \in \mathscr{P}(D)$ such that $D_1$ and $D_{N+1} \setminus D_N$ are singletons (and Section 1.3.6 specifies $|D_N| = N$ and $D_N \subseteq D_{N+1} \subseteq D$), while Definition 6.12 refers to $Ord(D)$ as "the class of all orderings of the set $D$" and Step 2 of Lemma 6.15 uses density of $D$ in $[t - 1, t + 1]$ to select $t_k \in D_{N_k} \cap [t - 1, t + 1]$ converging to an arbitrary $t \in \mathbb{R}$.
- **Mathematical note**: Without the exhaustion condition $\bigcup_{N} D_N = D$, an increasing singleton-step chain $D_N \subseteq D$ can be confined to $[1, +\infty)$ even when $D \subseteq \mathbb{R}$ is countable and dense, leaving correlations on $(-\infty, 0)$ untouched.
- **Compiling counterexample** (`TranslationMarkovHull.lean`):
  - `exists_nonexhaustive_subset_seq_not_strongMarkov`: for $D = \mathbb{Q} \subseteq \mathbb{R}$, $D_n = \{1, \dots, n + 1\} \subseteq D$, and the Markov-regular additively translation-invariant measure `branchingDriftMeasure` on `lipschitzPathSpace 1`, one has $M_{D_n}(\boldsymbol{\eta}) = \boldsymbol{\eta}$ for all $n \in \mathbb{N}$ (so $\boldsymbol{\eta}$ is a vague cluster point of $(M_{D_n}(\boldsymbol{\eta}))_{n \in \mathbb{N}}$), while $\boldsymbol{\eta}$ satisfies neither `IsMarkovMeasure` nor `IsStrongMarkovMeasure`.
- **Amended definition and theorems** (`ContinuousDisintegrationMap.lean` and `StrongMarkovHull.lean`):
  - `IsSubsetOrdering D Dseq` includes $\bigcup_{n \in \mathbb{N}} D_n = D$ alongside `D_n ⊆ D`, `|D_0| = 1`, `D_n ⊆ D_{n + 1}`, and `|D_{n + 1} \ D_n| = 1`.
  - `exists_isSubsetOrdering` proves that every countable dense subset $D \subseteq \mathbb{R}$ admits a subset ordering satisfying `IsSubsetOrdering D Dseq`; using this definition, `isStrongMarkovMeasure_of_mem_markovDHull` establishes Lemma 6.15 and `markovHull_nonempty_and_strongMarkov` establishes Theorem 1.2 unconditionally.

---

### 8. Setwise Group Invariance vs. Transitivity on Path Spaces (Section 1.3.9, Section 7.1)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 1.3.9 (including Example 1.3) and Section 7.1.
- **Source statement**: Section 1.3.9 and Section 7.1 assume that the pointwise left (or right) action $(y, \gamma) \mapsto y \cdot \gamma$ of $Y$ on $\Gamma$ is transitive, and Example 1.3 states that for $Y = \mathbb{R}^d$ and $\Gamma$ the space of $L$-Lipschitz paths ($L > 0$), the additive translation action $Y \times \Gamma \to \Gamma$ is well-defined and transitive.
- **Mathematical note**: Pointwise multiplication/addition by $y \in Y$ preserves path increments; for $Y = \mathbb{R}^d$ with $d > 0$ and $L > 0$, a constant path and a non-constant $L$-Lipschitz path cannot be mapped to one another by spatial translation. Section 7.1 uses this assumption only to conclude that $l_y\lfloor_\Gamma : \Gamma \to \Gamma$ is bijective, which already follows from setwise invariance $y \cdot \Gamma \subseteq \Gamma$ for all $y \in Y$ via the inverse $l_{y^{-1}}\lfloor_\Gamma$.
- **Compiling counterexamples** (`TranslationDisintegration.lean` and `TranslationMarkovHull.lean`):
  - `not_pretransitive_addLeftTranslatePath_lipschitzPathSpace` (`TranslationDisintegration.lean`, $d = 1$) and `not_pretransitive_addLeftTranslatePath_euclideanLipschitzPathSpace` (`TranslationMarkovHull.lean`, general $d > 0$ and $L > 0$).
- **Amended definitions and theorems** (`TranslationDisintegration.lean`, `TranslationInvariant.lean`, `TranslationMarkovHull.lean`):
  - `AdmissiblePathSpace.IsLeftInvariant`, `AdmissiblePathSpace.IsRightInvariant`, `AdmissiblePathSpace.IsAddLeftInvariant`, and `AdmissiblePathSpace.IsAddRightInvariant` require only setwise invariance under $Y$.
  - Under setwise invariance, `AdmissiblePathSpace.leftTranslateHomeomorph` gives the homeomorphism $l_y\lfloor_\Gamma : \Gamma \simeq_t \Gamma$, and Theorem 1.4 (`isMarkovRegular_of_left_or_right_invariant`), Corollary 1.5 (`markovHull_nonempty_and_strongMarkov_of_left_or_right_invariant`), and Example 1.3 (`isAddLeftInvariant_euclideanLipschitzPathSpace`, `isMarkovRegular_euclideanLipschitzPathSpace`, `markovHull_nonempty_and_strongMarkov_euclideanLipschitzPathSpace`) hold in full generality including $L$-Lipschitz paths on $\mathbb{R}^d$.

---

### 9. Coherence in Completeness under $\mathfrak{S}$-Convergence (Theorem 2.21)

- **Source location**: `arXiv:2605.29036v2`, `markov_measure_v5.tex`, Section 2.11, Theorem 2.21(2).
- **Source statement**: For a topological space $X$, a subset $\mathfrak{S} \subseteq \mathscr{P}(X)$, and a uniform space $Y$, if $Y$ is complete then $\mathcal{C}_{\mathfrak{S}}(X; Y)$ is complete.
- **Mathematical note**: While the full function space $\mathcal{F}_{\mathfrak{S}}(X; Y)$ (`UniformOnFun X Y 𝔖`) is complete whenever $Y$ is complete, the subspace $\mathcal{C}_{\mathfrak{S}}(X; Y)$ of continuous maps is closed in $\mathcal{F}_{\mathfrak{S}}(X; Y)$ — and hence complete — only when the topology of $X$ is coherent with $\mathfrak{S}$ (`Topology.IsCoherentWith 𝔖`), or under the metrizability / local-compactness hypotheses of Proposition 2.22 when $\mathfrak{S}$ is the family of compact subsets. Under pointwise convergence ($\mathfrak{S} = \{\{x\} : x \in X\}$) on a non-discrete space such as $[0, 1]$, a pointwise Cauchy sequence of continuous functions can converge to a discontinuous limit.
- **Compiling counterexample** (`UniformSpaces.lean`):
  - `not_completeSpace_continuousMapUniformSpace_singletons`: on $X = [0, 1]$ (`unitInterval`), $Y = \mathbb{R}$, and $\mathfrak{S} = \mathrm{range}(\mathrm{Set.singleton})$, the sequence $x \mapsto x^n$ (`ContinuousMap.unitPowSeq`) is Cauchy in $\mathcal{C}_{\mathfrak{S}}([0, 1]; \mathbb{R})$ (converging pointwise to the indicator of $\{1\}$) yet admits no limit in $C([0, 1], \mathbb{R})$.
- **Amended theorems** (`UniformSpaces.lean`):
  - `completeSpace_uniformOnFun`: `X →ᵤ[𝔖] Y` is complete unconditionally whenever `CompleteSpace Y`.
  - `completeSpace_continuousMapUniformSpace_of_isCoherentWith`: `C(X, Y)` endowed with `continuousMapUniformSpace 𝔖` is complete whenever `CompleteSpace Y` and `Topology.IsCoherentWith 𝔖` (specializing via `completeSpace_continuousMap_of_compactlyCoherent`, `completeSpace_continuousMap_of_metrizable`, and `completeSpace_continuousMap_of_locallyCompact` to Proposition 2.22 for compact convergence).

## Source & Attribution

- **Title**: *On the existence of Markovian measures on continuous paths*
- **Author(s)**: Jules Pitcho
- **Copyright**: Copyright © 2026 Jules Pitcho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29036 (`arXiv:2605.29036v2`, `markov_measure_v5.tex`); arXiv `math.AP` (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2605.29036v2`). Mathematical statements and proofs have been translated and formalized in Lean 4, with statement refinements and counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, corollary, and concrete Lipschitz path-space example in Sections 1–7 of `arXiv:2605.29036v2` (`markov_measure_v5.tex` up to `\end{document}`) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conditional assumptions.

- **Open research questions in Section 1.3.10**: Questions 1 and 2 (`markov_measure_v5.tex`, Section 1.3.10) are open problems posed by the author for future investigation without mathematical claims.
- **Statement discrepancies and formalization notes**: Eight statement refinements (covering compact-exhaustion vague compactness, piecewise gluing closure and splitting-range complements, non-compact test-family equicontinuity, the projection converse for `M_{t, x}`, compact-valued vs. global continuity of `δ'`, exhaustion in subset orderings, setwise invariance vs. transitivity on `L`-Lipschitz path spaces, and `𝔖`-coherence for completeness of `𝓒_𝔖(X; Y)`) are accompanied by compiling counterexamples on concrete spaces alongside amended theorems, together with one reconciliation note on ambient domain and time quantification in Markov regularity; see `## Formalization Notes`.

## Main Results Formalized

1. **Strong Markov Hull Theorem** (`markov_measure_v5.tex`, Theorem 1.2, `StrongMarkovHull.lean`):
   - `markovDHull_nonempty_and_strongMarkov` and `markovHull_nonempty_and_strongMarkov`: for any locally compact second-countable Hausdorff Borel space `Y`, Radon measure `μ : VagueRadon Y`, gluing-closed admissible path space `Γ : AdmissiblePathSpace Y`, and Markov-regular `μ`-invariant Radon measure `η : MuInvariantMeasure Γ μ`, the Markov hull `markovHull Γ hΓ μ η` is nonempty and every `ηBar ∈ markovHull Γ hΓ μ η` satisfies the strong Markov property (`IsStrongMarkovMeasure Γ hΓ μ ηBar`).
2. **Markov Regularity of Translation-Invariant Path Measures** (`markov_measure_v5.tex`, Theorem 1.4, `TranslationInvariant.lean`):
   - `isMarkovRegular_of_isLeftInvariantMeasure`, `isMarkovRegular_of_isRightInvariantMeasure`, and `isMarkovRegular_of_left_or_right_invariant` (plus additive group counterparts `isMarkovRegular_of_isAddLeftInvariantMeasure` and `isMarkovRegular_of_isAddRightInvariantMeasure`): on a locally compact second-countable Hausdorff topological group `Y` equipped with a left (or right) Haar measure `μ`, every left- (or right-) translation-invariant `η ∈ MuInvariantMeasure Γ μ` on a gluing-closed, setwise translation-invariant admissible path space `Γ` satisfies `IsMarkovRegular Γ hΓ μ η`.
3. **Strong-Markov Hulls for Translation-Invariant Measures and Euclidean `L`-Lipschitz Paths** (`markov_measure_v5.tex`, Corollary 1.5, and Examples 1.1 & 1.3, `DisintegrationContinuity.lean` and `TranslationMarkovHull.lean`):
   - `markovHull_nonempty_and_strongMarkov_of_isLeftInvariantMeasure`, `markovHull_nonempty_and_strongMarkov_of_isRightInvariantMeasure`, `markovHull_nonempty_and_strongMarkov_of_left_or_right_invariant`, and additive specializations.
   - `lipschitzPathSpaceMetric` and `euclideanLipschitzPathSpace d L` on `EuclideanSpace ℝ (Fin d)`, together with `isMarkovRegular_euclideanLipschitzPathSpace`, `markovHull_nonempty_and_strongMarkov_euclideanLipschitzPathSpace`, and `exists_isAddLeftInvariantMeasure_euclideanLipschitzPathSpace`.
   - `branchingDriftMeasure` and `exists_strongMarkov_mem_markovHull_ne_branchingDriftMeasure`: an explicit additively translation-invariant, Lebesgue-invariant Radon path measure on `lipschitzPathSpace 1` that is Markov regular yet neither Markov nor strong Markov, demonstrating that Markovianisation produces a genuinely distinct strong-Markov limit in `markovHull`.

## Module Structure

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `UniformSpaces.lean` | §2 | Neighborhood systems, initial & pseudometric-family uniformities, unique compact uniformity (Theorem 2.18), `𝔖`- and compact convergence (Theorem 2.21), Ascoli's theorem (Theorem 2.24), metrizability & separability of `C(X, Y)` (Theorem 2.25). |
| `VagueRadon.lean` | §§3.1, 3.2 (part 1), 3.4.3 | `VagueRadon`, `VagueProb`, vague uniformity, countable test embeddings, separability & metrizability (Lemmas 3.2–3.3), Borel Markov kernels, compact-space vague compactness (Proposition 3.4). |
| `RadonDisintegration.lean` | §§3.2 (part 2), 3.3 | Compact-exhaustion counterexamples and interior-bound vague compactness (Corollary 3.5), `IsRadonDisintegration` existence, a.e. uniqueness, and pushforward lemma (Lemma 3.6). |
| `PathSpace.lean` | §§1.3.1, 3.4.1–3.4.2, 5.1 | `AdmissiblePathSpace`, local compactness and completeness, vague compactness and metrizability of `MuInvariantMeasure Γ μ` (Lemma 3.7), `AdmissiblePathSpace.IsGluingClosed`, `lipschitzPathSpace`, `affinePathSpace`. |
| `TensorProduct.lean` | §4 | Pushforward/pullback measures, `tensorThrough` characterization (Proposition 4.1), naturality under commuting maps (Lemma 4.2). |
| `RestrictedPaths.lean` | §5.1 | `PathRestriction Γ I`, splitting embeddings `splitPair` and `splitAt`, `tensorAt`, `markovTensorAt`, single-time Markov operator `markovOp` (`M_t`, Lemma 5.1), `IsMarkovMeasure`. |
| `MarkovMultiTime.lean` | §§5.2–5.4 | Kernel-integration bilinearity (Lemma 5.2), 3-interval associativity (Lemma 5.4), commutativity `markovOp_comm` (Lemma 5.5), permutation invariance (Lemma 5.6), multi-time operator `markovOpFinset` (`M_F`). |
| `DisintegrationClass.lean` | §6.1 | `RawDisintegration`, `μ`-a.e. classes `DisintegrationClass Γ μ` (`𝒵_μ`), `TestDensity μ`, `testIntegral` (`ℐ_φ`, Lemma 6.1), Hausdorff second-countable metrizable initial uniformity on `𝒵_μ`. |
| `DisintegrationMap.lean` | §§6.2–6.3, 6.5 (Lemma 6.14) | `disintegrationMap` (`δ`) uniform continuity & precompactness (Lemma 6.2), `ContinuousDisintegration Γ μ` (`𝒳_μ`), canonical injections `ι` and `ι*` (Lemmas 6.3, 6.4, and 6.14). |
| `FiberMarkovLimit.lean` | §6.4 | Fiber operator `fiberMarkovOp` (`M_{t, x}`), forward vague continuity & converse counterexample (Lemma 6.5), `(Obs-Φ)` shift precompactness, Markov limit propagation (Lemma 6.6). |
| `ContinuousDisintegrationMap.lean` | §§1.3.6–1.3.8, 6.5 (part 1) | `HasContinuousDisintegration` (`𝒴_μ`), `continuousDisintegrationMap` (`δ'`), injectivity & compact-valued uniform continuity (Lemma 6.8), `IsStrongMarkovMeasure`, `IsMarkovRegular` (Definition 6.9), `IsSubsetOrdering`, `markovDHull` (Definition 6.12), `markovHull` (Definition 6.13). |
| `StrongMarkovHull.lean` | §§1.3.9, 6.5 (part 2) | Compact-valued continuity (Lemma 6.10), existence of subset orderings, precompactness (Lemma 6.11), strong Markov property on the hull (Lemma 6.15), and Strong Markov Hull Theorem (Theorem 1.2). |
| `DisintegrationContinuity.lean` | §§1.3.1, 6.5 (Lemma 6.8) | `lipschitzPathSpaceMetric`, `euclideanLipschitzPathSpace`, and the planar incompressible shear-flow counterexample to global continuity of `δ'` on `𝒴_μ`. |
| `TranslationDisintegration.lean` | §§7.1–7.3 (part 1) | Group actions on paths, continuity of `(l_y)_#` (Lemmas 7.1–7.3), structural disintegration (Lemma 7.5), Ascoli precompactness (Lemma 7.6), `markovOp` invariance. |
| `TranslationInvariant.lean` | §§1.3.9, 7.3 (part 2) | Target-homeomorphism transport (`e : Y ≃ₜ Y'`) and Theorem 1.4 for left, right, and additive group invariance. |
| `TranslationMarkovHull.lean` | §§1.3.6, 1.3.9, 6.5 | Corollary 1.5, Example 1.3 on `ℝ^d`, `branchingDriftMeasure` witness, and non-exhaustive subset-sequence counterexample. |
