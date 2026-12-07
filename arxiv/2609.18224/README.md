# Remembering Solomon Marcus (`arXiv:2609.18224v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`SM5final5bis11.tex` (`arXiv:2609.18224v1`) together with
explicit Lean 4 counterexamples under the paper's standing assumptions and verified scope
corrections.

1. **Section 2.1 (`SM5final5bis11.tex`, line 328): Typographical value $L_3(1) = 2$**
   - *Compiled text*: "$L_3(1) = L_3(1^{1^1}) = 2$."
   - *Formalization note*: By definition of $L_3$ ($m^{m^m} = x$, $m \ge 1$), $1^{1^1} = 1$ gives
     $L_3(1) = 1$, proved in `univLog3_one` and `univLog3_one_ne_two`
     (`Papers/arxiv_2609_18224/RealOperations.lean`).

2. **Section 2.1 (`SM5final5bis11.tex`, line 342): Domain of $L_2(x) \le R_2(x)$**
   - *Compiled text*: "In general, $L_2(x) \le R_2(x)$."
   - *Discrepancy and counterexample*: The inequality $L_2(x) \le R_2(x)$ holds on
     $[1, 4] \cup [256, \infty)$ with equality at $x \in \{1, 4, 256\}$ (`univLog2_le_genRad2_of_mem`,
     `univLog2_one_eq_genRad2`, `univLog2_four_eq_genRad2`, `univLog2_256_eq_genRad2`), because
     $\sqrt{\log_{\sqrt{2}} x} = t$ satisfies $t \le \sqrt{2}^t$ on $[0, 2] \cup [4, \infty)$ but
     reverses on $(2, 4)$. On the open interval $(4, 256)$, the inequality reverses:
     `exists_genRad2_lt_univLog2` proves $R_2(16\sqrt{2}) = 2\sqrt{2} < L_2(16\sqrt{2})$.

3. **Section 2.2 (`SM5final5bis11.tex`, line 366): Operation symbol in $a \oplus a \oplus a = a + 3$**
   - *Compiled text*: Immediately following the definition of $\oplus$ ($a \oplus a = a + 2$,
     $a \oplus b = \max(a, b) + 1$ for $a \ne b$), the paper prints "$a \circ a \circ a = a + 3$."
   - *Discrepancy and counterexample*: For $\oplus$, $(a \oplus a) \oplus a = (a + 2) \oplus a =
     a + 3$ holds unconditionally (`tropDeformAdd_three_self`). For $\circ$,
     `exists_logAdd_three_self_ne` proves that $(0 \circ 0) \circ 0 = \log_{\sqrt{2}} 3 \ne 3$.

4. **Section 2.3 (`SM5final5bis11.tex`, lines 387--390): Domain of $L_2(a^b) \le \sqrt{ab}$**
   - *Compiled text*: "For $a, b \ge 4$, we have the following inequalities:
     $L_2(a^b) \le \sqrt{ab} \le \frac{a+b}{2} \le a \circ b - 2$."
   - *Discrepancy and counterexample*: The second and third inequalities hold for all $a, b \ge 0$
     and $a, b \in \mathbb{R}$, respectively (`sqrt_mul_le_arith_mean`,
     `arith_mean_le_logAdd_sub_two`), and $L_2(a^b) \le \sqrt{ab}$ holds on the symmetric/ordered
     sector $4 \le b \le a$ (`univLog2_rpow_le_sqrt_mul_of_le`, `first_mean_chain_of_le`,
     `first_mean_chain_diag`). However, $L_2(a^b) \le \sqrt{ab}$ is false in general when
     $b > a \ge 4$: `exists_sqrt_mul_lt_univLog2_rpow` witnesses $a = 4, b = 100$ where
     $\sqrt{4 \cdot 100} = 20 < L_2(4^{100})$ (since $20^{20} < 4^{100}$).

5. **Section 2.4 (`SM5final5bis11.tex`, line 421): Additivity $\sqrt{2}^{s \oplus t} = \sqrt{2}^s + \sqrt{2}^t$**
   - *Compiled text*: States $\sqrt{2}^{s \oplus t} = \sqrt{2}^s + \sqrt{2}^t$ for $f(t) = \sqrt{2}^t$
     and extends to $\mathbb{R} \times \mathbb{R}$ via $(-\infty, t)$.
   - *Discrepancy and counterexample*: Additivity holds for $\circ$ (`rpow_logAdd`) and on the
     diagonal $s = t$ and neutral element $-\infty$ for $\oplus$
     (`withBotSqrtTwoPow_tropDeformAdd_self`), whereas `exists_sqrt_two_rpow_tropDeformAdd_ne`
     proves $\sqrt{2}^{0 \oplus 2} = 2\sqrt{2} \ne 1 + 2 = \sqrt{2}^0 + \sqrt{2}^2$. (In addition,
     `logEulerPair` requires $\cos(\sqrt{2}^t) \ne 0$ and $\sin(\sqrt{2}^t) \ne 0$ so that $\log_2$
     is evaluated at positive arguments; see `two_rpow_logEulerPair_sum_eq_one`.)

6. **Appendix, Section 4.2 (`SM5final5bis11.tex`, lines 713--725): Trigonometric identities in weak racks**
   - *Compiled text*: Repeats all six identities ($\cos \Pi = U$, $\sin \Pi = O$,
     $\cos(xy) = \cos x \cos y$, $\cos(x \diamond y) = \cos x \diamond \cos y$,
     $\sin(xy) = \sin x \sin y$, $\sin(x \diamond y) = \sin x \diamond \sin y$) for a general weak
     rack.
   - *Discrepancy and counterexamples*: Because a weak rack lacks left/right cancellation, only
     $\cos \Pi = U$ (`weakRackCos_pi`), $\cos(xy) = \cos x \cos y$ (`weakRackCos_act`),
     $\sin(x \diamond y) = \sin x \diamond \sin y$ (`weakRackSin_invAct`), and
     $\sin(\cos x) = \cos(\sin x)$ (`weakRackSin_weakRackCos`) hold in every weak rack.
     Counterexamples on finite Boolean algebras are proved in `exists_not_weakRackSin_pi` (using
     `boolSupInfWeakRack Bool`), `exists_not_weakRackCos_invAct`, and `exists_not_weakRackSin_act`
     (using `boolImpDiffWeakRack Bool`). Consequently, the weak-rack Euler identity yields
     $\exp_e(\Delta(\Pi)) = (U, \sin_e \Pi)$ (`euler_identity_weakRack`).

7. **Appendix, Section 4.3 (`SM5final5bis11.tex`, lines 847--867): Product/notation details in Remark 4.11**
   - *Compiled text*: Equations `(f11b)` and `(f111b)` write $e^{x(i \cosh y + j \sinh y)} =
     \cos x + i \sin x \cosh y + I \sin x \sinh y$ (switching $j$ and $I$ between LHS and RHS) and
     $x e^{h \cos y + H \sin y)}$ (unmatched right parenthesis). In addition, for generators
     satisfying $e_1^2 = \sigma_1$, $e_2^2 = \sigma_2$, and $e_1 e_2 = e_2 e_1 = 0$, the product in
     the 3-dimensional algebra $\mathbb{R} \oplus \mathbb{R}e_1 \oplus \mathbb{R}e_2$ is associative
     precisely when $\sigma_1 = \sigma_2 = 0$ (`QuadricAlg.associative_iff_zero`), while remaining
     power-associative on every 2-dimensional subalgebra $\mathbb{R} \oplus \mathbb{R}(a e_1 + b e_2)$.
   - *Formalization note*: Equations `(f11)`, `(f11b)`, and `(f111)` are proved for the convergent
     exponential power series `algExp` in arbitrary unital real normed algebras (`quadric_f11`,
     `quadric_f11b`, `quadric_f111`) and instantiated on the nontrivial 3-dimensional algebras
     `QuadricAlg (-1) (-1)`, `QuadricAlg (-1) 1`, and `QuadricAlg 1 1` (`quadricAlg_f11`,
     `quadricAlg_f11b`, `quadricAlg_f111`), while `(f111b)` and `(f1111)` are proved using
     `NormedSpace.exp` and instantiated on the associative algebra `QuadricAlg 0 0`.

## Source & Attribution

- **Title**: *Remembering Solomon Marcus*
- **Author(s)**: Florin Nichita
- **Copyright**: Copyright © 2026 Florin Nichita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18224 (`arXiv:2609.18224v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical constructions, identities, inequalities, and
theorems in Florin Nichita, *Remembering Solomon Marcus* (`arXiv:2609.18224v1`, compiled source
`SM5final5bis11.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Non-mathematical biographical, literary, and commentary prose (abstract, Section 1 historical
remarks, Section 3 conclusions) lies outside the mathematical content; the mathematical formulas
appearing in Section 1 (`project_euler_sum`, `complex_euler_identity`) and all mathematical
content in Sections 2 and 4 are formalized. Where a printed inequality or identity holds only on
a restricted domain or fails for general weak racks, both the sharp corrected theorem and an
explicit Lean 4 counterexample are included (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2609_18224.lean` (`Papers.arxiv_2609_18224`): top-level umbrella module
  re-exporting all submodules.
- `Papers/arxiv_2609_18224/Defs.lean`: definitions and `@[simp]`/unfolding API for universal
  logarithms `univLog2`, `univLog3`, generalized radical `genRad2`, operations `logAdd` ($\circ$),
  `tropDeformAdd` ($\oplus$), `withBotTropDeformAdd`, symmetric exponentiation `symmPow`,
  `logEulerPair`, `WeakRack`, rack/weak-rack trigonometric, exponential, and hyperbolic maps,
  and the set-theoretic Quantum Yang--Baxter predicate `IsSetTheoreticQYBE`.
- `Papers/arxiv_2609_18224/RealOperations.lean`: Section 1 arithmetic identities, Section 2.1
  universal logarithm/radical evaluations and sharp comparison bounds (`[1, 4] ∪ [256, ∞)`),
  Section 2.2 algebraic laws, Section 2.3 mean-type inequality chains (with sharp $4 \le b \le a$
  and natural-number $1 \le a, b$ proofs plus counterexamples), and Section 2.4 extended Euler
  identities on `WithBot ℝ`.
- `Papers/arxiv_2609_18224/RackTrigonometry.lean`: Section 4.1 rack axiom equivalence, group
  conjugation quandle, rack trigonometry, and induced `trigRack`; Section 4.2 Boolean algebra
  weak racks, valid weak-rack identities, and finite `Bool` counterexamples; Section 4.3 dual
  and self-dual racks, product-with-dual preservation, diagonal shelf homomorphism, rack and
  weak-rack Euler formulas/identities, hyperbolic decompositions, and Quantum Yang--Baxter
  theorems.
- `Papers/arxiv_2609_18224/ConicsQuadrics.lean`: Appendix Remarks 4.9--4.11 establishing the
  classical Euler formula/diagram/identity, 2-dimensional conic Euler formulas ($\mathbb{C}$,
  split-complex $\mathbb{R} \times \mathbb{R}$, and `DualNumber ℝ`), and 3-dimensional quadric
  Euler formulas both in arbitrary real normed algebras and in the explicit 3-dimensional real
  algebra `QuadricAlg σ₁ σ₂`.
- `## Formalization Notes`: statement discrepancies, domain restrictions, and
  machine-checked counterexamples relative to `arXiv:2609.18224v1`.
