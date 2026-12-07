# Formalization of *Bellis strong stable sets on infinite hyperbolic surfaces* (`arXiv:2604.02649`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bellis strong stable sets on infinite hyperbolic surfaces*
- **Author(s)**: Sergi Burniol Clotet, Françoise Dal'Bo, Sergio Herrero Vila
- **Copyright**: Copyright © 2026 Sergi Burniol Clotet, Françoise Dal'Bo, Sergio Herrero Vila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02649 (`arXiv:2604.02649v1`, 2026-04-03; `STRONG_STABLE_SETS.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled mathematical definition, property, lemma, proposition, theorem, and remark in `STRONG_STABLE_SETS.tex`, checked strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture assumptions.

The formalization models the hyperbolic plane via `UpperHalfPlane` ($\mathbb{H}^2$), the ideal boundary via `OnePoint ℝ` ($\partial\mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$), the unit tangent bundle $T^1\mathbb{H}^2$ via $\mathrm{PSL}(2, \mathbb{R})$ (`Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ`) acting on $\tilde u_0$ (basepoint $i$, forward endpoint $\infty$), and the quotient surface and unit tangent bundle via `MulAction.orbitRel.Quotient Γ ℍ` and `MulAction.orbitRel.Quotient Γ PSL(2, ℝ)` for discrete subgroups $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$.

## Module Map

| Module | Source Coverage | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2604_02649` (`Papers/arxiv_2604_02649.lean`) | Full paper umbrella | Re-exports all 8 submodules below |
| `Papers.arxiv_2604_02649.Defs` | §2 (`Preliminaries`, Defs 1–4) | `busemann`, `horocycle`, `geodesicFlow`, `horocycleFlow`, `distOne`, `surfDistOne`, `strongStableSet`, `horocycleOrbit_subset_strongStableSet`, `IsNestedSequence` |
| `Papers.arxiv_2604_02649.NestedSequence` | §2 (, Property 5) | `tendsto_attractingReal_atTop`, `tendsto_repellingReal_atBot`, `tendsto_crossingTime_atTop`, `axisMatrix`, `eq_axisMatrix_conj_dilation`, `hyperbolic_smul_strictMono_nonneg` |
| `Papers.arxiv_2604_02649.Appendix` | Appendix A (, Thm 14 , Prop 15 ) | `distTwo`, `surfDistTwo`, `strongStableSetTwo`, `tendsto_distOne_iff_tendsto_distTwo`, `strongStableSet_eq_strongStableSetTwo` |
| `Papers.arxiv_2604_02649.Winding` | §3 (, Prop 8 ) | `wind`, `mul_wind`, `windingTime`, `windingTime_conj`, `geodesicFlow_windingTime_wind_mem_horocycleFlow`, `abs_windingTime_le_translationLength` |
| `Papers.arxiv_2604_02649.WindingBound` | §3 (Prop 9 ) | `key_proposition` |
| `Papers.arxiv_2604_02649.WindingSequences` | §4 (Prop 10 ), §4.1 (Lemma 11 , Prop 12 , Remark ) | `countable_of_discrete_psl`, `exists_nestedSequence_of_crosses_closed_geodesics`, `betaProd`, `tailProd`, `seqVector`, `tendsto_seqVector`, `cauchySeq_windingTimeSeq`, `wAlpha`, `surfProj_wAlpha_mem_closure_horocycleOrbit` |
| `Papers.arxiv_2604_02649.SchottkyWitness` | Concrete non-vacuity witness | `schottkyGen`, `discreteTopology_closure_schottkyGen`, `isNestedSequence_schottkyGen`, `pairwise_distinct_schottkyAxes` |
| `Papers.arxiv_2604_02649.MainTheorem` | §4.2 (Prop 13 , Remark), §4.3, Main Theorem | `IsNestedSequence.subseq`, `uncountable_admissibleSubseq`, `prop_lema_clave`, `wAlpha_mem_strongStableSet`, `uncountable_wAlpha_forwardEndpoint`, `main_theorem`, `main_theorem_distTwo`, `main_theorem_schottky_witness` |

## Statement & Formalization Notes

- **Generalization beyond torsion-free groups**: While the paper states $\Gamma < \mathrm{PSL}(2, \mathbb{R})$ as a torsion-free discrete subgroup (`STRONG_STABLE_SETS.tex:270`), none of the proofs require torsion-freeness; `main_theorem` and `main_theorem_distTwo` hold for any discrete subgroup `[DiscreteTopology Γ]`.
- **Base case cutoff in Proposition 13**: In `prop_lema_clave`, choosing $T_0 := 3$ (rather than $T_0 = 0$ in the paper's proof sketch) guarantees $t + r_m \ge 0$ uniformly across all $t \ge T_\ell$ since $|r_m| \le 3$, matching the theorem's statement $\exists T_\ell \ge 0$.
- **Distinct closed geodesics & uncountability**: The condition in Theorem  that $u(\mathbb{R}^+)$ meets infinitely many closed geodesics whose lengths tend to $0$ is modeled by an injective sequence `γ₀ : ℕ → Γ` of hyperbolic elements whose projected axes in $\Gamma \backslash \mathbb{H}^2$ are pairwise distinct, intersected by `surfBasepoint Γ (surfGeodesicFlow Γ t u)` at times $t \ge 0$, with $\ell(\gamma_0(n)) \to 0$. The conclusion shows $h_{\mathbb{R}} u \subsetneq W^{ss}(u)$ and constructs an uncountable subset $S \subseteq W^{ss}(u)$ whose horocyclic orbits $h_{\mathbb{R}} v$ ($v \in S$) are pairwise disjoint and partition $W^{ss}(u)$, both for $W_{d_1}^{ss}(u)$ (`main_theorem`) and for $W_{d_2}^{ss}(u)$ (`main_theorem_distTwo`).
- **Joint non-vacuity**: `main_theorem_schottky_witness` constructs an explicit infinite Schottky Ping-Pong subgroup $\Gamma = \langle \gamma_n : n \ge 0 \rangle$ and verifies all hypotheses of `main_theorem` and `main_theorem_distTwo` jointly on $T^1(\Gamma \backslash \mathbb{H}^2)$.
