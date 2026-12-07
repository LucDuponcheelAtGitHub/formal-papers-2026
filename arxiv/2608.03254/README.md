# Cyclic-by-Abelian Counterexamples to the Second and Third Zassenhaus Conjectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brecht F. Verbeken, *Cyclic-by-abelian counterexamples to the second and third Zassenhaus conjectures* (`arXiv:2608.03254v1`, https://arxiv.org/abs/2608.03254v1).

## Scope

- **Completeness**: All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in `main.tex` (`arXiv:2608.03254v1`) are formalized without `sorry`, with one local note regarding Eq. (36) in Lemma 6.1, which is formally counterexampled and repaired to its sharp form (`2R ∩ R_± = 2𝔞_± ⊆ 2R_±`) under `## Formalization Notes` below without affecting any downstream result.
- **Proof notes**: Every theorem in this formalization — including Theorem 1.1 (`verbeken_main_theorem`) and Corollary 1.2 (`cor_pointwise_rational_conjugacy`) — is proved directly in Lean 4. In particular, Corollary 1.2 is proved directly via the three-corner central-idempotent decomposition of `ℚ[G_r]` rather than appealing to external literature on `(ZC1)`.

## Formalization Notes

- **Two-lattice intersection identity in Lemma 6.1 (Eq. (36), `main.tex:1106-1110`, `arXiv:2608.03254v1`)**:
  - **Compiled statement**: For an additively torsion-free ring $R$ with central involution $z \in R$, $e = (1+z)/2 \in \mathbb{Q} \otimes_{\mathbb{Z}} R$, $R_+ = eR$, and $R_- = (1-e)R$, Eq. (36) states that $2R \cap R_+ = 2R_+$ and $2R \cap R_- = 2R_-$ inside $\mathbb{Q} R$.
  - **Clarification and counterexample**: For $a = er \in R_+$, one has $2a = (1+z)r \in \mathfrak{a}_+ = R \cap R_+$, which need not lie in $2R$. On the additively torsion-free ring $R = \mathbb{Z}[C_2]$ with central involution $z$ the nontrivial generator of $C_2$, the elements $2e = 1 + z \in 2R_+$ and $2(1-e) = 1 - z \in 2R_-$ have odd coefficient $1$ at $1 \in C_2$, so neither lies in $2R$. This is proved under standard Lean axioms in `Papers.arxiv_2608_03254.counterexample_eq_twolatticeintersection` (`Papers/arxiv-2608.03254/GlobalAutomorphism.lean`).
  - **Sharp repair and downstream preservation**: The exact intersections are $2R \cap R_+ = 2\mathfrak{a}_+ \subseteq 2R_+$ and $2R \cap R_- = 2\mathfrak{a}_- \subseteq 2R_-$, proved in `Papers.arxiv_2608_03254.centralInvolutionPullback_two_lattice_exact` and `Papers.arxiv_2608_03254.centralInvolutionPullback_two_lattice_subset` (backed by `Ring.ratInclude_two_mul_inter_range_plusProjRing_eq` and `Ring.ratInclude_two_mul_inter_range_minusProjRing_eq` in `PaperLib/Algebra/Group/RingUnits/Pullback.lean`). Every downstream gluing step in Section 6 only requires the inclusion $2\Lambda \cap (1-e)\Lambda \subseteq 2(1-e)\Lambda \subseteq \mathfrak{a}_-$, so all subsequent constructions and main theorems hold unchanged.

## Module Map

### Paper Modules (`Papers/arxiv-2608.03254/`)

| Module | Sections | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2608.03254.lean` | Umbrella | Public re-export of all paper modules |
| `DefiningGroups.lean` | §2, §3 | Groups `W`, `G_r = (C_5 × C_3 × C_r) ⋊ W`, `δ`, centralizers, `lem:Wcalculations`, `prop:derived` |
| `QuotientTower.lean` | §3 | Involution `σ`, quotient groups `G_3`, `G_5`, `H`, quotient isomorphisms, `σ_{G_3}`, `σ_{G_5}`, `σ_H` |
| `MuUnit.lean` | §3.1 | Outerness of `δ` and `σ_H`; central idempotent `e`, element `s`, unit `μ ∈ ℤ[1/2][H]ˣ` (`lem:mu`) |
| `GroupObstruction.lean` | §3.2 | Semidirect conjugacy (`lem:semidirectconjugacy`), four nonconjugacies (`lem:four-nonconjugacies`), `Aut_c(W)` normal form (`lem:AutcWnormalform`), `Out_c(G_3) = Out_c(G_5) = 1` (`prop:Outc`) |
| `StandardPullback.lean` | §4.1 | Normal-subgroup pullback (`lem:standardpullback`), `Λ_3`, `Λ_5`, `ℤ[G_3] ≃+* ℤ[H] ×_{𝔽_3[H]} Λ_3` |
| `DoublePullback.lean` | §4.2 | Ideals `I_M`, `I_N`, `I`, `J`, quotient rings `Γ`, `Λ`, `Ω`, rational idempotents `e_M`, `e_N`, `f`, `lem:globalpullback` Parts 1–3 |
| `PullbackRings.lean` | §4.3 | Boundary quotients `Λ_3/5Λ_3`, `Λ_5/3Λ_5`, `lem:globalpullback` Part 4, CRT splitting `Ω ≃+* (Λ_3/5Λ_3) × (Λ_5/3Λ_5)` |
| `UnitsCongruences.lean` | §5.1, §5.3 | Cyclotomic quotient (`lem:cyclotomicquotient`), rational sign units `u, v`, sign automorphisms `ε_u, ε_v, ε_{uv}`, cyclotomic unit `t` and `t^{15} ∈ 1 + 2Λ` (`lem:tunit`) |
| `NuUnit.lean` | §5.2 | Integral unit `ν`, `ν^3 ≡ z (mod 5)` and `ν^3 ≡ μ (mod 3)`, boundary conjugacy bridges |
| `GlobalAutomorphism.lean` | §6 | Automorphisms `β`, `γ`, `Θ`, `θ`, `λ`, rational implementers `a_β`, `a_σ`, `a_λ`, two-lattice counterexample & sharp repair for `lem:centralinvolutionpullback`, `lem:lambdaboundary`, global augmentation-preserving automorphism `α_r`, `prop:uniformity` |
| `MainTheorem.lean` | §7, §8, §1 | Quotient descent (`lem:centraldescends`), no Zassenhaus factorization (`prop:nofactorization`), group basis `Y_r`, rational nonconjugacy (`prop:notconjugate`), failure of `(ZC2)` and `(ZC3)` (`thm:main`), smallest member `r = 7` (`rem:minimalfamily`), unconditional pointwise conjugacy (`cor:pointwise`) |

### Reusable Library Modules (`PaperLib/Algebra/Group/RingUnits/`)

- `PaperLib/Algebra/Group/RingUnits/GroupBasis.lean`: Class-preserving automorphisms (`MulAut.classPreservingSubgroup`, `MulAut.OutAut.classPreservingSubgroup`), cyclic-by-abelian groups (`Group.IsCyclicByAbelian`), normalized group bases (`MonoidAlgebra.IsGroupBasis`), Zassenhaus conjectures `(ZC1)`–`(ZC3)`, central ring automorphisms, and Zassenhaus factorizations.
- `PaperLib/Algebra/Group/RingUnits/Pullback.lean`: Universal fiber-product API for noncommutative rings, two-sided ideal pullbacks, normal-subgroup pullbacks for integral group rings, and central-involution subdirect-product pullbacks and automorphism gluing.

## Correspondence with Compiled Source (`main.tex`)

| Source Result (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2608_03254` |
| :--- | :--- |
| Theorem 1.1 (`thm:main`, L169) | `verbeken_main_properties`, `verbeken_main_theorem`, `exists_finite_cyclicByAbelian_not_satisfiesZC2`, `exists_finite_cyclicByAbelian_not_satisfiesZC3` |
| Corollary 1.2 (`cor:pointwise`, L192) | `groupBasisY_pointwise_ratConj`, `cor_pointwise_rational_conjugacy` |
| Lemma 2.1 (`lem:Wcalculations`, L259) | `commutator_W_eq`, `commutatorWEqCyclicFour`, `centralizer_wGen`, `centralizer_bGen`, `centralizer_cGen`, `centralizer_wGen_mul_cGen`, `conj_cGen_normalForm`, `conj_wGen_mul_cGen_normalForm`, `odd_of_conj_cGen_eq_zGen_mul_cGen`, `conj_nElem_of_conj_cGen_eq_zGen_mul_cGen`, `conj_mElem_of_conj_wGen_mul_cGen_eq`, `centralizerQ_inf_centralizer_bGen`, `closure_zGen_bGen_le_centralizerM` |
| Proposition 2.2 (`prop:derived`, L339) | `commutator_verbekenGroup_eq`, `commutatorEquivCyclic`, `abelianizationQuotientEquiv`, `isCyclicByAbelian_verbekenGroup` |
| Lemma 3.1 (`lem:mu`, L437) | `isUnit_muH`, `muHInv_mul_single_mul_muH`, `mapDomainRingEquiv_sigmaH_eq_conj` |
| Lemma 3.2 (`lem:semidirectconjugacy`, L472) | `semidirect_conjugacy` |
| Lemma 3.3 (`lem:four-nonconjugacies`, L491) | `not_isConj_q_w_g3`, `not_isConj_q_w_g5`, `not_isConj_n_b_g3`, `not_isConj_m_wc_g5`, `not_isConj_m_q_b_g5` |
| Lemma 3.4 (`lem:AutcWnormalform`, L536) | `autcW_normal_form` |
| Proposition 3.5 (`prop:Outc`, L560) | `outc_g3_eq_bot`, `outc_g5_eq_bot` |
| Lemma 4.1 (`lem:standardpullback`, L641) | `standardPullbackEquiv`, `g3StandardPullbackEquiv` |
| Lemma 4.2 (`lem:globalpullback`, L707) | `idealIM_inf_idealIN`, `idealIM_sup_idealIN`, `gammaPullbackEquiv`, `idealI_inf_idealJ`, `intGPullbackEquiv`, `omegaSplittingEquiv` |
| Lemma 5.1 (`lem:cyclotomicquotient`, L850) | `cyclotomicQuotToAdjoinEquiv`, `cyclotomicQuotToCyclotomicRingEquiv` |
| Lemma 5.2 (`lem:tunit`, L990) | `isUnit_tElem`, `tUnit`, `tUnit_pow_fifteen_mod_two` |
| Lemma 6.1 (`lem:centralinvolutionpullback`, L1091) | `counterexample_eq_twolatticeintersection`, `centralInvolutionPullback_two_lattice_exact`, `centralInvolutionPullback_two_lattice_subset` (see `## Formalization Notes`) |
| Lemma 6.2 (`lem:lambdaboundary`, L1192) | `lambdaToLambda3Mod5_lambdaAut`, `lambdaToLambda5Mod3_lambdaAut`, `lambdaToOmega_lambdaAut` |
| Proposition 6.3 (`prop:uniformity`, L1307) | `uniformity_integral_construction` |
| Lemma 7.1 (`lem:centraldescends`, L1341) | `isCentral_of_intertwines_quotient`, `central_descends_quotient` |
| Proposition 7.2 (`prop:nofactorization`, L1359) | `alphaAut_not_hasZassenhausFactorization` |
| Proposition 8.1 (`prop:notconjugate`, L1426) | `groupBasisY_not_ratConj_subgroup`, `groupBasisY_not_ratConj_to_ratGroupSubgroup`, `not_satisfiesZC2_verbekenGroup`, `not_satisfiesZC3_verbekenGroup` |
| Remark 8.2 (`rem:minimalfamily`, L1463) | `min_admissible_parameter`, `verbeken_smallest_member` |

## Source & Attribution

- **Title**: *Cyclic-by-abelian counterexamples to the second and third Zassenhaus conjectures*
- **Author(s)**: Brecht F. Verbeken
- **Copyright**: Copyright © 2026 Brecht F. Verbeken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03254v1 (`arXiv:2608.03254v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
