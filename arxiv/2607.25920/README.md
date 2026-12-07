# Affine Subspace Statistics in $\mathbb{F}_2^n$ (`arXiv:2607.25920`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, intermediate lemmas, propositions, claims,
and theorems in Ting-Wei Chao, Zixuan Xu, and Dmitrii Zakharov, *Asymptotically sharp bounds for
affine subspace statistics in $\mathbb{F}_2^n$*, `arXiv:2607.25920`
(`paper-v2.tex`, dated 2026-07-28).

All declarations are proved inside `namespace Papers.arxiv_2607_25920` strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional
axioms.

## Formalization Notes

Source formalized: `paper-v2.tex` (`arXiv:2607.25920`, dated
2026-07-28).

None.

## Source & Attribution

- **Title**: *Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$*
- **Author(s)**: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov
- **Copyright**: Copyright © 2026 Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25920 (`arXiv:2607.25920v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `paper-v2.tex` (`arXiv:2607.25920`, 2026-07-28).
- **Canonical carriers reused**:
  - Ambient space `Fin n → ZMod 2`, subspaces `Submodule (ZMod 2) (Fin n → ZMod 2)`, and affine
    flats `AffineSubspace (ZMod 2) (Fin n → ZMod 2)`.
  - Subspace counting (`PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount`), Gaussian
    binomial bounds (`PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds`),
    affine-subspace cardinality (`PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality`),
    projective blocking sets (`PaperLib.LinearAlgebra.LinearSet.BlockingSet`), and Gowers box
    inner products (`PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_25920.lean` | Top-level entry module re-exporting all paper modules |
| `Papers/arxiv_2607_25920/Defs.lean` | `grSet`, `affSet`, exact counts, averaging, `lambdaStarA`, `lambdaStar`, monotonicity, `lambdaStarLimit` |
| `Papers/arxiv_2607_25920/LowerBound.lean` | Parallel-flat construction, finite-rank Grassmannian probability, Gaussian binomial limit, Proposition 1.1 (`prop_lower`, `prop_lower_asymptotic`) |
| `Papers/arxiv_2607_25920/FourierBlocking.lean` | Unnormalized $\mathbb{F}_2$-Fourier transform, coset inversion identity, Bose–Burton specialization, $2$-adic Fourier-support lower bound |
| `Papers/arxiv_2607_25920/NiceExtensions.lean` | Local bad density `rhoFlat`, translation to linear subspace $W$, $|S|=2s$, Fourier support bounds, `IsNiceSubspace`, `extFamily`, `ncard_extFamily`, `ncard_inter_coset_ne` |
| `Papers/arxiv_2607_25920/ForcedBad.lean` | $(d+1)$-flat fiber decomposition $Q^+ = Q \cup (Q + w)$, double counting, forced bad flats (`forced_bad_of_isNiceSubspace`) |
| `Papers/arxiv_2607_25920/NiceCount.lean` | Ordered-basis counting of nice $a$-subspaces (`ncard_isNiceSubspace_ge`) and factorization of `|\mathrm{Aff}(d+a, d)|` |
| `Papers/arxiv_2607_25920/MainBound.lean` | Proposition 3.1 (`prop_finite`), Theorem 1.2 (`thm_main_upper`, `thm_main`), `(1 + o(1)) 2^{-k}` corollary (`thm_main_asymptotic_one_sub`), non-vacuity check |
| `Papers/arxiv_2607_25920/SingletonCase.lean` | Box operator $\Lambda_d$, Gowers–Cauchy–Schwarz lemma, degenerate direction bound, labeled-flat comparison, Bernoulli random-set lower bound, Theorem 1.3 (`lambdaStarLimit_singleton_eq`, `tendsto_lambdaStarLimit_singleton`) |

## Source-to-Lean Correspondence

| Source item (`paper-v2.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 definitions (`L96-L105`), monotonicity | `Defs.lambdaStarA`, `Defs.lambdaStar`, `Defs.lambdaStar_succ_le`, `Defs.lambdaStarLimit`, `Defs.tendsto_lambdaStar_atTop` |
| Section 2 (`L170-L185`) $\mathrm{Gr}(n, d)$, $\mathrm{Aff}(n, d)$ counts | `Defs.ncard_grSet`, `Defs.ncard_affSet` |
| Proposition 1.1 (`prop:lower`) & Section 2.1 | `LowerBound.ncard_surjective_restrict_grSet`, `LowerBound.eq_finite_rank_prob_le_lambdaStar`, `LowerBound.tendsto_finite_rank_prob`, `LowerBound.prop_lower`, `LowerBound.prop_lower_asymptotic` |
| Section 2.2 coset Fourier identity (`eq:coset-fourier`) | `FourierBlocking.sum_coset_eq_fourier` |
| Theorem 2.1 (`thm:bose-burton`, binary specialization) | `FourierBlocking.bose_burton_zmod2`, `FourierBlocking.bose_burton_zmod2_vectors` |
| Lemma 2.2 (`lem:2adic-support`) | `FourierBlocking.two_adic_fourierSupp_card` |
| Section 3 local bad density, $|S|=2s$, support bounds | `NiceExtensions.exists_affSet_rhoFlat_le`, `NiceExtensions.translate_to_linear_subspace`, `NiceExtensions.ncard_S_eq_two_mul_of_rhoFlat_lt`, `NiceExtensions.rhoFlat_linear_eq_fourierSupp`, `NiceExtensions.fourierSupp_card_bounds` |
| Section 3 nice subspace definition (`L364-L366`) | `NiceExtensions.IsNiceSubspace` |
| Claim 3.3 (`claim:extensions`) | `NiceExtensions.ncard_extFamily` |
| Section 3 unequal cosets (`eq:unequal-cosets`) | `NiceExtensions.ncard_inter_coset_ne` |
| Claim 3.4 (`claim:forced-bad`) | `ForcedBad.forced_bad_of_isNiceSubspace` |
| Section 3 nice-subspace count (`eq:nice-count`) & `eq:all-flats` | `NiceCount.ncard_isNiceSubspace_ge`, `NiceCount.ncard_affSet_eq_two_pow_mul_prod` |
| Proposition 3.1 (`prop:finite`) | `MainBound.prop_finite` |
| Theorem 1.2 (`thm:main`) & `(1+o(1))2^{-k}` corollary | `MainBound.thm_main_upper`, `MainBound.thm_main`, `MainBound.thm_main_asymptotic_one_sub` |
| Lemma 4.1 (`lem:gcs`) | `SingletonCase.lambdaD_one_le_diag` |
| Theorem 1.3 (`thm:singleton`) & Section 4 bounds | `SingletonCase.degenerateProb_lt_pow`, `SingletonCase.mul_lambdaStarA_le_labeledSingletonProb`, `SingletonCase.labeledSingletonProb_le`, `SingletonCase.le_lambdaStar_singleton`, `SingletonCase.lambdaStarLimit_singleton_eq`, `SingletonCase.tendsto_lambdaStarLimit_singleton` |
