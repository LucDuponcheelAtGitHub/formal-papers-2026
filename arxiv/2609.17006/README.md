# Unipotence of a Double Commutator with Transvections

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Ihechukwu Chinyere
- **Source:** `arXiv:2609.17006v2` (*Unipotence of a double commutator with transvections*, 2026-09-17)
- **Umbrella module:** `Papers/arxiv-2609.17006.lean` (`Papers.arxiv_2609_17006`)

## Formalization Notes

No mathematical divergences or source discrepancies were encountered; every statement and proof from `arXiv:2609.17006v2` is formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Unipotence of a double commutator with transvections*
- **Author(s)**: Ihechukwu Chinyere
- **Copyright**: Copyright © 2026 Ihechukwu Chinyere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17006 (`arXiv:2609.17006`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

Every definition, lemma, remark, and theorem in the compiled LaTeX source `TrivTrans.tex` of `arXiv:2609.17006v2` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external pillar axioms or open-conjecture hypotheses are used, and no sections or cases of the paper are omitted.

## Mathematical Overview

Let $R$ be a nonzero commutative ring with identity (`[CommRing R] [Nontrivial R]`), let $n \ge 3$, and let $\sigma \in \mathrm{GL}_n(R)$ (`GL (Fin n) R`). Using the group commutator convention $[g, h] = g h g^{-1} h^{-1}$ (`⁅g, h⁆` under `open scoped commutatorElement`), Problem 10.46 of the *Kourovka Notebook* (proposed by V. M. Petechuk) asks whether there exist transvections $\tau_1, \tau_2 \in \mathrm{GL}_n(R)$ whose double commutator $\big[[\sigma, \tau_1], \tau_2\big]$ is unipotent.

Chinyere proves the stronger identity statement over every nonzero commutative ring with identity (including rings with zero divisors): for every $\sigma \in \mathrm{GL}_n(R)$ with $n \ge 3$, there exist nonidentity rank-one transvections $\tau_1, \tau_2 \in \mathrm{GL}_n(R)$ such that

$$\big[[\sigma, \tau_1], \tau_2\big] = I_n.$$

The proof proceeds in three stages:

1. **Rank-one operator calculus:** Rank-one operators $x \mapsto f(x) \cdot u$ are represented by `LinearMap.smulRight f u` in `Module.End R V` and by `LinearMap.toMatrix' (f.smulRight u)` in `Matrix m m R`. Their quadratic, product, and general-linear conjugation identities govern products and conjugates of elementary transvections $\tau = I_n + u \otimes f$ with $f(u) = 0$ and $u \otimes f \neq 0$ (`IsRankOneTransvection`), which coincide with nonidentity elements of `LinearEquiv.transvections`.
2. **Annihilating linear functionals for $n \ge 3$:** Fixing a standard basis vector $v = e_i$ and putting $w = \sigma v$, choosing two distinct indices $j \neq k$ different from $i$ and using commutativity $w_k w_j - w_j w_k = 0$ produces a nonzero linear functional $f \in (R^n)^*$ satisfying $f(v) = f(\sigma v) = 0$ (whereas at $n = 2$ over $\mathbb{Z}$, no nonzero functional annihilates both $e_0$ and $e_1$).
3. **Double commutator cancellation:** Setting $N = v \otimes f$, $\tau_1 = I_n + N$, and $M = \sigma N \sigma^{-1}$ gives $N^2 = M^2 = N M = (M N)^2 = 0$, so $A = [\sigma, \tau_1] = I_n + M - N - M N$ commutes with $I_n + M N$. Choosing $\tau_2 = I_n + M N$ when $M N \neq 0$ (with unimodular direction vector $\sigma v$) and $\tau_2 = \tau_1$ when $M N = 0$ (with unimodular direction vector $v$) yields $\big[[\sigma, \tau_1], \tau_2\big] = I_n$.

To illustrate the theorem on a ring with zero divisors, the formalization also constructs an explicit zero-divisor shear and a non-identity, non-unipotent $3$-cycle permutation matrix in $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$.

## Module Mapping

| Module | Source Coverage (`TrivTrans.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_17006/RankOneTransvection.lean` | Section 1 (commutator and rank-one conventions), Section 2 (Definition 2.1, Lemma 2.2, Definition 2.3, Remark 2.4, Lemma 2.5, Definition 2.6) | Rank-one endomorphism and matrix identities, `IsRankOneTransvection` and equivalence with nonidentity `LinearEquiv.transvections`, unimodular direction vectors, standard-basis nonvanishing, `Matrix.GeneralLinearGroup.IsUnipotent`, and $\mathrm{GL}_3(\mathbb{Z})$ benchmarks |
| `Papers/arxiv_2609_17006/DoubleCommutator.lean` | Abstract, Section 1 (Problem 10.46 unipotence consequence and rings with zero divisors), Section 2 (Lemma 2.7, Remark 2.8, Theorem 2.9) | Annihilating functional existence for $n \ge 3$ and failure at $n = 2$, coordinate-free and matrix trivial double commutator theorems, unimodular-direction and `LinearEquiv.transvections` refinements, unipotence corollary, and $\mathrm{GL}_3(\mathbb{Z}/6\mathbb{Z})$ witnesses |
| `Papers/arxiv-2609.17006.lean` | Full paper (`arXiv:2609.17006v2`) | Public umbrella module re-exporting both modules |

## Key Declarations

```lean
-- Lemma 2.7: nonzero functional annihilating e_i and w for n ≥ 3
Papers.arxiv_2609_17006.LinearMap.exists_dual_ne_zero_apply_single_eq_zero_and_apply_eq_zero :
  ∀ {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}, 3 ≤ n →
    ∀ (i : Fin n) (w : Fin n → R),
      ∃ f : Module.Dual R (Fin n → R), f ≠ 0 ∧ f (Pi.single i 1) = 0 ∧ f w = 0

-- Theorem 2.9: trivial double commutator with nonidentity transvections
Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.exists_isRankOneTransvection_double_commutator_eq_one :
  ∀ {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}, 3 ≤ n →
    ∀ (σ : GL (Fin n) R),
      ∃ τ₁ τ₂ : GL (Fin n) R,
        τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
          Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.IsRankOneTransvection τ₁ ∧
          Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.IsRankOneTransvection τ₂ ∧
          ⁅⁅σ, τ₁⁆, τ₂⁆ = 1

-- Formulation via Mathlib's `LinearEquiv.transvections`
Papers.arxiv_2609_17006.LinearEquiv.exists_mem_transvections_double_commutator_eq_one :
  ∀ {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}, 3 ≤ n →
    ∀ (σ : (Fin n → R) ≃ₗ[R] (Fin n → R)),
      ∃ τ₁ τ₂ : (Fin n → R) ≃ₗ[R] (Fin n → R),
        τ₁ ∈ LinearEquiv.transvections R (Fin n → R) ∧ τ₁ ≠ 1 ∧
          τ₂ ∈ LinearEquiv.transvections R (Fin n → R) ∧ τ₂ ≠ 1 ∧
          ⁅⁅σ, τ₁⁆, τ₂⁆ = 1

-- Kourovka Notebook Problem 10.46 unipotence consequence over commutative rings
Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.exists_isRankOneTransvection_isUnipotent_double_commutator :
  ∀ {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}, 3 ≤ n →
    ∀ (σ : GL (Fin n) R),
      ∃ τ₁ τ₂ : GL (Fin n) R,
        τ₁ ≠ 1 ∧ τ₂ ≠ 1 ∧
          Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.IsRankOneTransvection τ₁ ∧
          Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.IsRankOneTransvection τ₂ ∧
          Papers.arxiv_2609_17006.Matrix.GeneralLinearGroup.IsUnipotent ⁅⁅σ, τ₁⁆, τ₂⁆
```
