# Cantor measures with odd base do not admit Fourier frames (`arXiv:2607.08656`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Cantor measures with odd base do not admit Fourier frames* (`arXiv:2607.08656`).

## Source & Attribution

- **Title**: *Cantor measures with odd base do not admit Fourier frames*
- **Author(s)**: Jaume de Dios Pont, Lukas Liehr, Mitchell A. Taylor
- **Copyright**: Copyright © 2026 Jaume de Dios Pont, Lukas Liehr, and Mitchell A. Taylor (retained under the source license; no separate copyright notice appears in `paper.tex`)
- **Source**: https://arxiv.org/abs/2607.08656 (`arXiv:2607.08656v1`, `paper.tex`)
- **Source Paper License**: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_08656/` (re-exported via `Papers/arxiv_2607_08656.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and main theorems in Sections 1–5 of `paper.tex` are formalized without `sorry` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Base-$b$ Cantor measure**: Defined genuinely on the infinite product space `BoolSeq := ℕ → Fin 2` equipped with the fair Bernoulli product measure `uniformBoolSeq`, pushed forward by `cantorCode b`. For $b = 3$, `cantorMeasure_three_eq` and `cantorSetBase_three_eq` identify these objects with the canonical middle-third Cantor measure `TauCeti.cantorStieltjesFunction.measure` and `cantorSet`.
- **Fourier frames & Cantor Haar basis**: Exponential waves `expWaveLp`, exponential systems (`IsExpSystem`, `IsExpFamily`), and frames (`IsFrame`, `IsFourierFrame`, bridged to `InnerProductSpace.IsHilbertFrame`) live in `Lp ℂ 2 (cantorMeasure b)`, with an explicit orthonormal basis `cantorHaarBasis` for the orthogonal detail subspace $W_n = V_n \ominus V_{n-1}$.
- **Contradiction argument & main result**: Formalizes the circle test polynomials $p_n$, the sampling measure $\sigma_n$, Cauchy–Schwarz lower bounds, the trigonometric inequality for odd integers $b > 1$, dominated convergence for $X_n(\lambda)$, the main nonexistence theorem `not_isFourierFrame_cantorMeasure` (and `noFourierFrameExists`), the middle-third specialization `not_isFourierFrame_cantorStieltjes`, and the joint non-vacuity witness `exists_isExpSystem_cantorMeasure_three`.

## Section-to-Module Mapping

All Lean declarations reside in namespace `Papers.arxiv_2607_08656.CantorFourier`.

| Source section | Mathematical content | Lean module(s) |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1) | Fourier frames, frame-spectral measures, Theorem 1.1 | `HaarSampling.lean`, `NoFourierFrame.lean` |
| Section 2 (Lemma 2.1) | Symbolic space, self-similar measure $\mu_b$, cylinders $C_\eta$ | `CantorMeasure.lean` |
| Section 3 (Lemmas 3.1, 3.2, 3.3, 3.4; Propositions 3.5, 3.6) | Fourier transform identity, odd-base trigonometric bound, Haar basis of $W_n$, digit bijection $q_m$, sampling measure $\sigma_n$ | `CirclePolynomials.lean`, `HaarSampling.lean` |
| Section 4 (Proposition 4.1, Proof of Theorem 1.1) | Test polynomials $p_n$, product formula for $F$, Cauchy–Schwarz bounds, dominated convergence contradiction | `CirclePolynomials.lean`, `NoFourierFrame.lean` |
| Section 5 (`NoFourierFrameExists`, `cantor_μ`, `IsExpSystem`, `IsFrame`) | Lean theorem formulation, Cantor measure, exponential system, and frame predicates | `CantorMeasure.lean`, `HaarSampling.lean`, `NoFourierFrame.lean` |
| Umbrella re-export | Public export of all submodules | `Papers/arxiv_2607_08656.lean` |

## Formalization Notes

- **Bernoulli product measure (`uniformBoolSeq`)**: Section 5.1 of `paper.tex` uses the deprecated `PMF.uniformOfFintype`; this formalization uses `Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))`, which defines the identical fair Bernoulli measure on `Fin 2`.
- **Trigonometric bound (Lemma 3.2)**: `cos_sq_ge_inv_sq_mul_sin_sq_mul_cos_sq_mul` is proved for all odd natural numbers `b` (including `b = 1` trivially, in addition to `b > 1`).

## Related formalizations

- **jaumededios/Cantor_Measure_Frames (Lean 4 formalization by Jaume de Dios Pont, Lukas Liehr, and Mitchell A. Taylor)** ([https://github.com/jaumededios/Cantor_Measure_Frames](https://github.com/jaumededios/Cantor_Measure_Frames)) — Authors' original Lean 4/Mathlib formalization accompanying arXiv:2607.08656 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
- [https://github.com/jaumededios/cantor-frames-palomar](https://github.com/jaumededios/cantor-frames-palomar) — Independent Lean 4 formalization (Cantor measures with odd base do not admit Fourier frames) of arXiv:2607.08656.
