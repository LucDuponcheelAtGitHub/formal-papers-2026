# Reduced and Mixed-Precision Block Householder QR Factorization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Reduced and Mixed-Precision Block Householder QR Factorization*
- **Author(s)**: Peter Benner, Martin Köhler, Xiaobo Liu, Eda Oktay
- **Copyright**: Copyright © 2026 Peter Benner, Martin Köhler, Xiaobo Liu, Eda Oktay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38537 (`arXiv:2610.38537v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic/cost identities, and rounding-error theorems from Sections 2–4 of the preprint (`background.tex`, `reduced_mixed_house.tex`, and `error.tex`), proved unconditionally in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_38537`.

**Explicit exclusions**:
- Empirical numerical experiments, timing benchmarks, memory/throughput plots, and hardware comparisons (Section 5, `experiments.tex`, as well as experimental Tables 1–2 in Section 3) are empirical performance measurements and are out of scope for formalization.
- The expository comparison remarks at the end of Section 4 discussing the probabilistic bounds of Connolly and Higham and the `mpBQR3` algorithm of Yang, Fox, and Sanders summarize external work and are not formalized as new results of this paper.

## Formalized Results & Module Map

- **`Papers/arxiv_2610_38537.lean`**: Top-level umbrella re-exporting all submodules below.
- **`Papers/arxiv_2610_38537/Defs.lean`**:
  - IEEE-754 half-precision (`fp16UnitRoundoff = 2^(-11)`) and single-precision (`fp32UnitRoundoff = 2^(-24)`) constants and enclosures.
  - Exact Householder vector/scalar construction (`signNonzero`, `tailNormSq`, `householderAlpha`, `householderUnitVec`, `householderBeta`, `householderReflector`) bridged to `Matrix.householder`.
  - Mixed-precision rounding schedules (`ReflectorRound`, `ApplyRound`), computed reflector quantities (`flNormHighToLow`, `mpHouseholderAlpha`, `mpHouseholderVec`, `mpHouseholderBeta`, `mpApplyReflector`), and the all-orders perturbation constant `epsilonMp`.
  - Bischof–Van Loan WY factors (`wyW`, `wyY`), Schreiber–Van Loan compact WY factor (`wyT`, `wyW_eq_wyY_mul_wyT`), high-precision flop count `4 m n - 2 n^2` (with relative cost bounds against `2 m n^2` and `qrLeadingFlops`), and `mpBQR3` conversion entry count.
- **`Papers/arxiv_2610_38537/ReflectorError.lean`**:
  - Mixed-precision norm enclosure (`flNormHighToLow_sandwich`) and active diagonal perturbation (`abs_mpHouseholderAlpha_sub_le_epsilonMp`).
  - Lemma 4.1 (`lem:householder-scaler-vec`): componentwise, Euclidean-norm, first-order quadratic-remainder, and raywise `O(t^2)` bounds on `v_hat - v` and `β_hat - β`.
  - Lemma 4.2 (`thm:householder-application-mp`): Frobenius and spectral (`L2Operator`) backward error bounds (`mpApplyDeltaP`, `‖ΔP‖_F ≤ ε_m`) and first-order expansion `ε_m = (4m + 4) u_h + (4m + 25) u_l + O(μ^2)`.
  - Concrete IEEE-754 `(fp32, fp16)` non-vacuity check on `Fin 3 → ℝ`.
- **`Papers/arxiv_2610_38537/SeqApplyAndBlocks.lean`**:
  - Unconditional zero-vector extensions of exact Householder reflectors, sequential vector/matrix reflector application (`mpSeqApplyVec`, `mpSeqApplyMat`), exact-arithmetic recovery, and lower-right block embeddings (`embedLowerBlock`, `embedLowerZeroBlock`).
- **`Papers/arxiv_2610_38537/QRAlgorithm.lean`**:
  - Full QR and `Q`-formation rounding schedules (`QRRound`, `QRound`) with nontrivial `(fp32, fp16)` witnesses.
  - Full `n`-step mixed-precision Householder QR algorithm (`mpHouseholderQRStep`, `mpHouseholderQRState`, `mpHouseholderR`, `mpHouseholderExactQ`, `mpHouseholderQHat`), upper-trapezoidal invariant, orthogonality of `Q`, per-step column evolution, and exact-arithmetic recovery.
- **`Papers/arxiv_2610_38537/QRBackwardError.lean`**:
  - Explicit Bernoulli/binomial excess and first-order quadratic-remainder bounds for `(1 + ε_m)^r - 1`.
  - Lemma 4.3 (`thm:mp-householder-columnwise`): all-orders, explicit first-order, and raywise `O(t^2)` columnwise and Frobenius backward error bounds for `mpSeqApplyMat`.
  - Theorem 4.4 (`thm:mp-householder-stad`): unconditional backward error `A + ΔA = Q * R_hat` with columnwise and Frobenius bounds `((1 + ε_m)^n - 1)`, `‖R_hat‖_F ≤ (1 + ε_m)^n ‖A‖_F`, explicit first-order bounds, and raywise `O(t^2)` asymptotics.
- **`Papers/arxiv_2610_38537/LossOfOrthogonality.lean`**:
  - Theorem 4.5 (`thm:mp-householder-loo`): all-orders, explicit first-order, and raywise `O(t^2)` bounds for `‖Q_hat - Q‖_F`, `‖A - Q_hat * R_hat‖_F`, and `‖Q_hatᵀ * Q_hat - 1‖_F`.
  - Concrete IEEE-754 `(fp32, fp16)` joint non-vacuity check on `Matrix (Fin 3) (Fin 2) ℝ`.
