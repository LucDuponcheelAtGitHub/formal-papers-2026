# Formalization of *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8 and Arm SVE2-i8mm* (`arXiv:2609.27831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor quantitative discrepancies encountered while formalizing Tomonori Kouya, *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8 and Arm SVE2-i8mm* (`arXiv:2609.27831`, `paper_en.tex`, August 2026). All three are benign in the paper's actual C implementation (which uses conservative runtime thresholds or larger prime pools), and each is accompanied by compiling formal counterexamples and amended bounds in `Papers/arxiv_2609_27831/`.

### 1. Signed `INT32` Worst-Case Inner-Product Dimension Bound (`133144` vs. `133146`)

- **Source location**: `paper_en.tex`, Section 2.3 (line 239) and Section 4.3 (line 441).
- **Source statement**: For centered residues bounded by $|r| \le 127$ accumulated in signed 32-bit integers (`INT32`, range $[-2^{31}, 2^{31} - 1]$), the worst-case non-overflow condition $K \cdot 127^2 < 2^{31}$ is stated as $K \le 133\,146$.
- **Note**: Since $127^2 = 16129$ and $2^{31} = 2147483648 = 133144 \times 16129 + 4072$, the sharp integer solution to $K \cdot 127^2 < 2^{31}$ is $K \le 133\,144$:
  - At $K = 133\,145$, $133145 \times 127^2 = 2147495705 \ge 2^{31}$.
  - At $K = 133\,146$, $133146 \times 127^2 = 2147511834 \ge 2^{31}$.
  Note that the implementation cap $K \le 133\,000$ stated on lines 442 and 1240 satisfies $133000 \times 127^2 = 2145157000 < 2^{31}$ with margin.
- **Formalization**:
  - Repaired sharp equivalence: `Papers.arxiv_2609_27831.int8AccumSafeBound_iff` (`K * 127 ^ 2 < 2 ^ 31 ↔ K ≤ 133144`), `Papers.arxiv_2609_27831.abs_sum_centeredRem_mul_lt_two_pow_31`, and `Papers.arxiv_2609_27831.int8AccumSafe_implCap`.
  - Counterexamples: `Papers.arxiv_2609_27831.not_int8AccumSafe_133146`, `Papers.arxiv_2609_27831.not_int8AccumSafe_133145`, `Papers.arxiv_2609_27831.sum_centeredRem_255_overflow_133146`, and `Papers.arxiv_2609_27831.sum_centeredRem_255_overflow_133145` (constant vectors of centered residue `127` modulo `255` over `Fin 133146` and `Fin 133145` whose inner product reaches or exceeds $2^{31}$).

### 2. IEEE-754 binary64 Modulus Threshold at $K = 4096$ (`2965820` vs. `2965821`)

- **Source location**: `paper_en.tex`, Section 4.3 (lines 473–480, ).
- **Source statement**: Equation  requires $q \cdot m^2 \le 4 u^{-1} = 2^{55}$ (equivalently $m \le \sqrt{2^{55}/q}$), and line 480 evaluates this bound at $q = K = 4096$ as $m \le 2\,965\,821$.
- **Note**: Because $\sqrt{2^{55}/4096} = 2^{21.5} \approx 2965820.8025$, the sharp integer solution to $4096 \cdot m^2 \le 2^{55}$ is $m \le 2\,965\,820$:
  - At $m = 2\,965\,820$, $4096 \times 2965820^2 = 36028777563750400 \le 2^{55} = 36028797018963968$.
  - At $m = 2\,965\,821$, $4096 \times 2965821^2 = 36028801859751936 > 2^{55}$.
  In practice, $2\,965\,821 = 3 \times 988\,607$ is composite so the largest prime modulus $2\,965\,819$ lies below $2\,965\,820$, and moreover for odd $m = 2\,965\,821$ centered residues satisfy $|r| \le \lfloor m/2 \rfloor = 1\,482\,910$ with $4096 \times 1482910^2 = 9007194390937600 \le 2^{53}$, so IEEE-754 binary64 dot products remain exact.
- **Formalization**:
  - Repaired sharp equivalence and pool bounds: `Papers.arxiv_2609_27831.fp64ModulusBound_4096_iff` (`4096 * m ^ 2 ≤ 2 ^ 55 ↔ m ≤ 2965820`) and `Papers.arxiv_2609_27831.fp64ModuliPool4096_bounds`.
  - Counterexample & odd-modulus exactness: `Papers.arxiv_2609_27831.not_fp64ModulusBound_4096_2965821`, `Papers.arxiv_2609_27831.fp64CenteredFloorBound_4096_2965821`, and `Papers.arxiv_2609_27831.rnDot_binary64_centeredRem_2965821_eq`.

### 3. Batched CRT Intermediate Sum Upper Bound ($L \cdot P$ vs. $P \cdot \sum_{\ell=1}^L m_\ell$)

- **Source location**: `paper_en.tex`, Section 5.4 (line 673, paragraph *Digit headroom*).
- **Source statement**: In the direct CRT sum $S = \sum_{\ell=1}^L v_\ell M_\ell$ where $M_\ell = P / m_\ell$ and $0 \le v_\ell < m_\ell$, the prose states that $S$ can reach $P \cdot \sum_{\ell=1}^L m_\ell$.
- **Mathematical note**: Since $v_\ell \le m_\ell - 1$ and $m_\ell M_\ell = P$, each summand satisfies $v_\ell M_\ell \le (m_\ell - 1) M_\ell = P - M_\ell < P$. Summing over $\ell = 1, \dots, L$ yields the sharper maximum
  \[
    S \;\le\; \sum_{\ell=1}^L (m_\ell - 1) M_\ell \;=\; L \cdot P - \sum_{\ell=1}^L M_\ell \;<\; L \cdot P \;\le\; P \cdot \sum_{\ell=1}^L m_\ell
  \]
  (attained at $u_\ell = -M_\ell$ for pairwise coprime positive moduli). Thus two extra 32-bit limbs (64 bits of headroom) prevent overflow whenever $L \le 2^{64}$, and a fortiori whenever $\sum_{\ell=1}^L m_\ell \le 2^{64}$.
- **Formalization**:
  - Sharp maximum and headroom theorems: `Papers.arxiv_2609_27831.directCrtSum_neg_rnsCofactor`, `Papers.arxiv_2609_27831.directCrtSum_lt_mul_rnsProd`, `Papers.arxiv_2609_27831.mul_rnsProd_le_rnsProd_mul_sum`, `Papers.arxiv_2609_27831.directCrtSum_lt_headroom_of_le`, and `Papers.arxiv_2609_27831.directCrtSum_lt_headroom_of_sum_le`.

## Source & Attribution

- **Title**: *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8 and Arm SVE2-i8mm*
- **Author(s)**: Tomonori Kouya
- **Copyright**: Copyright © 2026 Tomonori Kouya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27831 (`arXiv:2609.27831v1`, submitted `2026-08-19`); arXiv `math.NA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes, in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all mathematical definitions, algorithmic correctness theorems, per-backend exactness conditions, modulus pools, hardware data-layout bijections, batched CRT carry/headroom invariants, asymptotic GEMM count scalings, and end-to-end forward error bounds in `paper_en.tex`:

1. **Five-stage Ozaki Scheme II algorithm and worked RNS tutorial** (`Papers/arxiv_2609_27831/Defs.lean`):
   - MPFR strict upper-binade shared exponents (`rowSharedExp`, `colSharedExp`), internal significand width `t = p + g + ⌈log₂ K⌉` (`ozakiInternalWidth`), and the five-stage pipeline (`quantizeRow`, `quantizeCol`, `exactIntMatMul`, `residueMatrix`, `crtReconstructMatrix`, `crtReconstructCorrectedMatrix`, `rescaleAndRound`, `ozakiIIGemm`, `ozakiIIGemmDefault`).
   - Complete verification of the worked tutorial inner product (`9 * 8 + (-7) * 6 + 5 * (-4) = 10` modulo `5, 7, 9`, `P = 315`) and end-to-end `ozakiIIGemmDefault` evaluation.
   - Ozaki Scheme I triangular slice-pair count `s * (s + 1) / 2` (`1431` at `s = 53`) and hybrid one-limb/two-limb Karatsuba INT8 GEMM count (`ozakiIIAmxGemmCount`).

2. **Per-backend modulus bounds, prime/prime-power pools, and Table 2 configurations** (`Papers/arxiv_2609_27831/ModuliConfig.lean`):
   - Signed `INT8` (`[-128, 127]`) and `INT32` accumulation bounds (`K ≤ 133144`), plus balanced base-128 two-limb Karatsuba byte-fit (`|r₀| ≤ 64`, `|r₁| ≤ 63`, `|r₀ + r₁| ≤ 127`), `INT32` non-overflow, and exact reconstruction for `m ≤ 16191`.
   - IEEE-754 binary64 exact inner-product condition `q * m ^ 2 ≤ 2 ^ 55` (`m ≤ 2965820` at `K = 4096`).
   - Construction, primality/prime-power verification, pairwise coprimality, and maximality on `[2, 255]` of the 54 one-limb maximal prime powers (`≤ 255`), the 275 two-limb primes (`≤ 16191`), and the 194 binary64 primes at `K = 4096`.
   - Exact verification of all 16 rows of Table 2 (`p ∈ {53, 106, 113, 212, 256, 512, 1024, 2048}` at `K = 4096`), together with end-to-end RNS/CRT and binary64 `rnDot` matrix multiplication theorems over every Table 2 prefix.

3. **Hardware pack layouts, batched CRT arithmetic, and per-bit/asymptotic cost scaling** (`Papers/arxiv_2609_27831/LayoutsAndCost.lean`):
   - Intel AMX-INT8 4-way VNNI interleaving equivalence (`vnniEquiv`, `packVnniB`) and exact `16 × 16 × 64` `TDPBSSD` tile matrix multiplication (`tdpbssdTile_packVnniB`).
   - Arm SVE2-i8mm `SMMLA` `2 × 2` accumulation step (`32` MACs, `512×` granularity relative to AMX) and `8 × 8` micro-kernel pack index bijections (`packSmmlaA`, `packSmmlaB`, `smmlaGemm_pack_eq_mul`).
   - Base-$2^{16}$ residue reduction congruence and 32-bit unsigned non-overflow (`D ≤ 250`), AVX-512 radix-$2^{32}$ batched CRT carry propagation (`crtStepCarry`, `crtStepLimb`), 64-bit lane non-overflow, two-digit headroom bounds, and a 4-modulus INT8 overflow witness without headroom.
   - Per-bit throughput ratio identity (`(b₂ * R₂) / (b₁ * R₁)`), GB10 ratio bounds (`7.3 < (7.97 * 6.5) / (21.5 * 0.33) < 7.31`), and asymptotic `Θ(p)` vs `Θ(p ^ 2)` GEMM count scaling (`Filter.atTop`).

4. **End-to-end exact recovery, forward error bounds, and conservative CRT reduction** (`Papers/arxiv_2609_27831/ErrorBounds.lean`):
   - End-to-end reduction of `ozakiIIGemm` and `ozakiIIGemmDefault` to `rescaleAndRound p t e f (exactIntMatMul t e f A B)` whenever `2 * K * 2 ^ (2 * t) < Int.rnsProd m` (and exact integer matrix multiplication when `K * 2 ^ (2 * t) ≤ 2 ^ p`).
   - Entrywise forward quantization and IEEE-754 rescaling error bounds, establishing `< 1 ulp` accuracy at default guard bits `g ≥ 16` when `(A * B) i j` is a nonzero precision-`p` binary float (or stays at least `ulp / 4` below its upper binade boundary) without catastrophic cancellation beyond 13 binades.
   - Range `[0, 3P)` and at-most-two-subtractions recovery of `Int.directCrtRemExact` from `R = S - (αhat - 1) * P` without multiple-precision division.

Empirical runtime, throughput, and cache-residency measurements reported in Sections 5.2, 6, 7, 8.3–8.6, and 9.1–9.2 of the paper are experimental benchmarks outside the formal mathematical scope.

## Files

- `Papers/arxiv_2609_27831.lean`: root module re-exporting all formalization components.
- `Papers/arxiv_2609_27831/Defs.lean`: shared exponents, 5-stage pipeline, tutorial RNS example, and GEMM count formulas.
- `Papers/arxiv_2609_27831/ModuliConfig.lean`: per-backend exactness thresholds, prime/prime-power pools, and Table 2 proofs.
- `Papers/arxiv_2609_27831/LayoutsAndCost.lean`: AMX VNNI and SVE2-i8mm SMMLA pack layouts, batched CRT arithmetic, and asymptotic cost scaling.
- `Papers/arxiv_2609_27831/ErrorBounds.lean`: end-to-end exact RNS/CRT recovery, forward rounding error bounds, and conservative direct CRT reduction.
- `## Formalization Notes`: formalization notes on sharp integer bounds in the source text.
