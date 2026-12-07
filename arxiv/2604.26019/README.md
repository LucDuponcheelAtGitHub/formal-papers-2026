# Formalization of `arxiv-2604.26019`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Jaël Champagne Gareau and Daniel Lemire, *Converting an Integer to a Decimal String in Under Two Nanoseconds* (2026), `main.tex` (with supplementary scripts and benchmark tables under the source archive).

## Formalization Notes

Source: Jaël Champagne Gareau and Daniel Lemire, *Converting an Integer to a Decimal String in Under Two Nanoseconds*, `main.tex` (with supplementary script `daniel/scripts/somemath.py` and experimental table `results/table_homogeneous_vs_heterogeneous_clang++.tex`).

Each note below records the source location, a counterexample or clarification, the corresponding Lean 4 theorem(s), and the guarded or adjusted formulation.

---

### 1. Missing Domain Guard $d \le N + 1$ in `find(N, d)` (Figure 2)

1. **Source location**: `main.tex`, Section 2, Figure 2 (`lines 330–345`), and identically `find_theorem1(N, d)` in `daniel/scripts/somemath.py` (`lines 12–20`):
   ```python
   def find(N, d):
       L = 1
       while True:
           m = 2 ** L
           c = (m + d - 1) // d
           ra = N - (N + 1) % d
           if c * d *  ra < m * (ra + 1):
               return L, c
           L += 1
   ```
   The caption states without restriction on $(N, d)$: *"It finds $L$ and $c$ such that $\lfloor n / d \rfloor = \lfloor (c \times n) / 2^L \rfloor$ for all $n \in [0, N]$."*

2. **Counterexample and explanation**: Whenever $N + 1 < d$, one has $(N + 1) \bmod d = N + 1$, so $ra = N - (N + 1) = -1$ in signed Python/integer arithmetic (and $ra = 0$ under saturating natural-number subtraction). On the very first iteration $L = 1$ ($m = 2$), since $d \ge N + 2 \ge 2$ (for $N \ge 0$), $c = \lfloor (2 + d - 1)/d \rfloor = \lfloor (d + 1)/d \rfloor = 1$. Then:
   - in $\mathbb{Z}$: $c \cdot d \cdot ra = -d < 0 = 2 \cdot (-1 + 1)$,
   - in $\mathbb{N}$: $c \cdot d \cdot 0 = 0 < 2 \cdot (0 + 1)$,
   so the loop immediately terminates and returns $(L, c) = (1, 1)$. Yet for every $N \ge 2$ and $n = N$ (or $n = 2$), $\lfloor n / d \rfloor = 0$ since $n < N + 1 < d$, whereas $\lfloor (1 \cdot n) / 2^1 \rfloor = \lfloor n / 2 \rfloor \ge 1$. Concretely: $(N, d) = (2, 4)$ and $(N, d) = (2, 5)$ both return $(L, c) = (1, 1)$ yet give $\lfloor 2 / d \rfloor = 0 \ne 1 = \lfloor (1 \cdot 2)/2^1 \rfloor$.
   *(Note: the real-interval statement in prose at `lines 317–320` does not fail for $N + 1 < d$ because $\mathrm{remainder}(N + 1, d) = N + 1$ makes $N - \mathrm{remainder}(N + 1, d) = -1$, so the assumed interval $[1/d, (1 + (-1))/d) = [1/d, 0)$ is empty; see `Nat.floorDiv_eq_mul_floorDiv_of_bounds`.)*

3. **Lean 4 counterexample and formalization**:
   - `Papers/arxiv_2604_26019/FloorDivision.lean`: `Nat.exists_mulDiv_loop_test_div_ne_of_lt` (`N = 2, d = 4, L = 1, c = 1, n = 2`).
   - `Papers/arxiv_2604_26019/ErrataDisproofs.lean`:
     - `Nat.exists_mulDiv_loop_test_div_ne_five` (`N = 2, d = 5, L = 1, c = 1, n = 2`, testing both $\mathbb{Z}$ signed `ra = -1` and $\mathbb{N}$ truncated `ra = 0` loop conditions).
     - `Nat.mulDiv_loop_test_passes_and_fails_of_lt`: proves for **every** $N \ge 2$ and **every** $d > N + 1$ that $L = 1, c = (2^1 + d - 1) / d = 1$ satisfies both $\mathbb{Z}$ and $\mathbb{N}$ loop predicates while failing $\lfloor N / d \rfloor = \lfloor c \cdot N / 2^1 \rfloor$.

4. **Formalization**: Add `(hN : d ≤ N + 1)` (together with `0 < d`), under which $0 \le N - (N + 1) \bmod d$:
   - `Papers/arxiv_2604_26019/FloorDivision.lean`: `Nat.div_eq_mul_div_of_mul_lt`, `Nat.exists_mulDiv_pow_two`, `Nat.exists_mulDiv_shift`, `Nat.mulDivFind`, `Nat.mulDivFind_spec`, `Nat.mulDivFind_min`, and `Nat.div_eq_mulDivFind`.

---

### 2. Ceiling vs. Floor Multipliers in the AVX-512 IFMA Kernel (Section 5.2, line 789)

1. **Source location**: `main.tex`, Section 5.2, `line 789`:
   > *"Each chunk is then broadcast across eight lanes and multiplied by precomputed constants $c_k = \lceil 2^{52} / 10^k \rceil$ (see Section 5.3)."*
   *(In contrast, Figure 3 line 747, Figure 4a lines 811–813, Section 5.3 lines 847 & 853, Figure 5 line 869, and `daniel/scripts/somemath.py` line 38 all use $\lfloor 2^{52} / 10^k \rfloor$.)*

2. **Counterexample and explanation**: For every $k \ge 1$, $5 \mid 10^k$ whereas $5 \nmid 2^{52}$, so $10^k \nmid 2^{52}$. Therefore $\lceil 2^{52} / 10^k \rceil \cdot 10^k > 2^{52}$, i.e., $c_k / 2^{52} > 1 / 10^k$, violating the strict upper bound $c / m < 1 / d^k$ of Theorem 2 (`lines 579, 845`). Moreover, for every $1 \le k \le 8$, choosing $n = 10^k - 1 < 10^8$ yields true digit $\lfloor (10^k - 1) / 10^{k-1} \rfloor \bmod 10 = 9$, whereas $c_k n + c_k = c_k \cdot 10^k \in (2^{52}, 2^{52} + 10^8)$ overflows past $2^{52}$, so $\lfloor ((c_k n + c_k) \bmod 2^{52}) \cdot 10 / 2^{52} \rfloor = 0 \ne 9$. Concretely, for $k = 1$, $c_1 = \lceil 2^{52} / 10 \rceil = 450359962737050$ fails at $n = 9$; for $k = 8$, $c_8 = \lceil 2^{52} / 10^8 \rceil = 45035997$ fails at $n = 10^8 - 1$.

3. **Compiling Lean disproofs** (`Papers/arxiv_2604_26019/ErrataDisproofs.lean`):
   - `Nat.ceil_two_pow_52_div_ten_pow_violates_upper_bound`: proves $2^{52} < c_k \cdot 10^k$ and $1 / 10^k < c_k / 2^{52}$ for all $k \ge 1$.
   - `Nat.exists_ifma_ceil_failure_k1`: concrete refutation at $k = 1, c_1 = 450359962737050, n = 9$.
   - `Nat.exists_ifma_ceil_failure_k8`: concrete refutation at $k = 8, c_8 = 45035997, n = 10^8 - 1$.
   - `Nat.exists_ifma_ceil_failure_range`: proves failure at $n = 10^k - 1 < 10^8$ for all $1 \le k \le 8$.

4. **Formalization**: Use the floor constants $\lfloor 2^{52} / 10^k \rfloor$:
   - `Papers/arxiv_2604_26019/IFMAKernel.lean`: `DecimalFormatting.ifmaRecipConst`, `DecimalFormatting.ifmaRecip_fig_mathcheck`, `DecimalFormatting.ifmaRecip_digit_exact`, `DecimalFormatting.chars_toStringAvx512Ifma`, `DecimalFormatting.chars_toStringAvx512Ifma8`.

---

### 3. Claim $c \in [0, m)$ Requires $d \ge 2$ (Section 2, line 320)

1. **Source location**: `main.tex`, Section 2, *Division by Constants* (`lines 316–320`):
   > *"Given a non-zero divisor $d$ and a non-negative numerator, we have that $\mathrm{division}(n, d) = \mathrm{division}(c \cdot n, m)$ for all $n \in [0, N]$ if $1 / d \leq c / m < \left(1 + \frac{1}{N - \mathrm{remainder}(N + 1, d)} \right) 1 / d$, where $c$ and $m$ are non-negative integers. We can require that $c \in [0, m)$."*

2. **Counterexample and explanation**: For a non-zero natural divisor $d = 1$ (valid under $d \ne 0$) and any $m > 0$, the lower bound $1 / 1 \le c / m$ forces $m \le c$, making $c \in [0, m)$ impossible (every valid multiplier satisfies $m \le c \le (1 + 1/(N - 0)) \cdot m$, matching division-by-1). Note also that the `32-bit` / general multiplicative-division identity $\lfloor n / d \rfloor = \lfloor (c \cdot n)/m \rfloor$ itself holds for $d = 1, m = 1, c = 1$ (where $c \not< m$).

3. **Compiling Lean disproof** (`Papers/arxiv_2604_26019/ErrataDisproofs.lean`):
   - `Nat.not_exists_lt_mulDiv_coeff_of_divisor_one`: proves $\neg \exists c < m,\ 1 / 1 \le c / m \land m \le c \cdot 1$ for every $m > 0$.

4. **Adjusted formulation** (`Papers/arxiv_2604_26019/ErrataDisproofs.lean`):
   - `Nat.mulDiv_coeff_lt_of_two_le`: proves $c < m$ whenever $d \ge 2$, $m > 0$, $d \le N + 1$, and $c / m < (1 + 1 / (N - \mathrm{floorRem}(N + 1, d))) (1 / d)$.

---

### Editorial Clarifications

These source passages admit multiple natural readings or involve harmless editorial/rounding artifacts rather than mathematical falsehoods; the formalization documents and handles every interpretation cleanly without altering theorems:

1. **Zero input in Figure 1 (`main.tex`, line 232 vs. line 223)**: The C++ listing `while (n > 0)` produces an empty byte sequence on `n = 0` (consistent with the stated focus on $n \in [1, 2^{64}-1]$ at line 223). `ScalarConversion.lean` formalizes both `DecimalFormatting.naiveToChars` (matching the C++ `while (n > 0)` loop, empty at `0`) and `DecimalFormatting.naiveToCharsWithZero` (`0 ↦ ['0']`).
2. **Real domain sign phrasing (`main.tex`, lines 315–317, 558–559)**: Prose introduces $\mathrm{division}(x, y)$ and $\mathrm{remainder}(x, y)$ for "positive real numbers $x, y$ with $y \neq 0$" while immediately applying them to "non-negative numerator" $x = 0$. `FloorDivision.lean` defines `Real.floorDiv` and `Real.floorRem` cleanly on all `ℝ` with explicit positivity `0 < d` (and proves the negative-$d$ failure witness `Int.exists_floorDiv_ne_of_neg_and_mem_Ico` for Lemma 1).
3. **Typo "$c \times d$" (`main.tex`, line 323)**: Prose says "a multiplication ($c \times d$) followed by a shift" where $c \times n$ is meant (already written correctly as $c \times n$ in the preceding line and in Figure 2, line 342).
4. **Prose wording of `low` table (`main.tex`, lines 931–934)**: The prose describes `low` as "the largest integer that still has one fewer digit than that candidate length", meaning `10^d - 1` has `d` digits (one fewer than the incremented length `d + 1`). `DigitLength.lean` formalizes and verifies both conventions (`clzDigitsTable`/`clzLowTable` and `clzUpperPredTable`/`clzUpperPredLowTable`).
5. **Zero bin in Algorithm 1 (`main.tex`, line 1066 vs. line 1085)**: Algorithm 1 initializes `counts[ℓ] := 0` for `ℓ = 0 ... 20` (`Fin 21`), where bin `0` is identically zero (`DecimalFormatting.lengthHistogram_zero`), leaving at most `20` nonempty bins (`line 1085`).
6. **CITM histogram percentages and 1% subsampling (`main.tex`, lines 1154–1159 vs. `results/table_homogeneous_vs_heterogeneous_clang++.tex`)**: The plotted CITM percentages `(5.92, 0.38, 92.02, 1.69)` sum to `100.01%` from rounding the `14,392`-entry counts `(852, 54, 13243, 243)`. Evaluating `selectVariant` directly on the full `14,392`-entry dataset gives `.heterogeneous` (`13243 / 14392 < 0.95`), whereas on a 1% subsample of size `sampleSize 14392 (1/100) = 144` containing `≥ 137` 9-digit integers, `selectVariant` selects `.homogeneous` (`137 / 144 ≥ 0.95`), explaining the `Homo` entry in Table 2; both facts are proved in `DecimalFormatting.citm_full_vs_one_percent_subsample`.

## Source & Attribution

- **Title**: *Converting an Integer to a Decimal String in Under Two Nanoseconds*
- **Author(s)**: Jaël Champagne Gareau, Daniel Lemire
- **Copyright**: Copyright © 2026 Jaël Champagne Gareau, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26019v1 (`arXiv:2604.26019v1`, 2026-04-28); DOI: https://doi.org/10.1002/spe.70079; Software: Practice and Experience 56 (8), 2026 (`main.tex` uses `wiley-article` with an empty `\date{}` and links https://www.jaelgareau.com/en/publication/gareau_lemire-spe26/)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Built directly on `Mathlib` (real floors/ceilings, `Real.logb`, `Nat.digits` / `Nat.toDigits`, `BitVec` / `UInt8` / `UInt32` / `UInt64` / `Int64`, `Finset`), with all source-specific definitions and proofs living in `namespace Papers.arxiv_2604_26019` under `Papers/arxiv_2604_26019/`.

## Module Architecture

Umbrella module: [`Papers.arxiv_2604_26019`](Papers/arxiv_2604_26019/) (`public import`s all 6 submodules; all declarations live in `namespace Papers.arxiv_2604_26019`).

| Module | Lines | Public defs/types | Public thms | Scope & source correspondence |
|:--- | ---: | ---: | ---: |:--- |
| `FloorDivision.lean` | 731 | 3 | 37 | `Real.floorDiv`/`Real.floorRem`, Lemma 1 (`Int`/`Nat`), Theorem 2 + sharpness witnesses, Section 2 multiplicative division, `div 10^8` (`⌈2^90/10^8⌉`), repaired `find(N, d)` (`Nat.mulDivFind`) |
| `DigitLength.lean` | 1096 | 14 | 68 | `decimalLength`, `⌊log₁₀ n⌋ + 1`, `UInt64` `≤ 20` bound, ASCII `'0'..'9'` positional sum & uniqueness, zero-padded base-`10^k` chunking, dyadic dichotomy, branchless `clz` `fastDigitCount` |
| `ErrataDisproofs.lean` | 279 | 0 | 8 | Compiling counterexamples (under standard Lean axioms) for `find(N, d)` (`N + 1 < d`), IFMA ceiling constants `⌈2^52/10^k⌉`, and `c < m` at `d = 1`, plus adjusted formulations (`2 ≤ d`) |
| `IFMAKernel.lean` | 995 | 20 | 58 | Little-endian 64/128/512-bit SIMD packing, `vpmadd52lo`/`vpmadd52hi`, `permutex2varEpi8`, `⌊2^52/10^k⌋` constants (Figure 5), `toString8Digits`, `toStringAvx512Ifma`, `toStringAvx512Ifma8`, `div 10^4` & `div 10^16` multiply-shift identities |
| `ScalarConversion.lean` | 828 | 12 | 50 | `naiveToChars` / `naiveToCharsWithZero` (Figure 1), signed `intToDecimalChars` / `int64ToDecimalChars`, Hopman & LLVM chunking, `div 100` (`⌈2^64/100⌉`), 32-bit pseudo-remainder (`167773`) + 256-entry lookup table, `writeFourDigits10000`, `writeOneToFourDigits10000` |
| `DecimalConversion.lean` | 1227 | 20 | 88 | `avx512Mask16`/`8`, `maskedStoreEpi8`/`8Epi8`, `writeBytesAt` slice/frame preservation, `avx512ToChars` (Figure 6), `< 10^8` subpath, `avx512ToCharsHom1720` (Figure 7), fixed 1–20 paths, Algorithm 1 (`VariantChoice`, histogram conservation, Twitter/CITM/`natural-16`), and joint witness `exists_intended_domain_batch_conversion` |
| **Total** | **5156** | **69** | **309** | Complete end-to-end 64-bit decimal formatting pipeline (standard Lean axioms only) |

## Verification

Verification commands (run from the repository root):

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_26019'
lake exe module-system PaperLib
```
