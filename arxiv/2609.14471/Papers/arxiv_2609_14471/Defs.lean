module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v2, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntFourier
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Sieve.Majorant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions and Elementary Identities for `arXiv:2609.14471v2`

This module introduces the paper-specific arithmetic functions, Fejér weight, major/minor arcs,
sieve/triple-divisor convolution decompositions, $L^1$ bounds for $\rho_T$ and $\lambda_Q$, and
Chinese remainder solution parametrizations used throughout the formalization of Qijun Gu and
Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted primes
(`arXiv:2609.14471v2`, `conditional_paper_v4.tex`).

## Main declarations

- `Papers.arxiv_2609_14471.majorArc`, `Papers.arxiv_2609_14471.minorArcs`:
  Major arcs $\mathfrak{M}(R') \subseteq [0, 1]$ and minor arcs
  $\mathfrak{m}(R') = [0, 1] \setminus \mathfrak{M}(R')$.
- `Papers.arxiv_2609_14471.fourierSum_neg_of_real`,
  `Papers.arxiv_2609_14471.fourierSum_one_sub_of_real`,
  `Papers.arxiv_2609_14471.intervalIntegral_norm_sq_indicator_mul_trigPoly`:
  Conjugate-symmetry and triple-convolution integral identities for `CircleMethod.fourierSum` and
  `CircleMethod.trigPoly` (with `Nat.primeVonMangoldt` and `Finset.addConvFn` reused from
  `PaperLib`).
- `Papers.arxiv_2609_14471.tauFourT`, `Papers.arxiv_2609_14471.heathBrownLambda`,
  `Papers.arxiv_2609_14471.fejerWeight`, `Papers.arxiv_2609_14471.proofF`,
  `Papers.arxiv_2609_14471.proofG`, `Papers.arxiv_2609_14471.majorArcKernel`,
  `Papers.arxiv_2609_14471.sieveLambda`, `Papers.arxiv_2609_14471.tripleDivisorRho`:
  The functions $\tau_{4,T}$, $\Lambda_X$, $w$, $f$, $g$, $b_R$, $\lambda_X$, and $\rho_T$,
  together with $\Lambda_X = 1 \star \lambda_X$, $\tau_{4,T} = 1 \star \rho_T$, and explicit
  $L^1$ estimates for $\rho_T$ and $\lambda_X$.
- `Papers.arxiv_2609_14471.crtTripleSet`, `Papers.arxiv_2609_14471.crtModSolSet`,
  `Papers.arxiv_2609_14471.crtLcmSol`:
  The coprime triple index set $\mathcal{G}$, the simultaneous congruence solution set
  $\mathcal{S}(d_1, d_2, d_3)$ modulo $d_1 d_2 d_3$ (with cardinality $0, 1, 2$), and the unique
  residue $n_0(d_1, d_2, d_3)$ modulo $[d_1, d_2, d_3]$.

## Source correspondence

- `conditional_paper_v4.tex` (Section 2, lines 157–222):
  Major/minor arcs, `ZMod.intRamanujanSum` (Definition 2.2), and
  Definition 2.3.
- `conditional_paper_v4.tex` (Section 3, lines 334–339, 544–597):
  `majorArcKernel` ($b_R$), `sieveLambda` ($\lambda_Q$), `tripleDivisorRho` ($\rho_T$), and $L^1$
  estimates (3.4) and (3.5).
- `conditional_paper_v4.tex` (Section 4, lines 620–640) and (Section 5, line 735):
  Definition 4.1 ($\mathcal{G}$), $\mathcal{S}(d_1, d_2, d_3)$, and $n_0(d_1, d_2, d_3)$.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators Pointwise

/-! ### Major and minor arcs on the circle -/

/-- The major arc $\mathfrak{M}(R') \subseteq [0, 1]$ of radius $R'/N$ around rationals $a/q$
with $1 \le q \le R'$, measured modulo $1$ via `Real.distInt`. -/
@[expose] def majorArc (N R' : ℝ) : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 |
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ R' ∧ ∃ a : ℤ, Real.distInt (α - (a : ℝ) / q) ≤ R' / N}

/-- Definitional characterization of `majorArc`. -/
theorem majorArc_def (N R' : ℝ) :
    majorArc N R' = {α ∈ Set.Icc (0 : ℝ) 1 |
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ R' ∧
        ∃ a : ℤ, Real.distInt (α - (a : ℝ) / q) ≤ R' / N} :=
  rfl

/-- Membership characterization for `majorArc`. -/
@[simp, grind =]
theorem mem_majorArc_iff {N R' α : ℝ} :
    α ∈ majorArc N R' ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ R' ∧ ∃ a : ℤ, Real.distInt (α - (a : ℝ) / q) ≤ R' / N :=
  Iff.rfl

/-- The major arc $\mathfrak{M}(R')$ is contained in $[0, 1]$. -/
theorem majorArc_subset_Icc (N R' : ℝ) : majorArc N R' ⊆ Set.Icc 0 1 :=
  fun _ h ↦ h.1

/-- Zero frequency belongs to $\mathfrak{M}(R')$ whenever $1 \le R'$ and $0 < N$. -/
theorem zero_mem_majorArc {N R' : ℝ} (hN : 0 < N) (hR : 1 ≤ R') : (0 : ℝ) ∈ majorArc N R' := by
  refine ⟨⟨le_rfl, zero_le_one⟩, 1, le_rfl, ?_, 0, ?_⟩
  · exact_mod_cast hR
  · simp only [Int.cast_zero, Nat.cast_one, div_one, sub_zero, Real.distInt_zero]
    positivity

/-- The minor arc $\mathfrak{m}(R') = [0, 1] \setminus \mathfrak{M}(R')$. -/
@[expose] def minorArcs (N R' : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ majorArc N R'

/-- Definitional characterization of `minorArcs`. -/
theorem minorArcs_def (N R' : ℝ) : minorArcs N R' = Set.Icc (0 : ℝ) 1 \ majorArc N R' :=
  rfl

/-- Membership characterization for `minorArcs`. -/
@[simp, grind =]
theorem mem_minorArcs_iff {N R' α : ℝ} :
    α ∈ minorArcs N R' ↔ α ∈ Set.Icc (0 : ℝ) 1 ∧ α ∉ majorArc N R' :=
  Iff.rfl

/-- The minor arc $\mathfrak{m}(R')$ is contained in $[0, 1]$. -/
theorem minorArcs_subset_Icc (N R' : ℝ) : minorArcs N R' ⊆ Set.Icc 0 1 :=
  Set.sdiff_subset

/-- Major and minor arcs are disjoint. -/
theorem disjoint_majorArc_minorArcs (N R' : ℝ) : Disjoint (majorArc N R') (minorArcs N R') :=
  disjoint_sdiff_self_right

/-- Major and minor arcs partition $[0, 1]$. -/
theorem majorArc_union_minorArcs (N R' : ℝ) : majorArc N R' ∪ minorArcs N R' = Set.Icc 0 1 :=
  Set.union_sdiff_cancel (majorArc_subset_Icc N R')

/-! ### Fourier symmetries and triple-convolution integral identity -/

/-- Conjugate symmetry $\widehat{F}(-\alpha) = \overline{\widehat{F}(\alpha)}$ for real-valued
functions $F : \mathbb{Z} \to \mathbb{R}$. -/
theorem fourierSum_neg_of_real (F : ℤ → ℝ) (S : Finset ℤ) (α : ℝ) :
    CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S (-α) =
      star (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S α) := by
  simp only [CircleMethod.fourierSum_def, star_sum, star_mul']
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [CircleMethod.star_stdExp, Complex.star_def, Complex.conj_ofReal,
    show (n : ℝ) * (-α) = -((n : ℝ) * α) by ring]

/-- Periodicity combined with conjugate symmetry gives
$\widehat{F}(1 - \alpha) = \overline{\widehat{F}(\alpha)}$ for real-valued $F$. -/
theorem fourierSum_one_sub_of_real (F : ℤ → ℝ) (S : Finset ℤ) (α : ℝ) :
    CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S (1 - α) =
      star (CircleMethod.fourierSum (fun n ↦ (F n : ℂ)) S α) := by
  rw [show 1 - α = -α + 1 by ring, CircleMethod.fourierSum_periodic, fourierSum_neg_of_real]

/-- The interval $(0, N]$ in $\mathbb{Z}$ equals $[1, N]$. -/
theorem Ioc_zero_eq_Icc_one (N : ℕ) : Finset.Ioc (0 : ℤ) (0 + (N : ℤ)) = Finset.Icc 1 (N : ℤ) := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Triple-convolution identity
$\int_0^1 |\widehat{\mathbf{1}_A}(\alpha)|^2\,S_F(0, N; \alpha)\,d\alpha
= \sum_{a_1, a_2 \in A,\, 1 \le a_2 - a_1 \le N} F(a_2 - a_1)$. -/
theorem intervalIntegral_norm_sq_indicator_mul_trigPoly (A : Finset ℕ) (N : ℕ) (F : ℤ → ℂ) :
    ∫ α in (0 : ℝ)..1,
        ((‖CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α‖ ^ 2 : ℝ) : ℂ) *
          CircleMethod.trigPoly F 0 N α =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A,
        if 1 ≤ (a₂ : ℤ) - a₁ ∧ (a₂ : ℤ) - a₁ ≤ N then F ((a₂ : ℤ) - a₁) else 0 := by
  have hexpand : ∀ α : ℝ,
      ((‖CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α‖ ^ 2 : ℝ) : ℂ) *
          CircleMethod.trigPoly F 0 N α =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ n ∈ Finset.Ioc (0 : ℤ) (0 + (N : ℤ)),
          F n * CircleMethod.stdExp (((a₁ : ℤ) - a₂ + n : ℤ) * α) := by
    intro α
    have hsum : CircleMethod.fourierSum (fun _ ↦ (1 : ℂ)) (A.image Nat.cast) α =
        ∑ a ∈ A, CircleMethod.stdExp ((a : ℝ) * α) := by
      rw [CircleMethod.fourierSum_def, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      CircleMethod.trigPoly_def]
    simp only [map_sum, ← Complex.star_def, CircleMethod.star_stdExp]
    rw [mul_comm (∑ a ∈ A, CircleMethod.stdExp (-((a : ℝ) * α)))]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    conv_lhs =>
      arg 1
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : CircleMethod.stdExp ((a₁ : ℝ) * α) * CircleMethod.stdExp (-((a₂ : ℝ) * α)) *
        (F n * CircleMethod.stdExp ((n : ℝ) * α)) =
        F n * CircleMethod.stdExp ((((a₁ : ℤ) - a₂ + n : ℤ) : ℝ) * α) := by
      rw [show CircleMethod.stdExp ((a₁ : ℝ) * α) * CircleMethod.stdExp (-((a₂ : ℝ) * α)) *
            (F n * CircleMethod.stdExp ((n : ℝ) * α)) =
          F n * ((CircleMethod.stdExp ((a₁ : ℝ) * α) * CircleMethod.stdExp (-((a₂ : ℝ) * α))) *
            CircleMethod.stdExp ((n : ℝ) * α)) by ring,
        ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 2
      push_cast
      ring
    exact hexp
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1)]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp_rw [intervalIntegral.integral_const_mul, CircleMethod.integral_stdExp_int_mul]
  rw [Ioc_zero_eq_Icc_one]
  by_cases hmem : (a₂ : ℤ) - a₁ ∈ Finset.Icc 1 (N : ℤ)
  · rw [Finset.mem_Icc] at hmem
    rw [ite_eq_left hmem, Finset.sum_eq_single ((a₂ : ℤ) - a₁)]
    · simp
    · intro n _ hne
      simp [show (a₁ : ℤ) - a₂ + n ≠ 0 by omega]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr hmem) hnot
  · rw [Finset.mem_Icc] at hmem
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hne : (a₁ : ℤ) - a₂ + n ≠ 0 := by
      intro heq
      apply hmem
      omega
    simp [hne]

/-! ### Arithmetic functions, Fejér weight, major-arc kernel, and sieve convolutions -/

/-- Integer-indexed modified von Mangoldt function $\Lambda'(n)$ (zero for $n \le 0$). -/
@[expose] noncomputable def vonMangoldtPrimeInt (n : ℤ) : ℝ :=
  if 0 ≤ n then Nat.primeVonMangoldt n.natAbs else 0

/-- Integer-indexed von Mangoldt function $\Lambda(n)$ (zero for $n \le 0$). -/
@[expose] noncomputable def vonMangoldtInt (n : ℤ) : ℝ :=
  if 0 ≤ n then ArithmeticFunction.vonMangoldt n.natAbs else 0

@[simp]
theorem vonMangoldtPrimeInt_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    vonMangoldtPrimeInt n = Nat.primeVonMangoldt n.natAbs :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))

@[simp]
theorem vonMangoldtPrimeInt_of_neg {n : ℤ} (hn : n < 0) :
    vonMangoldtPrimeInt n = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hn h))

@[simp]
theorem vonMangoldtInt_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    vonMangoldtInt n = ArithmeticFunction.vonMangoldt n.natAbs :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))

@[simp]
theorem vonMangoldtInt_of_neg {n : ℤ} (hn : n < 0) :
    vonMangoldtInt n = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hn h))

/-- The restricted $4$-fold divisor function
$\tau_{4,T}(n) = \#\{(n_1, n_2, n_3, n_4) \in \mathbb{N}^4 : n_1 n_2 n_3 n_4 = n,\;
T \le n_1, n_2, n_3 \le 2T\}$. -/
@[expose] noncomputable def tauFourT (T : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ((Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ
    (Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊)).filter
      fun p ↦ p.1 * p.2.1 * p.2.2 ∣ n).card

/-- Definitional expansion of `tauFourT`. -/
theorem tauFourT_def (T : ℝ) (n : ℕ) :
    tauFourT T n = if n = 0 then 0
      else ((Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ
        (Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊)).filter
          fun p ↦ p.1 * p.2.1 * p.2.2 ∣ n).card :=
  rfl

@[simp]
theorem tauFourT_zero (T : ℝ) : tauFourT T 0 = 0 :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Heath-Brown's truncated approximant
$\Lambda_X(n) = \sum_{1 \le \ell \le X} \frac{\mu(\ell)}{\varphi(\ell)} c_\ell(n)$. -/
@[expose] noncomputable def heathBrownLambda (X : ℝ) (n : ℤ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
    (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) * (ZMod.intRamanujanSum ℓ n : ℝ)

/-- Definitional expansion of `heathBrownLambda`. -/
theorem heathBrownLambda_def (X : ℝ) (n : ℤ) :
    heathBrownLambda X n = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
      (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) * (ZMod.intRamanujanSum ℓ n : ℝ) :=
  rfl

/-- The Fejér cutoff weight $w(n) = 1 - n/N$ for $1 \le n \le N$ and $0$ otherwise. -/
@[expose] noncomputable def fejerWeight (N : ℕ) (n : ℤ) : ℝ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then 1 - (n : ℝ) / N else 0

/-- Definitional expansion of `fejerWeight`. -/
theorem fejerWeight_def (N : ℕ) (n : ℤ) :
    fejerWeight N n = if 1 ≤ n ∧ n ≤ (N : ℤ) then 1 - (n : ℝ) / N else 0 :=
  rfl

@[simp]
theorem fejerWeight_of_mem {N : ℕ} {n : ℤ} (h1 : 1 ≤ n) (hN : n ≤ N) :
    fejerWeight N n = 1 - (n : ℝ) / N :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, hN⟩))

@[simp]
theorem fejerWeight_of_not_mem {N : ℕ} {n : ℤ} (h : ¬(1 ≤ n ∧ n ≤ N)) :
    fejerWeight N n = 0 :=
  ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))

theorem fejerWeight_nonneg (N : ℕ) (n : ℤ) : 0 ≤ fejerWeight N n := by
  rw [fejerWeight_def]
  split_ifs with h
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hn_le : (n : ℝ) ≤ N := by exact_mod_cast h.2
    rw [sub_nonneg, div_le_one hN_pos]
    exact hn_le
  · exact le_rfl

theorem fejerWeight_le_one (N : ℕ) (n : ℤ) : fejerWeight N n ≤ 1 := by
  rw [fejerWeight_def]
  split_ifs with h
  · have hnn : 0 ≤ (n : ℝ) / N := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
      positivity
    linarith
  · exact zero_le_one

/-- The target weight $f(n) = \Lambda'(n-1)\,\tau_{4,T}(n)\,\Lambda_Q(n+1)\,w(n)$ supported on
shifted primes $p + 1 \in [1, N]$. -/
@[expose] noncomputable def proofF (N : ℕ) (Q T : ℝ) (n : ℤ) : ℝ :=
  vonMangoldtPrimeInt (n - 1) * (tauFourT T n.natAbs : ℝ) * heathBrownLambda Q (n + 1) *
    fejerWeight N n

/-- Definitional expansion of `proofF`. -/
theorem proofF_def (N : ℕ) (Q T : ℝ) (n : ℤ) :
    proofF N Q T n = vonMangoldtPrimeInt (n - 1) * (tauFourT T n.natAbs : ℝ) *
      heathBrownLambda Q (n + 1) * fejerWeight N n :=
  rfl

theorem proofF_eq_zero_of_not_mem {N : ℕ} (Q T : ℝ) {n : ℤ} (h : ¬(1 ≤ n ∧ n ≤ N)) :
    proofF N Q T n = 0 := by
  simp [proofF_def, fejerWeight_of_not_mem h]

/-- The sieve-approximant $g(n) = \Lambda_R(n-1)\,\tau_{4,T}(n)\,\Lambda_Q(n+1)$ with support
cut off to $1 \le n \le N$ per the global truncation convention. -/
@[expose] noncomputable def proofG (N : ℕ) (R Q T : ℝ) (n : ℤ) : ℝ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then
    heathBrownLambda R (n - 1) * (tauFourT T n.natAbs : ℝ) * heathBrownLambda Q (n + 1)
  else 0

/-- Definitional expansion of `proofG`. -/
theorem proofG_def (N : ℕ) (R Q T : ℝ) (n : ℤ) :
    proofG N R Q T n = if 1 ≤ n ∧ n ≤ (N : ℤ) then
      heathBrownLambda R (n - 1) * (tauFourT T n.natAbs : ℝ) * heathBrownLambda Q (n + 1)
    else 0 :=
  rfl

@[simp]
theorem proofG_of_mem {N : ℕ} (R Q T : ℝ) {n : ℤ} (h1 : 1 ≤ n) (hN : n ≤ N) :
    proofG N R Q T n =
      heathBrownLambda R (n - 1) * (tauFourT T n.natAbs : ℝ) * heathBrownLambda Q (n + 1) :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨h1, hN⟩))

@[simp]
theorem proofG_of_not_mem {N : ℕ} (R Q T : ℝ) {n : ℤ} (h : ¬(1 ≤ n ∧ n ≤ N)) :
    proofG N R Q T n = 0 :=
  ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))

/-- The physical-space major-arc kernel
$b_R(n) = \frac{R^2}{2N}\,\mathbf{1}_{|n| \le \lfloor N/R^2 \rfloor}\sum_{1 \le r \le R} c_r(n)$. -/
@[expose] noncomputable def majorArcKernel (N : ℕ) (R : ℝ) (n : ℤ) : ℝ :=
  if n.natAbs ≤ ⌊(N : ℝ) / R ^ 2⌋₊ then
    (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (ZMod.intRamanujanSum r n : ℝ)
  else 0

/-- Definitional expansion of `majorArcKernel`. -/
theorem majorArcKernel_def (N : ℕ) (R : ℝ) (n : ℤ) :
    majorArcKernel N R n = if n.natAbs ≤ ⌊(N : ℝ) / R ^ 2⌋₊ then
      (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (ZMod.intRamanujanSum r n : ℝ)
    else 0 :=
  rfl

/-- Symmetry $b_R(-n) = b_R(n)$ of the major-arc kernel. -/
theorem majorArcKernel_neg (N : ℕ) (R : ℝ) (n : ℤ) :
    majorArcKernel N R (-n) = majorArcKernel N R n := by
  simp only [majorArcKernel_def, Int.natAbs_neg, ZMod.intRamanujanSum_neg_right]

/-- Support bound on `majorArcKernel`: $b_R(n) = 0$ outside
$[-\lfloor N/R^2 \rfloor, \lfloor N/R^2 \rfloor]$. -/
theorem majorArcKernel_eq_zero_of_not_mem (N : ℕ) (R : ℝ) {n : ℤ}
    (hn : ¬(n.natAbs ≤ ⌊(N : ℝ) / R ^ 2⌋₊)) :
    majorArcKernel N R n = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))

/-- Sieve weights $\lambda_X(d) = d \sum_{1 \le \ell \le X,\, d \mid \ell}
\frac{\mu(\ell)}{\varphi(\ell)}\mu(\ell / d)$ satisfying $\Lambda_X = 1 \star \lambda_X$. -/
@[expose] noncomputable def sieveLambda (X : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else (d : ℝ) * ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
    (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
      (ArithmeticFunction.moebius (ℓ / d) : ℝ)

/-- Definitional expansion of `sieveLambda`. -/
theorem sieveLambda_def (X : ℝ) (d : ℕ) :
    sieveLambda X d = if d = 0 then 0
      else (d : ℝ) * ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
          (ArithmeticFunction.moebius (ℓ / d) : ℝ) :=
  rfl

@[simp]
theorem sieveLambda_zero (X : ℝ) : sieveLambda X 0 = 0 :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Equivalent squarefree formula for $\lambda_X(d)$:
$\lambda_X(d) = d \mu(d) \sum_{1 \le \ell \le X,\, d \mid \ell}
\frac{\mu(\ell)^2}{\varphi(\ell)}$. -/
theorem sieveLambda_eq_mu_mul_sum_sq (X : ℝ) (d : ℕ) :
    sieveLambda X d = if d = 0 then 0
      else (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) *
        ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
          (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) := by
  rw [sieveLambda_def]
  split_ifs with hd0
  · rfl
  · rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    rcases hℓ with ⟨_, hd_dvd⟩
    rcases hd_dvd with ⟨k, rfl⟩
    have hkd : d * k / d = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0)
    rw [hkd]
    by_cases hsq : Squarefree (d * k)
    · have hcop : d.Coprime k := Nat.coprime_of_squarefree_mul hsq
      have hmu_mul : ArithmeticFunction.moebius (d * k) =
          ArithmeticFunction.moebius d * ArithmeticFunction.moebius k :=
        ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
          ArithmeticFunction.isMultiplicative_moebius hcop
      have hsq_k : Squarefree k := hsq.of_mul_right
      have hmu_k_sq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_k
      have hmu_d_sq : (ArithmeticFunction.moebius d : ℝ) ^ 3 =
          (ArithmeticFunction.moebius d : ℝ) := by
        rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]; norm_num
      have hmu_mul_r : (ArithmeticFunction.moebius (d * k) : ℝ) =
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius k : ℝ) := by
        exact_mod_cast hmu_mul
      rw [hmu_mul_r]
      ring_nf
      rw [hmu_k_sq, hmu_d_sq]
    · have hmu0 : ArithmeticFunction.moebius (d * k) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmu0]

/-- Support and squarefreeness of `sieveLambda`: if $\lambda_X(d) \ne 0$, then
$1 \le d \le \lfloor X \rfloor_+$ and $d$ is squarefree. -/
theorem sieveLambda_support {X : ℝ} {d : ℕ} (h : sieveLambda X d ≠ 0) :
    1 ≤ d ∧ d ≤ ⌊X⌋₊ ∧ Squarefree d := by
  rw [sieveLambda_eq_mu_mul_sum_sq] at h
  split_ifs at h with hd0
  · exact absurd rfl h
  · have hmu0 : ArithmeticFunction.moebius d ≠ 0 := by
      intro hm
      apply h
      simp [hm]
    have hsq : Squarefree d := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu0
    have hfilt : ((Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h
      simp [hempty]
    obtain ⟨ℓ, hℓ⟩ := hfilt
    rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
    exact ⟨Nat.pos_of_ne_zero hd0, (Nat.le_of_dvd hℓ.1.1 hℓ.2).trans hℓ.1.2, hsq⟩

/-- The triple-divisor coefficient
$\rho_T(d) = \#\{(n_1, n_2, n_3) \in [T, 2T]^3 : n_1 n_2 n_3 = d\}$. -/
@[expose] noncomputable def tripleDivisorRho (T : ℝ) (d : ℕ) : ℕ :=
  if d = 0 then 0
  else ((Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ
    (Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊)).filter
      fun p ↦ p.1 * p.2.1 * p.2.2 = d).card

/-- Definitional expansion of `tripleDivisorRho`. -/
theorem tripleDivisorRho_def (T : ℝ) (d : ℕ) :
    tripleDivisorRho T d = if d = 0 then 0
      else ((Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ
        (Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊)).filter
          fun p ↦ p.1 * p.2.1 * p.2.2 = d).card :=
  rfl

@[simp]
theorem tripleDivisorRho_zero (T : ℝ) : tripleDivisorRho T 0 = 0 :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Support bounds for `tripleDivisorRho`: if $\rho_T(d) \ne 0$, then
$1 \le d \le \lfloor 8 T^3 \rfloor_+$ (and $T^3 \le d$ when $1 \le T$). -/
theorem tripleDivisorRho_support {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (hd : tripleDivisorRho T d ≠ 0) :
    1 ≤ d ∧ d ≤ ⌊8 * T ^ 3⌋₊ ∧ (1 ≤ T → T ^ 3 ≤ (d : ℝ)) := by
  rw [tripleDivisorRho_def] at hd
  split_ifs at hd with hd0
  · exact absurd rfl hd
  · have hpos := Nat.pos_of_ne_zero hd
    rw [Finset.card_pos] at hpos
    obtain ⟨p, hp⟩ := hpos
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨h1l, h1u⟩, ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩⟩, hprod⟩
    have h1ge : 1 ≤ p.1 := le_trans (le_max_left 1 ⌈T⌉₊) h1l
    have h2ge : 1 ≤ p.2.1 := le_trans (le_max_left 1 ⌈T⌉₊) h2l
    have h3ge : 1 ≤ p.2.2 := le_trans (le_max_left 1 ⌈T⌉₊) h3l
    have hd_ge1 : 1 ≤ d := by
      rw [← hprod]
      exact Nat.mul_pos (Nat.mul_pos h1ge h2ge) h3ge
    have hp1_le : (p.1 : ℝ) ≤ 2 * T := (Nat.cast_le.mpr h1u).trans (Nat.floor_le (by linarith))
    have hp2_le : (p.2.1 : ℝ) ≤ 2 * T := (Nat.cast_le.mpr h2u).trans (Nat.floor_le (by linarith))
    have hp3_le : (p.2.2 : ℝ) ≤ 2 * T := (Nat.cast_le.mpr h3u).trans (Nat.floor_le (by linarith))
    have hd_le_R : (d : ℝ) ≤ 8 * T ^ 3 := by
      have hcast : (d : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by exact_mod_cast hprod.symm
      rw [hcast]
      have := mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by linarith)
      have := mul_le_mul this hp3_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hd_le : d ≤ ⌊8 * T ^ 3⌋₊ := Nat.le_floor hd_le_R
    refine ⟨hd_ge1, hd_le, fun hT1 ↦ ?_⟩
    have hp1_ge : T ≤ (p.1 : ℝ) :=
      (Nat.le_ceil T).trans (Nat.cast_le.mpr (le_trans (le_max_right 1 ⌈T⌉₊) h1l))
    have hp2_ge : T ≤ (p.2.1 : ℝ) :=
      (Nat.le_ceil T).trans (Nat.cast_le.mpr (le_trans (le_max_right 1 ⌈T⌉₊) h2l))
    have hp3_ge : T ≤ (p.2.2 : ℝ) :=
      (Nat.le_ceil T).trans (Nat.cast_le.mpr (le_trans (le_max_right 1 ⌈T⌉₊) h3l))
    have hcast : (d : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by exact_mod_cast hprod.symm
    rw [hcast]
    nlinarith [mul_le_mul hp1_ge hp2_ge (by linarith) (Nat.cast_nonneg p.1)]

/-- Convolution identity for $\Lambda_X$:
$\Lambda_X(n) = \sum_{d \mid n} \lambda_X(d)$ for every nonzero integer $n \in \mathbb{Z}$. -/
theorem heathBrownLambda_eq_sum_divisors_sieveLambda (X : ℝ) {n : ℤ} (hn : n ≠ 0) :
    heathBrownLambda X n = ∑ d ∈ n.natAbs.divisors, sieveLambda X d := by
  rw [heathBrownLambda_def]
  have hram : ∀ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
      (ZMod.intRamanujanSum ℓ n : ℝ) =
        ∑ d ∈ (Int.gcd n ℓ).divisors, (d : ℝ) * (ArithmeticFunction.moebius (ℓ / d) : ℝ) := by
    intro ℓ _
    rw [ZMod.intRamanujanSum_def]
    push_cast
    rfl
  calc
    ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) * (ZMod.intRamanujanSum ℓ n : ℝ)
      = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ (Int.gcd n ℓ).divisors,
          (d : ℝ) * ((ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
            (ArithmeticFunction.moebius (ℓ / d) : ℝ)) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [hram ℓ hℓ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ n.natAbs.divisors,
          if d ∣ ℓ then (d : ℝ) * ((ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
            (ArithmeticFunction.moebius (ℓ / d) : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓ_pos : ℓ ≠ 0 := by
          have := (Finset.mem_Icc.mp hℓ).1
          omega
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd, Int.natAbs_natCast,
          Nat.dvd_gcd_iff]
        exact ⟨fun ⟨hd_n, _⟩ ↦ ⟨⟨hd_n.1, Int.natAbs_ne_zero.mpr hn⟩, hd_n.2⟩,
          fun ⟨⟨hd_n, _⟩, hd_ℓ⟩ ↦ ⟨⟨hd_n, hd_ℓ⟩, Nat.gcd_ne_zero_right hℓ_pos⟩⟩
    _ = ∑ d ∈ n.natAbs.divisors, sieveLambda X d := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        rw [sieveLambda_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd_ne h)),
          Finset.mul_sum, ← Finset.sum_filter]

/-- Convolution identity for $\tau_{4,T}$:
$\tau_{4,T}(n) = \sum_{d \mid n} \rho_T(d)$ for every $n \in \mathbb{N}$. -/
theorem tauFourT_eq_sum_divisors_tripleDivisorRho (T : ℝ) (n : ℕ) :
    tauFourT T n = ∑ d ∈ n.divisors, tripleDivisorRho T d := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [tauFourT_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0 h))]
    let S := Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ
      (Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊ ×ˢ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊)
    have hpart : S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 ∣ n) =
        n.divisors.biUnion (fun d ↦ S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      constructor
      · rintro ⟨hp, hdvd⟩
        exact ⟨p.1 * p.2.1 * p.2.2, ⟨hdvd, hn0⟩, hp, rfl⟩
      · rintro ⟨d, ⟨hdvd, _⟩, hp, rfl⟩
        exact ⟨hp, hdvd⟩
    have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint
        (fun d ↦ S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [tripleDivisorRho_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h))]

/-- Explicit $L^1$ bound for $\rho_T$:
$\sum_{d \le \lfloor 8 T^3 \rfloor_+} \rho_T(d) \le 8 T^3$ for $T \ge 1$. -/
theorem sum_tripleDivisorRho_le {T : ℝ} (hT : 1 ≤ T) :
    ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d : ℝ) ≤ 8 * T ^ 3 := by
  let I := Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊
  let S := I ×ˢ (I ×ˢ I)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hcard_eq :
      ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, tripleDivisorRho T d = S.card := by
    have hdisj : (Finset.Icc 1 ⌊8 * T ^ 3⌋₊ : Set ℕ).PairwiseDisjoint
        (fun d ↦ S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    have hcov : (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).biUnion
        (fun d ↦ S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) = S := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        have hp' := hp
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
          Finset.mem_Icc] at hp'
        refine ⟨p.1 * p.2.1 * p.2.2, ⟨?_, ?_⟩, hp, rfl⟩
        · have h1 : 1 ≤ p.1 := le_trans (le_max_left 1 ⌈T⌉₊) hp'.1.1
          have h2 : 1 ≤ p.2.1 := le_trans (le_max_left 1 ⌈T⌉₊) hp'.2.1.1
          have h3 : 1 ≤ p.2.2 := le_trans (le_max_left 1 ⌈T⌉₊) hp'.2.2.1
          exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
        · refine Nat.le_floor ?_
          have hp1_le : (p.1 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.1.2).trans (Nat.floor_le (by linarith))
          have hp2_le : (p.2.1 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.2.1.2).trans (Nat.floor_le (by linarith))
          have hp3_le : (p.2.2 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.2.2.2).trans (Nat.floor_le (by linarith))
          push_cast
          have h12 := mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by linarith)
          have h123 := mul_le_mul h12 hp3_le (Nat.cast_nonneg _) (by positivity)
          linarith
    calc
      ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, tripleDivisorRho T d
        = ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
            (S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)).card := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd0 : d ≠ 0 := by
            have := (Finset.mem_Icc.mp hd).1
            omega
          rw [tripleDivisorRho_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h))]
      _ = ((Finset.Icc 1 ⌊8 * T ^ 3⌋₊).biUnion
            (fun d ↦ S.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d))).card :=
          (Finset.card_biUnion hdisj).symm
      _ = S.card := by rw [hcov]
  have hI_card : (I.card : ℝ) ≤ 2 * T := by
    have hmax : max 1 ⌈T⌉₊ = ⌈T⌉₊ := max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith : 0 < T))
    by_cases hne : ⌈T⌉₊ ≤ ⌊2 * T⌋₊ + 1
    · have hcard_nat : I.card = ⌊2 * T⌋₊ + 1 - ⌈T⌉₊ := by
        dsimp [I]
        rw [hmax, Nat.card_Icc]
      have hcard_r : (I.card : ℝ) = (⌊2 * T⌋₊ : ℝ) + 1 - (⌈T⌉₊ : ℝ) := by
        rw [hcard_nat, Nat.cast_sub hne, Nat.cast_add, Nat.cast_one]
      have hfl : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
      have hcl : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      linarith
    · have h0 : I.card = 0 := by
        dsimp [I]
        rw [hmax, Nat.card_Icc]
        omega
      rw [h0, Nat.cast_zero]
      positivity
  have hS_card : (S.card : ℝ) = (I.card : ℝ) ^ 3 := by
    dsimp [S]
    rw [Finset.card_product, Finset.card_product]
    push_cast
    ring
  have hr : ((∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, tripleDivisorRho T d : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d : ℝ) := by push_cast; rfl
  rw [← hr, hcard_eq, hS_card]
  calc
    (I.card : ℝ) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card 3
    _ = 8 * T ^ 3 := by ring

/-- Explicit $L^1$ bound for $\lambda_X$:
$\sum_{1 \le d \le \lfloor X \rfloor_+} |\lambda_X(d)| \le e^{24}\,X\,(1 + \log X)^4$
for all $X \ge 1$. -/
theorem sum_abs_sieveLambda_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, |sieveLambda X d| ≤ Real.exp 24 * X * (1 + Real.log X) ^ 4 := by
  have hM1 : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hterm : ∀ d ∈ Finset.Icc 1 ⌊X⌋₊,
      |sieveLambda X d| ≤ (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 *
        ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
          (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) := by
    intro d hd
    have hd0 : d ≠ 0 := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hsum_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [sieveLambda_eq_mu_mul_sum_sq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h)),
      abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg hsum_nn]
    have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤
        (ArithmeticFunction.moebius d : ℝ) ^ 2 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmu_le (Nat.cast_nonneg d))
      (Finset.sum_nonneg (fun _ _ ↦ by positivity))
  have hswap :
      (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 *
        ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
          (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) =
      ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
        ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
          ∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 := by
    calc
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 *
          ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
            (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)
        = ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
            if d ∣ ℓ then ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2) *
              ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
      _ = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
            if d ∣ ℓ then ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
              ((d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
              ∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext d
          rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓX : ℓ ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hℓ).2
          exact ⟨fun ⟨⟨_, _⟩, hd⟩ ↦ ⟨hd, by omega⟩,
            fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hℓ1, (Nat.le_of_dvd hℓ1 hd).trans hℓX⟩, hd⟩⟩
  have hprod_bound : ∀ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
      ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
        (∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2) ≤
      (1 + Real.log X) ^ 4 * Real.exp 24 := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓX : ℓ ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hℓ).2
    by_cases hsq : Squarefree ℓ
    · have hmu_sq : (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      have hsum_dvd :
          ∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 =
            ∏ p ∈ ℓ.primeFactors, (1 + (p : ℝ)) := by
        have hmult_sum :
            ∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 =
              ∑ d ∈ ℓ.divisors, (d : ℝ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdsq : Squarefree d := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
          have hdsq_r : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdsq
          rw [hdsq_r, mul_one]
        rw [hmult_sum]
        have hid :=
          (ArithmeticFunction.isMultiplicative_id.natCast
            (R := ℝ)).prodPrimeFactors_one_add_of_squarefree hsq
        simpa using hid.symm
      have hℓ_prod : (ℓ : ℝ) = ∏ p ∈ ℓ.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq).symm
      have hdiv_tot := Nat.div_totient_eq_prod_primeFactors (by omega : ℓ ≠ 0)
      have hratio :
          ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
            (∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2) =
          ∏ p ∈ ℓ.primeFactors, (1 + 2 / ((p : ℝ) - 1)) := by
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hmu_sq, one_div, hsum_dvd]
        calc
          (ℓ.totient : ℝ)⁻¹ * ∏ p ∈ ℓ.primeFactors, (1 + (p : ℝ))
            = ((ℓ : ℝ) / (ℓ.totient : ℝ)) *
                ((∏ p ∈ ℓ.primeFactors, (1 + (p : ℝ))) / (ℓ : ℝ)) := by
              field_simp [hℓ_ne]
          _ = (∏ p ∈ ℓ.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
                (∏ p ∈ ℓ.primeFactors, (1 + (p : ℝ)) / (p : ℝ)) := by
              rw [hdiv_tot]
              congr 1
              rw [hℓ_prod, Finset.prod_div_distrib]
          _ = ∏ p ∈ ℓ.primeFactors,
                (((p : ℝ) / ((p : ℝ) - 1)) * ((1 + (p : ℝ)) / (p : ℝ))) :=
              (Finset.prod_mul_distrib).symm
          _ = ∏ p ∈ ℓ.primeFactors, (1 + 2 / ((p : ℝ) - 1)) := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
              ring
      have hexp_bound : ∏ p ∈ ℓ.primeFactors, (1 + 2 / ((p : ℝ) - 1)) ≤
          Real.exp (∑ p ∈ ℓ.primeFactors, 4 / (p : ℝ)) := by
        calc
          ∏ p ∈ ℓ.primeFactors, (1 + 2 / ((p : ℝ) - 1))
            ≤ ∏ p ∈ ℓ.primeFactors, Real.exp (2 / ((p : ℝ) - 1)) := by
              refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
              · have hp2 : (2 : ℝ) ≤ p := by
                  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
                have hp1 : 0 < (p : ℝ) - 1 := by linarith
                positivity
              · rw [add_comm (1 : ℝ)]
                exact Real.add_one_le_exp (2 / ((p : ℝ) - 1))
          _ = Real.exp (∑ p ∈ ℓ.primeFactors, 2 / ((p : ℝ) - 1)) :=
              (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑ p ∈ ℓ.primeFactors, 4 / (p : ℝ)) := by
              refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun p hp ↦ ?_)
              have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
      have hmertens : ∑ p ∈ ℓ.primeFactors, 4 / (p : ℝ) ≤ 4 * Real.log (1 + Real.log X) + 24 := by
        have hsub : ℓ.primeFactors ⊆ Nat.primesLE ⌊X⌋₊ := by
          intro p hp
          rw [Nat.mem_primesLE]
          exact ⟨(Nat.le_of_dvd hℓ1 (Nat.dvd_of_mem_primeFactors hp)).trans hℓX,
            Nat.prime_of_mem_primeFactors hp⟩
        have hsum_sub : ∑ p ∈ ℓ.primeFactors, (p : ℝ)⁻¹ ≤
            ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        have hmert : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ)⁻¹ ≤
            Real.log (1 + Real.log X) + 6 := by
          by_cases hX2 : 2 ≤ X
          · have h2 := Nat.sum_primesLE_floor_inv_le hX2
            have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
            have hlog_le : Real.log (Real.log X) ≤ Real.log (1 + Real.log X) :=
              Real.log_le_log hlogX_pos (by linarith)
            linarith
          · push Not at hX2
            have hfl1 : ⌊X⌋₊ = 1 :=
              (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hX, by norm_num; exact hX2⟩
            rw [hfl1]
            simp only [Nat.primesLE_one, Finset.sum_empty]
            have hnn : 0 ≤ Real.log (1 + Real.log X) :=
              Real.log_nonneg (by linarith [Real.log_nonneg hX])
            linarith
        calc
          ∑ p ∈ ℓ.primeFactors, 4 / (p : ℝ)
            = 4 * ∑ p ∈ ℓ.primeFactors, (p : ℝ)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ ≤ 4 * (Real.log (1 + Real.log X) + 6) := by linarith
          _ = 4 * Real.log (1 + Real.log X) + 24 := by ring
      rw [hratio]
      refine hexp_bound.trans ((Real.exp_le_exp.mpr hmertens).trans_eq ?_)
      have h1log_pos : 0 < 1 + Real.log X := by linarith [Real.log_nonneg hX]
      rw [Real.exp_add, show (4 : ℝ) * Real.log (1 + Real.log X) =
        ((4 : ℕ) : ℝ) * Real.log (1 + Real.log X) by norm_num, ← Real.log_pow,
        Real.exp_log (pow_pos h1log_pos 4)]
    · have hmu0 : ArithmeticFunction.moebius ℓ = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp only [hmu0, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, zero_mul]
      positivity
  calc
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, |sieveLambda X d|
      ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 *
          ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
            (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
          ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) *
            ∑ d ∈ ℓ.divisors, (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) ^ 2 := hswap
    _ ≤ ∑ _ℓ ∈ Finset.Icc 1 ⌊X⌋₊, (1 + Real.log X) ^ 4 * Real.exp 24 :=
        Finset.sum_le_sum hprod_bound
    _ = (⌊X⌋₊ : ℝ) * ((1 + Real.log X) ^ 4 * Real.exp 24) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ X * ((1 + Real.log X) ^ 4 * Real.exp 24) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
    _ = Real.exp 24 * X * (1 + Real.log X) ^ 4 := by ring

/-! ### Coprime triples $\mathcal{G}$ and CRT congruence parametrizations -/

/-- The triple index set $\mathcal{G} = \{(d_1, d_2, d_3) \in [R] \times [Q] \times [8T^3] :
(d_1, d_3) = (d_2, d_3) = 1,\; (d_1, d_2) \mid 2\}$. -/
@[expose] noncomputable def crtTripleSet (R Q T : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)).filter
    fun p ↦ p.1.Coprime p.2.2 ∧ p.2.1.Coprime p.2.2 ∧ Nat.gcd p.1 p.2.1 ∣ 2

/-- Membership characterization for `crtTripleSet`. -/
@[simp, grind =]
theorem mem_crtTripleSet_iff {R Q T : ℝ} {d₁ d₂ d₃ : ℕ} :
    (d₁, d₂, d₃) ∈ crtTripleSet R Q T ↔
      1 ≤ d₁ ∧ d₁ ≤ ⌊R⌋₊ ∧ 1 ≤ d₂ ∧ d₂ ≤ ⌊Q⌋₊ ∧ 1 ≤ d₃ ∧ d₃ ≤ ⌊8 * T ^ 3⌋₊ ∧
        d₁.Coprime d₃ ∧ d₂.Coprime d₃ ∧ Nat.gcd d₁ d₂ ∣ 2 := by
  simp only [crtTripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- The set $\mathcal{S}(d_1, d_2, d_3) \subseteq [0, d_1 d_2 d_3)$ of residues solving
$n \equiv 1 \pmod{d_1}$, $n \equiv -1 \pmod{d_2}$, and $n \equiv 0 \pmod{d_3}$. -/
@[expose] def crtModSolSet (d₁ d₂ d₃ : ℕ) : Finset ℕ :=
  (Finset.range (d₁ * d₂ * d₃)).filter
    fun n : ℕ ↦ ((n : ℤ) ≡ 1 [ZMOD d₁] ∧ (n : ℤ) ≡ -1 [ZMOD d₂] ∧ (n : ℤ) ≡ 0 [ZMOD d₃])

/-- The unique residue $n_0(d_1, d_2, d_3) \in [0, [d_1, d_2, d_3])$ solving the CRT system
modulo $[d_1, d_2, d_3]$ when $(d_1, d_3) = (d_2, d_3) = 1$ and $(d_1, d_2) \mid 2$ (and $0$
otherwise). -/
@[expose] def crtLcmSol (d₁ d₂ d₃ : ℕ) : ℕ :=
  let D := Nat.lcm d₁ (Nat.lcm d₂ d₃)
  let S := (Finset.range D).filter
    fun n : ℕ ↦ ((n : ℤ) ≡ 1 [ZMOD d₁] ∧ (n : ℤ) ≡ -1 [ZMOD d₂] ∧ (n : ℤ) ≡ 0 [ZMOD d₃])
  if h : S.Nonempty then S.min' h else 0

private lemma crt_equiv_of_gcd_dvd_two {d₁ d₂ d₃ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h13 : d₁.Coprime d₃) (h23 : d₂.Coprime d₃) (h12 : Nat.gcd d₁ d₂ ∣ 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a.Coprime d₃ ∧ b.Coprime d₃ ∧
      a * b * d₃ = Nat.lcm d₁ (Nat.lcm d₂ d₃) ∧
      ∀ n : ℤ, ((n ≡ 1 [ZMOD d₁] ∧ n ≡ -1 [ZMOD d₂] ∧ n ≡ 0 [ZMOD d₃]) ↔
        (n ≡ 1 [ZMOD a] ∧ n ≡ -1 [ZMOD b] ∧ n ≡ 0 [ZMOD d₃])) := by
  by_cases hcop : d₁.Coprime d₂
  · exact ⟨d₁, d₂, hd₁, hd₂, hcop, h13, h23, by
      rw [Nat.Coprime.lcm_eq_mul h23, Nat.Coprime.lcm_eq_mul (hcop.mul_right h13), mul_assoc],
      fun _ ↦ Iff.rfl⟩
  · have hgcd2 : Nat.gcd d₁ d₂ = 2 := by
      have hpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁
      have hle : Nat.gcd d₁ d₂ ≤ 2 := Nat.le_of_dvd (by decide) h12
      have hne1 : Nat.gcd d₁ d₂ ≠ 1 := hcop
      omega
    have h2d1 : 2 ∣ d₁ := hgcd2 ▸ Nat.gcd_dvd_left d₁ d₂
    have h2d2 : 2 ∣ d₂ := hgcd2 ▸ Nat.gcd_dvd_right d₁ d₂
    obtain ⟨d₁', rfl⟩ := h2d1
    obtain ⟨d₂', rfl⟩ := h2d2
    have hcop' : d₁'.Coprime d₂' := by
      have h := Nat.gcd_mul_left 2 d₁' d₂'
      rw [hgcd2] at h
      exact (by omega : Nat.gcd d₁' d₂' = 1)
    have hodd3 : Nat.Coprime 2 d₃ :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 d₁') h13
    have h13' : d₁'.Coprime d₃ := h13.coprime_dvd_left (dvd_mul_left d₁' 2)
    have h23' : d₂'.Coprime d₃ := h23.coprime_dvd_left (dvd_mul_left d₂' 2)
    have hmod2 : ∀ n : ℤ, n ≡ 1 [ZMOD 2] ↔ n ≡ -1 [ZMOD 2] := fun n ↦ by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
      omega
    by_cases h1odd : Nat.Coprime 2 d₁'
    · have ha_cop : d₁'.Coprime (2 * d₂') := h1odd.symm.mul_right hcop'
      have hlcm : d₁' * (2 * d₂') * d₃ = Nat.lcm (2 * d₁') (Nat.lcm (2 * d₂') d₃) := by
        rw [Nat.Coprime.lcm_eq_mul (hodd3.mul_left h23')]
        have hgcd_eq : Nat.gcd (2 * d₁') ((2 * d₂') * d₃) = 2 := by
          have h1 : Nat.Coprime d₁' (d₂' * d₃) := hcop'.mul_right h13'
          have h2 := Nat.gcd_mul_left 2 d₁' (d₂' * d₃)
          rw [h1, mul_one] at h2
          simpa [mul_assoc] using h2
        rw [Nat.lcm, hgcd_eq,
          show (2 * d₁') * (2 * d₂' * d₃) / 2 = (2 * d₁') * (d₂' * d₃) by
            rw [show (2 * d₁') * (2 * d₂' * d₃) = 2 * ((2 * d₁') * (d₂' * d₃)) by ring,
              Nat.mul_div_cancel_left _ (by decide)]]
        ring
      refine ⟨d₁', 2 * d₂', by omega, by omega, ha_cop, h13', hodd3.mul_left h23', hlcm,
        fun n ↦ ?_⟩
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.of_dvd (by exact_mod_cast (dvd_mul_left d₁' 2)), h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hn2 : n ≡ 1 [ZMOD 2] :=
          (hmod2 n).mpr (h2.of_dvd (by exact_mod_cast (dvd_mul_right 2 d₂')))
        have hn21 : n ≡ 1 [ZMOD ((2 * d₁' : ℕ) : ℤ)] := by
          rw [Nat.cast_mul]
          exact (Int.modEq_and_modEq_iff_modEq_mul
            (by exact_mod_cast h1odd)).mp ⟨hn2, h1⟩
        exact ⟨hn21, h2, h3⟩
    · have h2dvd1 : 2 ∣ d₁' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).not_left.mp h1odd
      have h2odd : Nat.Coprime 2 d₂' := by
        by_contra h2n
        have h2dvd2 : 2 ∣ d₂' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).not_left.mp h2n
        have : 2 ∣ Nat.gcd d₁' d₂' := Nat.dvd_gcd h2dvd1 h2dvd2
        rw [hcop'] at this
        omega
      have ha_cop : (2 * d₁').Coprime d₂' := h2odd.mul_left hcop'
      have hlcm : (2 * d₁') * d₂' * d₃ = Nat.lcm (2 * d₁') (Nat.lcm (2 * d₂') d₃) := by
        rw [Nat.Coprime.lcm_eq_mul (hodd3.mul_left h23')]
        have hgcd_eq : Nat.gcd (2 * d₁') ((2 * d₂') * d₃) = 2 := by
          have h1 : Nat.Coprime d₁' (d₂' * d₃) := hcop'.mul_right h13'
          have h2 := Nat.gcd_mul_left 2 d₁' (d₂' * d₃)
          rw [h1, mul_one] at h2
          simpa [mul_assoc] using h2
        rw [Nat.lcm, hgcd_eq,
          show (2 * d₁') * (2 * d₂' * d₃) / 2 = (2 * d₁') * (d₂' * d₃) by
            rw [show (2 * d₁') * (2 * d₂' * d₃) = 2 * ((2 * d₁') * (d₂' * d₃)) by ring,
              Nat.mul_div_cancel_left _ (by decide)]]
        ring
      refine ⟨2 * d₁', d₂', by omega, by omega, ha_cop, hodd3.mul_left h13', h23', hlcm,
        fun n ↦ ?_⟩
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2.of_dvd (by exact_mod_cast (dvd_mul_left d₂' 2)), h3⟩
      · rintro ⟨h1, h2, h3⟩
        have hn2 : n ≡ -1 [ZMOD 2] :=
          (hmod2 n).mp (h1.of_dvd (by exact_mod_cast (dvd_mul_right 2 d₁')))
        have hn22 : n ≡ -1 [ZMOD ((2 * d₂' : ℕ) : ℤ)] := by
          rw [Nat.cast_mul]
          exact (Int.modEq_and_modEq_iff_modEq_mul
            (by exact_mod_cast h2odd)).mp ⟨hn2, h2⟩
        exact ⟨h1, hn22, h3⟩

/-- Existence and uniqueness modulo $[d_1, d_2, d_3]$ of the simultaneous congruence solution
$n_0(d_1, d_2, d_3)$ whenever $(d_1, d_3) = (d_2, d_3) = 1$ and $(d_1, d_2) \mid 2$. -/
theorem crtLcmSol_spec {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (h13 : d₁.Coprime d₃) (h23 : d₂.Coprime d₃) (h12 : Nat.gcd d₁ d₂ ∣ 2) :
    crtLcmSol d₁ d₂ d₃ < Nat.lcm d₁ (Nat.lcm d₂ d₃) ∧
      ∀ n : ℤ, ((n ≡ 1 [ZMOD d₁] ∧ n ≡ -1 [ZMOD d₂] ∧ n ≡ 0 [ZMOD d₃]) ↔
        n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD Nat.lcm d₁ (Nat.lcm d₂ d₃)]) := by
  obtain ⟨a, b, ha, hb, hab, hac, hbc, hlcm, hequiv⟩ :=
    crt_equiv_of_gcd_dvd_two hd₁ hd₂ h13 h23 h12
  set D := Nat.lcm d₁ (Nat.lcm d₂ d₃)
  have hD_pos : 0 < D := by rw [← hlcm]; exact Nat.mul_pos (Nat.mul_pos ha hb) hd₃
  have hD_eq : D = a * b * d₃ := hlcm.symm
  have hab_c : (a * b).Coprime d₃ := hac.mul_left hbc
  have hex : ∃ x₀ : ℕ, x₀ < D ∧
      (x₀ : ℤ) ≡ 1 [ZMOD a] ∧ (x₀ : ℤ) ≡ -1 [ZMOD b] ∧ (x₀ : ℤ) ≡ 0 [ZMOD d₃] := by
    obtain ⟨u, hu⟩ := Nat.chineseRemainder hab 1 (b - 1)
    obtain ⟨w, hw⟩ := Nat.chineseRemainder hab_c u 0
    refine ⟨w % D, Nat.mod_lt _ hD_pos, ?_, ?_, ?_⟩
    · have hw1 : (w : ℤ) ≡ (u : ℤ) [ZMOD a] := by
        exact_mod_cast Nat.ModEq.of_mul_right b hw.1
      have hu1 : (u : ℤ) ≡ 1 [ZMOD a] := by exact_mod_cast hu.1
      have hmod : ((w % D : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD a] := by
        have hdvd : a ∣ D := hD_eq ▸ dvd_mul_of_dvd_left (dvd_mul_right a b) d₃
        exact_mod_cast (Nat.mod_modEq w D).of_dvd hdvd
      exact hmod.trans (hw1.trans hu1)
    · have hw2 : (w : ℤ) ≡ (u : ℤ) [ZMOD b] := by
        exact_mod_cast Nat.ModEq.of_mul_left a hw.1
      have hu2 : (u : ℤ) ≡ (b - 1 : ℕ) [ZMOD b] := by exact_mod_cast hu.2
      have hb1 : ((b - 1 : ℕ) : ℤ) ≡ -1 [ZMOD b] := by
        rw [Nat.cast_sub hb, Nat.cast_one, Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      have hmod : ((w % D : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD b] := by
        have hdvd : b ∣ D := hD_eq ▸ dvd_mul_of_dvd_left (dvd_mul_left b a) d₃
        exact_mod_cast (Nat.mod_modEq w D).of_dvd hdvd
      exact hmod.trans (hw2.trans (hu2.trans hb1))
    · have hw3 : (w : ℤ) ≡ 0 [ZMOD d₃] := by exact_mod_cast hw.2
      have hmod : ((w % D : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD d₃] := by
        have hdvd : d₃ ∣ D := hD_eq ▸ dvd_mul_left d₃ (a * b)
        exact_mod_cast (Nat.mod_modEq w D).of_dvd hdvd
      exact hmod.trans hw3
  obtain ⟨x₀, hx₀_lt, hx₀_eq⟩ := hex
  let S : Finset ℕ := (Finset.range D).filter
    fun n : ℕ ↦ ((n : ℤ) ≡ 1 [ZMOD d₁] ∧ (n : ℤ) ≡ -1 [ZMOD d₂] ∧ (n : ℤ) ≡ 0 [ZMOD d₃])
  have hSne : S.Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx₀_lt, (hequiv x₀).mpr hx₀_eq⟩⟩
  have hsol_def : crtLcmSol d₁ d₂ d₃ = S.min' hSne := dite_eq_left hSne
  have hmem : crtLcmSol d₁ d₂ d₃ ∈ S := hsol_def ▸ Finset.min'_mem S hSne
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨hmem.1, fun n ↦ ?_⟩
  have hn0_abc := (hequiv (crtLcmSol d₁ d₂ d₃)).mp hmem.2
  rw [hequiv n, ← hlcm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD a] := h1.trans hn0_abc.1.symm
    have h2' : n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD b] := h2.trans hn0_abc.2.1.symm
    have h3' : n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD d₃] := h3.trans hn0_abc.2.2.symm
    have h12' : n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD ((a : ℤ) * b)] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hab)).mp ⟨h1', h2'⟩
    have h123' : n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD (((a * b : ℕ) : ℤ) * d₃)] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hab_c)).mp
        ⟨by simpa using h12', h3'⟩
    simpa [Nat.cast_mul, mul_assoc] using h123'
  · intro hnD
    have ha_dvd : (a : ℤ) ∣ ((a * b * d₃ : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_right a b) d₃
    have hb_dvd : (b : ℤ) ∣ ((a * b * d₃ : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left b a) d₃
    have hc_dvd : (d₃ : ℤ) ∣ ((a * b * d₃ : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_left d₃ (a * b)
    exact ⟨(hnD.of_dvd ha_dvd).trans hn0_abc.1,
      (hnD.of_dvd hb_dvd).trans hn0_abc.2.1,
      (hnD.of_dvd hc_dvd).trans hn0_abc.2.2⟩

/-- Characterization and cardinality (`0`, `1`, or `2`) of `crtModSolSet d₁ d₂ d₃`. -/
theorem card_crtModSolSet_le_two {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) :
    (crtModSolSet d₁ d₂ d₃).card =
      if d₁.Coprime d₃ ∧ d₂.Coprime d₃ ∧ Nat.gcd d₁ d₂ ∣ 2 then Nat.gcd d₁ d₂ else 0 := by
  by_cases hcond : d₁.Coprime d₃ ∧ d₂.Coprime d₃ ∧ Nat.gcd d₁ d₂ ∣ 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
    rcases hcond with ⟨h13, h23, h12⟩
    obtain ⟨hn0_lt, hn0_iff⟩ := crtLcmSol_spec hd₁ hd₂ hd₃ h13 h23 h12
    let D := Nat.lcm d₁ (Nat.lcm d₂ d₃)
    let g := Nat.gcd d₁ d₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) h12
    have hD_mul : d₁ * d₂ * d₃ = g * D := by
      dsimp [D, g]
      rw [Nat.Coprime.lcm_eq_mul h23]
      have hgcd_eq : Nat.gcd d₁ (d₂ * d₃) = Nat.gcd d₁ d₂ :=
        h13.symm.gcd_mul_right_cancel_right d₂
      have hlcm := Nat.gcd_mul_lcm d₁ (d₂ * d₃)
      rw [hgcd_eq] at hlcm
      linarith
    have heq_set : crtModSolSet d₁ d₂ d₃ =
        (Finset.range g).image (fun k ↦ crtLcmSol d₁ d₂ d₃ + k * D) := by
      ext n
      simp only [crtModSolSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hn_lt, hn_congr⟩
        have hmod : (n : ℤ) ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD D] := (hn0_iff n).mp hn_congr
        have hmod_nat : n % D = crtLcmSol d₁ d₂ d₃ := by
          have : n ≡ crtLcmSol d₁ d₂ d₃ [MOD D] := by exact_mod_cast hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt hn0_lt] at this
          exact this
        refine ⟨n / D, ?_, ?_⟩
        · rw [hD_mul] at hn_lt
          exact Nat.div_lt_of_lt_mul (mul_comm g D ▸ hn_lt)
        · have := Nat.div_add_mod n D
          rw [hmod_nat, mul_comm D (n / D)] at this
          omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hD_mul]
          have h1 : (k + 1) * D ≤ g * D := Nat.mul_le_mul_right D hk
          nlinarith
        · refine (hn0_iff _).mpr ?_
          rw [Nat.cast_add, Nat.cast_mul, Int.modEq_iff_dvd]
          exact ⟨-(k : ℤ), by ring⟩
    rw [heq_set, Finset.card_image_of_injective]
    · exact Finset.card_range g
    · intro k₁ k₂ h
      have hD_pos : 0 < D := by
        have : 0 < d₁ * d₂ * d₃ := Nat.mul_pos (Nat.mul_pos hd₁ hd₂) hd₃
        rw [hD_mul] at this
        exact Nat.pos_of_mul_pos_left this
      have : k₁ * D = k₂ * D := Nat.add_left_cancel h
      exact Nat.mul_right_cancel hD_pos this
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    rw [crtModSolSet, Finset.mem_filter] at hn
    rcases hn.2 with ⟨h1, h2, h3⟩
    apply hcond
    refine ⟨?_, ?_, ?_⟩
    · have hgcd : Nat.gcd d₁ d₃ ∣ 1 := by
        have hd1 : ((Nat.gcd d₁ d₃ : ℕ) : ℤ) ∣ (d₁ : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_left d₁ d₃
        have hd3 : ((Nat.gcd d₁ d₃ : ℕ) : ℤ) ∣ (d₃ : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right d₁ d₃
        have hn1 : ((Nat.gcd d₁ d₃ : ℕ) : ℤ) ∣ (n : ℤ) - 1 :=
          hd1.trans (Int.modEq_iff_dvd.mp h1.symm)
        have hn0 : ((Nat.gcd d₁ d₃ : ℕ) : ℤ) ∣ (n : ℤ) - 0 :=
          hd3.trans (Int.modEq_iff_dvd.mp h3.symm)
        have : ((Nat.gcd d₁ d₃ : ℕ) : ℤ) ∣ 1 := by
          simpa using dvd_sub hn0 hn1
        exact_mod_cast this
      exact Nat.eq_one_of_dvd_one hgcd
    · have hgcd : Nat.gcd d₂ d₃ ∣ 1 := by
        have hd2 : ((Nat.gcd d₂ d₃ : ℕ) : ℤ) ∣ (d₂ : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_left d₂ d₃
        have hd3 : ((Nat.gcd d₂ d₃ : ℕ) : ℤ) ∣ (d₃ : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right d₂ d₃
        have hn2 : ((Nat.gcd d₂ d₃ : ℕ) : ℤ) ∣ (n : ℤ) - (-1) :=
          hd2.trans (Int.modEq_iff_dvd.mp h2.symm)
        have hn0 : ((Nat.gcd d₂ d₃ : ℕ) : ℤ) ∣ (n : ℤ) - 0 :=
          hd3.trans (Int.modEq_iff_dvd.mp h3.symm)
        have : ((Nat.gcd d₂ d₃ : ℕ) : ℤ) ∣ -1 := by
          simpa using dvd_sub hn0 hn2
        exact_mod_cast Int.dvd_neg.mp this
      exact Nat.eq_one_of_dvd_one hgcd
    · have hd1 : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ (d₁ : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_left d₁ d₂
      have hd2 : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ (d₂ : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_right d₁ d₂
      have hn1 : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ (n : ℤ) - 1 :=
        hd1.trans (Int.modEq_iff_dvd.mp h1.symm)
      have hn2 : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ (n : ℤ) - (-1) :=
        hd2.trans (Int.modEq_iff_dvd.mp h2.symm)
      have : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ 2 := by
        simpa [show ((n : ℤ) - (-1)) - ((n : ℤ) - 1) = 2 by ring] using dvd_sub hn2 hn1
      exact_mod_cast this

end Papers.arxiv_2609_14471

end
