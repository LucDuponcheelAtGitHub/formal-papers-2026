module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.MarkovPrelims
public import Papers.arxiv_2601_10890.SpectralFavard

import Mathlib.Topology.Algebra.Polynomial

/-!
# Countable Infinite Markov Chains with Positive Bidiagonal Factorization

Formalization of the spectral theory for countable infinite Markov chains admitting a normalized
positive bidiagonal factorization (Section 2.2 of *Spectral theory for Markov chains with
transition matrix admitting a stochastic bidiagonal factorization*, `arXiv:2601.10890`). All
results are proved under standard Lean axioms.

## Main declarations

* Karlin–McGregor spectral representation: `karlinMcGregor_matrixPow`,
  `karlinMcGregor_transGenFun`, `karlinMcGregor_firstPassageGenFun_of_ne`,
  `karlinMcGregor_firstPassageGenFun_self`, `karlinMcGregor_spectral_representation`,
  `exists_karlinMcGregor_spectral_representation`.
* Irreducibility and aperiodicity: `truncMat_pow_le_matrixPow`, `exists_matrixPow_pos_of_normPBF`,
  `isIrreducible_of_normPBF`, `isAperiodic_of_normPBF`.
* Recurrence and transience criterion: `karlinMcGregor_matrixPow_zero_zero`,
  `karlinMcGregor_transGenFun_zero_zero`, `karlinMcGregor_firstPassageGenFun_zero_zero`,
  `isRecurrent_zero_iff_lintegral_eq_top`, `isRecurrent_iff_lintegral_eq_top`,
  `isTransient_iff_lintegral_lt_top`.
* Ergodic (positive recurrent) Markov chains and stationary distribution: `spectralMassAtOne`,
  `spectralStationaryVec`, `tendsto_matrixPow_eq_spectralMass`,
  `tendsto_matrixPow_self_eq_spectralStationaryVec`, `tendsto_matrixPow_zero_zero`,
  `tendsto_matrixPow_two_mul_zero_zero`, `isPositiveRecurrent_iff_massAtOne_pos`,
  `spectralStationaryVec_eq_unique_stationary`, `ergodic_markov_chain_spectral_criterion`,
  `truncEig_zero_strictMono_and_lt_one`, `tendsto_truncEig_zero_one_of_massAtOne_pos`.
-/

public section

namespace Papers.arxiv_2601_10890

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Polynomial

/-! ### 1. Karlin–McGregor Spectral Representation -/

section KarlinMcGregor

/-- For any stochastic matrix `T` on `ℕ`, state `m`, and `|s| < 1`, the diagonal transition
generating function `T_{m,m}(s)` is nonzero. -/
private lemma transGenFun_self_ne_zero_of_abs_lt_one {T : ℕ → ℕ → ℝ}
    (hStoch : Kernel.IsStochasticMatrix T) (m : ℕ) {s : ℝ} (hs : |s| < 1) :
    transGenFun T m m s ≠ 0 := by
  intro h0
  have h := transGenFun_self_eq_one_add_mul hStoch m hs
  rw [h0, mul_zero, add_zero] at h
  exact zero_ne_one h

/-- **Karlin–McGregor spectral representation (iterated transition probabilities)**:
for all `k, n, m : ℕ`,
`(T^k)_{n,m} = ∑_{a,b} ∫_{[0,1]} B_n^{(b)}(x) x^k A_m^{(a)}(x) dψ_{b,a}(x)`. -/
theorem karlinMcGregor_matrixPow {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) (k n m : ℕ) :
    Kernel.matrixPow T k n m =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a) := by
  rw [← semiPow_eq_matrixPow hStoch k, S.spectral_rep k n m]

/-- **Karlin–McGregor spectral representation (transition generating functions)**:
for `|s| < 1` and all `n, m : ℕ`,
`T_{n,m}(s) = ∑_{a,b} ∫_{[0,1]} B_n^{(b)}(x) (1 - s x)⁻¹ A_m^{(a)}(x) dψ_{b,a}(x)`. -/
theorem karlinMcGregor_transGenFun {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) (n m : ℕ) {s : ℝ} (hs : |s| < 1) :
    transGenFun T n m s =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a) := by
  let g : Fin p → Fin q → ℝ → ℝ := fun a b x ↦
    (rightRecPoly q T (canonXi F) b n).eval x * (leftRecPoly p T (canonNu F) a m).eval x
  have hg_cont : ∀ a b, Continuous (g a b) := fun a b ↦
    ((rightRecPoly q T (canonXi F) b n).continuous).mul
      ((leftRecPoly p T (canonNu F) a m).continuous)
  have hsum_ab : ∀ a b, Summable (fun k : ℕ ↦
      (∫ x in Set.Icc (0 : ℝ) 1, g a b x * x ^ k ∂(S.meas b a)) * s ^ k) := fun a b ↦ by
    have := S.isFinite b a
    exact summable_integral_mul_pow_mul_pow (hg_cont a b) hs
  have hrew : (fun k : ℕ ↦ Kernel.matrixPow T k n m * s ^ k) =
      fun k : ℕ ↦ ∑ a : Fin p, ∑ b : Fin q,
        (∫ x in Set.Icc (0 : ℝ) 1, g a b x * x ^ k ∂(S.meas b a)) * s ^ k := by
    ext k
    rw [karlinMcGregor_matrixPow hStoch S k n m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g]
    ring
  rw [transGenFun_def, hrew,
    Summable.tsum_finsetSum (fun a _ ↦ summable_sum fun b _ ↦ hsum_ab a b)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun b _ ↦ hsum_ab a b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have := S.isFinite b a
  rw [tsum_integral_mul_pow_eq_integral_inv_one_sub (hg_cont a b) hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [g]
  ring

/-- **Karlin–McGregor spectral representation (off-diagonal first-passage generating functions)**:
for `n ≠ m` and `|s| < 1`, `F_{n,m}(s)` is the ratio of the spectral generating-function
integrals at `(n, m)` and `(m, m)`. -/
theorem karlinMcGregor_firstPassageGenFun_of_ne {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) {n m : ℕ} (hnm : n ≠ m) {s : ℝ} (hs : |s| < 1) :
    firstPassageGenFun T n m s =
      (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) /
      (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) := by
  rw [firstPassageGenFun_eq_div_of_ne hStoch hnm hs
      (transGenFun_self_ne_zero_of_abs_lt_one hStoch m hs),
    karlinMcGregor_transGenFun hStoch S n m hs, karlinMcGregor_transGenFun hStoch S m m hs]

/-- **Karlin–McGregor spectral representation (diagonal first-passage generating functions)**:
for `|s| < 1`, `F_{m,m}(s) = 1 - (T_{m,m}(s))⁻¹` expressed via the spectral measure matrix `S`. -/
theorem karlinMcGregor_firstPassageGenFun_self {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) (m : ℕ) {s : ℝ} (hs : |s| < 1) :
    firstPassageGenFun T m m s =
      1 - (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a))⁻¹ := by
  rw [firstPassageGenFun_self_eq_one_sub_inv hStoch m hs
      (transGenFun_self_ne_zero_of_abs_lt_one hStoch m hs),
    one_div, karlinMcGregor_transGenFun hStoch S m m hs]

/-- **Karlin–McGregor spectral representation theorem**: bundled four-part representation for
iterated transition probabilities, transition generating functions, and off-diagonal and diagonal
first-passage generating functions for a given spectral measure matrix `S`. -/
theorem karlinMcGregor_spectral_representation {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) :
    (∀ k n m : ℕ, Kernel.matrixPow T k n m =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) ∧
    (∀ (n m : ℕ) {s : ℝ}, |s| < 1 → transGenFun T n m s =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) ∧
    (∀ {n m : ℕ}, n ≠ m → ∀ {s : ℝ}, |s| < 1 → firstPassageGenFun T n m s =
      (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) /
      (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a))) ∧
    (∀ (m : ℕ) {s : ℝ}, |s| < 1 → firstPassageGenFun T m m s =
      1 - (∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a))⁻¹) :=
  ⟨fun k n m ↦ karlinMcGregor_matrixPow hStoch S k n m,
   fun n m {_s} hs ↦ karlinMcGregor_transGenFun hStoch S n m hs,
   fun {_n _m} hnm {_s} hs ↦ karlinMcGregor_firstPassageGenFun_of_ne hStoch S hnm hs,
   fun m {_s} hs ↦ karlinMcGregor_firstPassageGenFun_self hStoch S m hs⟩

/-- Existential form of the **Karlin–McGregor spectral representation theorem**: every stochastic
matrix `T` admitting a normalized PBF with `p, q > 0` admits a spectral measure matrix `S`
satisfying all four Karlin–McGregor spectral representation formulas. -/
theorem exists_karlinMcGregor_spectral_representation {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) :
    ∃ S : SpectralMeasureMatrix F,
      (∀ k n m : ℕ, Kernel.matrixPow T k n m =
        ∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) ∧
      (∀ (n m : ℕ) {s : ℝ}, |s| < 1 → transGenFun T n m s =
        ∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) ∧
      (∀ {n m : ℕ}, n ≠ m → ∀ {s : ℝ}, |s| < 1 → firstPassageGenFun T n m s =
        (∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b n).eval x * (1 - s * x)⁻¹ *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a)) /
        (∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a))) ∧
      (∀ (m : ℕ) {s : ℝ}, |s| < 1 → firstPassageGenFun T m m s =
        1 - (∑ a : Fin p, ∑ b : Fin q,
          ∫ x in Set.Icc (0 : ℝ) 1,
            (rightRecPoly q T (canonXi F) b m).eval x * (1 - s * x)⁻¹ *
              (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a))⁻¹) := by
  obtain ⟨S⟩ := exists_spectralMeasureMatrix F hp hq hStoch
  exact ⟨S, karlinMcGregor_spectral_representation hStoch S⟩

end KarlinMcGregor

/-! ### 2. Irreducibility and Aperiodicity -/

section IrreducibilityAndAperiodicity

/-- Entrywise dominance of truncated matrix powers by the full countable Markov transition powers:
`((T^{[N]})^k)_{i,j} ≤ (T^k)_{i,j}` for all `N, k` and `i, j ≤ N`. -/
theorem truncMat_pow_le_matrixPow {T : ℕ → ℕ → ℝ} (hStoch : Kernel.IsStochasticMatrix T)
    (N : ℕ) : ∀ (k : ℕ) (i j : Fin (N + 1)),
    ((truncMat N T) ^ k) i j ≤ Kernel.matrixPow T k i.1 j.1
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply, Kernel.matrixPow_zero_eq_ite]
    simp [Fin.ext_iff]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply, Kernel.matrixPow_succ_right hStoch]
    have hstep : ∑ r : Fin (N + 1), ((truncMat N T) ^ k) i r * truncMat N T r j ≤
        ∑ r : Fin (N + 1), Kernel.matrixPow T k i.1 r.1 * T r.1 j.1 :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (truncMat_pow_le_matrixPow hStoch N k i r)
          (hStoch.nonneg r.1 j.1)
    have hsum_eq : (∑ r : Fin (N + 1), Kernel.matrixPow T k i.1 r.1 * T r.1 j.1) =
        ∑ r ∈ Finset.range (N + 1), Kernel.matrixPow T k i.1 r * T r j.1 :=
      Fin.sum_univ_eq_sum_range (fun r ↦ Kernel.matrixPow T k i.1 r * T r j.1) (N + 1)
    have hsumm : Summable (fun r : ℕ ↦ Kernel.matrixPow T k i.1 r * T r j.1) := by
      simpa [Kernel.matrixPow_one hStoch] using Kernel.summable_matrixPow_mul hStoch k 1 i.1 j.1
    exact hstep.trans (hsum_eq ▸ hsumm.sum_le_tsum (Finset.range (N + 1)) fun r _ ↦
      mul_nonneg (Kernel.matrixPow_nonneg T k i.1 r) (hStoch.nonneg r j.1))

/-- Every pair of states `(i, j)` in a stochastic matrix admitting a normalized PBF with `p, q > 0`
has a strictly positive transition probability in finitely many steps. -/
theorem exists_matrixPow_pos_of_normPBF {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (i j : ℕ) :
    ∃ k : ℕ, 0 < Kernel.matrixPow T k i j := by
  let N : ℕ := max i j
  have hi : i < N + 1 := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < N + 1 := Nat.lt_succ_of_le (le_max_right i j)
  obtain ⟨k, _, hk⟩ := (F.truncMat N).exists_pow_entry_pos hp hq ⟨i, hi⟩ ⟨j, hj⟩
  exact ⟨k, lt_of_lt_of_le hk (truncMat_pow_le_matrixPow hStoch N k ⟨i, hi⟩ ⟨j, hj⟩)⟩

/-- **Irreducibility proposition**: a countable Markov chain whose transition matrix admits a
normalized PBF with `p, q > 0` is irreducible (all states communicate). -/
theorem isIrreducible_of_normPBF {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) :
    Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix T) :=
  (isIrreducible_transitionKernelOfMatrix_iff hStoch).mpr
    (exists_matrixPow_pos_of_normPBF F hp hq hStoch)

/-- **Aperiodicity**: a countable Markov chain whose transition matrix admits a normalized PBF is
aperiodic, because every diagonal entry `T i i` is strictly positive. -/
theorem isAperiodic_of_normPBF {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) :
    (Kernel.transitionKernelOfMatrix T).IsAperiodic :=
  isAperiodic_of_forall_pos_diag F.diag_pos

end IrreducibilityAndAperiodicity

/-! ### 3. Recurrence and Transience Criterion -/

section RecurrenceAndTransience

/-- Collapse of a double sum over `Fin p × Fin q` when all terms with `a ≠ 0` or `b ≠ 0` vanish. -/
private lemma sum_fin_zero_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (g : Fin p → Fin q → ℝ)
    (hleft : ∀ a : Fin p, a.1 ≠ 0 → ∀ b : Fin q, g a b = 0)
    (hright : ∀ b : Fin q, b.1 ≠ 0 → g ⟨0, hp⟩ b = 0) :
    ∑ a : Fin p, ∑ b : Fin q, g a b = g ⟨0, hp⟩ ⟨0, hq⟩ := by
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · rw [Finset.sum_eq_single ⟨0, hq⟩]
    · intro b _ hb; exact hright b fun h ↦ hb (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ hleft a (fun h ↦ ha (Fin.ext h)) b
  · intro h; exact absurd (Finset.mem_univ _) h

/-- State-0 collapse of the double spectral integral: since `B_0^{(b)} = δ_{b,0}` and
`A_0^{(a)} = δ_{a,0}`, only the `(0, 0)` measure `ψ_{0,0}` survives. -/
private lemma spectral_sum_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (S : SpectralMeasureMatrix F) (f : ℝ → ℝ) :
    ∑ a : Fin p, ∑ b : Fin q,
      ∫ x in Set.Icc (0 : ℝ) 1,
        (rightRecPoly q T (canonXi F) b 0).eval x * f x *
          (leftRecPoly p T (canonNu F) a 0).eval x ∂(S.meas b a) =
      ∫ x in Set.Icc (0 : ℝ) 1, f x ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) := by
  rw [sum_fin_zero_zero hp hq]
  · simp [rightRecPoly_zero (isLowerUnitriangular_canonXi F),
      leftRecPoly_zero (isLowerUnitriangular_canonNu F)]
  · intro a ha0 b; simp [leftRecPoly_zero (isLowerUnitriangular_canonNu F), ha0]
  · intro b hb0; simp [rightRecPoly_zero (isLowerUnitriangular_canonXi F), hb0]

/-- State-0 Karlin–McGregor representation for iterated return probabilities:
`(T^k)_{0,0} = ∫_{[0,1]} x^k dψ_{0,0}(x)`. -/
theorem karlinMcGregor_matrixPow_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F) (k : ℕ) :
    Kernel.matrixPow T k 0 0 =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) := by
  rw [karlinMcGregor_matrixPow hStoch S k 0 0, spectral_sum_zero_zero hp hq S]

/-- State-0 Karlin–McGregor representation for the transition generating function:
for `|s| < 1`, `T_{0,0}(s) = ∫_{[0,1]} (1 - s x)⁻¹ dψ_{0,0}(x)`. -/
theorem karlinMcGregor_transGenFun_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F)
    {s : ℝ} (hs : |s| < 1) :
    transGenFun T 0 0 s =
      ∫ x in Set.Icc (0 : ℝ) 1, (1 - s * x)⁻¹ ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) := by
  rw [karlinMcGregor_transGenFun hStoch S 0 0 hs, spectral_sum_zero_zero hp hq S]

/-- State-0 Karlin–McGregor representation for the first-passage generating function:
for `|s| < 1`, `F_{0,0}(s) = 1 - (∫_{[0,1]} (1 - s x)⁻¹ dψ_{0,0}(x))⁻¹`. -/
theorem karlinMcGregor_firstPassageGenFun_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F)
    {s : ℝ} (hs : |s| < 1) :
    firstPassageGenFun T 0 0 s =
      1 - (∫ x in Set.Icc (0 : ℝ) 1, (1 - s * x)⁻¹ ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩))⁻¹ := by
  rw [karlinMcGregor_firstPassageGenFun_self hStoch S 0 hs, spectral_sum_zero_zero hp hq S]

/-- State-0 recurrence criterion: state `0` is recurrent if and only if
`∫⁻_{[0,1]} (1 - x)⁻¹ dψ_{0,0}(x) = ⊤`. -/
theorem isRecurrent_zero_iff_lintegral_eq_top {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) :
    (Kernel.transitionKernelOfMatrix T).IsRecurrent 0 ↔
      ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) = ⊤ := by
  have := S.isFinite ⟨0, hq⟩ ⟨0, hp⟩
  rw [isRecurrent_iff_tendsto_transGenFun_atTop hStoch 0,
    ← tendsto_integral_inv_one_sub_atTop_iff_lintegral_eq_top]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
  have habs : |s| < 1 := by rw [abs_of_nonneg (le_of_lt hs.1)]; exact hs.2
  exact karlinMcGregor_transGenFun_zero_zero hp hq hStoch S habs

/-- **Recurrence criterion**: the countable Markov chain is recurrent (every state is recurrent)
if and only if `∫⁻_{[0,1]} (1 - x)⁻¹ dψ_{0,0}(x) = ⊤`. -/
theorem isRecurrent_iff_lintegral_eq_top {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) :
    (∀ m : ℕ, (Kernel.transitionKernelOfMatrix T).IsRecurrent m) ↔
      ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) = ⊤ := by
  constructor
  · intro hrec
    exact (isRecurrent_zero_iff_lintegral_eq_top hp hq hStoch S).mp (hrec 0)
  · intro htop m
    have hrec0 := (isRecurrent_zero_iff_lintegral_eq_top hp hq hStoch S).mpr htop
    have hcomm : (Kernel.transitionKernelOfMatrix T).Communicates 0 m :=
      (communicates_transitionKernelOfMatrix_iff hStoch 0 m).mpr
        ⟨exists_matrixPow_pos_of_normPBF F hp hq hStoch 0 m,
         exists_matrixPow_pos_of_normPBF F hp hq hStoch m 0⟩
    exact (class_properties_of_communicates hcomm).1.mp hrec0

/-- **Transience criterion**: the countable Markov chain is transient (every state is transient)
if and only if `∫⁻_{[0,1]} (1 - x)⁻¹ dψ_{0,0}(x) < ⊤`. -/
theorem isTransient_iff_lintegral_lt_top {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) :
    (∀ m : ℕ, (Kernel.transitionKernelOfMatrix T).IsTransient m) ↔
      ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) < ⊤ := by
  rw [lt_top_iff_ne_top]
  constructor
  · intro htr htop
    have hrec0 := (isRecurrent_zero_iff_lintegral_eq_top hp hq hStoch S).mpr htop
    exact (Kernel.isTransient_iff.mp (htr 0)) hrec0
  · intro hne m
    have htr0 : (Kernel.transitionKernelOfMatrix T).IsTransient 0 :=
      Kernel.isTransient_iff.mpr fun hrec0 ↦
        hne ((isRecurrent_zero_iff_lintegral_eq_top hp hq hStoch S).mp hrec0)
    have hcomm : (Kernel.transitionKernelOfMatrix T).Communicates 0 m :=
      (communicates_transitionKernelOfMatrix_iff hStoch 0 m).mpr
        ⟨exists_matrixPow_pos_of_normPBF F hp hq hStoch 0 m,
         exists_matrixPow_pos_of_normPBF F hp hq hStoch m 0⟩
    exact (class_properties_of_communicates hcomm).2.1.mp htr0

end RecurrenceAndTransience

/-! ### 4. Ergodic (Positive Recurrent) Markov Chains and Stationary Distribution -/

section ErgodicAndStationary

/-- Point mass `m_{b,a} = ψ_{b,a}({1})` of the `(b, a)` spectral measure at `x = 1`. -/
noncomputable def spectralMassAtOne {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F)
    (b : Fin q) (a : Fin p) : ℝ :=
  (S.meas b a {1}).toReal

/-- Unapplied definitional unfolding of `spectralMassAtOne`. -/
theorem spectralMassAtOne_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F) :
    spectralMassAtOne S = fun b a ↦ (S.meas b a {1}).toReal := by
  rfl

/-- Pointwise evaluation of `spectralMassAtOne`. -/
@[simp] theorem spectralMassAtOne_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F)
    (b : Fin q) (a : Fin p) :
    spectralMassAtOne S b a = (S.meas b a {1}).toReal := by
  rfl

/-- Every spectral point mass at `x = 1` is nonnegative. -/
theorem spectralMassAtOne_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F)
    (b : Fin q) (a : Fin p) :
    0 ≤ spectralMassAtOne S b a :=
  ENNReal.toReal_nonneg

/-- Spectral candidate stationary vector
`π_n = ∑_{a,b} B_n^{(b)}(1) m_{b,a} A_n^{(a)}(1)` built from the masses at `x = 1`. -/
noncomputable def spectralStationaryVec {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F) (n : ℕ) : ℝ :=
  ∑ a : Fin p, ∑ b : Fin q,
    (rightRecPoly q T (canonXi F) b n).eval 1 * spectralMassAtOne S b a *
      (leftRecPoly p T (canonNu F) a n).eval 1

/-- Unapplied definitional unfolding of `spectralStationaryVec`. -/
theorem spectralStationaryVec_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F) :
    spectralStationaryVec S = fun n ↦
      ∑ a : Fin p, ∑ b : Fin q,
        (rightRecPoly q T (canonXi F) b n).eval 1 * spectralMassAtOne S b a *
          (leftRecPoly p T (canonNu F) a n).eval 1 := by
  rfl

/-- Entrywise evaluation of `spectralStationaryVec`. -/
theorem spectralStationaryVec_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (S : SpectralMeasureMatrix F) (n : ℕ) :
    spectralStationaryVec S n =
      ∑ a : Fin p, ∑ b : Fin q,
        (rightRecPoly q T (canonXi F) b n).eval 1 * spectralMassAtOne S b a *
          (leftRecPoly p T (canonNu F) a n).eval 1 := by
  rfl

/-- At state `0`, `spectralStationaryVec S 0` reduces to the `(0, 0)` mass at `1`. -/
theorem spectralStationaryVec_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (S : SpectralMeasureMatrix F) :
    spectralStationaryVec S 0 = spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ := by
  rw [spectralStationaryVec_apply, sum_fin_zero_zero hp hq]
  · simp [rightRecPoly_zero (isLowerUnitriangular_canonXi F),
      leftRecPoly_zero (isLowerUnitriangular_canonNu F)]
  · intro a ha0 b; simp [leftRecPoly_zero (isLowerUnitriangular_canonNu F), ha0]
  · intro b hb0; simp [rightRecPoly_zero (isLowerUnitriangular_canonXi F), hb0]

/-- Finite-sum limit rule for sequences in `ℝ`. -/
private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Limit of iterated transition probabilities from the spectral representation:
for all `n, m : ℕ`,
`(T^k)_{n,m} → ∑_{a,b} B_n^{(b)}(1) m_{b,a} A_m^{(a)}(1)` as `k → ∞`. -/
theorem tendsto_matrixPow_eq_spectralMass {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) (n m : ℕ) :
    Tendsto (fun k : ℕ ↦ Kernel.matrixPow T k n m) atTop
      (𝓝 (∑ a : Fin p, ∑ b : Fin q,
        (rightRecPoly q T (canonXi F) b n).eval 1 * spectralMassAtOne S b a *
          (leftRecPoly p T (canonNu F) a m).eval 1)) := by
  have hfun : (fun k : ℕ ↦ Kernel.matrixPow T k n m) =
      fun k : ℕ ↦ ∑ a : Fin p, ∑ b : Fin q,
        ∫ x in Set.Icc (0 : ℝ) 1,
          (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
            (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a) :=
    funext fun k ↦ karlinMcGregor_matrixPow hStoch S k n m
  rw [hfun]
  refine tendsto_finset_sum_aux Finset.univ _ _ fun a _ ↦
    tendsto_finset_sum_aux Finset.univ _ _ fun b _ ↦ ?_
  have := S.isFinite b a
  let g : ℝ → ℝ := fun x ↦
    (rightRecPoly q T (canonXi F) b n).eval x * (leftRecPoly p T (canonNu F) a m).eval x
  have hg : Continuous g :=
    ((rightRecPoly q T (canonXi F) b n).continuous).mul
      ((leftRecPoly p T (canonNu F) a m).continuous)
  have hlim := tendsto_integral_mul_pow_eq_mass_at_one (ψ := S.meas b a) hg
  have harg : (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂(S.meas b a)) =
      fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        (rightRecPoly q T (canonXi F) b n).eval x * x ^ k *
          (leftRecPoly p T (canonNu F) a m).eval x ∂(S.meas b a) := by
    ext k
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g]
    ring
  have hval : g 1 * (S.meas b a {1}).toReal =
      (rightRecPoly q T (canonXi F) b n).eval 1 * spectralMassAtOne S b a *
        (leftRecPoly p T (canonNu F) a m).eval 1 := by
    simp only [g, spectralMassAtOne_apply]
    ring
  rwa [harg, hval] at hlim

/-- Diagonal specialization of `tendsto_matrixPow_eq_spectralMass`:
`(T^k)_{n,n} → spectralStationaryVec S n` as `k → ∞`. -/
theorem tendsto_matrixPow_self_eq_spectralStationaryVec {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hStoch : Kernel.IsStochasticMatrix T)
    (S : SpectralMeasureMatrix F) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ Kernel.matrixPow T k n n) atTop (𝓝 (spectralStationaryVec S n)) :=
  tendsto_matrixPow_eq_spectralMass hStoch S n n

/-- State-0 return probability limit: `(T^k)_{0,0} → m_{0,0}` as `k → ∞`. -/
theorem tendsto_matrixPow_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F) :
    Tendsto (fun k : ℕ ↦ Kernel.matrixPow T k 0 0) atTop
      (𝓝 (spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩)) := by
  have := S.isFinite ⟨0, hq⟩ ⟨0, hp⟩
  have hfun : (fun k : ℕ ↦ Kernel.matrixPow T k 0 0) =
      fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) :=
    funext fun k ↦ karlinMcGregor_matrixPow_zero_zero hp hq hStoch S k
  rw [hfun, spectralMassAtOne_apply]
  exact tendsto_integral_pow_eq_mass_at_one

/-- Even-power state-0 return probability limit: `(T^{2k})_{0,0} → m_{0,0}` as `k → ∞`. -/
theorem tendsto_matrixPow_two_mul_zero_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    {F : NormPosBidiagFactorization p q T} (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F) :
    Tendsto (fun k : ℕ ↦ Kernel.matrixPow T (2 * k) 0 0) atTop
      (𝓝 (spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩)) := by
  have := S.isFinite ⟨0, hq⟩ ⟨0, hp⟩
  have hfun : (fun k : ℕ ↦ Kernel.matrixPow T (2 * k) 0 0) =
      fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ (2 * k) ∂(S.meas ⟨0, hq⟩ ⟨0, hp⟩) :=
    funext fun k ↦ karlinMcGregor_matrixPow_zero_zero hp hq hStoch S (2 * k)
  rw [hfun, spectralMassAtOne_apply]
  exact tendsto_integral_pow_two_mul_eq_mass_at_one

/-- **Positive recurrence (ergodicity) criterion**: the countable Markov chain is positive
recurrent if and only if the `(0, 0)` spectral measure has a strictly positive mass at `1`. -/
theorem isPositiveRecurrent_iff_massAtOne_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) :
    (∀ m : ℕ, (Kernel.transitionKernelOfMatrix T).IsPositiveRecurrent m) ↔
      0 < spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ := by
  have := isIrreducible_of_normPBF F hp hq hStoch
  have hAp := isAperiodic_of_normPBF F
  constructor
  · intro hpr
    obtain ⟨π, ⟨hπ_nn, hπ_sum, hπ_one, hπ_stat⟩, _⟩ :=
      existsUnique_stationary_of_isPositiveRecurrent hStoch (hpr 0)
    have hπ0_pos : 0 < π 0 :=
      (unique_stationary_and_recurrent_of_isIrreducible hStoch hπ_nn hπ_sum hπ_one hπ_stat).2.1 0
    have hlim_erg :=
      tendsto_matrixPow_of_ergodic hStoch hAp hπ_nn hπ_sum hπ_one hπ_stat 0 0
    have hlim_spec := tendsto_matrixPow_zero_zero hp hq hStoch S
    have heq : π 0 = spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ :=
      tendsto_nhds_unique hlim_erg hlim_spec
    rwa [← heq]
  · intro hpos m
    have hpr0 : (Kernel.transitionKernelOfMatrix T).IsPositiveRecurrent 0 :=
      isPositiveRecurrent_of_tendsto_matrixPow_self_pos hpos
        (tendsto_matrixPow_zero_zero hp hq hStoch S)
    have hreach : (Kernel.transitionKernelOfMatrix T).Reaches 0 m :=
      (reaches_transitionKernelOfMatrix_iff hStoch 0 m).mpr
        (exists_matrixPow_pos_of_normPBF F hp hq hStoch 0 m)
    exact hpr0.of_reaches hreach

/-- **Spectral stationary distribution**: whenever `0 < m_{0,0}`, the spectral vector
`π_n = ∑_{a,b} B_n^{(b)}(1) m_{b,a} A_n^{(a)}(1)` is strictly positive, summable with total
mass `1`, satisfies `π T = π`, and induces the unique invariant probability measure of the
Markov chain. -/
theorem spectralStationaryVec_eq_unique_stationary {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) (hpos : 0 < spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩) :
    (∀ n : ℕ, 0 < spectralStationaryVec S n) ∧
    Summable (spectralStationaryVec S) ∧
    (∑' n : ℕ, spectralStationaryVec S n = 1) ∧
    (semiVecMul (spectralStationaryVec S) T = spectralStationaryVec S) ∧
    IsProbabilityMeasure (stationaryMeasureOfVec (spectralStationaryVec S)) ∧
    (Kernel.transitionKernelOfMatrix T).Invariant
      (stationaryMeasureOfVec (spectralStationaryVec S)) ∧
    (∀ π' : ℕ → ℝ, (∀ n, 0 ≤ π' n) → Summable π' → ∑' n, π' n = 1 →
      semiVecMul π' T = π' → π' = spectralStationaryVec S) ∧
    (∀ μ : Measure ℕ, IsProbabilityMeasure μ → (Kernel.transitionKernelOfMatrix T).Invariant μ →
      μ = stationaryMeasureOfVec (spectralStationaryVec S)) := by
  have := isIrreducible_of_normPBF F hp hq hStoch
  have hAp := isAperiodic_of_normPBF F
  have hpr := (isPositiveRecurrent_iff_massAtOne_pos F hp hq hStoch S).mpr hpos
  obtain ⟨π, ⟨hπ_nn, hπ_sum, hπ_one, hπ_stat⟩, hπ_uniq⟩ :=
    existsUnique_stationary_of_isPositiveRecurrent hStoch (hpr 0)
  have hπ_eq : π = spectralStationaryVec S := funext fun n ↦
    tendsto_nhds_unique
      (tendsto_matrixPow_of_ergodic hStoch hAp hπ_nn hπ_sum hπ_one hπ_stat n n)
      (tendsto_matrixPow_self_eq_spectralStationaryVec hStoch S n)
  subst hπ_eq
  have huniq_all := unique_stationary_and_recurrent_of_isIrreducible hStoch hπ_nn hπ_sum hπ_one
    hπ_stat
  have hprob : IsProbabilityMeasure (stationaryMeasureOfVec (spectralStationaryVec S)) :=
    isProbabilityMeasure_stationaryMeasureOfVec hπ_nn hπ_sum hπ_one
  have hinv : (Kernel.transitionKernelOfMatrix T).Invariant
      (stationaryMeasureOfVec (spectralStationaryVec S)) :=
    (invariant_stationaryMeasureOfVec_iff hStoch hπ_nn hπ_sum).mpr hπ_stat
  refine ⟨huniq_all.2.1, hπ_sum, hπ_one, funext hπ_stat, hprob, hinv, ?_, ?_⟩
  · intro π' h1 h2 h3 h4
    exact hπ_uniq π' ⟨h1, h2, h3, fun j ↦ congrFun h4 j⟩
  · intro μ hμ_prob hμ_inv
    exact hμ_inv.eq_of_isProbabilityMeasure hinv

/-- **Ergodic Markov chains theorem**: the chain is positive recurrent if and only if `m_{0,0} > 0`
(with all spectral masses `m_{b,a} ≥ 0`), in which case `spectralStationaryVec S` is the unique
stationary probability distribution. -/
theorem ergodic_markov_chain_spectral_criterion {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) [IsMarkovKernel (Kernel.transitionKernelOfMatrix T)]
    (S : SpectralMeasureMatrix F) :
    ((∀ m : ℕ, (Kernel.transitionKernelOfMatrix T).IsPositiveRecurrent m) ↔
      0 < spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ ∧
        ∀ (b : Fin q) (a : Fin p), 0 ≤ spectralMassAtOne S b a) ∧
    (0 < spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ →
      IsProbabilityMeasure (stationaryMeasureOfVec (spectralStationaryVec S)) ∧
        (Kernel.transitionKernelOfMatrix T).Invariant
          (stationaryMeasureOfVec (spectralStationaryVec S)) ∧
        semiVecMul (spectralStationaryVec S) T = spectralStationaryVec S ∧
        ∑' n : ℕ, spectralStationaryVec S n = 1) := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rw [isPositiveRecurrent_iff_massAtOne_pos F hp hq hStoch S]
    exact ⟨fun h ↦ ⟨h, fun b a ↦ spectralMassAtOne_nonneg S b a⟩, fun h ↦ h.1⟩
  · have hstat := spectralStationaryVec_eq_unique_stationary F hp hq hStoch S hpos
    exact ⟨hstat.2.2.2.2.1, hstat.2.2.2.2.2.1, hstat.2.2.2.1, hstat.2.2.1⟩

/-- The largest truncated eigenvalue `λ_0^{[N]}` is strictly increasing in `N` and strictly
bounded above by `1`. -/
theorem truncEig_zero_strictMono_and_lt_one {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) :
    StrictMono (fun N : ℕ ↦ truncEig F hp hq N 0) ∧
      ∀ N : ℕ, truncEig F hp hq N 0 < 1 := by
  refine ⟨strictMono_nat_of_lt_succ fun N ↦ ?_,
    fun N ↦ truncEig_lt_one_of_stochastic F hp hq hStoch N 0⟩
  have hint := (truncEig_strict_interlacing F hp hq N 0).2
  simpa using hint

/-- State-0 discrete spectral collapse for `((truncMat N T) ^ k) 0 0`. -/
private lemma truncMat_pow_zero_zero_eq_sum {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N k : ℕ) :
    ((truncMat N T) ^ k) 0 0 =
      ∑ j : Fin (N + 1),
        (christoffelRho q T (canonXi F) N (truncEig F hp hq N j) ⟨0, hq⟩ *
          christoffelMu p T (canonNu F) N (truncEig F hp hq N j) ⟨0, hp⟩) *
        (truncEig F hp hq N j) ^ k := by
  rw [discrete_spectral_representation F hp hq N k 0 0, sum_fin_zero_zero hp hq]
  · simp only [Fin.val_zero, rightRecPoly_zero (isLowerUnitriangular_canonXi F),
      leftRecPoly_zero (isLowerUnitriangular_canonNu F), ↓reduceIte, Polynomial.eval_one,
      one_mul, mul_one]
    exact integral_discreteSpectralMeasure F hp hq N ⟨0, hq⟩ ⟨0, hp⟩ (fun x ↦ x ^ k)
  · intro a ha0 b; simp [leftRecPoly_zero (isLowerUnitriangular_canonNu F), ha0]
  · intro b hb0; simp [rightRecPoly_zero (isLowerUnitriangular_canonXi F), hb0]

/-- When `1` is a mass point of `ψ_{0,0}` (equivalently, the chain is positive recurrent), the
largest truncated eigenvalue `λ_0^{[N]}` converges strictly monotonically to `1` as `N → ∞`. -/
theorem tendsto_truncEig_zero_one_of_massAtOne_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (S : SpectralMeasureMatrix F)
    (hpos : 0 < spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩) :
    Tendsto (fun N : ℕ ↦ truncEig F hp hq N 0) atTop (𝓝 1) := by
  obtain ⟨hmono, hlt1⟩ := truncEig_zero_strictMono_and_lt_one F hp hq hStoch
  have hbdd : BddAbove (Set.range fun N : ℕ ↦ truncEig F hp hq N 0) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact (hlt1 N).le⟩
  set L : ℝ := ⨆ N : ℕ, truncEig F hp hq N 0
  have hlim_L : Tendsto (fun N : ℕ ↦ truncEig F hp hq N 0) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono.monotone hbdd
  have hL_le : L ≤ 1 := ciSup_le fun N ↦ (hlt1 N).le
  have hL_pos : 0 < L := lt_of_lt_of_le (truncEig_pos F hp hq 0 0) (le_ciSup hbdd 0)
  have hL_eq : L = 1 := by
    refine le_antisymm hL_le (le_of_not_gt fun hL_lt ↦ ?_)
    have hpow_le : ∀ k : ℕ, Kernel.matrixPow T k 0 0 ≤ L ^ k := fun k ↦ by
      let N : ℕ := k * q
      have heq_mat : Kernel.matrixPow T k 0 0 = ((truncMat N T) ^ k) 0 0 := by
        rw [← semiPow_eq_matrixPow hStoch k]
        exact (truncMat_semiPow_eq_pow F.isBanded k (i := (0 : Fin (N + 1)))
          (j := (0 : Fin (N + 1))) (by simp [N])).symm
      rw [heq_mat, truncMat_pow_zero_zero_eq_sum F hp hq N k]
      have hw_sum : ∑ j : Fin (N + 1),
          christoffelRho q T (canonXi F) N (truncEig F hp hq N j) ⟨0, hq⟩ *
            christoffelMu p T (canonNu F) N (truncEig F hp hq N j) ⟨0, hp⟩ = 1 := by
        simpa [pow_zero, Matrix.one_apply] using
          (truncMat_pow_zero_zero_eq_sum F hp hq N 0).symm
      calc ∑ j : Fin (N + 1),
            (christoffelRho q T (canonXi F) N (truncEig F hp hq N j) ⟨0, hq⟩ *
              christoffelMu p T (canonNu F) N (truncEig F hp hq N j) ⟨0, hp⟩) *
            (truncEig F hp hq N j) ^ k
          ≤ ∑ j : Fin (N + 1),
            (christoffelRho q T (canonXi F) N (truncEig F hp hq N j) ⟨0, hq⟩ *
              christoffelMu p T (canonNu F) N (truncEig F hp hq N j) ⟨0, hp⟩) * L ^ k := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
            · exact pow_le_pow_left₀ (truncEig_pos F hp hq N j).le
                (((truncEig_strictAnti F hp hq N).antitone (Fin.zero_le j)).trans
                  (le_ciSup hbdd N)) k
            · exact (mul_pos (christoffelRho_canonXi_pos F hp hq N j ⟨0, hq⟩)
                (christoffelMu_canonNu_pos F hp hq N j ⟨0, hp⟩)).le
        _ = (∑ j : Fin (N + 1),
            christoffelRho q T (canonXi F) N (truncEig F hp hq N j) ⟨0, hq⟩ *
              christoffelMu p T (canonNu F) N (truncEig F hp hq N j) ⟨0, hp⟩) * L ^ k :=
          (Finset.sum_mul _ _ _).symm
        _ = L ^ k := by rw [hw_sum, one_mul]
    have hlim0 : Tendsto (fun k : ℕ ↦ Kernel.matrixPow T k 0 0) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ Kernel.matrixPow_nonneg T k 0 0) hpow_le
        (tendsto_pow_atTop_nhds_zero_of_lt_one hL_pos.le hL_lt)
    have hm0 : spectralMassAtOne S ⟨0, hq⟩ ⟨0, hp⟩ = 0 :=
      tendsto_nhds_unique (tendsto_matrixPow_zero_zero hp hq hStoch S) hlim0
    linarith
  rwa [hL_eq] at hlim_L

end ErgodicAndStationary

end Papers.arxiv_2601_10890
