module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
import Mathlib.Data.ZMod.Basic
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Moment and Chebyshev Bound for Random Matrix Rank-Metric Codes

This module formalizes the second-moment and Chebyshev argument from Section 5 (Eq. (21)) of
Alfarano, Pratihar, and Vinçotte (`arXiv:2610.03460v1`).

Over a finite field `F` of cardinality `q = |F|`, let `U` be drawn uniformly at random from the
Grassmannian `grassmannian F m n K` of all `K`-dimensional subspaces of `F^{m × n}`, let
`B_r = rankBall F m n r` be the set of nonzero matrices in `F^{m × n}` of rank at most `r`, and
let `X = hitCount U r = |U ∩ B_r|`. Under standard Lean axioms we prove:

* `expectedHitCount_eq`: `𝔼[X] = |B_r| * (q^K - 1) / (q^{m * n} - 1)`.
* `prob_two_indep_le`: two `F`-linearly independent matrices lie in `U` with probability at most
  `((q^K - 1) / (q^{m * n} - 1))^2`.
* `varianceHitCount_le`: `Var(X) ≤ (q - 1) * 𝔼[X]`.
* `probZeroHit_le_chebyshev`: when `𝔼[X] > 0`,
  `Pr[X = 0] ≤ Var(X) / 𝔼[X]^2 ≤ (q - 1) / 𝔼[X]`.
* `card_rankBall_eq_sum_rankCount`: `|B_r| = ∑ k ∈ Finset.Icc 1 r, Matrix.rankCount q m n k`.
* `mirandaLevelI_expectedHitCount_gt` and `mirandaLevelI_probZeroHit_lt`: for the MIRANDA NIST
  Level I parameters `(q, m, n, K, r) = (2, 113, 113, 461, 107)`, `𝔼[X] > 2 ^ 426` and
  `Pr[X = 0] < 2 ^ (-426 : ℤ)`.
-/

namespace Papers.arxiv_2610_03460

public section

open scoped BigOperators

/-! ### Core definitions -/

/-- The Grassmannian of all `K`-dimensional `F`-subspaces of `F^{m × n}`. -/
@[nolint defsWithUnderscore]
noncomputable def grassmannian (F : Type*) [Field F] [Fintype F] (m n K : ℕ) :
    Finset (Submodule F (Matrix (Fin m) (Fin n) F)) :=
  let _ := Classical.decEq (Submodule F (Matrix (Fin m) (Fin n) F))
  Finset.univ.filter fun U : Submodule F (Matrix (Fin m) (Fin n) F) => Module.finrank F U = K

theorem grassmannian_def (F : Type*) [Field F] [Fintype F] (m n K : ℕ) :
    grassmannian F m n K =
      let _ := Classical.decEq (Submodule F (Matrix (Fin m) (Fin n) F))
      Finset.univ.filter fun U : Submodule F (Matrix (Fin m) (Fin n) F) =>
        Module.finrank F U = K := by
  rfl

@[simp]
theorem mem_grassmannian {F : Type*} [Field F] [Fintype F] {m n K : ℕ}
    {U : Submodule F (Matrix (Fin m) (Fin n) F)} :
    U ∈ grassmannian F m n K ↔ Module.finrank F U = K := by
  classical
  simp [grassmannian]

/-- The punctured rank ball `B_r = { M ∈ F^{m × n} | M ≠ 0 ∧ rk(M) ≤ r }`. -/
@[nolint defsWithUnderscore]
noncomputable def rankBall (F : Type*) [Field F] [Fintype F] (m n r : ℕ) :
    Finset (Matrix (Fin m) (Fin n) F) :=
  let _ := Classical.decEq (Matrix (Fin m) (Fin n) F)
  Finset.univ.filter fun M : Matrix (Fin m) (Fin n) F => M ≠ 0 ∧ M.rank ≤ r

theorem rankBall_def (F : Type*) [Field F] [Fintype F] (m n r : ℕ) :
    rankBall F m n r =
      let _ := Classical.decEq (Matrix (Fin m) (Fin n) F)
      Finset.univ.filter fun M : Matrix (Fin m) (Fin n) F => M ≠ 0 ∧ M.rank ≤ r := by
  rfl

@[simp]
theorem mem_rankBall {F : Type*} [Field F] [Fintype F] {m n r : ℕ}
    {M : Matrix (Fin m) (Fin n) F} :
    M ∈ rankBall F m n r ↔ M ≠ 0 ∧ M.rank ≤ r := by
  classical
  simp [rankBall]

/-- The hit count `X(U) = |U ∩ B_r|` of nonzero matrices of rank at most `r` in a code `U`. -/
@[nolint defsWithUnderscore]
noncomputable def hitCount {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (U : Submodule F (Matrix (Fin m) (Fin n) F)) (r : ℕ) : ℕ :=
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  ((rankBall F m n r).filter (· ∈ U)).card

theorem hitCount_def {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (U : Submodule F (Matrix (Fin m) (Fin n) F)) (r : ℕ) :
    hitCount U r =
      let _ : DecidablePred (· ∈ U) := Classical.decPred _
      ((rankBall F m n r).filter (· ∈ U)).card := by
  rfl

/-- The uniform expectation `𝔼[X]` of `hitCount U r` over `U ∈ grassmannian F m n K`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedHitCount (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) : ℝ :=
  (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) / ((grassmannian F m n K).card : ℝ)

theorem expectedHitCount_def (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) :
    expectedHitCount F m n K r =
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) / ((grassmannian F m n K).card : ℝ) := by
  rfl

/-- The uniform variance `Var(X) = 𝔼[(X - 𝔼[X])^2]` over `U ∈ grassmannian F m n K`. -/
@[nolint defsWithUnderscore]
noncomputable def varianceHitCount (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) : ℝ :=
  (∑ U ∈ grassmannian F m n K, ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2) /
    ((grassmannian F m n K).card : ℝ)

theorem varianceHitCount_def (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) :
    varianceHitCount F m n K r =
      (∑ U ∈ grassmannian F m n K, ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2) /
        ((grassmannian F m n K).card : ℝ) := by rfl

/-- The uniform probability `Pr[X = 0]` over `U ∈ grassmannian F m n K`. -/
@[nolint defsWithUnderscore]
noncomputable def probZeroHit (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) : ℝ :=
  let _ : DecidablePred (fun U : Submodule F (Matrix (Fin m) (Fin n) F) => hitCount U r = 0) :=
    Classical.decPred _
  (((grassmannian F m n K).filter fun U => hitCount U r = 0).card : ℝ) /
    ((grassmannian F m n K).card : ℝ)

theorem probZeroHit_def (F : Type*) [Field F] [Fintype F] (m n K r : ℕ) :
    probZeroHit F m n K r =
      let _ : DecidablePred
          (fun U : Submodule F (Matrix (Fin m) (Fin n) F) => hitCount U r = 0) :=
        Classical.decPred _
      (((grassmannian F m n K).filter fun U => hitCount U r = 0).card : ℝ) /
        ((grassmannian F m n K).card : ℝ) := by
  rfl

/-! ### Grassmannian counting and Gaussian binomial identities -/

private lemma finrank_matrix_eq (F : Type*) [Field F] (m n : ℕ) :
    Module.finrank F (Matrix (Fin m) (Fin n) F) = m * n := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]

/-- The cardinality of the Grassmannian of `K`-dimensional subspaces of `F^{m × n}` is the
Gaussian `q`-binomial coefficient `[m * n choose K]_q`. -/
theorem card_grassmannian (F : Type*) [Field F] [Fintype F] (m n K : ℕ) :
    (grassmannian F m n K).card = qBinom (Fintype.card F) (m * n) K := by
  rw [grassmannian_def, Submodule.card_finrank_eq, finrank_matrix_eq]

private lemma card_grassmannian_pos {F : Type*} [Field F] [Fintype F] {m n K : ℕ}
    (hKmn : K ≤ m * n) :
    0 < (grassmannian F m n K).card := by
  rw [card_grassmannian]
  exact Nat.qBinom_pos (Fintype.card F) hKmn

private lemma card_grassmannian_filter_le {F : Type*} [Field F] [Fintype F] {m n K : ℕ}
    (W : Submodule F (Matrix (Fin m) (Fin n) F)) (hW : Module.finrank F W ≤ K)
    [DecidablePred fun U : Submodule F (Matrix (Fin m) (Fin n) F) => W ≤ U] :
    ((grassmannian F m n K).filter fun U => W ≤ U).card =
      qBinom (Fintype.card F) (m * n - Module.finrank F W) (K - Module.finrank F W) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hfilter :
      (grassmannian F m n K).filter (fun U => W ≤ U) =
        Finset.univ.filter (fun U : Submodule F (Matrix (Fin m) (Fin n) F) =>
          W ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F W + (K - Module.finrank F W)) := by
    ext U
    simp only [Finset.mem_filter, mem_grassmannian, Finset.mem_univ, true_and, le_top,
      Nat.add_sub_cancel' hW]
    exact and_comm
  rw [hfilter, Submodule.card_le_and_le_and_finrank_eq (a := ⊤) le_top (K - Module.finrank F W),
    finrank_top, finrank_matrix_eq]

private lemma qBinom_succ_mul_pow_sub_one_real (q : ℝ) {N k : ℕ} (hkN : k ≤ N) :
    qBinom q (N + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q N k * (q ^ (N + 1) - 1) := by
  rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
  have hexp : q ^ (k + 1) * q ^ (N - k) = q ^ (N + 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    q ^ (k + 1) * (qBinom q N k * (q ^ (N - k) - 1)) + qBinom q N k * (q ^ (k + 1) - 1)
      = qBinom q N k * (q ^ (k + 1) * q ^ (N - k) - 1) := by ring
    _ = qBinom q N k * (q ^ (N + 1) - 1) := by rw [hexp]

private lemma cast_qBinom_real (q N k : ℕ) :
    ((qBinom q N k : ℕ) : ℝ) = qBinom (q : ℝ) N k := by
  simpa using (RingHom.map_qBinom (Nat.castRingHom ℝ) q N k)

private lemma one_lt_card_real (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast (Fintype.one_lt_card (α := F))

private lemma pow_sub_one_pos {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 1 ≤ d) :
    0 < q ^ d - 1 := by
  have h1 : (1 : ℝ) < q ^ d := one_lt_pow₀ hq (by omega)
  linarith

private lemma qBinom_step_div_real {F : Type*} [Field F] [Fintype F] {N K : ℕ}
    (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    ((qBinom (Fintype.card F) (N - 1) (K - 1) : ℕ) : ℝ) /
        ((qBinom (Fintype.card F) N K : ℕ) : ℝ) =
      ((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ N - 1) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := one_lt_card_real F
  have hqN : 0 < (Fintype.card F : ℝ) ^ N - 1 := pow_sub_one_pos hq (by omega)
  have hden : (0 : ℝ) < ((qBinom (Fintype.card F) N K : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos (Fintype.card F) hKN
  rw [div_eq_div_iff hden.ne' hqN.ne', cast_qBinom_real, cast_qBinom_real]
  have hid := qBinom_succ_mul_pow_sub_one_real (Fintype.card F : ℝ) (N := N - 1) (k := K - 1)
    (by omega)
  have hN1 : N - 1 + 1 = N := by omega
  have hK1' : K - 1 + 1 = K := by omega
  rw [hN1, hK1'] at hid
  linarith

/-! ### Single-matrix and two-independent-matrix inclusion probabilities -/

private lemma prob_mem_eq {F : Type*} [Field F] [Fintype F] {m n K : ℕ}
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) {M : Matrix (Fin m) (Fin n) F} (hM : M ≠ 0)
    [DecidablePred fun U : Submodule F (Matrix (Fin m) (Fin n) F) => M ∈ U] :
    (((grassmannian F m n K).filter (M ∈ ·)).card : ℝ) / ((grassmannian F m n K).card : ℝ) =
      ((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hdim : Module.finrank F (Submodule.span F ({M} : Set (Matrix (Fin m) (Fin n) F))) = 1 :=
    finrank_span_singleton hM
  have hfilt :
      (grassmannian F m n K).filter (M ∈ ·) =
        (grassmannian F m n K).filter fun U => Submodule.span F {M} ≤ U := by
    ext U
    simp [Submodule.span_singleton_le_iff_mem]
  rw [hfilt, card_grassmannian_filter_le (Submodule.span F {M}) (by rw [hdim]; exact hK1),
    hdim, card_grassmannian]
  exact qBinom_step_div_real hK1 hKmn

/-- Expectation of `X = |U ∩ B_r|` for a uniformly random `K`-dimensional code `U ≤ F^{m × n}`:
`𝔼[X] = |B_r| * (q^K - 1) / (q^{m * n} - 1)`. -/
theorem expectedHitCount_eq (F : Type*) [Field F] [Fintype F] (m n K r : ℕ)
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) :
    expectedHitCount F m n K r =
      ((rankBall F m n r).card : ℝ) *
        (((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1)) := by
  classical
  rw [expectedHitCount_def]
  have hsum :
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) =
        ∑ M ∈ rankBall F m n r, (((grassmannian F m n K).filter (M ∈ ·)).card : ℝ) := by
    calc
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ))
        = ∑ U ∈ grassmannian F m n K, ∑ M ∈ rankBall F m n r, if M ∈ U then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [hitCount_def, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun M _ => ?_
            by_cases hMU : M ∈ U
            · simp [hMU]
            · simp [hMU]
      _ = ∑ M ∈ rankBall F m n r, ∑ U ∈ grassmannian F m n K, if M ∈ U then (1 : ℝ) else 0 :=
            Finset.sum_comm
      _ = ∑ M ∈ rankBall F m n r, (((grassmannian F m n K).filter (M ∈ ·)).card : ℝ) := by
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum, Finset.sum_div]
  have hconst :
      (∑ M ∈ rankBall F m n r,
        (((grassmannian F m n K).filter (M ∈ ·)).card : ℝ) / ((grassmannian F m n K).card : ℝ)) =
        ∑ _M ∈ rankBall F m n r,
          (((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1)) := by
    refine Finset.sum_congr rfl fun M hM => ?_
    exact prob_mem_eq hK1 hKmn (mem_rankBall.mp hM).1
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- Two `F`-linearly independent matrices lie in a uniformly random `K`-dimensional code
`U ≤ F^{m × n}` with probability at most `((q^K - 1) / (q^{m * n} - 1))^2`. -/
theorem prob_two_indep_le {F : Type*} [Field F] [Fintype F] {m n K : ℕ}
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) {M₁ M₂ : Matrix (Fin m) (Fin n) F}
    (hlin : LinearIndependent F ![M₁, M₂])
    [DecidablePred fun U : Submodule F (Matrix (Fin m) (Fin n) F) => M₁ ∈ U ∧ M₂ ∈ U] :
    (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
        ((grassmannian F m n K).card : ℝ) ≤
      (((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1)) ^ 2 := by
  classical
  rw [Finset.filter_congr_decidable]
  let W : Submodule F (Matrix (Fin m) (Fin n) F) := Submodule.span F (Set.range ![M₁, M₂])
  have hdimW : Module.finrank F W = 2 := by
    simpa [W] using finrank_span_eq_card hlin
  have hmemW : ∀ U : Submodule F (Matrix (Fin m) (Fin n) F), M₁ ∈ U ∧ M₂ ∈ U ↔ W ≤ U := by
    intro U
    rw [Submodule.span_le]
    constructor
    · rintro ⟨h1, h2⟩ _ ⟨i, rfl⟩
      fin_cases i
      · exact h1
      · exact h2
    · intro h
      exact ⟨h ⟨0, rfl⟩, h ⟨1, rfl⟩⟩
  have hfilt :
      (grassmannian F m n K).filter (fun U => M₁ ∈ U ∧ M₂ ∈ U) =
        (grassmannian F m n K).filter (fun U => W ≤ U) := by
    ext U
    simp [hmemW]
  rw [hfilt]
  by_cases hK2 : 2 ≤ K
  · rw [card_grassmannian_filter_le W (by rw [hdimW]; exact hK2), hdimW, card_grassmannian]
    have hq : (1 : ℝ) < (Fintype.card F : ℝ) := one_lt_card_real F
    have hpos1 : (0 : ℝ) < ((qBinom (Fintype.card F) (m * n - 1) (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.qBinom_pos (Fintype.card F) (by omega : K - 1 ≤ m * n - 1)
    have hstep1 := qBinom_step_div_real (F := F) hK1 hKmn
    have hstep2 := qBinom_step_div_real (F := F) (N := m * n - 1) (K := K - 1)
      (by omega) (by omega)
    have hsub1 : m * n - 1 - 1 = m * n - 2 := by omega
    have hsub2 : K - 1 - 1 = K - 2 := by omega
    rw [hsub1, hsub2] at hstep2
    have hprod :
        ((qBinom (Fintype.card F) (m * n - 2) (K - 2) : ℕ) : ℝ) /
            ((qBinom (Fintype.card F) (m * n) K : ℕ) : ℝ) =
          (((Fintype.card F : ℝ) ^ (K - 1) - 1) / ((Fintype.card F : ℝ) ^ (m * n - 1) - 1)) *
            (((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1)) := by
      rw [← hstep2, ← hstep1]
      field_simp [hpos1.ne']
    rw [hprod, sq]
    have hp_nonneg :
        0 ≤ ((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1) := by
      have hnum : 0 < (Fintype.card F : ℝ) ^ K - 1 := pow_sub_one_pos hq hK1
      have hden : 0 < (Fintype.card F : ℝ) ^ (m * n) - 1 := pow_sub_one_pos hq (by omega)
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hp_nonneg
    have hden1 : 0 < (Fintype.card F : ℝ) ^ (m * n - 1) - 1 := pow_sub_one_pos hq (by omega)
    have hden2 : 0 < (Fintype.card F : ℝ) ^ (m * n) - 1 := pow_sub_one_pos hq (by omega)
    rw [div_le_div_iff₀ hden1 hden2]
    have hpowK : (Fintype.card F : ℝ) ^ K = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (K - 1) :=
      by
        conv_lhs => rw [← Nat.sub_add_cancel hK1]
        rw [pow_succ']
    have hpowN :
        (Fintype.card F : ℝ) ^ (m * n) =
          (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (m * n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m * n)]
      rw [pow_succ']
    have hmono :
        (Fintype.card F : ℝ) ^ (K - 1) ≤ (Fintype.card F : ℝ) ^ (m * n - 1) :=
      pow_le_pow_right₀ hq.le (by omega)
    rw [hpowK, hpowN]
    nlinarith
  · have hKeq : K = 1 := by omega
    have hempty : (grassmannian F m n K).filter (fun U => W ≤ U) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U hU hWU
      have hle : Module.finrank F W ≤ Module.finrank F U := Submodule.finrank_mono hWU
      rw [hdimW, mem_grassmannian.mp hU, hKeq] at hle
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact sq_nonneg _

/-! ### Scalar invariance of `rankBall` and variance bound -/

private lemma rank_smul_eq {F : Type*} [Field F] {m n : ℕ} {c : F} (hc : c ≠ 0)
    (M : Matrix (Fin m) (Fin n) F) :
    (c • M).rank = M.rank := by
  have hr : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨c • u, by simpa [Matrix.mulVec_smul] using hu⟩
    · rintro ⟨u, hu⟩
      refine ⟨c⁻¹ • u, ?_⟩
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact hu
  change Module.finrank F (LinearMap.range (c • M).mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hr]

private lemma card_rankBall_filter_mem_span_singleton {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} {M₁ : Matrix (Fin m) (Fin n) F} (hM₁ : M₁ ∈ rankBall F m n r)
    [DecidablePred fun M₂ : Matrix (Fin m) (Fin n) F => M₂ ∈ Submodule.span F ({M₁} : Set _)] :
    ((rankBall F m n r).filter fun M₂ => M₂ ∈ Submodule.span F ({M₁} : Set _)).card =
      Fintype.card F - 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hM₁_ne : M₁ ≠ 0 := (mem_rankBall.mp hM₁).1
  have hM₁_rk : M₁.rank ≤ r := (mem_rankBall.mp hM₁).2
  have heq :
      (rankBall F m n r).filter (fun M₂ => M₂ ∈ Submodule.span F ({M₁} : Set _)) =
        (Finset.univ.erase (0 : F)).image (· • M₁) := by
    ext M₂
    simp only [Finset.mem_filter, mem_rankBall, Submodule.mem_span_singleton,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hM₂_ne, _⟩, ⟨c, rfl⟩⟩
      refine ⟨c, ?_, rfl⟩
      intro hc
      exact hM₂_ne (by simp [hc])
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨smul_ne_zero hc hM₁_ne, ?_⟩, ⟨c, rfl⟩⟩
      rw [rank_smul_eq hc M₁]
      exact hM₁_rk
  rw [heq, Finset.card_image_of_injective _ (smul_left_injective F hM₁_ne),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

private lemma linearIndependent_pair_of_notMem_span {F : Type*} [Field F] {m n : ℕ}
    {M₁ M₂ : Matrix (Fin m) (Fin n) F} (hM₁ : M₁ ≠ 0)
    (hM₂ : M₂ ∉ Submodule.span F ({M₁} : Set (Matrix (Fin m) (Fin n) F))) :
    LinearIndependent F ![M₁, M₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hM₂_eq : M₂ = (-(c 1)⁻¹ * c 0) • M₁ := by
      have h1' : c 1 • M₂ = -(c 0 • M₁) := eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg ((c 1)⁻¹ • ·) h1'
      simpa [smul_smul, inv_mul_cancel₀ h1, neg_mul] using h2
    exact hM₂ (Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, hM₂_eq.symm⟩)
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hM₁
  fin_cases i
  · exact hc0
  · exact hc1

private lemma varianceHitCount_eq_second_moment_sub_sq {F : Type*} [Field F] [Fintype F]
    {m n K r : ℕ} (hKmn : K ≤ m * n) :
    varianceHitCount F m n K r =
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2) / ((grassmannian F m n K).card : ℝ) -
        (expectedHitCount F m n K r) ^ 2 := by
  have hGpos : (0 : ℝ) < ((grassmannian F m n K).card : ℝ) := by
    exact_mod_cast card_grassmannian_pos (F := F) hKmn
  set μ : ℝ := expectedHitCount F m n K r
  have hsum_X :
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) =
        ((grassmannian F m n K).card : ℝ) * μ := by
    have hμ : μ = (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) /
        ((grassmannian F m n K).card : ℝ) := expectedHitCount_def F m n K r
    rw [hμ, mul_div_cancel₀ _ hGpos.ne']
  rw [varianceHitCount_def]
  have hexpand :
      (∑ U ∈ grassmannian F m n K, ((hitCount U r : ℝ) - μ) ^ 2) =
        (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2) -
          2 * μ * (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ)) +
          ((grassmannian F m n K).card : ℝ) * μ ^ 2 := by
    have h1 :
        (∑ U ∈ grassmannian F m n K, ((hitCount U r : ℝ) - μ) ^ 2) =
          ∑ U ∈ grassmannian F m n K,
            ((hitCount U r : ℝ) ^ 2 - 2 * μ * (hitCount U r : ℝ) + μ ^ 2) := by
      refine Finset.sum_congr rfl fun U _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  rw [hexpand, hsum_X]
  field_simp [hGpos.ne']
  ring

/-- Second-moment variance bound: `Var(X) ≤ (q - 1) * 𝔼[X]`. -/
theorem varianceHitCount_le (F : Type*) [Field F] [Fintype F] (m n K r : ℕ)
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) :
    varianceHitCount F m n K r ≤
      ((Fintype.card F : ℝ) - 1) * expectedHitCount F m n K r := by
  classical
  let p : ℝ := ((Fintype.card F : ℝ) ^ K - 1) / ((Fintype.card F : ℝ) ^ (m * n) - 1)
  have hμ : expectedHitCount F m n K r = ((rankBall F m n r).card : ℝ) * p :=
    expectedHitCount_eq F m n K r hK1 hKmn
  have hsecond :
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2) / ((grassmannian F m n K).card : ℝ) =
        ∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
          (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
            ((grassmannian F m n K).card : ℝ) := by
    have hsum_sq :
        (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2) =
          ∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
            (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) := by
      calc
        (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2)
          = ∑ U ∈ grassmannian F m n K,
              ∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
                if M₁ ∈ U ∧ M₂ ∈ U then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            have hX : (hitCount U r : ℝ) =
                ∑ M ∈ rankBall F m n r, if M ∈ U then (1 : ℝ) else 0 := by
              rw [hitCount_def, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun M _ => ?_
              by_cases hMU : M ∈ U
              · simp [hMU]
              · simp [hMU]
            rw [hX, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun M₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun M₂ _ => ?_
            by_cases h1 : M₁ ∈ U <;> by_cases h2 : M₂ ∈ U <;> simp [h1, h2]
        _ = ∑ M₁ ∈ rankBall F m n r, ∑ U ∈ grassmannian F m n K,
              ∑ M₂ ∈ rankBall F m n r, if M₁ ∈ U ∧ M₂ ∈ U then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
              ∑ U ∈ grassmannian F m n K, if M₁ ∈ U ∧ M₂ ∈ U then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun M₁ _ => Finset.sum_comm
        _ = ∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
              (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) := by
            refine Finset.sum_congr rfl fun M₁ _ => Finset.sum_congr rfl fun M₂ _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hsum_sq, Finset.sum_div]
    refine Finset.sum_congr rfl fun M₁ _ => Finset.sum_div _ _ _
  have hinner :
      ∀ M₁ ∈ rankBall F m n r,
        (∑ M₂ ∈ rankBall F m n r,
          (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
            ((grassmannian F m n K).card : ℝ)) ≤
          ((Fintype.card F : ℝ) - 1) * p + ((rankBall F m n r).card : ℝ) * p ^ 2 := by
    intro M₁ hM₁
    have hM₁_ne : M₁ ≠ 0 := (mem_rankBall.mp hM₁).1
    rw [← Finset.sum_filter_add_sum_filter_not (rankBall F m n r)
      (fun M₂ => M₂ ∈ Submodule.span F ({M₁} : Set _))]
    have hdep :
        (∑ M₂ ∈ (rankBall F m n r).filter (fun M₂ => M₂ ∈ Submodule.span F ({M₁} : Set _)),
          (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
            ((grassmannian F m n K).card : ℝ)) =
          ((Fintype.card F : ℝ) - 1) * p := by
      have hterm :
          ∀ M₂ ∈ (rankBall F m n r).filter (fun M₂ => M₂ ∈ Submodule.span F ({M₁} : Set _)),
            (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
              ((grassmannian F m n K).card : ℝ) = p := by
        intro M₂ hM₂
        have hspan : M₂ ∈ Submodule.span F ({M₁} : Set _) := (Finset.mem_filter.mp hM₂).2
        have hfilt_eq :
            (grassmannian F m n K).filter (fun U => M₁ ∈ U ∧ M₂ ∈ U) =
              (grassmannian F m n K).filter (M₁ ∈ ·) := by
          ext U
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hU, h1, _⟩; exact ⟨hU, h1⟩
          · rintro ⟨hU, h1⟩
            refine ⟨hU, h1, ?_⟩
            exact (Submodule.span_singleton_le_iff_mem M₁ U).mpr h1 hspan
        rw [hfilt_eq]
        exact prob_mem_eq hK1 hKmn hM₁_ne
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_rankBall_filter_mem_span_singleton hM₁]
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have hindep :
        (∑ M₂ ∈ (rankBall F m n r).filter (fun M₂ => M₂ ∉ Submodule.span F ({M₁} : Set _)),
          (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
            ((grassmannian F m n K).card : ℝ)) ≤
          ((rankBall F m n r).card : ℝ) * p ^ 2 := by
      calc
        (∑ M₂ ∈ (rankBall F m n r).filter (fun M₂ => M₂ ∉ Submodule.span F ({M₁} : Set _)),
          (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
            ((grassmannian F m n K).card : ℝ))
          ≤ ∑ _M₂ ∈ (rankBall F m n r).filter (fun M₂ => M₂ ∉ Submodule.span F ({M₁} : Set _)),
              p ^ 2 := by
            refine Finset.sum_le_sum fun M₂ hM₂ => ?_
            have hnot : M₂ ∉ Submodule.span F ({M₁} : Set _) := (Finset.mem_filter.mp hM₂).2
            exact prob_two_indep_le hK1 hKmn (linearIndependent_pair_of_notMem_span hM₁_ne hnot)
        _ = (((rankBall F m n r).filter
              (fun M₂ => M₂ ∉ Submodule.span F ({M₁} : Set _))).card : ℝ) * p ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((rankBall F m n r).card : ℝ) * p ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
            exact_mod_cast Finset.card_filter_le _ _
    linarith
  have htotal :
      (∑ U ∈ grassmannian F m n K, (hitCount U r : ℝ) ^ 2) / ((grassmannian F m n K).card : ℝ) ≤
        ((Fintype.card F : ℝ) - 1) * expectedHitCount F m n K r +
          (expectedHitCount F m n K r) ^ 2 := by
    rw [hsecond]
    calc
      (∑ M₁ ∈ rankBall F m n r, ∑ M₂ ∈ rankBall F m n r,
        (((grassmannian F m n K).filter fun U => M₁ ∈ U ∧ M₂ ∈ U).card : ℝ) /
          ((grassmannian F m n K).card : ℝ))
        ≤ ∑ _M₁ ∈ rankBall F m n r,
            (((Fintype.card F : ℝ) - 1) * p + ((rankBall F m n r).card : ℝ) * p ^ 2) :=
          Finset.sum_le_sum hinner
      _ = ((rankBall F m n r).card : ℝ) *
            (((Fintype.card F : ℝ) - 1) * p + ((rankBall F m n r).card : ℝ) * p ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card F : ℝ) - 1) * expectedHitCount F m n K r +
            (expectedHitCount F m n K r) ^ 2 := by
          rw [hμ]
          ring
  rw [varianceHitCount_eq_second_moment_sub_sq hKmn]
  linarith

/-! ### Chebyshev bound (Eq. (21)) -/

/-- **Eq. (21)**: Chebyshev's inequality for the probability that a uniformly
random `K`-dimensional matrix code `U ≤ F^{m × n}` contains no nonzero matrix of rank at most `r`,
combined with the variance bound `Var(X) ≤ (q - 1) * 𝔼[X]`:
`Pr[X = 0] ≤ Var(X) / 𝔼[X]^2 ≤ (q - 1) / 𝔼[X]`. -/
theorem probZeroHit_le_chebyshev (F : Type*) [Field F] [Fintype F] (m n K r : ℕ)
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) (hμ : 0 < expectedHitCount F m n K r) :
    probZeroHit F m n K r ≤
        varianceHitCount F m n K r / (expectedHitCount F m n K r) ^ 2 ∧
      varianceHitCount F m n K r / (expectedHitCount F m n K r) ^ 2 ≤
        ((Fintype.card F : ℝ) - 1) / expectedHitCount F m n K r := by
  classical
  have hGpos : (0 : ℝ) < ((grassmannian F m n K).card : ℝ) := by
    exact_mod_cast card_grassmannian_pos (F := F) hKmn
  have hμ2 : 0 < (expectedHitCount F m n K r) ^ 2 := sq_pos_of_pos hμ
  constructor
  · rw [le_div_iff₀ hμ2, probZeroHit_def, varianceHitCount_def, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hGpos]
    set S := (grassmannian F m n K).filter
      (fun U : Submodule F (Matrix (Fin m) (Fin n) F) => hitCount U r = 0)
    have hS : (S.card : ℝ) * (expectedHitCount F m n K r) ^ 2 =
        ∑ _U ∈ S, (expectedHitCount F m n K r) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hS2 : ∑ _U ∈ S, (expectedHitCount F m n K r) ^ 2 =
        ∑ U ∈ S, ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2 := by
      refine Finset.sum_congr rfl fun U hU => ?_
      have h0 : hitCount U r = 0 := (Finset.mem_filter.mp hU).2
      rw [h0, Nat.cast_zero, zero_sub, neg_sq]
    have hS3 : ∑ U ∈ S, ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2 ≤
        ∑ U ∈ grassmannian F m n K,
          ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro U _ _
      exact sq_nonneg _
    have hS4 : (S.card : ℝ) * (expectedHitCount F m n K r) ^ 2 ≤
        ∑ U ∈ grassmannian F m n K,
          ((hitCount U r : ℝ) - expectedHitCount F m n K r) ^ 2 :=
      (hS.trans hS2).trans_le hS3
    rwa [Finset.filter_congr_decidable]
  · have hvar := varianceHitCount_le F m n K r hK1 hKmn
    calc
      varianceHitCount F m n K r / (expectedHitCount F m n K r) ^ 2
        ≤ (((Fintype.card F : ℝ) - 1) * expectedHitCount F m n K r) /
            (expectedHitCount F m n K r) ^ 2 :=
          div_le_div_of_nonneg_right hvar hμ2.le
      _ = ((Fintype.card F : ℝ) - 1) / expectedHitCount F m n K r := by
          field_simp [hμ.ne']

/-- Direct upper bound `Pr[X = 0] ≤ (q - 1) / 𝔼[X]` from Eq. (21). -/
theorem probZeroHit_le (F : Type*) [Field F] [Fintype F] (m n K r : ℕ)
    (hK1 : 1 ≤ K) (hKmn : K ≤ m * n) (hμ : 0 < expectedHitCount F m n K r) :
    probZeroHit F m n K r ≤ ((Fintype.card F : ℝ) - 1) / expectedHitCount F m n K r :=
  (probZeroHit_le_chebyshev F m n K r hK1 hKmn hμ).1.trans
    (probZeroHit_le_chebyshev F m n K r hK1 hKmn hμ).2

/-! ### Rank-ball enumeration and NIST Level I numerical bounds -/

private lemma rank_pos_of_ne_zero {F : Type*} [Field F] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) F} (hM : M ≠ 0) :
    1 ≤ M.rank := by
  by_contra hlt
  have hr0 : M.rank = 0 := by omega
  have hrange : LinearMap.range M.mulVecLin = ⊥ :=
    (Submodule.finrank_eq_zero (R := F)).mp hr0
  apply hM
  ext i j
  have hv : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (Fin m → F)) := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ _
  rw [Submodule.mem_bot] at hv
  have hi := congrFun hv i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one] using hi

/-- The cardinality of the punctured rank ball `B_r` equals the sum of `Matrix.rankCount q m n k`
over `1 ≤ k ≤ r`. -/
theorem card_rankBall_eq_sum_rankCount (F : Type*) [Field F] [Fintype F] (m n r : ℕ) :
    (rankBall F m n r).card = ∑ k ∈ Finset.Icc 1 r, Matrix.rankCount (Fintype.card F) m n k := by
  classical
  have hpart :
      (rankBall F m n r).card =
        ∑ k ∈ Finset.Icc 1 r,
          ((rankBall F m n r).filter (fun M : Matrix (Fin m) (Fin n) F => M.rank = k)).card := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun M : Matrix (Fin m) (Fin n) F => M.rank) fun M hM => ?_
    rw [Finset.mem_coe, mem_rankBall] at hM
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨rank_pos_of_ne_zero hM.1, hM.2⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
  have hfilt :
      (rankBall F m n r).filter (fun M : Matrix (Fin m) (Fin n) F => M.rank = k) =
        Finset.univ.filter (fun M : Matrix (Fin m) (Fin n) F => M.rank = k) := by
    ext M
    simp only [Finset.mem_filter, mem_rankBall, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hrk
    refine ⟨?_, hrk ▸ hkr⟩
    intro h0
    rw [h0, Matrix.rank_zero] at hrk
    omega
  rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Matrix.natCard_fin_rank_eq]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs1 i hi)
    have hstep : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr ha1)
    have hexpand : 1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by
      have hmul : 0 ≤ f a * ∑ i ∈ s, f i := mul_nonneg ha0 (Finset.sum_nonneg hs0)
      linarith
    exact hexpand.trans hstep

private lemma sum_two_div_pow_lt :
    ∑ i ∈ Finset.range 107, (2 : ℚ) / (2 : ℚ) ^ (113 - i) < 1 / 32 := by
  have hgeom :
      ∑ i ∈ Finset.range 107, (2 : ℚ) / (2 : ℚ) ^ (113 - i) =
        ∑ i ∈ Finset.range 107, (2 : ℚ) ^ i / (2 : ℚ) ^ 112 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi107 : i < 107 := Finset.mem_range.mp hi
    have hpow1 : (2 : ℚ) ^ (113 - i) * (2 : ℚ) ^ i = (2 : ℚ) ^ 113 := by
      rw [← pow_add]
      congr 1
      omega
    have hpow2 : (2 : ℚ) ^ 113 = (2 : ℚ) * (2 : ℚ) ^ 112 := by
      rw [← pow_succ']
    field_simp
    nlinarith
  rw [hgeom, ← Finset.sum_div]
  have hsum : ∑ i ∈ Finset.range 107, (2 : ℚ) ^ i = (2 : ℚ) ^ 107 - 1 := by
    have h1 := geom_sum_mul (2 : ℚ) 107
    norm_num at h1
    linarith
  rw [hsum]
  have hdiv : ((2 : ℚ) ^ 107 - 1) / (2 : ℚ) ^ 112 < (2 : ℚ) ^ 107 / (2 : ℚ) ^ 112 := by
    refine div_lt_div_of_pos_right (by linarith) (by positivity)
  have hpow : (2 : ℚ) ^ 107 / (2 : ℚ) ^ 112 = 1 / 32 := by
    have h2 : (2 : ℚ) ^ 112 = (2 : ℚ) ^ 107 * 32 := by
      have h5 : (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
      rw [h5, ← pow_add]
    rw [h2]
    field_simp
  linarith

private lemma rankCount_mirandaLevelI_ge :
    (62 / 21 : ℚ) * (2 : ℚ) ^ 12733 ≤ (Matrix.rankCount 2 113 113 107 : ℚ) := by
  rw [Matrix.rankCount_rat_eq_prod_div (by omega) 113 113 107]
  simp only [Nat.cast_ofNat]
  let num : ℚ := ∏ i ∈ Finset.range 107, (1 - (1 : ℚ) / (2 : ℚ) ^ (113 - i)) ^ 2
  let den : ℚ := ∏ i ∈ Finset.range 107, (1 - (1 : ℚ) / (2 : ℚ) ^ (107 - i))
  have hterm :
      ∀ i ∈ Finset.range 107,
        (((2 : ℚ) ^ 113 - (2 : ℚ) ^ i) * ((2 : ℚ) ^ 113 - (2 : ℚ) ^ i) /
          ((2 : ℚ) ^ 107 - (2 : ℚ) ^ i)) =
          (2 : ℚ) ^ 119 *
            ((1 - (1 : ℚ) / (2 : ℚ) ^ (113 - i)) ^ 2 /
              (1 - (1 : ℚ) / (2 : ℚ) ^ (107 - i))) := by
    intro i hi
    have hi107 : i < 107 := Finset.mem_range.mp hi
    have hp1 : (2 : ℚ) ^ 113 - (2 : ℚ) ^ i =
        (2 : ℚ) ^ 113 * (1 - (1 : ℚ) / (2 : ℚ) ^ (113 - i)) := by
      have hp : (2 : ℚ) ^ (113 - i) * (2 : ℚ) ^ i = (2 : ℚ) ^ 113 := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_sub, mul_one, mul_one_div, sub_right_inj, eq_div_iff (by positivity), mul_comm, hp]
    have hp2 : (2 : ℚ) ^ 107 - (2 : ℚ) ^ i =
        (2 : ℚ) ^ 107 * (1 - (1 : ℚ) / (2 : ℚ) ^ (107 - i)) := by
      have hp : (2 : ℚ) ^ (107 - i) * (2 : ℚ) ^ i = (2 : ℚ) ^ 107 := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_sub, mul_one, mul_one_div, sub_right_inj, eq_div_iff (by positivity), mul_comm, hp]
    have hpow_rat : (2 : ℚ) ^ 113 * (2 : ℚ) ^ 113 / (2 : ℚ) ^ 107 = (2 : ℚ) ^ 119 := by
      have hp : (2 : ℚ) ^ 113 * (2 : ℚ) ^ 113 = (2 : ℚ) ^ 119 * (2 : ℚ) ^ 107 := by
        rw [← pow_add, ← pow_add]
      rw [hp, mul_div_cancel_right₀ _ (by positivity)]
    rw [hp1, hp2]
    set x : ℚ := 1 - 1 / (2 : ℚ) ^ (113 - i)
    set y : ℚ := 1 - 1 / (2 : ℚ) ^ (107 - i)
    have hring :
        ((2 : ℚ) ^ 113 * x) * ((2 : ℚ) ^ 113 * x) / ((2 : ℚ) ^ 107 * y) =
          ((2 : ℚ) ^ 113 * (2 : ℚ) ^ 113 / (2 : ℚ) ^ 107) * (x ^ 2 / y) := by
      rw [div_mul_div_comm, sq]
      ring
    rw [hring, hpow_rat]
  have hprod_eq :
      (∏ i ∈ Finset.range 107,
        (((2 : ℚ) ^ 113 - (2 : ℚ) ^ i) * ((2 : ℚ) ^ 113 - (2 : ℚ) ^ i) /
          ((2 : ℚ) ^ 107 - (2 : ℚ) ^ i))) =
        (2 : ℚ) ^ 12733 * (num / den) := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← pow_mul, Finset.prod_div_distrib]
  rw [hprod_eq]
  have hnum_ge : (31 / 32 : ℚ) ≤ num := by
    have hweier := one_sub_sum_le_prod_one_sub (Finset.range 107)
      (fun i => (2 : ℚ) / (2 : ℚ) ^ (113 - i))
      (fun i _ => by positivity)
      (fun i hi => by
        have hi107 : i < 107 := Finset.mem_range.mp hi
        rw [div_le_one (by positivity)]
        have h2 : (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        rw [h2]
        exact pow_le_pow_right₀ (by norm_num) (by omega))
    have hsq :
        ∏ i ∈ Finset.range 107, (1 - (2 : ℚ) / (2 : ℚ) ^ (113 - i)) ≤ num := by
      refine Finset.prod_le_prod₀
        (fun i hi => by
          have hi107 : i < 107 := Finset.mem_range.mp hi
          have hle : (2 : ℚ) / (2 : ℚ) ^ (113 - i) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h2 : (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
            rw [h2]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith)
        (fun i _ => by
          have hsq_nonneg : 0 ≤ (1 / (2 : ℚ) ^ (113 - i)) ^ 2 := sq_nonneg _
          have hid : (1 - (1 : ℚ) / (2 : ℚ) ^ (113 - i)) ^ 2 =
              1 - (2 : ℚ) / (2 : ℚ) ^ (113 - i) + (1 / (2 : ℚ) ^ (113 - i)) ^ 2 := by ring
          linarith)
    have hsum := sum_two_div_pow_lt
    linarith
  have hden_pos : 0 < den := by
    refine Finset.prod_pos fun i hi => ?_
    have hi107 : i < 107 := Finset.mem_range.mp hi
    have hlt : (1 : ℚ) / (2 : ℚ) ^ (107 - i) < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hden_le : den ≤ 21 / 64 := by
    let tail : Finset ℕ := {104, 105, 106}
    have hsub : tail ⊆ Finset.range 107 := by
      intro i hi
      simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp
    have hprod_sub :
        den ≤ ∏ i ∈ tail, (1 - (1 : ℚ) / (2 : ℚ) ^ (107 - i)) :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hsub
        (fun i hi => by
          have hi107 : i < 107 := Finset.mem_range.mp hi
          have hlt : (1 : ℚ) / (2 : ℚ) ^ (107 - i) < 1 := by
            rw [div_lt_one (by positivity)]
            exact one_lt_pow₀ (by norm_num) (by omega)
          linarith)
        (fun i _ _ => sub_le_self _ (by positivity))
    have htail :
        (∏ i ∈ tail, (1 - (1 : ℚ) / (2 : ℚ) ^ (107 - i))) = 21 / 64 := by
      norm_num [tail]
    linarith
  have hratio : (62 / 21 : ℚ) ≤ num / den := by
    rw [le_div_iff₀ hden_pos]
    have h1 : (62 / 21 : ℚ) * den ≤ (62 / 21 : ℚ) * (21 / 64) :=
      mul_le_mul_of_nonneg_left hden_le (by norm_num)
    have h2 : (62 / 21 : ℚ) * (21 / 64) = 31 / 32 := by norm_num
    linarith
  rw [mul_comm ((62 / 21 : ℚ)) ((2 : ℚ) ^ 12733)]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- MIRANDA NIST Level I expected hit count lower bound (`arXiv:2610.03460v1`, line 386):
for `(q, m, n, K, r) = (2, 113, 113, 461, 107)`, `𝔼[X] > 2 ^ 426`. -/
theorem mirandaLevelI_expectedHitCount_gt :
    ((2 ^ 426 : ℕ) : ℝ) < expectedHitCount (ZMod 2) 113 113 461 107 := by
  have h_pow : ((2 ^ 426 : ℕ) : ℝ) = (2 : ℝ) ^ 426 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [h_pow]
  have hball_nat :
      Matrix.rankCount 2 113 113 107 ≤ (rankBall (ZMod 2) 113 113 107).card := by
    rw [card_rankBall_eq_sum_rankCount, ZMod.card 2]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hball_real :
      (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 ≤ ((rankBall (ZMod 2) 113 113 107).card : ℝ) := by
    have h1q : ((62 / 21 * (2 : ℚ) ^ 12733 : ℚ) : ℝ) ≤
        ((Matrix.rankCount 2 113 113 107 : ℚ) : ℝ) :=
      Rat.cast_le.mpr rankCount_mirandaLevelI_ge
    have hcast : ((62 / 21 * (2 : ℚ) ^ 12733 : ℚ) : ℝ) = (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 := by
      push_cast
      rfl
    rw [hcast] at h1q
    have h2 : (Matrix.rankCount 2 113 113 107 : ℝ) ≤
        ((rankBall (ZMod 2) 113 113 107).card : ℝ) :=
      Nat.cast_le.mpr hball_nat
    rw [Rat.cast_natCast] at h1q
    exact h1q.trans h2
  rw [expectedHitCount_eq (ZMod 2) 113 113 461 107 (by omega) (by omega), ZMod.card 2]
  simp only [Nat.cast_ofNat]
  have hdim_eq : 113 * 113 = 12769 := by norm_num
  rw [hdim_eq]
  have h461_pos : 0 < (2 : ℝ) ^ 461 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have h12769_pos : 0 < (2 : ℝ) ^ 12769 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hp_gt : ((2 : ℝ) ^ 461 - 1) / (2 : ℝ) ^ 12769 <
      ((2 : ℝ) ^ 461 - 1) / ((2 : ℝ) ^ 12769 - 1) :=
    div_lt_div_of_pos_left h461_pos h12769_pos (sub_one_lt _)
  have hp_pos : 0 < ((2 : ℝ) ^ 461 - 1) / ((2 : ℝ) ^ 12769 - 1) :=
    div_pos h461_pos h12769_pos
  have hmul1 :
      (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 * (((2 : ℝ) ^ 461 - 1) / (2 : ℝ) ^ 12769) <
        ((rankBall (ZMod 2) 113 113 107).card : ℝ) *
          (((2 : ℝ) ^ 461 - 1) / ((2 : ℝ) ^ 12769 - 1)) := by
    calc
      (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 * (((2 : ℝ) ^ 461 - 1) / (2 : ℝ) ^ 12769)
        < (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 * (((2 : ℝ) ^ 461 - 1) / ((2 : ℝ) ^ 12769 - 1)) :=
          mul_lt_mul_of_pos_left hp_gt (by positivity)
      _ ≤ ((rankBall (ZMod 2) 113 113 107).card : ℝ) *
            (((2 : ℝ) ^ 461 - 1) / ((2 : ℝ) ^ 12769 - 1)) :=
          mul_le_mul_of_nonneg_right hball_real hp_pos.le
  have hpow426 : (2 : ℝ) ^ 12733 * (2 : ℝ) ^ 461 = (2 : ℝ) ^ 426 * (2 : ℝ) ^ 12768 := by
    rw [← pow_add, ← pow_add]
  have hpow36 : (2 : ℝ) ^ 12733 * (2 : ℝ) ^ 36 = (2 : ℝ) ^ 12769 := by
    rw [← pow_add]
  have hpow12769 : (2 : ℝ) ^ 12769 = 2 * (2 : ℝ) ^ 12768 := by
    rw [← pow_succ']
  have hrhs_rew :
      (31 / 21 : ℝ) * (2 : ℝ) ^ 426 - (62 / 21 : ℝ) / (2 : ℝ) ^ 36 =
        ((31 / 21 : ℝ) * (2 : ℝ) ^ 426 * (2 : ℝ) ^ 36 - (62 / 21 : ℝ)) / (2 : ℝ) ^ 36 := by
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]
  have hsimp :
      (62 / 21 : ℝ) * (2 : ℝ) ^ 12733 * (((2 : ℝ) ^ 461 - 1) / (2 : ℝ) ^ 12769) =
        (31 / 21 : ℝ) * (2 : ℝ) ^ 426 - (62 / 21 : ℝ) / (2 : ℝ) ^ 36 := by
    rw [hrhs_rew, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    have halg : ∀ a b c d e f : ℝ,
        a * b = d * e → a * c = f → f = 2 * e →
        (62 / 21 : ℝ) * a * (b - 1) * c =
          ((31 / 21 : ℝ) * d * c - (62 / 21 : ℝ)) * f := by
      intro a b c d e f h1 h2 h3
      rw [h3] at h2
      calc
        (62 / 21 : ℝ) * a * (b - 1) * c
          = (62 / 21 : ℝ) * (a * b) * c - (62 / 21 : ℝ) * (a * c) := by ring
        _ = (62 / 21 : ℝ) * (d * e) * c - (62 / 21 : ℝ) * (2 * e) := by rw [h1, h2]
        _ = ((31 / 21 : ℝ) * d * c - (62 / 21 : ℝ)) * (2 * e) := by ring
        _ = ((31 / 21 : ℝ) * d * c - (62 / 21 : ℝ)) * f := by rw [← h3]
    exact halg _ _ _ _ _ _ hpow426 hpow36 hpow12769
  have h426_ge : (2 : ℝ) ≤ (2 : ℝ) ^ 426 :=
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ 426 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h36_ge : (4 : ℝ) ≤ (2 : ℝ) ^ 36 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv_le : (62 / 21 : ℝ) / (2 : ℝ) ^ 36 ≤ (62 / 21 : ℝ) / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h36_ge
  have h_gt : (2 : ℝ) ^ 426 < (31 / 21 : ℝ) * (2 : ℝ) ^ 426 - (62 / 21 : ℝ) / (2 : ℝ) ^ 36 := by
    have h1 : (62 / 21 : ℝ) / (2 : ℝ) ^ 36 < (10 / 21 : ℝ) * (2 : ℝ) ^ 426 := by
      have h2 : (20 / 21 : ℝ) ≤ (10 / 21 : ℝ) * (2 : ℝ) ^ 426 :=
        calc
          (20 / 21 : ℝ) = (10 / 21 : ℝ) * 2 := by norm_num
          _ ≤ (10 / 21 : ℝ) * (2 : ℝ) ^ 426 :=
            mul_le_mul_of_nonneg_left h426_ge (by norm_num)
      exact hdiv_le.trans_lt ((by norm_num : (62 / 21 : ℝ) / 4 < 20 / 21).trans_le h2)
    have hsub_pos : 0 < (10 / 21 : ℝ) * (2 : ℝ) ^ 426 - (62 / 21 : ℝ) / (2 : ℝ) ^ 36 :=
      sub_pos.mpr h1
    have hid : ∀ x y : ℝ, x + ((10 / 21 : ℝ) * x - y) = (31 / 21 : ℝ) * x - y := by
      intro x y
      ring
    rw [← hid ((2 : ℝ) ^ 426) ((62 / 21 : ℝ) / (2 : ℝ) ^ 36)]
    exact lt_add_of_pos_right _ hsub_pos
  exact h_gt.trans (hsimp ▸ hmul1)

/-- MIRANDA NIST Level I zero-hit probability upper bound (`arXiv:2610.03460v1`, line 386):
for `(q, m, n, K, r) = (2, 113, 113, 461, 107)`, `Pr[X = 0] < 1 / 2 ^ 426`. -/
theorem mirandaLevelI_probZeroHit_lt :
    probZeroHit (ZMod 2) 113 113 461 107 < 1 / ((2 ^ 426 : ℕ) : ℝ) := by
  have hpow_pos : (0 : ℝ) < ((2 ^ 426 : ℕ) : ℝ) := by positivity
  have hμ : 0 < expectedHitCount (ZMod 2) 113 113 461 107 :=
    lt_trans hpow_pos mirandaLevelI_expectedHitCount_gt
  have hle := probZeroHit_le (ZMod 2) 113 113 461 107 (by omega) (by omega) hμ
  rw [ZMod.card 2] at hle
  have hsub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at hle
  have hinv : 1 / expectedHitCount (ZMod 2) 113 113 461 107 < 1 / ((2 ^ 426 : ℕ) : ℝ) :=
    one_div_lt_one_div_of_lt hpow_pos mirandaLevelI_expectedHitCount_gt
  exact hle.trans_lt hinv

end

end Papers.arxiv_2610_03460
