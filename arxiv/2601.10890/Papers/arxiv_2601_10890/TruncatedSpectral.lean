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

public import PaperLib.Analysis.TotalPositivity.BidiagonalOscillatory
public import PaperLib.Analysis.TotalPositivity.OscillatorySpectral
public import PaperLib.Analysis.TotalPositivity.OscillatorySignVariation
public import Papers.arxiv_2601_10890.BidiagonalFactorization
public import Papers.arxiv_2601_10890.RecursionPolynomials

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Oscillatory Spectral Theory of Leading Principal Truncations

Oscillatory spectral properties of leading principal truncations `T^{[N]}` for semi-infinite
matrices admitting a normalized positive bidiagonal factorization (PBF): strictly decreasing
positive simple eigenvalues `truncEig`, characteristic polynomial factorization, strict
interlacing between consecutive truncations, Perron spectral bound `< 1` for stochastic `T`, and
strict entrywise positivity of the dominant left and right determinantal eigenvectors in
*Spectral theory for Markov chains with transition matrix admitting a stochastic bidiagonal
factorization* (`arXiv:2601.10890`). All declarations are proved under standard Lean axioms.

## Main declarations

* `truncMat_lower_eq_finUnitLowerBidiagMat`, `truncMat_upper_eq_finUnitUpperBidiagMat`,
  `truncMat_eq_finPosBidiagProd`, `truncMat_isOscillatory`.
* `truncEig`, `truncEig_strictAnti`, `truncEig_injective`, `truncEig_pos`,
  `truncMat_charpoly_eq_prod_truncEig`, `charPolyN_succ_eq_prod_truncEig`,
  `charPolyN_eval_truncEig`.
* `charPolyN_mul_derivative_truncEig_pos`, `charPolyN_sign_truncEig`,
  `charPolyN_eval_truncEig_ne_zero`, `charPolyN_derivative_sign_truncEig`,
  `truncEig_strict_interlacing`.
* `truncEig_lt_one_of_stochastic`, `detRightEigvec_zero_pos`, `detLeftEigvec_zero_pos`.
-/

public section

namespace Papers.arxiv_2601_10890

open Matrix Polynomial ProbabilityTheory
open scoped BigOperators Polynomial

/-! ### Private algebraic and spectral helpers -/

private lemma eq_of_strictAnti_prod_X_sub_C {n : ℕ} {lam₁ lam₂ : Fin n → ℝ}
    (h1 : StrictAnti lam₁) (h2 : StrictAnti lam₂)
    (heq : (∏ k : Fin n, (Polynomial.X - Polynomial.C (lam₁ k))) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam₂ k))) : lam₁ = lam₂ := by
  have hsub : ∀ {a b : Fin n → ℝ},
      (∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))) =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (b k)) →
      ∀ i : Fin n, ∃ j : Fin n, a i = b j := fun {a b} hab i ↦ by
    have h0 := congrArg (Polynomial.eval (a i)) hab
    rw [Polynomial.eval_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at h0
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h0.symm
    exact ⟨j, sub_eq_zero.mp (by simpa using hj)⟩
  have hmem12 := hsub heq; have hmem21 := hsub heq.symm
  have hcard : ∀ (f : Fin n → ℝ), StrictAnti f → ∀ k : Fin n,
      (Finset.univ.filter (fun x : Fin n ↦ f k < f x)).card = k.1 := fun f hf k ↦ by
    have hset : Finset.univ.filter (fun x : Fin n ↦ f k < f x) =
        Finset.univ.image (fun r : Fin k.1 ↦ (⟨r.1, lt_trans r.2 k.2⟩ : Fin n)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hx ↦ ⟨⟨x.1, ?_⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ hf (Fin.mk_lt_mk.mpr r.2)⟩
      rcases lt_trichotomy x k with hlt | rfl | hgt
      · exact hlt
      · exact absurd hx (lt_irrefl _)
      · exact absurd hx (lt_asymm (hf hgt))
    rw [hset,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hbij : Finset.univ.image lam₁ = Finset.univ.image lam₂ := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨b, hb⟩ := hmem12 a; exact ⟨b, hb.symm.trans ha⟩,
      fun ⟨b, hb⟩ ↦ by obtain ⟨a, ha⟩ := hmem21 b; exact ⟨a, ha.symm.trans hb⟩⟩
  have hfilt : ∀ (f : Fin n → ℝ) (hf : StrictAnti f) (c : ℝ),
      (Finset.univ.filter (fun x : Fin n ↦ c < f x)).card =
        ((Finset.univ.image f).filter (fun r ↦ c < r)).card := fun f hf c ↦ by
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun x ↦ c < f x) hf.injective]
    congr 1; ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨⟨x, hxr⟩, hxr ▸ hx⟩, fun ⟨⟨x, hxr⟩, hr⟩ ↦ ⟨x, hxr.symm ▸ hr, hxr⟩⟩
  funext i; obtain ⟨j, hij⟩ := hmem12 i
  have hceq : (i : ℕ) = (j : ℕ) := by
    rw [← hcard lam₁ h1 i, hfilt lam₁ h1 (lam₁ i), hbij, hij,
      ← hfilt lam₂ h2 (lam₂ j), hcard lam₂ h2 j]
  rw [hij, Fin.ext hceq]

private lemma exists_smul_of_eigenvector_simple {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} {u w : Fin n → Fin n → ℝ}
    (hanti : StrictAnti lam) (hwA : ∀ k, w k ᵥ* A = lam k • w k)
    (hUW : (Matrix.of fun i k ↦ u k i) * (Matrix.of fun k j ↦ w k j) = 1)
    {k : Fin n} {v : Fin n → ℝ} (hAv : A *ᵥ v = lam k • v) :
    v = (w k ⬝ᵥ v) • u k := by
  have hv_exp : v = ∑ j : Fin n, (w j ⬝ᵥ v) • u j := by
    funext i
    have h := congrFun (congrArg (· *ᵥ v) hUW) i
    rw [Matrix.one_mulVec] at h
    rw [← h]; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  conv_lhs => rw [hv_exp]
  rw [Finset.sum_eq_single k]
  · intro j _ hjk
    have hdot : lam j * (w j ⬝ᵥ v) = lam k * (w j ⬝ᵥ v) := by
      calc lam j * (w j ⬝ᵥ v) = (w j ᵥ* A) ⬝ᵥ v := by rw [hwA j, smul_dotProduct, smul_eq_mul]
        _ = w j ⬝ᵥ (lam k • v) := by rw [← Matrix.dotProduct_mulVec, hAv]
        _ = lam k * (w j ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
    have hzero : w j ⬝ᵥ v = 0 :=
      (mul_eq_zero.mp (by linarith : (lam j - lam k) * (w j ⬝ᵥ v) = 0)).resolve_left
        (sub_ne_zero.mpr (hanti.injective.ne hjk))
    rw [hzero, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma submatrix_castSucc_truncMat (T : ℕ → ℕ → ℝ) (N : ℕ) :
    (truncMat (N + 1) T).submatrix Fin.castSucc Fin.castSucc = truncMat N T := by ext i j; rfl

/-! ### Oscillatory truncations, canonical eigenvalues, and Perron positivity -/

/-- The leading `(N + 1) × (N + 1)` truncation of a normalized positive lower bidiagonal
semi-infinite matrix is `Matrix.finUnitLowerBidiagMat`. -/
theorem truncMat_lower_eq_finUnitLowerBidiagMat {L : ℕ → ℕ →
    ℝ} (hL : IsNormPosLowerBidiag L) (N : ℕ) :
    truncMat N L = Matrix.finUnitLowerBidiagMat (fun j : Fin (N + 1) ↦ L (j.1 + 1) j.1) := by
  ext i j; rw [truncMat_apply, Matrix.finUnitLowerBidiagMat_apply]
  by_cases hij : i = j
  · subst hij; simp [hL.1 i.1]
  · simp only [hij, ↓reduceIte]
    by_cases hsub : i.1 = j.1 + 1
    · simp [hsub]
    · simp [hsub, hL.2.2 i.1 j.1 (fun h ↦ hij (Fin.ext h)) hsub]

/-- The leading `(N + 1) × (N + 1)` truncation of a normalized positive upper bidiagonal
semi-infinite matrix is `Matrix.finUnitUpperBidiagMat`. -/
theorem truncMat_upper_eq_finUnitUpperBidiagMat {U : ℕ → ℕ →
    ℝ} (hU : IsNormPosUpperBidiag U) (N : ℕ) :
    truncMat N U = Matrix.finUnitUpperBidiagMat (fun i : Fin (N + 1) ↦ U i.1 (i.1 + 1)) := by
  ext i j; rw [truncMat_apply, Matrix.finUnitUpperBidiagMat_apply]
  by_cases hij : i = j
  · subst hij; simp [hU.1 i.1]
  · simp only [hij, ↓reduceIte]
    by_cases hsup : j.1 = i.1 + 1
    · simp [hsup]
    · simp [hsup, hU.2.2 i.1 j.1 (fun h ↦ hij (Fin.ext h)) hsup]

/-- The leading `(N + 1) × (N + 1)` truncation of a matrix admitting a normalized PBF is a
`Matrix.finPosBidiagProd` matrix. -/
theorem truncMat_eq_finPosBidiagProd {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (N : ℕ) :
    truncMat N T =
      Matrix.finPosBidiagProd
        (fun r (j : Fin (N + 1)) ↦ F.L r (j.1 + 1) j.1)
        (fun i : Fin (N + 1) ↦ F.Δ i.1)
        (fun s (i : Fin (N + 1)) ↦ F.U s i.1 (i.1 + 1)) := by
  rw [(F.truncMat N).factor_eq, Matrix.finPosBidiagProd_def]
  have hL : (F.truncMat N).L = fun r : Fin p ↦
      Matrix.finUnitLowerBidiagMat (fun j : Fin (N + 1) ↦ F.L r (j.1 + 1) j.1) :=
    funext fun r ↦ by rw [F.truncMat_L]; exact truncMat_lower_eq_finUnitLowerBidiagMat (F.hL r) N
  have hΔ : (F.truncMat N).Δ = fun i : Fin (N + 1) ↦ F.Δ i.1 := funext (F.truncMat_Δ N)
  have hU : (F.truncMat N).U = fun s : Fin q ↦
      Matrix.finUnitUpperBidiagMat (fun i : Fin (N + 1) ↦ F.U s i.1 (i.1 + 1)) :=
    funext fun s ↦ by rw [F.truncMat_U]; exact truncMat_upper_eq_finUnitUpperBidiagMat (F.hU s) N
  rw [hL, hΔ, hU]

/-- Every leading principal truncation `T^{[N]}` of a matrix admitting a normalized PBF with
`p, q > 0` is oscillatory. -/
theorem truncMat_isOscillatory {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    (truncMat N T).IsOscillatory := by
  rw [truncMat_eq_finPosBidiagProd F N]
  exact Matrix.isOscillatory_finPosBidiagProd hp hq
    (fun r j _ ↦ (F.hL r).2.1 j.1) (fun i ↦ F.hΔ i.1) (fun s i _ ↦ (F.hU s).2.1 i.1)

/-- Canonical strictly decreasing positive eigenvalues of `truncMat N T`. -/
noncomputable def truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Fin (N + 1) → ℝ :=
  Classical.choose
    ((truncMat_isOscillatory F hp hq N).exists_strictAnti_pos_charpoly (Nat.succ_pos N))

theorem truncEig_strictAnti {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    StrictAnti (truncEig F hp hq N) :=
  (Classical.choose_spec
    ((truncMat_isOscillatory F hp hq N).exists_strictAnti_pos_charpoly (Nat.succ_pos N))).1

theorem truncEig_injective {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Function.Injective (truncEig F hp hq N) :=
  (truncEig_strictAnti F hp hq N).injective

theorem truncEig_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) : 0 < truncEig F hp hq N k :=
  (Classical.choose_spec
    ((truncMat_isOscillatory F hp hq N).exists_strictAnti_pos_charpoly (Nat.succ_pos N))).2.1 k

theorem truncMat_charpoly_eq_prod_truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    (truncMat N T).charpoly =
      ∏ k : Fin (N + 1), (Polynomial.X - Polynomial.C (truncEig F hp hq N k)) :=
  (Classical.choose_spec
    ((truncMat_isOscillatory F hp hq N).exists_strictAnti_pos_charpoly (Nat.succ_pos N))).2.2

theorem charPolyN_succ_eq_prod_truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    charPolyN T (N + 1) =
      ∏ k : Fin (N + 1), (Polynomial.X - Polynomial.C (truncEig F hp hq N k)) := by
  rw [charPolyN_succ]; exact truncMat_charpoly_eq_prod_truncEig F hp hq N

theorem charPolyN_eval_truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) : (charPolyN T (N + 1)).eval (truncEig F hp hq N k) = 0 := by
  rw [charPolyN_succ_eq_prod_truncEig F hp hq N, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Positivity of `P_N(λ_k) P_{N+1}'(λ_k)` at every eigenvalue `λ_k` of `T^{[N]}`. -/
theorem charPolyN_mul_derivative_truncEig_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) :
    0 < (charPolyN T N).eval (truncEig F hp hq N k) *
      (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k) := by
  cases N with
  | zero =>
    rw [charPolyN_zero, charPolyN_succ_eq_prod_truncEig F hp hq 0, Fin.prod_univ_one]
    simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
  | succ M =>
    have hsub := (truncMat_isOscillatory F hp hq (M + 1)).submatrix_charpoly_mul_derivative_pos
      (truncEig_strictAnti F hp hq (M + 1)) (truncMat_charpoly_eq_prod_truncEig F hp hq (M + 1)) k
    rw [submatrix_castSucc_truncMat, ← charPolyN_succ, ← charPolyN_succ] at hsub
    exact hsub.1

/-- Strict sign alternation `(-1)^k P_N(λ_k) > 0` at every eigenvalue `λ_k` of `T^{[N]}`. -/
theorem charPolyN_sign_truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ k.1 * (charPolyN T N).eval (truncEig F hp hq N k) := by
  cases N with
  | zero => simp [charPolyN_zero]
  | succ M =>
    have hsub := (truncMat_isOscillatory F hp hq (M + 1)).submatrix_charpoly_mul_derivative_pos
      (truncEig_strictAnti F hp hq (M + 1)) (truncMat_charpoly_eq_prod_truncEig F hp hq (M + 1)) k
    rw [submatrix_castSucc_truncMat, ← charPolyN_succ] at hsub
    exact hsub.2.1

theorem charPolyN_eval_truncEig_ne_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) : (charPolyN T N).eval (truncEig F hp hq N k) ≠ 0 := fun h0 ↦ by
  have hpos := charPolyN_sign_truncEig F hp hq N k
  rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Strict sign alternation `(-1)^k P_{N+1}'(λ_k) > 0` at every eigenvalue `λ_k` of `T^{[N]}`. -/
theorem charPolyN_derivative_sign_truncEig {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ k.1 * (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k) := by
  have h1 := charPolyN_sign_truncEig F hp hq N k
  have h2 := charPolyN_mul_derivative_truncEig_pos F hp hq N k
  have h3 := sq_pos_of_ne_zero (charPolyN_eval_truncEig_ne_zero F hp hq N k)
  have hprod : 0 < ((-1 : ℝ) ^ k.1 * (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k)) *
      ((charPolyN T N).eval (truncEig F hp hq N k)) ^ 2 := by
    have heq : ((-1 : ℝ) ^ k.1 * (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k)) *
        ((charPolyN T N).eval (truncEig F hp hq N k)) ^ 2 =
        ((-1 : ℝ) ^ k.1 * (charPolyN T N).eval (truncEig F hp hq N k)) *
          ((charPolyN T N).eval (truncEig F hp hq N k) *
            (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k)) := by ring
    rw [heq]; exact mul_pos h1 h2
  exact pos_of_mul_pos_left hprod h3.le

/-- Strict interlacing of eigenvalues between consecutive leading principal truncations
`T^{[N]}` and `T^{[N+1]}`. -/
theorem truncEig_strict_interlacing {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) :
    truncEig F hp hq (N + 1) k.succ < truncEig F hp hq N k ∧
      truncEig F hp hq N k < truncEig F hp hq (N + 1) k.castSucc :=
  (truncMat_isOscillatory F hp hq (N + 1)).strict_interlacing_castSucc
    (truncEig_strictAnti F hp hq (N + 1)) (truncMat_charpoly_eq_prod_truncEig F hp hq (N + 1))
    (truncEig_strictAnti F hp hq N)
    (by rw [submatrix_castSucc_truncMat]; exact truncMat_charpoly_eq_prod_truncEig F hp hq N) k

/-- Biorthogonal spectral decomposition of `truncMat N T` indexed by the canonical eigenvalues
`truncEig F hp hq N`, with strictly positive Perron right and left eigenvectors at index `0`. -/
private lemma exists_truncMat_spectral_decomposition {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ∃ (u w : Fin (N + 1) → Fin (N + 1) → ℝ),
      (∀ k, truncMat N T *ᵥ u k = truncEig F hp hq N k • u k) ∧
      (∀ k, w k ᵥ* truncMat N T = truncEig F hp hq N k • w k) ∧
      (∀ i, 0 < u 0 i) ∧ (∀ i, 0 < w 0 i) ∧
      (Matrix.of fun i k ↦ u k i) * (Matrix.of fun k j ↦ w k j) = 1 := by
  obtain ⟨lam, u, w, hanti, _, hcp, hAu, hwA, _, hu0_pos, hw0_pos, hUW, _, _⟩ :=
    (truncMat_isOscillatory F hp hq N).exists_spectral_decomposition (Nat.succ_pos N)
  have hlam_eq : lam = truncEig F hp hq N :=
    eq_of_strictAnti_prod_X_sub_C hanti (truncEig_strictAnti F hp hq N)
      (hcp.symm.trans (truncMat_charpoly_eq_prod_truncEig F hp hq N))
  subst hlam_eq
  exact ⟨u, w, hAu, hwA, hu0_pos, hw0_pos, hUW⟩

/-- Every eigenvalue of every leading principal truncation of a stochastic matrix admitting a
normalized PBF lies strictly inside `(0, 1)`. -/
theorem truncEig_lt_one_of_stochastic {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (hStoch : Kernel.IsStochasticMatrix T) (N : ℕ) (k : Fin (N + 1)) :
    truncEig F hp hq N k < 1 := by
  set A := truncMat N T
  obtain ⟨u, _, hAu, _, hu0_pos, _, _⟩ := exists_truncMat_spectral_decomposition F hp hq N
  suffices h0 : truncEig F hp hq N 0 < 1 from
    lt_of_le_of_lt ((truncEig_strictAnti F hp hq N).antitone (Fin.zero_le k)) h0
  set u₀ : Fin (N + 1) → ℝ := u 0
  have hStoch' := Kernel.isStochasticMatrix_iff.mp hStoch
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ hStoch'.1 i.1 j.1
  have hrow_le : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), A i j ≤ 1 := fun i ↦ by
    have hsum := hStoch'.2 i.1
    rw [show (∑ j : Fin (N + 1), A i j) = ∑ j ∈ Finset.range (N + 1), T i.1 j from
      Fin.sum_univ_eq_sum_range (fun j ↦ T i.1 j) (N + 1)]
    exact (hsum.1.sum_le_tsum (Finset.range (N + 1)) fun j _ ↦ hStoch'.1 i.1 j).trans_eq hsum.2
  have hlast_lt : ∑ j : Fin (N + 1), A (Fin.last N) j < 1 := by
    have hsum := hStoch'.2 N
    have hnotmem : N + q ∉ Finset.range (N + 1) := by simp; omega
    have hpos : 0 < T N (N + q) := F.extreme_superdiag_pos N
    have hle : (∑ j ∈ Finset.range (N + 1), T N j) + T N (N + q) ≤ 1 := by
      rw [add_comm, ← Finset.sum_insert hnotmem]
      exact (hsum.1.sum_le_tsum _ fun j _ ↦ hStoch'.1 N j).trans_eq hsum.2
    rw [show (∑ j : Fin (N + 1), A (Fin.last N) j) = ∑ j ∈ Finset.range (N + 1), T N j from
      Fin.sum_univ_eq_sum_range (fun j ↦ T N j) (N + 1)]
    linarith
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ u₀ Finset.univ_nonempty
  have hpow_props : ∀ m : ℕ, (∀ i j, 0 ≤ (A ^ m) i j) ∧ ∀ i, ∑ j, (A ^ m) i j ≤ 1 := fun m ↦ by
    induction m with
    | zero => exact ⟨fun i j ↦ by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
        fun i ↦ by simp [Matrix.one_apply]⟩
    | succ m ih =>
      refine ⟨fun i j ↦ by
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih.1 i r) (hAnn r j),
        fun i ↦ ?_⟩
      calc ∑ j, (A ^ (m + 1)) i j = ∑ r, (A ^ m) i r * ∑ j, A r j := by
            simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ r, (A ^ m) i r * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hrow_le r) (ih.1 i r)
        _ ≤ 1 := by simpa using ih.2 i
  obtain ⟨m, _, hm_pos⟩ := (F.truncMat N).exists_pow_entry_pos hp hq i₀ (Fin.last N)
  have hrow_strict : ∑ j : Fin (N + 1), (A ^ (m + 1)) i₀ j < 1 := by
    calc ∑ j, (A ^ (m + 1)) i₀ j = ∑ r, (A ^ m) i₀ r * ∑ j, A r j := by
          simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
      _ < ∑ r, (A ^ m) i₀ r * 1 :=
          Finset.sum_lt_sum
            (fun r _ ↦ mul_le_mul_of_nonneg_left (hrow_le r) ((hpow_props m).1 i₀ r))
            ⟨Fin.last N, Finset.mem_univ _, mul_lt_mul_of_pos_left hlast_lt hm_pos⟩
      _ ≤ 1 := by simpa using (hpow_props m).2 i₀
  have hpow_eig : ∀ r : ℕ, (A ^ r) *ᵥ u₀ = (truncEig F hp hq N 0) ^ r • u₀ := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAu 0, smul_smul, ← pow_succ]
  have heq_i₀ := congrFun (hpow_eig (m + 1)) i₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heq_i₀
  have hu₀_pos : 0 < u₀ i₀ := hu0_pos i₀
  have hpow_lt : (truncEig F hp hq N 0) ^ (m + 1) * u₀ i₀ < u₀ i₀ := by
    rw [← heq_i₀]
    calc ∑ j, (A ^ (m + 1)) i₀ j * u₀ j
        ≤ ∑ j, (A ^ (m + 1)) i₀ j * u₀ i₀ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) ((hpow_props (m + 1)).1 i₀ j)
      _ = (∑ j, (A ^ (m + 1)) i₀ j) * u₀ i₀ := (Finset.sum_mul _ _ _).symm
      _ < 1 * u₀ i₀ := mul_lt_mul_of_pos_right hrow_strict hu₀_pos
      _ = u₀ i₀ := one_mul _
  have hlt_pow : (truncEig F hp hq N 0) ^ (m + 1) < 1 := by nlinarith
  by_contra hge; push Not at hge
  linarith [one_le_pow₀ (n := m + 1) hge]

/-- Strict positivity of the dominant (`k = 0`) right determinantal eigenvector for any lower
unitriangular initial condition matrix `ξ`. -/
theorem detRightEigvec_zero_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    {ξ : Matrix (Fin q) (Fin q) ℝ} (hξ : IsLowerUnitriangular ξ) (N : ℕ) (n : Fin (N + 1)) :
    0 < detRightEigvec q T ξ N (truncEig F hp hq N 0) n := by
  obtain ⟨u, w, _, hwA, hu0_pos, _, hUW⟩ := exists_truncMat_spectral_decomposition F hp hq N
  have hsmul := exists_smul_of_eigenvector_simple (truncEig_strictAnti F hp hq N) hwA hUW (k := 0)
    (truncMat_mulVec_detRightEigvec hq F.isBanded (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m))
      hξ N (charPolyN_eval_truncEig F hp hq N 0))
  have hlast : detRightEigvec q T ξ N (truncEig F hp hq N 0) (Fin.last N) =
      (charPolyN T N).eval (truncEig F hp hq N 0) := by
    rw [detRightEigvec_apply, Fin.val_last]
    simpa using congrArg (Polynomial.eval (truncEig F hp hq N 0))
      (betaConst_mul_detPolyR_self hq F.isBanded
        (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m)) hξ N)
  have hlast_pos : 0 < detRightEigvec q T ξ N (truncEig F hp hq N 0) (Fin.last N) := by
    rw [hlast]; simpa using charPolyN_sign_truncEig F hp hq N 0
  have hc_pos : 0 < w 0 ⬝ᵥ detRightEigvec q T ξ N (truncEig F hp hq N 0) := by
    have hl := congrFun hsmul (Fin.last N)
    simp only [Pi.smul_apply, smul_eq_mul] at hl
    rw [hl] at hlast_pos; exact pos_of_mul_pos_left hlast_pos (hu0_pos (Fin.last N)).le
  rw [congrFun hsmul n]; exact mul_pos hc_pos (hu0_pos n)

/-- Strict positivity of the dominant (`k = 0`) left determinantal eigenvector for any lower
unitriangular initial condition matrix `ν`. -/
theorem detLeftEigvec_zero_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    {ν : Matrix (Fin p) (Fin p) ℝ} (hν : IsLowerUnitriangular ν) (N : ℕ) (n : Fin (N + 1)) :
    0 < detLeftEigvec p T ν N (truncEig F hp hq N 0) n := by
  obtain ⟨u, w, hAu, _, _, hw0_pos, hUW⟩ := exists_truncMat_spectral_decomposition F hp hq N
  have hUW_t : (Matrix.of fun i k ↦ w k i) * (Matrix.of fun k j ↦ u k j) = 1 := by
    ext a b; have h := congrFun (congrFun hUW b) a
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h ⊢
    simpa [mul_comm, eq_comm (a := a) (b := b)] using h
  have hsmul := exists_smul_of_eigenvector_simple (A := (truncMat N T)ᵀ)
    (truncEig_strictAnti F hp hq N)
    (fun j ↦ by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, hAu j])
    hUW_t (k := 0) (by
      rw [Matrix.mulVec_transpose]
      exact detLeftEigvec_vecMul_truncMat hp F.isBanded
        (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m)) hν N (charPolyN_eval_truncEig F hp hq N 0))
  have hlast : detLeftEigvec p T ν N (truncEig F hp hq N 0) (Fin.last N) =
      ((charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N 0))⁻¹ := by
    rw [detLeftEigvec_apply, Fin.val_last]
    have hself := congrArg (Polynomial.eval (truncEig F hp hq N 0))
      (alphaConst_mul_detPolyQ_self hp F.isBanded
        (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m)) hν N)
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at hself
    rw [show (alphaConst T p N / ((charPolyN T N).eval (truncEig F hp hq N 0) *
          (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N 0))) *
          (detPolyQ p T ν N N).eval (truncEig F hp hq N 0) =
        (alphaConst T p N * (detPolyQ p T ν N N).eval (truncEig F hp hq N 0)) /
          ((charPolyN T N).eval (truncEig F hp hq N 0) *
            (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N 0)) by ring,
      hself, div_mul_eq_div_div, div_self (charPolyN_eval_truncEig_ne_zero F hp hq N 0), one_div]
  have hlast_pos : 0 < detLeftEigvec p T ν N (truncEig F hp hq N 0) (Fin.last N) := by
    rw [hlast]; exact inv_pos.mpr (by simpa using charPolyN_derivative_sign_truncEig F hp hq N 0)
  have hd_pos : 0 < u 0 ⬝ᵥ detLeftEigvec p T ν N (truncEig F hp hq N 0) := by
    have hl := congrFun hsmul (Fin.last N)
    simp only [Pi.smul_apply, smul_eq_mul] at hl
    rw [hl] at hlast_pos; exact pos_of_mul_pos_left hlast_pos (hw0_pos (Fin.last N)).le
  rw [congrFun hsmul n]; exact mul_pos hd_pos (hw0_pos n)

end Papers.arxiv_2601_10890
