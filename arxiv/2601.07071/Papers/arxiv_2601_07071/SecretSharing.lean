module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "LINEture:
   novel signature cryptosystem", arXiv:2601.07071, https://arxiv.org/abs/2601.07071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Papers.arxiv_2601_07071.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sections 3.1, 3.2, and 4: Homomorphic Matrix Secret Sharing and LINEture Completeness

Formalizes Sections 3.1, 3.2, and 4 (including Table 1) of Gennady Khalimov and Yevgen Kotukh,
*"LINEture: novel signature cryptosystem"* (`arXiv:2601.07071`):

* Eqs. (5)–(6) block-transpose multiplication identity and a counterexample showing that literal
  entrywise transpose `(horizBlocks ϖ)ᵀ` disagrees with Eq. (6) for non-symmetric blocks.
* Eqs. (7)–(9) shared-secret reconstruction `Bᵢ ψ = βᵢ E^{blkT}` and single-key verification
  correctness (line 119).
* Transformation 2 last-block preservation `lastSessionBlock (sk.sessionKey ϖ₁ ϖ_q) = ϖ_q`
  (Table 1, lines 166–167).
* Sharp repair of Transformation 4 / Eq. (22) (`ϖ_j = γ_j⁻¹ (λ_j ϖ_q + δ_j ϖ₁)`) yielding exact
  cancellation in Eqs. (20)–(21), shared-secret invariance across multiple session keys,
  bijectivity when `ϖ₁ ∈ GL_m(𝔽₂)`, and session-key distinctness, paired with concrete
  counterexamples (`transform4_literal_counterexample`, `sessionBlock_mid_eq_when_lam_zero`)
  documenting the literal formula's failure and the missing `λ_j` non-degeneracy hypothesis.
* Instantiation of LINEture as a canonical `Cslib.Crypto.Protocols.ROMSignature.Scheme` (both
  standard Table 1 verification and strengthened Section 5 shared-secret equality verification)
  and full completeness proofs (`linetureROMScheme_correct`, `linetureROMSchemeStrong_correct`),
  together with an unconditional non-degenerate joint-hypothesis witness.

## Main results

* `Papers.arxiv_2601_07071.eq5_literalTranspose_counterexample`: counterexample to Eq. (5) =
  Eq. (6) under literal entrywise transpose.
* `Papers.arxiv_2601_07071.transform4_literal_counterexample`: counterexample to printed
  Transformation 4 / Eq. (22) under invertible parameters.
* `Papers.arxiv_2601_07071.eq20_eq21_repaired`: exact cancellation
  `βᵢ E^{blkT} = (R_{i1} + τᵢ) ϖ₁`.
* `Papers.arxiv_2601_07071.linetureROMScheme_correct` and
  `Papers.arxiv_2601_07071.linetureROMSchemeStrong_correct`: `ROMSignature.Scheme.Correct`
  completeness for standard and strengthened LINEture.
* `Papers.arxiv_2601_07071.nonvacuity_lineture_honest`: concrete non-degenerate intended-domain
  witness inhabiting `SecretParams` and verifying honest signatures.
-/

public section

namespace Papers.arxiv_2601_07071

open scoped BigOperators Matrix
open Cslib Cslib.Crypto.Protocols

/-! ### Section 3.1: Secret Sharing Identities and Block-Transpose Discrepancy (Eqs. (5)–(9)) -/

/-- Eqs. (5)–(6) under block-vertical stacking:
`concatShares β * stackBlocks ϖ = ∑ j, β j * ϖ j`. -/
theorem eq5_eq6_blockTranspose {m q : ℕ} (β : Fin q → SubMatrix m)
    (ϖ : Fin q → SquareMatrix m) :
    concatShares β * stackBlocks ϖ = ∑ j : Fin q, β j * ϖ j :=
  concatShares_mul_stackBlocks β ϖ

/-- Counterexample to Eq. (5) = Eq. (6) (lines 77–84) under literal entrywise matrix transpose:
when `E = horizBlocks ϖ` is transposed entrywise, `βᵢ Eᵀ = ∑ j, βᵢⱼ ϖⱼᵀ ≠ ∑ j, βᵢⱼ ϖⱼ`
whenever some `ϖⱼ` is non-symmetric. -/
theorem eq5_literalTranspose_counterexample :
    ∃ (β : Fin 2 → SubMatrix 2) (ϖ : Fin 2 → SquareMatrix 2),
      concatShares β * (horizBlocks ϖ)ᵀ ≠ ∑ j : Fin 2, β j * ϖ j := by
  let β0 : SubMatrix 2 := Matrix.of fun (j, b) c ↦ if b = 1 ∧ j = c then 1 else 0
  let β : Fin 2 → SubMatrix 2 := ![β0, 0]
  let w0 : SquareMatrix 2 := Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 1 else 0
  let ϖ : Fin 2 → SquareMatrix 2 := ![w0, 0]
  refine ⟨β, ϖ, ?_⟩
  rw [concatShares_mul_horizBlocks_transpose]
  intro heq
  have h := congr_fun (congr_fun heq (0, 1)) 1
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    β, β0, ϖ, w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, Matrix.of_apply]
    at h
  revert h
  decide

/-- Eqs. (7)–(9) shared-secret reconstruction: for any invertible `ω`,
`Bᵢ ψ = (βᵢ ω)(ω⁻¹ E^{blkT}) = βᵢ E^{blkT}`. -/
theorem sharedSecret_reconstruct {m q : ℕ} (β : ShareMatrix m q)
    (ω : GL (Fin q × Fin m) (ZMod 2)) (E : SessionMatrix m q) :
    (β * ω.val) * (ω.inv * E) = β * E := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ω.val, ω.val_inv, Matrix.one_mul]

/-- Section 3.1 single-key verification correctness (line 119): if `Bᵢ = βᵢ ω`, `ψ = ω⁻¹ E`,
`Sᵢ = βᵢ E` is bijective, and `xᵢ = Sᵢ⁻¹(yᵢ)`, then `Bᵢ(xᵢ) ψ = yᵢ`. -/
theorem singleKey_verify_correct {m q : ℕ} (β : ShareMatrix m q)
    (ω : GL (Fin q × Fin m) (ZMod 2)) (E : SessionMatrix m q)
    (hS : IsUnit (subDiffMat (β * E))) (y : Word m) :
    evalSubMatrix (β * ω.val) (invEvalSubMatrix (β * E) y) ᵥ* (ω.inv * E) = y := by
  rw [← evalSubMatrix_mul, sharedSecret_reconstruct, evalSubMatrix_invEvalSubMatrix hS]

/-! ### Section 4: Transformations 2, 3, and 4 (Eqs. (20)–(22)) -/

/-- Transformation 2 last-block preservation (Section 3.2, Table 1 lines 166–167):
the bottom `[m × m]` block of `ψ = ω⁻¹ E^{blkT}` equals `ϖ_q`. -/
theorem sessionKey_lastBlock_eq {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    lastSessionBlock (by omega) (sk.sessionKey ϖ₁ ϖ_q) = ϖ_q := by
  rw [sk.sessionKey_eq, sk.omega_inv, lastSessionBlock_blockDiagOmega_mul,
    sk.buildSession_eq_stackBlocks, lastSessionBlock_stackBlocks, sk.buildSessionBlocks_last]

/-- **Repaired Eqs. (20)–(21) (Section 4)**: under the sharply repaired Transformation 4 formula
`ϖ_j = γ_j⁻¹ (λ_j ϖ_q + δ_j ϖ₁)`, all middle terms cancel over `ZMod 2` and
`βᵢ E^{blkT}(h, h_id) = (R_{i1} + dupRows τᵢ) ϖ₁` identically, independent of `ϖ_q`. -/
theorem eq20_eq21_repaired {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) (i : Fin l) :
    sk.beta i * sk.buildSession ϖ₁ ϖ_q = sk.sharedSecret ϖ₁ i := by
  rw [sk.beta_eq_concatShares, sk.buildSession_eq_stackBlocks, concatShares_mul_stackBlocks,
    sum_fin_eq_first_add_mid_add_last hq, sk.betaBlock_first, sk.buildSessionBlocks_first,
    sk.betaBlock_last, sk.buildSessionBlocks_last, sk.sharedSecret_eq]
  have hmid :
      (∑ k : Fin (q - 2),
        sk.betaBlock i (midToFull hq k) * sk.buildSessionBlocks ϖ₁ ϖ_q (midToFull hq k)) =
      (∑ k : Fin (q - 2), sk.randShare i k * sk.lam k * ϖ_q) +
        (∑ k : Fin (q - 2), sk.randShare i k * sk.delta k * ϖ₁) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sk.betaBlock_mid, sk.buildSessionBlocks_mid]
    calc
      (sk.randShare i k * (sk.gamma k).val) *
          ((sk.gamma k).inv * (sk.lam k * ϖ_q + sk.delta k * ϖ₁))
        = sk.randShare i k *
            (((sk.gamma k).val * (sk.gamma k).inv) * (sk.lam k * ϖ_q + sk.delta k * ϖ₁)) := by
              simp only [Matrix.mul_assoc]
      _ = sk.randShare i k * (sk.lam k * ϖ_q + sk.delta k * ϖ₁) := by
              rw [(sk.gamma k).val_inv, Matrix.one_mul]
      _ = sk.randShare i k * sk.lam k * ϖ_q + sk.randShare i k * sk.delta k * ϖ₁ := by
              rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hmid, Matrix.add_mul, Matrix.sum_mul, Matrix.sum_mul]
  let A := (sk.baseSub i + dupRows (sk.tau i)) * ϖ₁
  let D := ∑ k : Fin (q - 2), sk.randShare i k * sk.delta k * ϖ₁
  let L := ∑ k : Fin (q - 2), sk.randShare i k * sk.lam k * ϖ_q
  change A + D + (L + D) + L = A
  calc
    A + D + (L + D) + L = A + (D + D) + (L + L) := by abel
    _ = A + 0 + 0 := by rw [matrix_add_self D, matrix_add_self L]
    _ = A := by rw [add_zero, add_zero]

/-- Public-key reconstruction of the shared secret: `Bᵢ ψ(h, h_id) = Sᵢ(h_id)`. -/
theorem publicKey_mul_sessionKey {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) (i : Fin l) :
    sk.publicKey i * sk.sessionKey ϖ₁ ϖ_q = sk.sharedSecret ϖ₁ i := by
  rw [sk.publicKey_apply, sk.sessionKey_eq, sharedSecret_reconstruct, eq20_eq21_repaired]

/-- Shared-secret invariance across distinct session-key hashes `h₁, h₂` (Section 4, line 382). -/
theorem sharedSecret_independent_of_hq {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q1 ϖ_q2 : SquareMatrix m) (i : Fin l) :
    sk.publicKey i * sk.sessionKey ϖ₁ ϖ_q1 = sk.publicKey i * sk.sessionKey ϖ₁ ϖ_q2 := by
  rw [publicKey_mul_sessionKey sk, publicKey_mul_sessionKey sk]

/-- Bijectivity of the shared secret `Sᵢ = (R_{i1} + dupRows τᵢ) ϖ₁` whenever `ϖ₁ ∈ GL_m(𝔽₂)`. -/
theorem sharedSecret_isUnit_diffMat {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    {ϖ₁ : SquareMatrix m} (hϖ₁ : IsUnit ϖ₁) (i : Fin l) :
    IsUnit (subDiffMat (sk.sharedSecret ϖ₁ i)) := by
  rw [sk.sharedSecret_eq, subDiffMat_mul, subDiffMat_add, subDiffMat_dupRows, add_zero]
  exact (sk.baseSub_bijective i).mul hϖ₁

/-- Distinct hash blocks `ϖ_q(h₁) ≠ ϖ_q(h₂)` always yield distinct session matrices `E` and
distinct session keys `ψ` (Section 4, line 389). -/
theorem sessionKey_distinct_of_hq_ne {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ : SquareMatrix m) {ϖ_q1 ϖ_q2 : SquareMatrix m} (hne : ϖ_q1 ≠ ϖ_q2) :
    sk.buildSession ϖ₁ ϖ_q1 ≠ sk.buildSession ϖ₁ ϖ_q2 ∧
    sk.sessionKey ϖ₁ ϖ_q1 ≠ sk.sessionKey ϖ₁ ϖ_q2 := by
  refine ⟨fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · have hb := congr_arg (lastSessionBlock (by omega)) h
    simpa only [sk.buildSession_eq_stackBlocks, lastSessionBlock_stackBlocks,
      sk.buildSessionBlocks_last] using hb
  · have hb := congr_arg (lastSessionBlock (by omega)) h
    simpa only [sessionKey_lastBlock_eq] using hb

/-- Middle session blocks `ϖ_{j1}` and `ϖ_{j2}` are distinct whenever `ϖ_q(h₁) ≠ ϖ_q(h₂)` and
`λ_j` is invertible (clarifying Section 4, line 389). -/
theorem sessionBlock_mid_distinct_of_isUnit_lam {m l q : ℕ} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) (ϖ₁ : SquareMatrix m) {ϖ_q1 ϖ_q2 : SquareMatrix m}
    (hne : ϖ_q1 ≠ ϖ_q2) {k : Fin (q - 2)} (hlam : IsUnit (sk.lam k)) :
    sk.buildSessionBlocks ϖ₁ ϖ_q1 (midToFull hq k) ≠
      sk.buildSessionBlocks ϖ₁ ϖ_q2 (midToFull hq k) := by
  rw [sk.buildSessionBlocks_mid, sk.buildSessionBlocks_mid]
  intro heq
  have h1 : sk.lam k * ϖ_q1 + sk.delta k * ϖ₁ = sk.lam k * ϖ_q2 + sk.delta k * ϖ₁ := by
    have hmul := congr_arg ((sk.gamma k).val * ·) heq
    simpa only [← Matrix.mul_assoc, (sk.gamma k).val_inv, Matrix.one_mul] using hmul
  have h2 : sk.lam k * ϖ_q1 = sk.lam k * ϖ_q2 := add_right_cancel h1
  obtain ⟨u, hu⟩ := hlam
  rw [← hu] at h2
  have h3 := congr_arg (u.inv * ·) h2
  simp only [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul] at h3
  exact hne h3

/-! ### Counterexamples to Literal Transformation 4 / Eq. (22) and Line 389 -/

/-- Counterexample to printed Transformation 4 (lines 364, 368) and Eq. (22) (lines 385–386):
even when `m = 2, l = 1, q = 3` and every matrix `ω₁, γ₂, λ₂, ϖ₁, ϖ_q(h₁), ϖ_q(h₂)` is
invertible in `GL`, the literal formula `ϖ_j = (γ_j ϖ_q + δ_j ϖ₁) λ_j⁻¹` violates BOTH
Eq. (21) (`βᵢ E_lit ≠ (R_{i1} + τᵢ) ϖ₁`) AND shared-secret equality across `h₁, h₂`. -/
theorem transform4_literal_counterexample :
    ∃ (sk : SecretParams 2 1 3 (by decide)) (ϖ₁ ϖ_q1 ϖ_q2 : SquareMatrix 2),
      IsUnit ϖ₁ ∧ IsUnit ϖ_q1 ∧ IsUnit ϖ_q2 ∧ IsUnit (sk.lam 0) ∧
      sk.beta 0 * sk.buildSessionLiteral ϖ₁ ϖ_q1 ≠ sk.sharedSecret ϖ₁ 0 ∧
      sk.beta 0 * sk.buildSessionLiteral ϖ₁ ϖ_q1 ≠
        sk.beta 0 * sk.buildSessionLiteral ϖ₁ ϖ_q2 := by
  let R1 : SubMatrix 2 := Matrix.of fun (j, b) c ↦ if b = 1 ∧ j = c then 1 else 0
  let L : SquareMatrix 2 := Matrix.of ![![0, 1], ![1, 1]]
  let Linv : SquareMatrix 2 := Matrix.of ![![1, 1], ![1, 0]]
  have hR1unit : IsUnit (subDiffMat R1) := by
    have hId : subDiffMat R1 = (1 : SquareMatrix 2) := by
      ext j c
      simp only [subDiffMat_apply, R1, Matrix.of_apply, Matrix.one_apply]
      fin_cases j <;> fin_cases c <;> decide
    rw [hId]
    exact isUnit_one
  have hLmul : L * Linv = 1 := by decide
  have hLmul' : Linv * L = 1 := by decide
  have hLunit : IsUnit L := ⟨⟨L, Linv, hLmul, hLmul'⟩, rfl⟩
  have hLinv_eq : L⁻¹ = Linv := by
    calc
      L⁻¹ = L⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = L⁻¹ * (L * Linv) := by rw [hLmul]
      _ = (L⁻¹ * L) * Linv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Linv := by rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hLunit)]
      _ = Linv := Matrix.one_mul _
  let sk : SecretParams 2 1 3 (by decide) := {
    omega1 := 1
    baseSub := fun _ ↦ R1
    baseSub_bijective := fun _ ↦ hR1unit
    tau := fun _ ↦ 0
    randShare := fun _ _ ↦ R1
    delta := fun _ ↦ 0
    lam := fun _ ↦ L
    gamma := fun _ ↦ 1
  }
  have hevalLit : ∀ W : SquareMatrix 2,
      sk.beta 0 * sk.buildSessionLiteral 1 W = R1 + R1 * (W * Linv) + (R1 * L) * W := by
    intro W
    rw [sk.beta_eq_concatShares, sk.buildSessionLiteral_eq_stackBlocks,
      concatShares_mul_stackBlocks, sum_fin_eq_first_add_mid_add_last (q := 3) (by decide),
      sk.betaBlock_first, sk.buildSessionBlocksLiteral_first,
      sk.betaBlock_last, sk.buildSessionBlocksLiteral_last]
    have hsum1 : ∀ f : Fin 1 → SubMatrix 2, ∑ k : Fin 1, f k = f 0 := fun f ↦ Fin.sum_univ_one f
    rw [hsum1, hsum1, hsum1, sk.betaBlock_mid, sk.buildSessionBlocksLiteral_mid]
    simp only [sk, Units.val_one, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero,
      hLinv_eq]
    have hdup : dupRows (0 : SquareMatrix 2) = 0 := by
      ext ⟨j, b⟩ c; exact dupRows_apply _ _ _ _
    rw [hdup, add_zero]
  refine ⟨sk, 1, 1, L, isUnit_one, isUnit_one, hLunit, hLunit, ?_, ?_⟩
  · rw [hevalLit 1, sk.sharedSecret_eq]
    simp only [sk, Matrix.mul_one, Matrix.one_mul]
    have hdup : dupRows (0 : SquareMatrix 2) = 0 := by
      ext ⟨j, b⟩ c; exact dupRows_apply _ _ _ _
    rw [hdup, add_zero]
    intro heq
    have h0 := congr_fun (congr_fun heq (0, 1)) 0
    simp only [Matrix.add_apply, R1, L, Linv, Matrix.of_apply] at h0
    revert h0
    decide
  · rw [hevalLit 1, hevalLit L]
    simp only [Matrix.mul_one, Matrix.one_mul, hLmul]
    intro heq
    have h0 := congr_fun (congr_fun heq (0, 1)) 0
    simp only [Matrix.add_apply, R1, L, Linv, Matrix.of_apply] at h0
    revert h0
    decide

/-- Counterexample clarifying Section 4 line 389: when `λ_j = 0` (permitted by Transformation 3,
which only requires `γ_j` to be non-singular), `ϖ_q(h₁) ≠ ϖ_q(h₂)` does not imply
`ϖ_{j1} ≠ ϖ_{j2}`. -/
theorem sessionBlock_mid_eq_when_lam_zero :
    ∃ (sk : SecretParams 2 1 3 (by decide)) (ϖ₁ ϖ_q1 ϖ_q2 : SquareMatrix 2),
      ϖ_q1 ≠ ϖ_q2 ∧
      sk.buildSessionBlocks ϖ₁ ϖ_q1 (midToFull (by decide) 0) =
        sk.buildSessionBlocks ϖ₁ ϖ_q2 (midToFull (by decide) 0) := by
  let R1 : SubMatrix 2 := Matrix.of fun (j, b) c ↦ if b = 1 ∧ j = c then 1 else 0
  have hR1unit : IsUnit (subDiffMat R1) := by
    have hId : subDiffMat R1 = (1 : SquareMatrix 2) := by
      ext j c
      simp only [subDiffMat_apply, R1, Matrix.of_apply, Matrix.one_apply]
      fin_cases j <;> fin_cases c <;> decide
    rw [hId]
    exact isUnit_one
  let sk : SecretParams 2 1 3 (by decide) := {
    omega1 := 1
    baseSub := fun _ ↦ R1
    baseSub_bijective := fun _ ↦ hR1unit
    tau := fun _ ↦ 0
    randShare := fun _ _ ↦ 0
    delta := fun _ ↦ 0
    lam := fun _ ↦ 0
    gamma := fun _ ↦ 1
  }
  refine ⟨sk, 1, 0, 1, ?_, ?_⟩
  · intro h
    have h0 := congr_fun (congr_fun h 0) 0
    revert h0
    decide
  · rw [sk.buildSessionBlocks_mid, sk.buildSessionBlocks_mid]
    simp only [sk, Matrix.zero_mul]

/-! ### Honest Signing and Table 1 Completeness -/

/-- Honest LINEture signing routine (Table 1, lines 142–159, generalized to `t` session keys). -/
noncomputable def honestSign {m l q t : ℕ} {Nonce : Type*} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) (ϖ₁ : SquareMatrix m) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (nonce : Fin t → Nonce) :
    Signature m l q t Nonce where
  x := fun i ↦ invEvalSubMatrix (sk.sharedSecret ϖ₁ i) (msgHash i)
  psi := fun v ↦ sk.sessionKey ϖ₁ (sessionHash v)
  nonce := nonce

/-- Algebraic completeness of Table 1 verification (`verifySignature`) for honest LINEture
signatures whenever `ϖ₁ ∈ GL_m(𝔽₂)`. -/
theorem verifySignature_honestSign {m l q t : ℕ} {Nonce : Type*} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) {ϖ₁ : SquareMatrix m} (hϖ₁ : IsUnit ϖ₁)
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) :
    verifySignature (by omega) sk.publicKey msgHash sessionHash
      (honestSign sk ϖ₁ msgHash sessionHash nonce) := by
  rw [verifySignature_iff]
  refine ⟨fun v ↦ sessionKey_lastBlock_eq sk ϖ₁ (sessionHash v), fun v i ↦ ?_⟩
  change evalSubMatrix (sk.publicKey i) (invEvalSubMatrix (sk.sharedSecret ϖ₁ i) (msgHash i)) ᵥ*
      sk.sessionKey ϖ₁ (sessionHash v) = msgHash i
  rw [← evalSubMatrix_mul, publicKey_mul_sessionKey,
    evalSubMatrix_invEvalSubMatrix (sharedSecret_isUnit_diffMat sk hϖ₁ i)]

/-- Algebraic completeness of strengthened shared-secret equality verification
(`verifySignatureStrong`, Section 5 line 426) for honest LINEture signatures. -/
theorem verifySignatureStrong_honestSign {m l q t : ℕ} {Nonce : Type*} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) {ϖ₁ : SquareMatrix m} (hϖ₁ : IsUnit ϖ₁)
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) :
    verifySignatureStrong (by omega) sk.publicKey msgHash sessionHash
      (honestSign sk ϖ₁ msgHash sessionHash nonce) := by
  rw [verifySignatureStrong_iff]
  refine ⟨verifySignature_honestSign sk hϖ₁ msgHash sessionHash nonce, fun v₁ v₂ i ↦ ?_⟩
  exact sharedSecret_independent_of_hq sk ϖ₁ (sessionHash v₁) (sessionHash v₂) i

/-! ### Canonical `Cslib.Crypto.Protocols.ROMSignature.Scheme` Instantiation -/

/-- Domain-separated random-oracle queries for LINEture: `msgHash msg` hashes `msg` to
`y = H(msg)` and `sessionHash r msg` hashes `(r, msg)` to `ϖ_q(H(r, msg))`. -/
inductive LinetureQuery (M Nonce : Type) where
  /-- Message hash query `H(msg)`. -/
  | msgHash (msg : M)
  /-- Session nonce hash query `H(r, msg)`. -/
  | sessionHash (nonce : Nonce) (msg : M)
  deriving DecidableEq

/-- Random-oracle digest pairing a message hash vector `y ∈ (𝔽₂^m)^l` and a session-key
block matrix `ϖ_q ∈ 𝔽₂^{m×m}`. -/
public abbrev LinetureDigest (m l : ℕ) : Type := (Fin l → Word m) × SquareMatrix m

/-- Sequential oracle queries indexed by `Fin t`. -/
def queryFin {Q D : Type} : {t : ℕ} → (Fin t → Q) → OracleComp (fun _ : Q ↦ D) (Fin t → D)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
      let head ← OracleComp.query (qs 0)
      let tail ← queryFin (fun i ↦ qs i.succ)
      return Fin.cons head tail

/-- Cache entries already present before calling `ROMSignature.oracle` are preserved after. -/
theorem lookup_preserved_oracle {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D]
    {q q₀ : Q} {d₀ : D} {cache : List (Q × D)} {res : D × List (Q × D)}
    (hmem : res ∈ (ROMSignature.oracle D q cache).support)
    (hlook : cache.lookup q₀ = some d₀) :
    res.2.lookup q₀ = some d₀ := by
  cases hq : cache.lookup q with
  | none =>
    have hrun := ROMSignature.run_oracle_of_lookup_eq_none (Digest := D) hq
    change res ∈ ((ROMSignature.oracle D q).run cache).support at hmem
    rw [hrun] at hmem
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨c, _, rfl⟩ := hmem
    have hne : q ≠ q₀ := fun heq ↦ by subst heq; rw [hq] at hlook; cases hlook
    have hbeq : (q₀ == q) = false := beq_false_of_ne hne.symm
    simp only [List.lookup, hbeq, hlook]
  | some c =>
    have hrun := ROMSignature.run_oracle_of_lookup_eq_some (Digest := D) hq
    change res ∈ ((ROMSignature.oracle D q).run cache).support at hmem
    rw [hrun, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact hlook

/-- `queryFin` preserves pre-existing cache lookups and records all queried values in the
resulting cache. -/
theorem queryFin_support_spec {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D] :
    ∀ {t : ℕ} (qs : Fin t → Q) (cache : List (Q × D))
      {res : (Fin t → D) × List (Q × D)},
      res ∈ ((OracleComp.interpret (ROMSignature.oracle D) (queryFin qs)).run cache).support →
      (∀ q₀ d₀, cache.lookup q₀ = some d₀ → res.2.lookup q₀ = some d₀) ∧
      (∀ v : Fin t, res.2.lookup (qs v) = some (res.1 v))
  | 0, _, _, _, hmem => by
    simp only [queryFin, OracleComp.interpret_pure, StateT.run_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact ⟨fun _ _ h ↦ h, fun v ↦ Fin.elim0 v⟩
  | t + 1, qs, cache, res, hmem => by
    simp only [queryFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨⟨head, cache₁⟩, hhead, ⟨tail, cache₂⟩, htail, rfl⟩ := hmem
    have hheadLook : cache₁.lookup (qs 0) = some head :=
      ROMSignature.lookup_of_mem_support_oracle hhead
    have hih := queryFin_support_spec (fun i : Fin t ↦ qs i.succ) cache₁ htail
    refine ⟨fun q₀ d₀ h0 ↦ hih.1 q₀ d₀ (lookup_preserved_oracle hhead h0), fun v ↦ ?_⟩
    refine Fin.cases ?_ ?_ v
    · simp only [Fin.cons_zero]
      exact hih.1 (qs 0) head hheadLook
    · intro i
      simp only [Fin.cons_succ]
      exact hih.2 i

/-- When every point of `qs` is already cached, `queryFin` returns the cached values
deterministically without modifying the cache. -/
theorem run_interpret_queryFin_of_cached {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D] :
    ∀ {t : ℕ} (qs : Fin t → Q) (vals : Fin t → D) (cache : List (Q × D)),
      (∀ v : Fin t, cache.lookup (qs v) = some (vals v)) →
      (OracleComp.interpret (ROMSignature.oracle D) (queryFin qs)).run cache =
        PMF.pure (vals, cache)
  | 0, _, vals, cache, _ => by
    simp only [queryFin, OracleComp.interpret_pure, StateT.run_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure]
    apply congr_arg (fun f ↦ PMF.pure (f, cache))
    funext v
    exact Fin.elim0 v
  | t + 1, qs, vals, cache, hcache => by
    simp only [queryFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure]
    rw [ROMSignature.run_oracle_of_lookup_eq_some (hcache 0), PMF.pure_bind,
      run_interpret_queryFin_of_cached (fun i : Fin t ↦ qs i.succ) (fun i ↦ vals i.succ) cache
        (fun i ↦ hcache i.succ),
      PMF.pure_bind]
    apply congr_arg (fun f ↦ PMF.pure (f, cache))
    funext v
    refine Fin.cases ?_ ?_ v
    · simp only [Fin.cons_zero]
    · intro i
      simp only [Fin.cons_succ]

/-- Query cost bound for `queryFin`: querying `t` points incurs cost at most `t` under unit
oracle cost. -/
theorem isCostBounded_queryFin {Q D : Type} :
    ∀ {t : ℕ} (qs : Fin t → Q),
      OracleComp.IsCostBounded (fun _ : Q ↦ 1) (queryFin (D := D) qs) t
  | 0, _ => OracleComp.IsCostBounded.pure Fin.elim0 0
  | t + 1, qs => by
    have h1 : OracleComp.IsCostBounded (fun _ : Q ↦ 1)
        (OracleComp.query (spec := fun _ : Q ↦ D) (qs 0)) 1 :=
      OracleComp.IsCostBounded.query (qs 0)
    have h2 : ∀ head : D, OracleComp.IsCostBounded (fun _ : Q ↦ 1)
        (do
          let tail ← queryFin (D := D) (fun i : Fin t ↦ qs i.succ)
          return (Fin.cons head tail : Fin (t + 1) → D)) t := fun head ↦ by
      have ht := isCostBounded_queryFin (D := D) (fun i : Fin t ↦ qs i.succ)
      simpa only [add_zero] using
        ht.bind fun tail ↦ OracleComp.IsCostBounded.pure (Fin.cons head tail : Fin (t + 1) → D) 0
    simpa only [queryFin, Nat.add_comm 1 t] using h1.bind h2

/-- Canonical random-oracle LINEture signature scheme (`Cslib.Crypto.Protocols.ROMSignature.Scheme`)
using standard Table 1 verification (`verifySignatureBool`). -/
noncomputable def linetureROMScheme {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l) where
  keyGen := skDist.map fun sk ↦ (sk.publicKey, sk)
  SignCoins := GL (Fin m) (ZMod 2) × (Fin t → Nonce)
  signCoins := fun _ _ ↦ ϖ₁Dist.bind fun ϖ₁ ↦ nonceDist.map fun r ↦ (ϖ₁, r)
  sign := fun sk msg coins ↦ do
    let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
    let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg)
    return honestSign sk coins.1.val dMsg.1 (fun v ↦ (dSess v).2) coins.2
  verify := fun pk msg sig ↦ do
    let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
    let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (sig.nonce v) msg)
    return verifySignatureBool (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig

/-- Strengthened random-oracle LINEture signature scheme checking shared-secret equality
`Bᵢ ψ_{v₁} = Bᵢ ψ_{v₂}` (`verifySignatureStrongBool`, Section 5 line 426). -/
noncomputable def linetureROMSchemeStrong {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l) where
  keyGen := skDist.map fun sk ↦ (sk.publicKey, sk)
  SignCoins := GL (Fin m) (ZMod 2) × (Fin t → Nonce)
  signCoins := fun _ _ ↦ ϖ₁Dist.bind fun ϖ₁ ↦ nonceDist.map fun r ↦ (ϖ₁, r)
  sign := fun sk msg coins ↦ do
    let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
    let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg)
    return honestSign sk coins.1.val dMsg.1 (fun v ↦ (dSess v).2) coins.2
  verify := fun pk msg sig ↦ do
    let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
    let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (sig.nonce v) msg)
    return verifySignatureStrongBool (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig

/-- Keys in the support of `linetureROMScheme.keyGen` satisfy `pk = sk.publicKey`. -/
theorem linetureROMScheme_keyGen_eq {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈ (linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    pk = sk.publicKey := by
  simp only [linetureROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk', _, heq⟩ := hkeys
  cases heq
  rfl

/-- Secret keys in the support of `linetureROMScheme.keyGen` lie in `skDist.support`. -/
theorem linetureROMScheme_keyGen_mem_support {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈ (linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    sk ∈ skDist.support := by
  simp only [linetureROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk', hsk', heq⟩ := hkeys
  cases heq
  exact hsk'

/-- Keys in the support of `linetureROMSchemeStrong.keyGen` satisfy `pk = sk.publicKey`. -/
theorem linetureROMSchemeStrong_keyGen_eq {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈
      (linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    pk = sk.publicKey := by
  simp only [linetureROMSchemeStrong, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk', _, heq⟩ := hkeys
  cases heq
  rfl

/-- Secret keys in the support of `linetureROMSchemeStrong.keyGen` lie in `skDist.support`. -/
theorem linetureROMSchemeStrong_keyGen_mem_support {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈
      (linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    sk ∈ skDist.support := by
  simp only [linetureROMSchemeStrong, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk', hsk', heq⟩ := hkeys
  cases heq
  exact hsk'

/-- Every signature produced by `linetureROMScheme.sign` induces bijective shared-secret maps
`Bᵢ ψᵥ` for all `v` and `i`. -/
theorem linetureROMScheme_sign_bijective {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (sk : SecretParams m l q hq) (msg : M)
    (coins : (linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).SignCoins)
    (cache : List (LinetureQuery M Nonce × LinetureDigest m l))
    {sig : Signature m l q t Nonce} {cache' : List (LinetureQuery M Nonce × LinetureDigest m l)}
    (hsig : (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (LinetureDigest m l))
      ((linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).sign sk msg coins)).run
      cache).support) :
    ∀ (v : Fin t) (i : Fin l), IsUnit (subDiffMat (sk.publicKey i * sig.psi v)) := by
  simp only [linetureROMScheme, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨⟨_, _⟩, _, ⟨dS, _⟩, _, heq⟩ := hsig
  cases heq
  intro v i
  change IsUnit (subDiffMat (sk.publicKey i * sk.sessionKey coins.1.val (dS v).2))
  rw [publicKey_mul_sessionKey]
  exact sharedSecret_isUnit_diffMat sk coins.1.isUnit i

/-- Every signature produced by `linetureROMSchemeStrong.sign` induces bijective shared-secret maps
`Bᵢ ψᵥ` for all `v` and `i`. -/
theorem linetureROMSchemeStrong_sign_bijective {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (sk : SecretParams m l q hq) (msg : M)
    (coins : (linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).SignCoins)
    (cache : List (LinetureQuery M Nonce × LinetureDigest m l))
    {sig : Signature m l q t Nonce} {cache' : List (LinetureQuery M Nonce × LinetureDigest m l)}
    (hsig : (sig, cache') ∈ ((OracleComp.interpret (ROMSignature.oracle (LinetureDigest m l))
      ((linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).sign sk msg coins)).run
      cache).support) :
    ∀ (v : Fin t) (i : Fin l), IsUnit (subDiffMat (sk.publicKey i * sig.psi v)) := by
  simp only [linetureROMSchemeStrong, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨⟨_, _⟩, _, ⟨dS, _⟩, _, heq⟩ := hsig
  cases heq
  intro v i
  change IsUnit (subDiffMat (sk.publicKey i * sk.sessionKey coins.1.val (dS v).2))
  rw [publicKey_mul_sessionKey]
  exact sharedSecret_isUnit_diffMat sk coins.1.isUnit i

/-- Oracle computation of `linetureROMScheme.verify`. -/
theorem linetureROMScheme_verify_eq {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (pk : Fin l → ShareMatrix m q) (msg : M) (sig : Signature m l q t Nonce) :
    (linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).verify pk msg sig = do
      let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
      let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (sig.nonce v) msg)
      return verifySignatureBool (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig := by
  rfl

/-- Oracle computation of `linetureROMSchemeStrong.verify`. -/
theorem linetureROMSchemeStrong_verify_eq {m l q t : ℕ} {M Nonce : Type} (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (pk : Fin l → ShareMatrix m q) (msg : M) (sig : Signature m l q t Nonce) :
    (linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).verify pk msg sig = do
      let dMsg ← OracleComp.query (LinetureQuery.msgHash msg)
      let dSess ← queryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (sig.nonce v) msg)
      return verifySignatureStrongBool (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig := by
  rfl

/-- Completeness of `linetureROMScheme` (`Cslib.Crypto.Protocols.ROMSignature.Scheme.Correct`):
every honest signature passes Table 1 verification under the shared random oracle. -/
theorem linetureROMScheme_correct {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    (linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).Correct := by
  intro keys hkeys msg coins _ cache signed hsigned verified hverified
  simp only [linetureROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk, _, rfl⟩ := hkeys
  simp only [linetureROMScheme, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsigned
  obtain ⟨⟨dMsg, cache₁⟩, hdMsg, ⟨dSess, cache₂⟩, hdSess, rfl⟩ := hsigned
  have hmsgLook := ROMSignature.lookup_of_mem_support_oracle hdMsg
  have hsessSpec := queryFin_support_spec
    (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg) cache₁ hdSess
  have hmsgLook₂ := hsessSpec.1 (LinetureQuery.msgHash msg) dMsg hmsgLook
  simp only [linetureROMScheme, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure] at hverified
  dsimp only at hmsgLook₂ hsessSpec hverified
  rw [ROMSignature.run_oracle_of_lookup_eq_some hmsgLook₂, PMF.pure_bind] at hverified
  dsimp only [honestSign] at hverified
  rw [run_interpret_queryFin_of_cached (Q := LinetureQuery M Nonce)
      (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg) dSess cache₂ hsessSpec.2,
    PMF.pure_bind, PMF.mem_support_pure_iff] at hverified
  cases hverified
  exact (verifySignatureBool_eq_true_iff _ _ _ _ _).mpr
    (verifySignature_honestSign sk coins.1.isUnit dMsg.1 (fun v ↦ (dSess v).2) coins.2)

/-- Completeness of `linetureROMSchemeStrong`: every honest signature also satisfies the
strengthened shared-secret equality check `Bᵢ ψ_{v₁} = Bᵢ ψ_{v₂}`. -/
theorem linetureROMSchemeStrong_correct {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (hq : 2 ≤ q)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    (linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist).Correct := by
  intro keys hkeys msg coins _ cache signed hsigned verified hverified
  simp only [linetureROMSchemeStrong, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk, _, rfl⟩ := hkeys
  simp only [linetureROMSchemeStrong, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsigned
  obtain ⟨⟨dMsg, cache₁⟩, hdMsg, ⟨dSess, cache₂⟩, hdSess, rfl⟩ := hsigned
  have hmsgLook := ROMSignature.lookup_of_mem_support_oracle hdMsg
  have hsessSpec := queryFin_support_spec
    (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg) cache₁ hdSess
  have hmsgLook₂ := hsessSpec.1 (LinetureQuery.msgHash msg) dMsg hmsgLook
  simp only [linetureROMSchemeStrong, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure] at hverified
  dsimp only at hmsgLook₂ hsessSpec hverified
  rw [ROMSignature.run_oracle_of_lookup_eq_some hmsgLook₂, PMF.pure_bind] at hverified
  dsimp only [honestSign] at hverified
  rw [run_interpret_queryFin_of_cached (Q := LinetureQuery M Nonce)
      (fun v : Fin t ↦ LinetureQuery.sessionHash (coins.2 v) msg) dSess cache₂ hsessSpec.2,
    PMF.pure_bind, PMF.mem_support_pure_iff] at hverified
  cases hverified
  exact (verifySignatureStrongBool_eq_true_iff _ _ _ _ _).mpr
    (verifySignatureStrong_honestSign sk coins.1.isUnit dMsg.1 (fun v ↦ (dSess v).2) coins.2)

/-! ### Unconditional Non-Degenerate Intended-Domain Non-Vacuity Witness -/

/-- Concrete non-degenerate `SecretParams 2 2 3` with non-identity `ω₁`, distinct bijective base
substitutions `R_{i1}`, nonzero masks `τᵢ, R_{ij}, δ₂`, and non-identity invertible `λ₂, γ₂`. -/
def nondegenerateSecretParams : SecretParams 2 2 3 (by decide) :=
  let matA : SquareMatrix 2 := Matrix.of ![![0, 1], ![1, 1]]
  let matAInv : SquareMatrix 2 := Matrix.of ![![1, 1], ![1, 0]]
  let matB : SquareMatrix 2 := Matrix.of ![![1, 1], ![0, 1]]
  let glA : GL (Fin 2) (ZMod 2) := ⟨matA, matAInv, by decide, by decide⟩
  let glB : GL (Fin 2) (ZMod 2) := ⟨matB, matB, by decide, by decide⟩
  let ω1Val : TopMatrix 2 3 :=
    Matrix.of fun (j₁, r₁) (j₂, r₂) ↦
      if j₁ = 0 ∧ j₂ = 0 then matA r₁ r₂
      else if j₁ = 1 ∧ j₂ = 1 then matB r₁ r₂
      else 0
  let ω1Inv : TopMatrix 2 3 :=
    Matrix.of fun (j₁, r₁) (j₂, r₂) ↦
      if j₁ = 0 ∧ j₂ = 0 then matAInv r₁ r₂
      else if j₁ = 1 ∧ j₂ = 1 then matB r₁ r₂
      else 0
  let glOmega1 : GL (Fin (3 - 1) × Fin 2) (ZMod 2) := ⟨ω1Val, ω1Inv, by decide, by decide⟩
  let R0 : SubMatrix 2 := Matrix.of fun (j, b) c ↦
    if b = 0 then (if j = 0 ∧ c = 1 then 1 else 0)
    else (if j = 0 ∧ c = 1 then 1 else 0) + matA j c
  let R1 : SubMatrix 2 := Matrix.of fun (j, b) c ↦
    if b = 0 then (if j = 1 ∧ c = 0 then 1 else 0)
    else (if j = 1 ∧ c = 0 then 1 else 0) + matB j c
  { omega1 := glOmega1
    baseSub := ![R0, R1]
    baseSub_bijective := fun i ↦ by
      fin_cases i
      · have hD : subDiffMat R0 = matA := by
          ext j c
          simp only [subDiffMat_apply, R0, matA, Matrix.of_apply]
          fin_cases j <;> fin_cases c <;> decide
        change IsUnit (subDiffMat R0)
        rw [hD]
        exact glA.isUnit
      · have hD : subDiffMat R1 = matB := by
          ext j c
          simp only [subDiffMat_apply, R1, matB, Matrix.of_apply]
          fin_cases j <;> fin_cases c <;> decide
        change IsUnit (subDiffMat R1)
        rw [hD]
        exact glB.isUnit
    tau := ![matB, matA]
    randShare := fun i _ ↦ if i = 0 then R1 else R0
    delta := fun _ ↦ matB
    lam := fun _ ↦ matA
    gamma := fun _ ↦ glB }

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for LINEture (`m = 2, l = 2,
q = 3, t = 2`): exhibits a non-identity `SecretParams`, invertible `ϖ₁ ≠ I₂`, distinct hash blocks
`ϖ_q(h₁) ≠ ϖ_q(h₂)`, distinct session keys `ψ₁ ≠ ψ₂`, and a verified honest signature passing both
standard and strengthened verification. -/
theorem nonvacuity_lineture_honest :
    let sk := nondegenerateSecretParams
    let ϖ₁ : SquareMatrix 2 := Matrix.of ![![1, 1], ![1, 0]]
    let msgHash : Fin 2 → Word 2 := ![![1, 0], ![0, 1]]
    let sessHash : Fin 2 → SquareMatrix 2 :=
      ![Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![0, 1], ![1, 0]]]
    let sig := honestSign sk ϖ₁ msgHash sessHash (![0, 1] : Fin 2 → ℕ)
    sk.omega1 ≠ 1 ∧ sk.baseSub 0 ≠ sk.baseSub 1 ∧
    IsUnit ϖ₁ ∧ sessHash 0 ≠ sessHash 1 ∧ sig.psi 0 ≠ sig.psi 1 ∧
    verifySignature (by decide) sk.publicKey msgHash sessHash sig ∧
    verifySignatureStrong (by decide) sk.publicKey msgHash sessHash sig := by
  dsimp only
  let sk := nondegenerateSecretParams
  let ϖ₁ : SquareMatrix 2 := Matrix.of ![![1, 1], ![1, 0]]
  let ϖ₁Inv : SquareMatrix 2 := Matrix.of ![![0, 1], ![1, 1]]
  have hϖ₁ : IsUnit ϖ₁ := ⟨⟨ϖ₁, ϖ₁Inv, by decide, by decide⟩, rfl⟩
  let msgHash : Fin 2 → Word 2 := ![![1, 0], ![0, 1]]
  let sessHash : Fin 2 → SquareMatrix 2 :=
    ![Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![0, 1], ![1, 0]]]
  have hωne : sk.omega1 ≠ 1 := by
    intro h
    have h0 := congr_fun (congr_fun
      (congr_arg (fun u : GL (Fin (3 - 1) × Fin 2) (ZMod 2) ↦ (u.val : TopMatrix 2 3)) h)
      (0, 0)) (0, 0)
    revert h0
    decide
  have hRne : sk.baseSub 0 ≠ sk.baseSub 1 := by
    intro h
    have h0 := congr_fun (congr_fun h (0, 0)) 1
    revert h0
    decide
  have hHne : sessHash 0 ≠ sessHash 1 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    revert h0
    decide
  have hPsiNe :
      (honestSign sk ϖ₁ msgHash sessHash (![0, 1] : Fin 2 → ℕ)).psi 0 ≠
        (honestSign sk ϖ₁ msgHash sessHash (![0, 1] : Fin 2 → ℕ)).psi 1 :=
    (sessionKey_distinct_of_hq_ne sk ϖ₁ hHne).2
  exact ⟨hωne, hRne, hϖ₁, hHne, hPsiNe,
    verifySignature_honestSign sk hϖ₁ msgHash sessHash (![0, 1] : Fin 2 → ℕ),
    verifySignatureStrong_honestSign sk hϖ₁ msgHash sessHash (![0, 1] : Fin 2 → ℕ)⟩

/-- Concrete `[2 × 4]` top-block evaluation matrix of `nondegenerateSecretParams.publicKey` at
`x = 0` has an explicit right inverse `R` (`U_top * R = I₂`), witnessing the generic full-row-rank
condition `l ≤ m(q - 1)` for key-only linear forgery. -/
theorem nondegenerateSecretParams_topEval_rightInv :
    (Matrix.of fun i p ↦
      evalSubMatrix (topShareBlocks (by decide) (nondegenerateSecretParams.publicKey i))
        (0 : Word 2) p) *
      (Matrix.of fun (p : Fin (3 - 1) × Fin 2) (c : Fin 2) ↦
        if p.1 = 1 ∧ p.2 = c then (1 : ZMod 2) else 0) = 1 := by
  have heval : ∀ (i : Fin 2) (j : Fin (3 - 1)) (c : Fin 2),
      evalSubMatrix (topShareBlocks (by decide) (nondegenerateSecretParams.publicKey i))
        (0 : Word 2) (j, c) =
      ∑ k : Fin 2,
        (nondegenerateSecretParams.beta i * nondegenerateSecretParams.omega.val)
          (k, 0) (topToFull (by decide) j, c) := by
    intro i j c
    rw [evalSubMatrix_eq_affine]
    simp only [Matrix.zero_vecMul, add_zero, subConst_apply, topShareBlocks_apply,
      SecretParams.publicKey_apply]
  ext i c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [heval]
  have hterm : ∀ (i : Fin 2) (k : Fin 2) (j : Fin (3 - 1)) (r : Fin 2),
      (nondegenerateSecretParams.beta i * nondegenerateSecretParams.omega.val)
        (k, 0) (topToFull (by decide) j, r) =
      ∑ j' : Fin 3, ∑ s : Fin 2,
        nondegenerateSecretParams.betaBlock i j' (k, 0) s *
          blockDiagOmega nondegenerateSecretParams.omega1.val
            (j', s) (topToFull (by decide) j, r) := by
    intro i k j r
    rw [SecretParams.beta_eq_concatShares, SecretParams.omega_val, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [concatShares_apply]
  simp only [hterm, blockDiagOmega_apply, topToFull_val]
  have hblk : ∀ (i : Fin 2) (j' : Fin 3),
      nondegenerateSecretParams.betaBlock i j' =
        if j'.val = 0 then
          nondegenerateSecretParams.baseSub i + dupRows (nondegenerateSecretParams.tau i) +
            nondegenerateSecretParams.randShare i 0 * nondegenerateSecretParams.delta 0
        else if j'.val = 1 then
          nondegenerateSecretParams.randShare i 0 * (nondegenerateSecretParams.gamma 0).val
        else
          nondegenerateSecretParams.randShare i 0 * nondegenerateSecretParams.lam 0 := by
    intro i j'
    have h0 : (⟨0, by decide⟩ : Fin 3) = firstIdx (by decide) :=
      Fin.ext (by simp only [firstIdx_val])
    have h1 : (⟨1, by decide⟩ : Fin 3) = midToFull (by decide) 0 :=
      Fin.ext (by simp only [midToFull_val, Fin.val_zero])
    have h2 : (⟨2, by decide⟩ : Fin 3) = lastIdx (by decide) :=
      Fin.ext (by simp only [lastIdx_val])
    fin_cases j'
    · rw [h0, nondegenerateSecretParams.betaBlock_first, Fin.sum_univ_one]
      simp only [firstIdx_val, ↓reduceIte]
    · rw [h1, nondegenerateSecretParams.betaBlock_mid]
      simp only [midToFull_val, Fin.val_zero, zero_add, Nat.one_ne_zero, ↓reduceIte]
    · rw [h2, nondegenerateSecretParams.betaBlock_last, Fin.sum_univ_one]
      simp only [lastIdx_val, Nat.reduceSub, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  simp only [hblk]
  fin_cases i <;> fin_cases c
  all_goals
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, nondegenerateSecretParams]
    decide

/-- Explicit public kernel matrix `K = stackBlocks ![0, matA, 1]` for `nondegenerateSecretParams`,
satisfying `lastSessionBlock K = 1` and `∀ i, nondegenerateSecretParams.publicKey i * K = 0`. -/
theorem nondegenerateSecretParams_kernel :
    let K : SessionMatrix 2 3 := stackBlocks ![0, Matrix.of ![![0, 1], ![1, 1]], 1]
    lastSessionBlock (by decide) K = 1 ∧
    ∀ i : Fin 2, nondegenerateSecretParams.publicKey i * K = 0 := by
  intro K
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [lastSessionBlock_stackBlocks]
    have h2 : lastIdx (by decide : 1 ≤ 3) = 2 := Fin.ext (lastIdx_val _)
    rw [h2]
    rfl
  · let eK : Fin 3 → SquareMatrix 2 := ![0, Matrix.of ![![1, 0], ![1, 1]], 1]
    have hKeq : nondegenerateSecretParams.omega.val * K = stackBlocks eK := by
      ext p c
      obtain ⟨j, r⟩ := p
      rw [SecretParams.omega_val, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [blockDiagOmega_apply, stackBlocks_apply, K, eK]
      fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, nondegenerateSecretParams] <;> decide
    rw [SecretParams.publicKey_apply, Matrix.mul_assoc, hKeq, SecretParams.beta_eq_concatShares,
      concatShares_mul_stackBlocks, Fin.sum_univ_three]
    have hblk1 : nondegenerateSecretParams.betaBlock i 1 =
        nondegenerateSecretParams.randShare i 0 * (nondegenerateSecretParams.gamma 0).val := by
      have hm : (1 : Fin 3) = midToFull (by decide) 0 :=
        Fin.ext (by simp only [midToFull_val]; rfl)
      rw [hm, nondegenerateSecretParams.betaBlock_mid]
    have hblk2 : nondegenerateSecretParams.betaBlock i 2 =
        nondegenerateSecretParams.randShare i 0 * nondegenerateSecretParams.lam 0 := by
      have hl : (2 : Fin 3) = lastIdx (by decide) :=
        Fin.ext (by simp only [lastIdx_val]; rfl)
      rw [hl, nondegenerateSecretParams.betaBlock_last, Fin.sum_univ_one]
    have he0 : eK 0 = 0 := rfl
    have he1 : eK 1 = Matrix.of ![![1, 0], ![1, 1]] := rfl
    have he2 : eK 2 = 1 := rfl
    rw [he0, he1, he2, Matrix.mul_zero, zero_add, Matrix.mul_one, hblk1, hblk2, Matrix.mul_assoc]
    have hgl : (nondegenerateSecretParams.gamma 0).val * Matrix.of ![![1, 0], ![1, 1]] =
        nondegenerateSecretParams.lam 0 := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp only [nondegenerateSecretParams, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide
    rw [hgl]
    exact matrix_add_self _

end Papers.arxiv_2601_07071
