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

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Papers.arxiv_2601_07071.SecretSharing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Security Estimates, Tables 3–4, and Cryptanalytic Refutations

Formalizes Section 5 (and Tables 3–4) of Gennady Khalimov and Yevgen Kotukh,
*"LINEture: novel signature cryptosystem"* (`arXiv:2601.07071`):

1. **Restricted brute-force & combinatorial security estimates (lines 396–468)**:
   exact `PMF.uniformOfFintype` probabilities for fixed-`ψ` hash collisions (`2^(-t m^2)`),
   random signature-vector coincidence (`2^(-m l (t - 1))`), random shared-secret coincidence
   (`2^(-2 m^2 l (t - 1))`), the reliability inequality `2 m^2 l ≥ t m^2 q ↔ 2 l ≥ t q`,
   session-key guessing (`2^(-t m^2 (q - 1))`), and the `N`-signature collision bound
   (`N · 2^(-t m^2)`).
2. **Analytical attack counts and single-key factorization multiplicity (lines 470–529)**:
   the unknown/equation counting identities `m^2(q^2 - 1)`, `m^2(q^2 - 2q)`, `m^2(q^2 - q)`,
   and an explicit bijection showing that a single session key `ψ = ω⁻¹ E^{blkT}` admits
   `|GL(Fin (q - 1) × Fin m, ZMod 2)|` factorizations `(ω₁, E_top)`.
3. **Tables 3 and 4 byte-cost and security-bit checks (lines 543–646)**:
   exact verification of the consistent rows plus explicit refutations of the arithmetic typos
   in Table 3 row `(8, 8, 4, 2)` and Table 4 rows `(8, 8, 3, 5)` and `(16, 8, 3, 3)`.
4. **Formal cryptanalytic refutations of LINEture's claimed unforgeability (Abstract, §3.2, §5,
   §6)**:
   * `exists_public_kernel_matrix`: every honest public key `B` admits a public-key-determined
     kernel matrix `K = stackTopBot K_top Iₘ` with `Bᵢ K = 0` for all `i` (an `𝔽₂` linear system).
   * `single_signature_difference_kernel`: closed-form formula `K = (ψ₁ - ψ₂)(ψ₁_q - ψ₂_q)⁻¹`
     requiring zero secret keys and zero linear-system search.
   * `universal_forgery_from_kernel_and_base`: deterministic polynomial-time universal forgery
     passing BOTH Table 1 (`verifySignature`) and strengthened shared-secret equality
     (`verifySignatureStrong`) checks for any message and any `t` session keys.
   * `lineture_eufCma_break` and `lineture_strong_eufCma_break`: a `CallBounded 1 (t + 1)`
     `ROMSignature.Forger` wins `ROMSignature.eufCmaGame` with probability `1` on BOTH
     `linetureROMScheme` and `linetureROMSchemeStrong` using only the `𝔽₂` linear kernel solve
     `findPublicKernelMatrix`.
   * `keyOnly_direct_linear_forgery`, `lineture_directLinear_ufCma0_break`,
     `lineture_directLinear_ufCma0_break_example`, `keyOnly_direct_linear_strong_forgery`,
     `lineture_directLinear_strong_ufCma0_break`, and
     `lineture_directLinear_strong_ufCma0_break_example`: polynomial-time explicit `𝔽₂`
     linear-algebra key-only (0-signing-query) forgeries winning `ROMSignature.ufCma0Game` with
     probability `1` on BOTH `linetureROMScheme` and `linetureROMSchemeStrong` whenever `U_top`
     admits a right inverse (generic for `l ≤ m(q - 1)`), witnessed on
     `nondegenerateSecretParams` with zero `Classical.choose`.
   * `lineture_ufCma0_break`: query-model (`CallBounded 0 (t + 1)`) key-only forgery winning
     `ROMSignature.ufCma0Game` with probability `1` for arbitrary `(m, l, q, t)` on both
     `linetureROMScheme` and `linetureROMSchemeStrong`; because `Cslib`'s `ROMSignature.ufCma0Game`
     bounds queries without bounding runtime, `findBijectiveBaseSession` uses non-constructive
     `Classical.choose` over the nonlinear determinantal predicate
     `∃ ψ₀, ∀ i, IsUnit (subDiffMat (Bᵢ ψ₀))` (so this establishes query-model breakability rather
     than an asymptotically poly-time break for arbitrary `l`, while random sampling remains
     practical for small `l ≤ 16`).

## Main results

* `Papers.arxiv_2601_07071.fixedSessionCollision_prob`, `randomVectorCollision_prob`,
  `randomSecretCollision_prob`, `sessionKeyGuess_prob`, `databaseCollision_prob`: exact Section 5
  uniform brute-force probabilities.
* `Papers.arxiv_2601_07071.singleSessionFactorizationsEquiv`: bijection between single-key
  factorizations of `ψ` and `GL(Fin (q - 1) × Fin m, ZMod 2)`.
* `Papers.arxiv_2601_07071.exists_public_kernel_matrix`,
  `Papers.arxiv_2601_07071.single_signature_difference_kernel`,
  `Papers.arxiv_2601_07071.universal_forgery_from_kernel_and_base`: algebraic universal forgery
  attacks.
* `Papers.arxiv_2601_07071.lineture_eufCma_break`,
  `Papers.arxiv_2601_07071.lineture_strong_eufCma_break`,
  `Papers.arxiv_2601_07071.lineture_directLinear_ufCma0_break`,
  `Papers.arxiv_2601_07071.lineture_directLinear_strong_ufCma0_break`,
  `Papers.arxiv_2601_07071.lineture_ufCma0_break`: formal probability-1 EUF-CMA and UF-CMA0
  refutations of LINEture's claimed forgery security.
-/

public section

namespace Papers.arxiv_2601_07071

open scoped BigOperators Matrix
open Cslib Cslib.Crypto.Protocols Cslib.Probability

/-! ### Part 1: Section 5 Probabilistic Brute-Force & Combinatorial Estimates (Lines 396–468) -/

/-- Event that all `t` components of a tuple are pairwise equal. -/
def allEqual {α : Type*} {t : ℕ} (f : Fin t → α) : Prop :=
  ∀ v₁ v₂ : Fin t, f v₁ = f v₂

/-- Characterization of `allEqual`. -/
theorem allEqual_iff {α : Type*} {t : ℕ} {f : Fin t → α} :
    allEqual f ↔ ∀ v₁ v₂ : Fin t, f v₁ = f v₂ := by
  rfl

instance instDecidablePredAllEqual {α : Type*} {t : ℕ} [DecidableEq α] :
    DecidablePred (allEqual (α := α) (t := t)) :=
  fun _ ↦ decidable_of_iff _ allEqual_iff.symm

private lemma card_word (m : ℕ) : Fintype.card (Word m) = 2 ^ m := by
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_squareMatrix (m : ℕ) : Fintype.card (SquareMatrix m) = 2 ^ (m ^ 2) := by
  change Fintype.card (Fin m → Fin m → ZMod 2) = 2 ^ (m ^ 2)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, sq]

private lemma card_subMatrix (m : ℕ) : Fintype.card (SubMatrix m) = 2 ^ (2 * m ^ 2) := by
  change Fintype.card (Fin m × Fin 2 → Fin m → ZMod 2) = 2 ^ (2 * m ^ 2)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

private lemma card_topSessionMatrix (m q : ℕ) :
    Fintype.card (TopSessionMatrix m q) = 2 ^ (m ^ 2 * (q - 1)) := by
  change Fintype.card (Fin (q - 1) × Fin m → Fin m → ZMod 2) = 2 ^ (m ^ 2 * (q - 1))
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, ← pow_mul]
  congr 1
  ring

private lemma sum_uniform_allEqual {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {t : ℕ} (ht : 1 ≤ t) :
    (∑ f ∈ Finset.univ.filter (allEqual (α := α) (t := t)),
      PMF.uniformOfFintype (Fin t → α) f) =
      ((Fintype.card α : ENNReal) ^ (t - 1))⁻¹ := by
  classical
  have hconst : ∀ f ∈ Finset.univ.filter (allEqual (α := α) (t := t)),
      PMF.uniformOfFintype (Fin t → α) f = ((Fintype.card α : ENNReal) ^ t)⁻¹ := by
    intro f _
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  have hcard : (Finset.univ.filter (allEqual (α := α) (t := t))).card = Fintype.card α := by
    refine Finset.card_bij (fun f _ ↦ f ⟨0, ht⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_filter] at hf₁ hf₂
      funext v
      rw [hf₁.2 v ⟨0, ht⟩, heq, ← hf₂.2 v ⟨0, ht⟩]
    · intro a _
      refine ⟨fun _ ↦ a, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
  rw [hcard, nsmul_eq_mul]
  have hpos : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsplit : (Fintype.card α : ENNReal) ^ t =
      (Fintype.card α : ENNReal) * (Fintype.card α : ENNReal) ^ (t - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le ht, pow_add, pow_one]
  rw [hsplit, ENNReal.mul_inv (Or.inl hpos) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hpos htop, one_mul]

/-- Attack 1 fixed-`ψ` hash collision probability (Section 5, lines 396–409):
for `t` uniform independent `[m × m]` hash blocks, matching a fixed tuple occurs with
probability `2^(-t m²)`. -/
theorem fixedSessionCollision_prob (m t : ℕ) (target : Fin t → SquareMatrix m) :
    PMF.uniformOfFintype (Fin t → SquareMatrix m) target =
      ((2 : ENNReal) ^ (t * m ^ 2))⁻¹ := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, card_squareMatrix,
    ← pow_mul, mul_comm (m ^ 2) t, Nat.cast_pow, Nat.cast_ofNat]

/-- Attack 1 specialization at `t = 2`: `P_ψ = 2^(-2 m²)` (line 398). -/
theorem fixedSessionCollision_prob_two (m : ℕ) (target : Fin 2 → SquareMatrix m) :
    PMF.uniformOfFintype (Fin 2 → SquareMatrix m) target =
      ((2 : ENNReal) ^ (2 * m ^ 2))⁻¹ :=
  fixedSessionCollision_prob m 2 target

/-- Attack 2 random signature-vector coincidence probability (Section 5, lines 411–424):
for `t ≥ 1` independent uniform vectors in `(Word m)^l`, the event `x₁ = ⋯ = x_t` has
probability `2^(-m l (t - 1))`. -/
theorem randomVectorCollision_prob (m l : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ f ∈ Finset.univ.filter (allEqual (α := Fin l → Word m) (t := t)),
      PMF.uniformOfFintype (Fin t → (Fin l → Word m)) f) =
      ((2 : ENNReal) ^ (m * l * (t - 1)))⁻¹ := by
  rw [sum_uniform_allEqual ht, Fintype.card_fun, Fintype.card_fin, card_word, ← pow_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

/-- Shared-secret equality check coincidence probability (Section 5, lines 426–435):
for `t ≥ 1` independent uniform shared-secret tuples in `(SubMatrix m)^l`, the event
`S₁ = ⋯ = S_t` has probability `2^(-2 m² l (t - 1))`. -/
theorem randomSecretCollision_prob (m l : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ f ∈ Finset.univ.filter (allEqual (α := Fin l → SubMatrix m) (t := t)),
      PMF.uniformOfFintype (Fin t → (Fin l → SubMatrix m)) f) =
      ((2 : ENNReal) ^ (2 * m ^ 2 * l * (t - 1)))⁻¹ := by
  rw [sum_uniform_allEqual ht, Fintype.card_fun, Fintype.card_fin, card_subMatrix, ← pow_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

/-- Reliability inequality (Section 5, lines 437–444):
`L_S ≥ L_{ψ,t}` (`2 m² l ≥ t m² q`) holds iff `2 l ≥ t q` for every `m > 0`. -/
theorem reliability_condition_iff {m l q t : ℕ} (hm : 0 < m) :
    2 * m ^ 2 * l ≥ t * m ^ 2 * q ↔ 2 * l ≥ t * q := by
  have hm2 : 0 < m ^ 2 := by positivity
  have h1 : 2 * m ^ 2 * l = m ^ 2 * (2 * l) := by ring
  have h2 : t * m ^ 2 * q = m ^ 2 * (t * q) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left_iff hm2

/-- Session-key guessing probability (Section 5, lines 446–453):
guessing the `q - 1` secret `[m × m]` blocks in each of `t` session keys succeeds on one uniform
trial with probability `2^(-t m² (q - 1))`. -/
theorem sessionKeyGuess_prob (m q t : ℕ) (target : Fin t → TopSessionMatrix m q) :
    PMF.uniformOfFintype (Fin t → TopSessionMatrix m q) target =
      ((2 : ENNReal) ^ (t * m ^ 2 * (q - 1)))⁻¹ := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, card_topSessionMatrix,
    ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  ring

/-- Database collision probability over `N` distinct stored `t`-tuples (Section 5, lines 455–468):
hitting any entry of a database `db` of cardinality `N` occurs with probability
`N · 2^(-t m²)`. -/
theorem databaseCollision_prob (m t : ℕ) (db : Finset (Fin t → SquareMatrix m)) :
    (∑ x ∈ db, PMF.uniformOfFintype (Fin t → SquareMatrix m) x) =
      (db.card : ENNReal) * ((2 : ENNReal) ^ (t * m ^ 2))⁻¹ := by
  have hconst : ∀ x ∈ db,
      PMF.uniformOfFintype (Fin t → SquareMatrix m) x = ((2 : ENNReal) ^ (t * m ^ 2))⁻¹ :=
    fun x _ ↦ fixedSessionCollision_prob m t x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Power-of-two database specialization (Section 5, line 467): when `db.card = 2^k` with
`k ≤ t m²`, the collision probability simplifies to `2^(-(t m² - k))` (giving `C_col = t m² - 32`
at `k = 32`). -/
theorem databaseCollision_prob_pow_two {m t k : ℕ} (hk : k ≤ t * m ^ 2)
    (db : Finset (Fin t → SquareMatrix m)) (hcard : db.card = 2 ^ k) :
    (∑ x ∈ db, PMF.uniformOfFintype (Fin t → SquareMatrix m) x) =
      ((2 : ENNReal) ^ (t * m ^ 2 - k))⁻¹ := by
  rw [databaseCollision_prob, hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ENNReal) ^ k ≠ 0 := by positivity
  have htop : (2 : ENNReal) ^ k ≠ ⊤ := by finiteness
  have hsplit : (2 : ENNReal) ^ (t * m ^ 2) =
      (2 : ENNReal) ^ k * (2 : ENNReal) ^ (t * m ^ 2 - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hsplit, ENNReal.mul_inv (Or.inl hpos) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hpos htop, one_mul]

/-! ### Part 2: Analytical Attack Counts and Single-Key Multiplicity (Lines 470–529) -/

/-- Analytical equation/unknown count for two session keys sharing `ϖ₁` (lines 509–510):
`(m² q² + m² q + m²(q - 1)) - 2 m² q = m²(q² - 1)` for `q ≥ 1`. -/
theorem analytical_uncertainty_two_keys (m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    m ^ 2 * q ^ 2 + m ^ 2 * q + m ^ 2 * (q - 1) - 2 * m ^ 2 * q = m ^ 2 * (q ^ 2 - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have h1 : m ^ 2 * (r + 1) ^ 2 + m ^ 2 * (r + 1) + m ^ 2 * r =
      2 * m ^ 2 * (r + 1) + m ^ 2 * (r ^ 2 + 2 * r) := by ring
  have h2 : (r + 1) ^ 2 - 1 = r ^ 2 + 2 * r := by
    have : (r + 1) ^ 2 = (r ^ 2 + 2 * r) + 1 := by ring
    omega
  rw [Nat.add_sub_cancel, h1, Nat.add_sub_cancel_left, h2]

/-- Reduced-dimension analytical and brute-force complexity exponents (lines 513–529):
`m²(q - 1)² - m² = m²(q² - 2q)` and `m²(q - 1)² + m²(q - 1) = m²(q² - q)` for `q ≥ 2`. -/
theorem analytical_complexity_reduced_omega (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    m ^ 2 * (q - 1) ^ 2 - m ^ 2 = m ^ 2 * (q ^ 2 - 2 * q) ∧
    m ^ 2 * (q - 1) ^ 2 + m ^ 2 * (q - 1) = m ^ 2 * (q ^ 2 - q) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  constructor
  · have h1 : m ^ 2 * (r + 1) ^ 2 = m ^ 2 + m ^ 2 * (r ^ 2 + 2 * r) := by ring
    have h2 : (r + 2) ^ 2 - 2 * (r + 2) = r ^ 2 + 2 * r := by
      have : (r + 2) ^ 2 = 2 * (r + 2) + (r ^ 2 + 2 * r) := by ring
      omega
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub, h1, Nat.add_sub_cancel_left, h2]
  · have h2 : (r + 2) ^ 2 - (r + 2) = (r + 1) * (r + 2) := by
      have : (r + 2) ^ 2 = (r + 2) + (r + 1) * (r + 2) := by ring
      omega
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub, h2]
    ring

/-- Exact factorization multiplicity of a single session key `ψ`: the set of pairs
`(ω₁, E_top)` satisfying `diag(ω₁, Iₘ)⁻¹ · stackTopBot E_top ψ_q = ψ` is in explicit bijection
with `GL(Fin (q - 1) × Fin m, ZMod 2)`. -/
def singleSessionFactorizationsEquiv {m q : ℕ} (hq : 1 ≤ q) (ψ : SessionMatrix m q) :
    { p : GL (Fin (q - 1) × Fin m) (ZMod 2) × TopSessionMatrix m q //
      (blockDiagOmegaGL hq p.1).inv * stackTopBot p.2 (lastSessionBlock hq ψ) = ψ } ≃
      GL (Fin (q - 1) × Fin m) (ZMod 2) where
  toFun p := p.1.1
  invFun ω₁ :=
    ⟨(ω₁, ω₁.val * topSessionBlocks hq ψ), by
      rw [blockDiagOmegaGL_inv, blockDiagOmega_mul_stackTopBot hq, ← Matrix.mul_assoc,
        ω₁.inv_val, Matrix.one_mul, stackTopBot_top_last hq]⟩
  left_inv p := by
    ext1
    refine Prod.ext rfl ?_
    have hp := p.2
    rw [blockDiagOmegaGL_inv, blockDiagOmega_mul_stackTopBot hq] at hp
    have htop := congr_arg (topSessionBlocks hq) hp
    rw [topSessionBlocks_stackTopBot] at htop
    have hmul := congr_arg (p.1.1.val * ·) htop
    exact (by simpa only [← Matrix.mul_assoc, p.1.1.val_inv, Matrix.one_mul] using hmul :
      p.1.2 = p.1.1.val * topSessionBlocks hq ψ).symm
  right_inv _ := rfl

/-! ### Part 3: Tables 3 and 4 Byte Costs, Security Bits, and Arithmetic Checks (Lines 543–646) -/

/-- Byte size of private share vector `β` (`2 l m² q / 8`, line 554). -/
def betaBytes (m l q : ℕ) : ℕ := 2 * l * m ^ 2 * q / 8

/-- Byte size of private key reported in Table 3 (`n_β + 32 + 32`, lines 551, 557, 582–590). -/
def privateKeyTableBytes (m l q : ℕ) : ℕ := betaBytes m l q + 64

/-- Byte size of signature vector `x` (`l m / 8`, line 569). -/
def sigXBytes (m l : ℕ) : ℕ := l * m / 8

/-- Byte size of `t` session keys `ψ` (`t q m² / 8`, line 570). -/
def sigPsiBytes (m q t : ℕ) : ℕ := t * q * m ^ 2 / 8

/-- Byte size of `t` nonces `r` (`32 t`, line 573). -/
def sigNonceBytes (t : ℕ) : ℕ := 32 * t

/-- Total signature byte size (`n_x + n_ψ + n_r`, Table 3). -/
def signatureTotalBytes (m l q t : ℕ) : ℕ :=
  sigXBytes m l + sigPsiBytes m q t + sigNonceBytes t

/-- Verification of all 9 consistent rows of Table 3 (lines 599–607). -/
theorem table3_consistent_rows_verified :
    (betaBytes 8 8 3, privateKeyTableBytes 8 8 3, sigXBytes 8 8, sigPsiBytes 8 3 2,
      sigNonceBytes 2, signatureTotalBytes 8 8 3 2) = (384, 448, 8, 48, 64, 120) ∧
    (betaBytes 8 8 3, privateKeyTableBytes 8 8 3, sigXBytes 8 8, sigPsiBytes 8 3 3,
      sigNonceBytes 3, signatureTotalBytes 8 8 3 3) = (384, 448, 8, 72, 96, 176) ∧
    (betaBytes 8 8 3, privateKeyTableBytes 8 8 3, sigXBytes 8 8, sigPsiBytes 8 3 4,
      sigNonceBytes 4, signatureTotalBytes 8 8 3 4) = (384, 448, 8, 96, 128, 232) ∧
    (betaBytes 8 8 3, privateKeyTableBytes 8 8 3, sigXBytes 8 8, sigPsiBytes 8 3 5,
      sigNonceBytes 5, signatureTotalBytes 8 8 3 5) = (384, 448, 8, 120, 160, 288) ∧
    (betaBytes 8 16 3, privateKeyTableBytes 8 16 3, sigXBytes 8 16, sigPsiBytes 8 3 2,
      sigNonceBytes 2, signatureTotalBytes 8 16 3 2) = (768, 832, 16, 48, 64, 128) ∧
    (betaBytes 8 16 3, privateKeyTableBytes 8 16 3, sigXBytes 8 16, sigPsiBytes 8 3 3,
      sigNonceBytes 3, signatureTotalBytes 8 16 3 3) = (768, 832, 16, 72, 96, 184) ∧
    (betaBytes 8 16 3, privateKeyTableBytes 8 16 3, sigXBytes 8 16, sigPsiBytes 8 3 4,
      sigNonceBytes 4, signatureTotalBytes 8 16 3 4) = (768, 832, 16, 96, 128, 240) ∧
    (betaBytes 16 8 3, privateKeyTableBytes 16 8 3, sigXBytes 16 8, sigPsiBytes 16 3 2,
      sigNonceBytes 2, signatureTotalBytes 16 8 3 2) = (1536, 1600, 16, 192, 64, 272) ∧
    (betaBytes 16 8 3, privateKeyTableBytes 16 8 3, sigXBytes 16 8, sigPsiBytes 16 3 3,
      sigNonceBytes 3, signatureTotalBytes 16 8 3 3) = (1536, 1600, 16, 288, 96, 400) := by
  simp only [betaBytes, privateKeyTableBytes, sigXBytes, sigPsiBytes, sigNonceBytes,
    signatureTotalBytes]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Arithmetic discrepancy in Table 3 row 1 (`m = 8, l = 8, q = 4, t = 2`, line 592):
the stated formula yields `n_ψ = 64` (not `32`) and total signature size `136` (not `160`). -/
theorem table3_row1_discrepancy :
    sigPsiBytes 8 4 2 = 64 ∧ sigPsiBytes 8 4 2 ≠ 32 ∧
    signatureTotalBytes 8 8 4 2 = 136 ∧ signatureTotalBytes 8 8 4 2 ≠ 160 := by
  simp only [sigPsiBytes, signatureTotalBytes, sigXBytes, sigNonceBytes]
  decide

/-- Claimed shared-secret equality security bits `C_{S,t} = 2 m² l (t - 1)` (line 435). -/
def secretEqualitySecurityBits (m l t : ℕ) : ℕ :=
  2 * m ^ 2 * l * (t - 1)

/-- Arithmetic discrepancies in Table 4 (lines 638, 643): for `(8, 8, 3, 5)`,
`C_{S,t} = 2 · 8² · 8 · 4 = 4096 ≠ 4095`; for `(16, 8, 3, 3)`,
`C_{S,t} = 2 · 16² · 8 · 2 = 8192 ≠ 4096`. -/
theorem table4_arithmetic_discrepancies :
    secretEqualitySecurityBits 8 8 5 = 4096 ∧ secretEqualitySecurityBits 8 8 5 ≠ 4095 ∧
    secretEqualitySecurityBits 16 8 3 = 8192 ∧ secretEqualitySecurityBits 16 8 3 ≠ 4096 := by
  simp only [secretEqualitySecurityBits]
  decide

/-! ### Part 4: Formal Cryptanalytic Refutations of Claimed Unforgeability -/

/-- Public-key linear kernel predicate: `K_top` solves `Bᵢ · stackTopBot K_top Iₘ = 0`
(equivalently `Bᵢ^{top} K_top = Bᵢ^{bot}` over `𝔽₂`) for every `i ∈ Fin l`. -/
def IsPublicKernelMatrix {m l q : ℕ} (B : Fin l → ShareMatrix m q)
    (Ktop : TopSessionMatrix m q) : Prop :=
  ∀ i : Fin l, B i * stackTopBot Ktop 1 = 0

/-- **Public-key linear kernel existence**: every honestly generated LINEture public key `B`
(`q ≥ 2`) admits a solution `K_top` to the purely public linear system
`Bᵢ^{top} K_top = Bᵢ^{bot}` (`∀ i, Bᵢ * stackTopBot K_top Iₘ = 0`). -/
theorem exists_public_kernel_matrix {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) :
    ∃ Ktop : TopSessionMatrix m q, IsPublicKernelMatrix sk.publicKey Ktop := by
  let eKerBlocks : Fin q → SquareMatrix m := fun j ↦
    if h0 : j.val = 0 then
      0
    else if h : j.val < q - 1 then
      (sk.gamma ⟨j.val - 1, by omega⟩).inv * sk.lam ⟨j.val - 1, by omega⟩
    else
      1
  let K : SessionMatrix m q := sk.omega.inv * stackBlocks eKerBlocks
  have hlast : lastSessionBlock (by omega) K = 1 := by
    rw [show K = sk.omega.inv * stackBlocks eKerBlocks from rfl, sk.omega_inv,
      lastSessionBlock_blockDiagOmega_mul, lastSessionBlock_stackBlocks]
    have hne : q - 1 ≠ 0 := by omega
    have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
    simp only [eKerBlocks, lastIdx_val, hne, hlt, ↓reduceDIte]
  refine ⟨topSessionBlocks (by omega) K, fun i ↦ ?_⟩
  rw [← hlast, stackTopBot_top_last (by omega)]
  change sk.publicKey i * (sk.omega.inv * stackBlocks eKerBlocks) = 0
  rw [sk.publicKey_apply, sharedSecret_reconstruct, sk.beta_eq_concatShares,
    concatShares_mul_stackBlocks, sum_fin_eq_first_add_mid_add_last hq]
  have hfirst : eKerBlocks (firstIdx hq) = 0 := by
    simp only [eKerBlocks, firstIdx_val, ↓reduceDIte]
  have hlastE : eKerBlocks (lastIdx (by omega)) = 1 := by
    have hne : q - 1 ≠ 0 := by omega
    have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
    simp only [eKerBlocks, lastIdx_val, hne, hlt, ↓reduceDIte]
  have hmid :
      (∑ k : Fin (q - 2), sk.betaBlock i (midToFull hq k) * eKerBlocks (midToFull hq k)) =
      ∑ k : Fin (q - 2), sk.randShare i k * sk.lam k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have hlt : k.val + 1 < q - 1 := by omega
    rw [sk.betaBlock_mid]
    have hek : eKerBlocks (midToFull hq k) = (sk.gamma k).inv * sk.lam k := by
      simp only [eKerBlocks, midToFull_val, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rw [hek]
    calc
      (sk.randShare i k * (sk.gamma k).val) * ((sk.gamma k).inv * sk.lam k)
        = sk.randShare i k * (((sk.gamma k).val * (sk.gamma k).inv) * sk.lam k) := by
            simp only [Matrix.mul_assoc]
      _ = sk.randShare i k * sk.lam k := by rw [(sk.gamma k).val_inv, Matrix.one_mul]
  rw [hfirst, Matrix.mul_zero, zero_add, hmid, hlastE, Matrix.mul_one, sk.betaBlock_last]
  exact matrix_add_self _

/-- **Closed-form single-signature difference kernel**: given ONLY the public key `B` and two
session keys `ψ₁, ψ₂` yielding the same shared secret (`∀ i, Bᵢ ψ₁ = Bᵢ ψ₂`) whose bottom-block
difference `Δ = ψ₁_q - ψ₂_q` is invertible in `GL_m(𝔽₂)`, the explicit algebraic formula
`K = (ψ₁ - ψ₂) Δ⁻¹` satisfies `Bᵢ K = 0` for all `i` and `lastSessionBlock K = Iₘ`. -/
theorem single_signature_difference_kernel {m l q : ℕ} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (ψ₁ ψ₂ : SessionMatrix m q)
    (hsame : ∀ i : Fin l, B i * ψ₁ = B i * ψ₂)
    (hΔ : IsUnit (lastSessionBlock hq ψ₁ - lastSessionBlock hq ψ₂)) :
    let K := (ψ₁ - ψ₂) * (lastSessionBlock hq ψ₁ - lastSessionBlock hq ψ₂)⁻¹
    lastSessionBlock hq K = 1 ∧ (∀ i : Fin l, B i * K = 0) := by
  intro K
  constructor
  · change lastSessionBlock hq
      ((ψ₁ - ψ₂) * (lastSessionBlock hq ψ₁ - lastSessionBlock hq ψ₂)⁻¹) = 1
    rw [lastSessionBlock_mul_right, matrix_sub_eq_add ψ₁ ψ₂, lastSessionBlock_add,
      ← matrix_sub_eq_add (lastSessionBlock hq ψ₁),
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hΔ)]
  · intro i
    change B i * ((ψ₁ - ψ₂) * (lastSessionBlock hq ψ₁ - lastSessionBlock hq ψ₂)⁻¹) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_sub, hsame i, sub_self, Matrix.zero_mul]

/-- Algebraic universal forgery construction: given public key `B`, a kernel matrix `K`
(`Bᵢ K = 0`, `K_q = Iₘ`), and a base session key `ψ₀` (such that `Bᵢ ψ₀` is bijective),
forges a signature for any target `msgHash`, any `t` session hash blocks `sessionHash`,
and any nonces `nonce`. -/
noncomputable def forgeFromKernelAndBase {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (K ψ₀ : SessionMatrix m q)
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) : Signature m l q t Nonce where
  x := fun i ↦ invEvalSubMatrix (B i * ψ₀) (msgHash i)
  psi := fun v ↦ ψ₀ + K * (sessionHash v - lastSessionBlock hq ψ₀)
  nonce := nonce

/-- **Universal forgery soundness**: `forgeFromKernelAndBase` passes BOTH Table 1 verification
(`verifySignature`) AND strengthened shared-secret equality verification (`verifySignatureStrong`)
for EVERY target message hash, EVERY `t`, and EVERY sequence of session hash blocks. -/
theorem universal_forgery_from_kernel_and_base {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (K ψ₀ : SessionMatrix m q)
    (hKlast : lastSessionBlock hq K = 1)
    (hKker : ∀ i : Fin l, B i * K = 0)
    (hψ₀ : ∀ i : Fin l, IsUnit (subDiffMat (B i * ψ₀)))
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) :
    verifySignature hq B msgHash sessionHash
      (forgeFromKernelAndBase hq B K ψ₀ msgHash sessionHash nonce) ∧
    verifySignatureStrong hq B msgHash sessionHash
      (forgeFromKernelAndBase hq B K ψ₀ msgHash sessionHash nonce) := by
  have hshared : ∀ v : Fin t, ∀ i : Fin l,
      B i * (forgeFromKernelAndBase hq B K ψ₀ msgHash sessionHash nonce).psi v = B i * ψ₀ := by
    intro v i
    change B i * (ψ₀ + K * (sessionHash v - lastSessionBlock hq ψ₀)) = B i * ψ₀
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hKker i, Matrix.zero_mul, add_zero]
  have hver : verifySignature hq B msgHash sessionHash
      (forgeFromKernelAndBase hq B K ψ₀ msgHash sessionHash nonce) := by
    rw [verifySignature_iff]
    refine ⟨fun v ↦ ?_, fun v i ↦ ?_⟩
    · change lastSessionBlock hq (ψ₀ + K * (sessionHash v - lastSessionBlock hq ψ₀)) =
        sessionHash v
      rw [lastSessionBlock_add, lastSessionBlock_mul_right, hKlast, Matrix.one_mul,
        matrix_sub_eq_add]
      calc
        lastSessionBlock hq ψ₀ + (sessionHash v + lastSessionBlock hq ψ₀)
          = sessionHash v + (lastSessionBlock hq ψ₀ + lastSessionBlock hq ψ₀) := by abel
        _ = sessionHash v + 0 := by rw [matrix_add_self]
        _ = sessionHash v := add_zero _
    · rw [← evalSubMatrix_mul, hshared v i]
      exact evalSubMatrix_invEvalSubMatrix (hψ₀ i) (msgHash i)
  refine ⟨hver, ?_⟩
  rw [verifySignatureStrong_iff]
  refine ⟨hver, fun v₁ v₂ i ↦ ?_⟩
  rw [hshared v₁ i, hshared v₂ i]

/-- Public-key-only kernel solver choosing a solution `stackTopBot K_top Iₘ` of
`IsPublicKernelMatrix B` purely from the public key `B` (zero secret-key input). -/
noncomputable def findPublicKernelMatrix {m l q : ℕ} (B : Fin l → ShareMatrix m q) :
    SessionMatrix m q := by
  classical
  exact if h : ∃ Ktop : TopSessionMatrix m q, IsPublicKernelMatrix B Ktop then
    stackTopBot (Classical.choose h) 1
  else 0

private lemma findPublicKernelMatrix_spec {m l q : ℕ} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) :
    lastSessionBlock (by omega) (findPublicKernelMatrix sk.publicKey) = 1 ∧
    ∀ i : Fin l, sk.publicKey i * findPublicKernelMatrix sk.publicKey = 0 := by
  have hex : ∃ Ktop : TopSessionMatrix m q, IsPublicKernelMatrix sk.publicKey Ktop :=
    exists_public_kernel_matrix sk
  have hdef : findPublicKernelMatrix sk.publicKey = stackTopBot (Classical.choose hex) 1 := by
    classical
    simp only [findPublicKernelMatrix, hex, ↓reduceDIte]
  rw [hdef]
  exact ⟨lastSessionBlock_stackTopBot (by omega) _ _, Classical.choose_spec hex⟩

/-- Lift an oracle program over `LinetureQuery M Nonce` into `ROMSignature.ForgerSpec` (hash
queries only, zero signing queries). -/
def liftHashQueryFin {M Nonce : Type} {m l : ℕ} {Sig : Type} :
    {t : ℕ} → (Fin t → LinetureQuery M Nonce) →
      OracleComp (ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
        (Fin t → LinetureDigest m l)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
      let head ← OracleComp.query (Sum.inr (qs 0))
      let tail ← liftHashQueryFin (fun i ↦ qs i.succ)
      return Fin.cons head tail

private lemma liftHashQueryFin_support_spec {m l q t : ℕ} {hq : 2 ≤ q} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (scheme : ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l))
    (sk : SecretParams m l q hq) :
    ∀ {k : ℕ} (qs : Fin k → LinetureQuery M Nonce)
      (cache : List (LinetureQuery M Nonce × LinetureDigest m l)) (signed : List M)
      {res : (Fin k → LinetureDigest m l) ×
        (List (LinetureQuery M Nonce × LinetureDigest m l) × List M)},
      res ∈ ((OracleComp.interpret (ROMSignature.handler scheme sk)
        (liftHashQueryFin qs)).run (cache, signed)).support →
      res.2.2 = signed ∧
      (∀ q₀ d₀, cache.lookup q₀ = some d₀ → res.2.1.lookup q₀ = some d₀) ∧
      (∀ v : Fin k, res.2.1.lookup (qs v) = some (res.1 v))
  | 0, _, _, _, _, hmem => by
    simp only [liftHashQueryFin, OracleComp.interpret_pure, StateT.run_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact ⟨rfl, fun _ _ h ↦ h, fun v ↦ Fin.elim0 v⟩
  | k + 1, qs, cache, signed, res, hmem => by
    simp only [liftHashQueryFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, ROMSignature.handler,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨⟨head, cache₁, signed₁⟩, hhead, ⟨tail, cache₂, signed₂⟩, htail, rfl⟩ := hmem
    dsimp only [StateT.run] at hhead
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hhead
    obtain ⟨⟨d₁, c₁⟩, hd₁, hpair⟩ := hhead
    cases hpair
    have hheadLook := ROMSignature.lookup_of_mem_support_oracle hd₁
    have hih := liftHashQueryFin_support_spec scheme sk (fun i : Fin k ↦ qs i.succ) c₁ signed htail
    refine ⟨hih.1, fun q₀ d₀ h0 ↦ hih.2.1 q₀ d₀ (lookup_preserved_oracle hd₁ h0), fun v ↦ ?_⟩
    refine Fin.cases ?_ ?_ v
    · simp only [Fin.cons_zero]
      exact hih.2.1 (qs 0) d₁ hheadLook
    · intro i
      simp only [Fin.cons_succ]
      exact hih.2.2 i

private lemma isCostBounded_liftHashQueryFin_signing {M Nonce Sig : Type} {m l : ℕ} :
    ∀ {k : ℕ} (qs : Fin k → LinetureQuery M Nonce),
      OracleComp.IsCostBounded ROMSignature.signingCost
        (liftHashQueryFin (Sig := Sig) (m := m) (l := l) qs) 0
  | 0, _ => OracleComp.IsCostBounded.pure Fin.elim0 0
  | k + 1, qs => by
    have hq0 : OracleComp.IsCostBounded ROMSignature.signingCost
        (OracleComp.query
          (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
          (Sum.inr (qs 0))) 0 := OracleComp.IsCostBounded.query _
    simpa only [liftHashQueryFin, add_zero] using hq0.bind fun head ↦
      (isCostBounded_liftHashQueryFin_signing (Sig := Sig) (m := m) (l := l)
        (fun i : Fin k ↦ qs i.succ)).bind fun tail ↦
        OracleComp.IsCostBounded.pure (Fin.cons head tail : Fin (k + 1) → LinetureDigest m l) 0

private lemma isCostBounded_liftHashQueryFin_hash {M Nonce Sig : Type} {m l : ℕ} :
    ∀ {k : ℕ} (qs : Fin k → LinetureQuery M Nonce),
      OracleComp.IsCostBounded ROMSignature.hashCost
        (liftHashQueryFin (Sig := Sig) (m := m) (l := l) qs) k
  | 0, _ => OracleComp.IsCostBounded.pure Fin.elim0 0
  | k + 1, qs => by
    have hq0 : OracleComp.IsCostBounded ROMSignature.hashCost
        (OracleComp.query
          (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
          (Sum.inr (qs 0))) 1 := OracleComp.IsCostBounded.query _
    simpa only [liftHashQueryFin, add_zero, Nat.add_comm 1 k] using hq0.bind fun head ↦
      (isCostBounded_liftHashQueryFin_hash (Sig := Sig) (m := m) (l := l)
        (fun i : Fin k ↦ qs i.succ)).bind fun tail ↦
        OracleComp.IsCostBounded.pure (Fin.cons head tail : Fin (k + 1) → LinetureDigest m l) 0

private lemma pmf_bool_true_eq_one_of_support {p : PMF Bool}
    (h : ∀ b ∈ p.support, b = true) : p true = 1 := by
  have hfalse : p false = 0 := by
    by_contra hne
    exact Bool.false_ne_true (h false ((PMF.mem_support_iff p false).mpr hne))
  have hsum : p true + p false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using p.tsum_coe
  rwa [hfalse, add_zero] at hsum

private lemma isCostBounded_msgAndSessHash_signing {M Nonce Sig : Type} {m l t : ℕ}
    (m₁ : M) (r' : Fin t → Nonce)
    (cont : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Sig) :
    OracleComp.IsCostBounded ROMSignature.signingCost
      (do
        let dMsg ← OracleComp.query
          (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
          (Sum.inr (LinetureQuery.msgHash m₁))
        let dSess ← liftHashQueryFin (Sig := Sig)
          (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
        return cont dMsg dSess) 0 := by
  have hq0 : OracleComp.IsCostBounded ROMSignature.signingCost
      (OracleComp.query
        (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
        (Sum.inr (LinetureQuery.msgHash m₁))) 0 := OracleComp.IsCostBounded.query _
  simpa only [add_zero] using hq0.bind fun dMsg ↦
    (isCostBounded_liftHashQueryFin_signing (Sig := Sig) (m := m) (l := l)
      (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)).bind fun dSess ↦
      OracleComp.IsCostBounded.pure (cont dMsg dSess) 0

private lemma isCostBounded_msgAndSessHash_hash {M Nonce Sig : Type} {m l t : ℕ}
    (m₁ : M) (r' : Fin t → Nonce)
    (cont : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Sig) :
    OracleComp.IsCostBounded ROMSignature.hashCost
      (do
        let dMsg ← OracleComp.query
          (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
          (Sum.inr (LinetureQuery.msgHash m₁))
        let dSess ← liftHashQueryFin (Sig := Sig)
          (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
        return cont dMsg dSess) (t + 1) := by
  have hq0 : OracleComp.IsCostBounded ROMSignature.hashCost
      (OracleComp.query
        (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce) Sig (LinetureDigest m l))
        (Sum.inr (LinetureQuery.msgHash m₁))) 1 := OracleComp.IsCostBounded.query _
  simpa only [add_zero, Nat.add_comm 1 t] using hq0.bind fun dMsg ↦
    (isCostBounded_liftHashQueryFin_hash (Sig := Sig) (m := m) (l := l)
      (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)).bind fun dSess ↦
      OracleComp.IsCostBounded.pure (cont dMsg dSess) 0

/-- Deterministic 1-signing-query linear-algebra EUF-CMA forger against LINEture
(`Cslib.Crypto.Protocols.ROMSignature.Forger`): requests 1 signature on `m₀`, extracts `ψ₀`,
solves the public kernel system `Bᵢ K = 0`, queries the random oracle on `m₁` and `r'`, and
outputs a forged signature on `m₁`. -/
noncomputable def linetureLinearForger {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (ht : 1 ≤ t) (m₀ m₁ : M) (r' : Fin t → Nonce) :
    ROMSignature.Forger (Fin l → ShareMatrix m q) M (Signature m l q t Nonce)
      (LinetureQuery M Nonce) (LinetureDigest m l) where
  Coins := Unit
  coins := PMF.pure ()
  forge := fun pk _ ↦ do
    let sig₀ ← OracleComp.query (Sum.inl m₀)
    let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
    let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
    let K := findPublicKernelMatrix pk
    let ψ₀ := sig₀.psi ⟨0, ht⟩
    return (m₁, forgeFromKernelAndBase (by omega) pk K ψ₀ dMsg.1 (fun v ↦ (dSess v).2) r')

/-- Query complexity of `linetureLinearForger`: exactly `1` signing query and `t + 1` hash queries,
independent of the matrix dimensions `m, l, q`. -/
theorem linetureLinearForger_callBounded {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (ht : 1 ≤ t) (m₀ m₁ : M) (r' : Fin t → Nonce) :
    (linetureLinearForger (m := m) (l := l) hq ht m₀ m₁ r').CallBounded 1 (t + 1) := by
  intro pk _
  let mkOut : Signature m l q t Nonce → LinetureDigest m l → (Fin t → LinetureDigest m l) →
      M × Signature m l q t Nonce := fun sig₀ dMsg dSess ↦
    (m₁, forgeFromKernelAndBase (by omega) pk (findPublicKernelMatrix pk)
      (sig₀.psi ⟨0, ht⟩) dMsg.1 (fun v ↦ (dSess v).2) r')
  refine ⟨?_, ?_⟩
  · have hq0 : OracleComp.IsCostBounded ROMSignature.signingCost
        (OracleComp.query (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce)
          (Signature m l q t Nonce) (LinetureDigest m l)) (Sum.inl m₀)) 1 :=
      OracleComp.IsCostBounded.query _
    simpa only [linetureLinearForger, add_zero] using hq0.bind fun sig₀ ↦
      isCostBounded_msgAndSessHash_signing m₁ r' (mkOut sig₀)
  · have hq0 : OracleComp.IsCostBounded ROMSignature.hashCost
        (OracleComp.query (spec := ROMSignature.ForgerSpec M (LinetureQuery M Nonce)
          (Signature m l q t Nonce) (LinetureDigest m l)) (Sum.inl m₀)) 0 :=
      OracleComp.IsCostBounded.query _
    simpa only [linetureLinearForger, zero_add] using hq0.bind fun sig₀ ↦
      isCostBounded_msgAndSessHash_hash m₁ r' (mkOut sig₀)

private lemma msgAndSessHash_support_spec {m l q t : ℕ} {hq : 2 ≤ q} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (scheme : ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l))
    (sk : SecretParams m l q hq) (m₁ : M) (r' : Fin t → Nonce)
    (cache₀ : List (LinetureQuery M Nonce × LinetureDigest m l)) (signed₀ : List M)
    {dMsg : LinetureDigest m l} {cache₁ : List (LinetureQuery M Nonce × LinetureDigest m l)}
    {signed₁ : List M}
    {dSess : Fin t → LinetureDigest m l}
    {cache : List (LinetureQuery M Nonce × LinetureDigest m l)} {signed : List M}
    (hdMsg : (dMsg, cache₁, signed₁) ∈
      (StateT.run
        (fun state ↦
          (ROMSignature.oracle (LinetureDigest m l) (LinetureQuery.msgHash m₁) state.1).bind
            fun answer ↦ PMF.pure (answer.1, answer.2, state.2))
        (cache₀, signed₀)).support)
    (hdSess : (dSess, cache, signed) ∈
      ((OracleComp.interpret (ROMSignature.handler scheme sk)
        (liftHashQueryFin (Sig := Signature m l q t Nonce)
          (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁))).run
        (cache₁, signed₁)).support) :
    signed = signed₀ ∧
    cache.lookup (LinetureQuery.msgHash m₁) = some dMsg ∧
    (∀ v : Fin t, cache.lookup (LinetureQuery.sessionHash (r' v) m₁) = some (dSess v)) := by
  dsimp only [StateT.run] at hdMsg
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hdMsg
  obtain ⟨⟨dMsg', cache1'⟩, hdMsg', hpair1⟩ := hdMsg
  cases hpair1
  have hmsgLook := ROMSignature.lookup_of_mem_support_oracle hdMsg'
  have hsessSpec := liftHashQueryFin_support_spec scheme sk
    (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁) cache1' signed₀ hdSess
  exact ⟨hsessSpec.1, hsessSpec.2.1 (LinetureQuery.msgHash m₁) dMsg' hmsgLook, hsessSpec.2.2⟩

private lemma msgAndSessHash_forged_spec {m l q t : ℕ} {hq : 2 ≤ q} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (scheme : ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l))
    (sk : SecretParams m l q hq) (m₁ : M) (r' : Fin t → Nonce)
    (cont : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Signature m l q t Nonce)
    (cache₀ : List (LinetureQuery M Nonce × LinetureDigest m l)) (signed₀ : List M)
    {msig : M × Signature m l q t Nonce}
    {cache : List (LinetureQuery M Nonce × LinetureDigest m l)} {signed : List M}
    (hforged : (msig, cache, signed) ∈
      ((OracleComp.interpret (ROMSignature.handler scheme sk)
        (do
          let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
          let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
          return cont dMsg dSess)).run (cache₀, signed₀)).support) :
    ∃ dMsg dSess,
      msig = cont dMsg dSess ∧
      signed = signed₀ ∧
      cache.lookup (LinetureQuery.msgHash m₁) = some dMsg ∧
      (∀ v : Fin t, cache.lookup (LinetureQuery.sessionHash (r' v) m₁) = some (dSess v)) := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, ROMSignature.handler,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hforged
  obtain ⟨⟨dMsg, cache₁, signed₁⟩, hdMsg, ⟨dSess, cache₂, signed₂⟩, hdSess, hfin⟩ := hforged
  cases hfin
  have hsessSpec := msgAndSessHash_support_spec scheme sk m₁ r' cache₀ signed₀ hdMsg hdSess
  exact ⟨dMsg, dSess, rfl, hsessSpec.1, hsessSpec.2.1, hsessSpec.2.2⟩

private lemma verify_eq_true_of_cached_core {m l q t : ℕ} {hq : 2 ≤ q} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (pk : Fin l → ShareMatrix m q) (m₁ : M) (r' : Fin t → Nonce)
    (sig : Signature m l q t Nonce)
    (dMsg : LinetureDigest m l) (dSess : Fin t → LinetureDigest m l)
    (cache : List (LinetureQuery M Nonce × LinetureDigest m l))
    {ver : Bool} {cacheV : List (LinetureQuery M Nonce × LinetureDigest m l)}
    (strong : Bool)
    (hnonce : sig.nonce = r')
    (hmsg : cache.lookup (LinetureQuery.msgHash m₁) = some dMsg)
    (hsess : ∀ v : Fin t, cache.lookup (LinetureQuery.sessionHash (r' v) m₁) = some (dSess v))
    (hver : (ver, cacheV) ∈ ((OracleComp.interpret (ROMSignature.oracle (LinetureDigest m l))
      ((if strong then linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist
        else linetureROMScheme hq skDist ϖ₁Dist nonceDist).verify pk m₁ sig)).run cache).support)
    (hvalid : if strong then verifySignatureStrong (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig
      else verifySignature (by omega) pk dMsg.1 (fun v ↦ (dSess v).2) sig) :
    ver = true := by
  have hver' : (ver, cacheV) ∈ ((OracleComp.interpret (ROMSignature.oracle (LinetureDigest m l))
      (do
        let md ← OracleComp.query (LinetureQuery.msgHash m₁)
        let sds ← queryFin (fun i : Fin t ↦ LinetureQuery.sessionHash (sig.nonce i) m₁)
        return if strong then
          verifySignatureStrongBool (by omega) pk md.1 (fun i ↦ (sds i).2) sig
        else verifySignatureBool (by omega) pk md.1 (fun i ↦ (sds i).2) sig)).run
      cache).support := by
    cases strong
    · simpa only [Bool.false_eq_true, ↓reduceIte, linetureROMScheme_verify_eq] using hver
    · simpa only [↓reduceIte, linetureROMSchemeStrong_verify_eq] using hver
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure] at hver'
  rw [ROMSignature.run_oracle_of_lookup_eq_some hmsg, PMF.pure_bind, hnonce,
    run_interpret_queryFin_of_cached (Q := LinetureQuery M Nonce)
      (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁) dSess cache hsess,
    PMF.pure_bind, PMF.mem_support_pure_iff] at hver'
  cases hver'
  cases strong
  · exact (verifySignatureBool_eq_true_iff _ _ _ _ _).mpr hvalid
  · exact (verifySignatureStrongBool_eq_true_iff _ _ _ _ _).mpr hvalid

private lemma scheme_keyGen_eq {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2))) (nonceDist : PMF (Fin t → Nonce))
    (strong : Bool) {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈ (if strong then linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist
      else linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    pk = sk.publicKey := by
  cases strong
  · exact linetureROMScheme_keyGen_eq hq skDist ϖ₁Dist nonceDist hkeys
  · exact linetureROMSchemeStrong_keyGen_eq hq skDist ϖ₁Dist nonceDist hkeys

private lemma eufCma_support_true_core {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (ht : 1 ≤ t) {m₀ m₁ : M} (hne : m₁ ≠ m₀) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (strong : Bool) :
    let scheme : ROMSignature.Scheme (Fin l → ShareMatrix m q) (SecretParams m l q hq) M
      (Signature m l q t Nonce) (LinetureQuery M Nonce) (LinetureDigest m l) :=
      if strong then linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist
      else linetureROMScheme hq skDist ϖ₁Dist nonceDist
    ∀ b ∈ (ROMSignature.eufCmaGame scheme (linetureLinearForger hq ht m₀ m₁ r')).support,
      b = true := by
  intro scheme b hb
  simp only [ROMSignature.eufCmaGame, linetureLinearForger,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨⟨pk, sk⟩, hkeys, ⟨⟨msg, sig⟩, cache, signed⟩, hforged, ⟨ver, cacheV⟩, hver, rfl⟩ := hb
  have hpk : pk = sk.publicKey := scheme_keyGen_eq hq skDist ϖ₁Dist nonceDist strong hkeys
  subst hpk
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, ROMSignature.handler,
    Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hforged
  obtain ⟨⟨sig₀, cache₀, signed₀⟩, hsign₀, hrest⟩ := hforged
  -- Step 1: Extract `ψ₀` and `signed₀ = [m₀]` from the single signing query.
  dsimp only [StateT.run] at hsign₀
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsign₀
  obtain ⟨coins, _, ⟨sig0', cache0'⟩, hsig0', hpair0⟩ := hsign₀
  cases hpair0
  have hψ₀Bijective : ∀ i : Fin l, IsUnit (subDiffMat (sk.publicKey i * sig0'.psi ⟨0, ht⟩)) := by
    cases strong
    · exact linetureROMScheme_sign_bijective hq skDist ϖ₁Dist nonceDist sk m₀ coins [] hsig0'
        ⟨0, ht⟩
    · exact linetureROMSchemeStrong_sign_bijective hq skDist ϖ₁Dist nonceDist sk m₀ coins [] hsig0'
        ⟨0, ht⟩
  -- Step 2: Track oracle cache entries across `dMsg` and `dSess`.
  obtain ⟨⟨dMsg, cache₁, signed₁⟩, hdMsg, ⟨dSess, cache₂, signed₂⟩, hdSess, hfin⟩ := hrest
  cases hfin
  obtain ⟨hsigned, hmsgLook₂, hsessSpec⟩ :=
    msgAndSessHash_support_spec scheme sk m₁ r' cache0' [m₀] hdMsg hdSess
  -- Step 3: Evaluate `scheme.verify` on the memoized cache.
  have hKspec := findPublicKernelMatrix_spec sk
  have hforge := universal_forgery_from_kernel_and_base (by omega) sk.publicKey
    (findPublicKernelMatrix sk.publicKey) (sig0'.psi ⟨0, ht⟩) hKspec.1 hKspec.2 hψ₀Bijective
    dMsg.1 (fun v ↦ (dSess v).2) r'
  have hfresh : [m₀].contains m₁ = false := by
    simp [hne]
  dsimp only at hver ⊢
  rw [hsigned, hfresh]
  simp only [Bool.not_false, Bool.and_true]
  cases strong
  · exact verify_eq_true_of_cached_core skDist ϖ₁Dist nonceDist sk.publicKey m₁ r' _ dMsg dSess
      cache false rfl hmsgLook₂ hsessSpec hver hforge.1
  · exact verify_eq_true_of_cached_core skDist ϖ₁Dist nonceDist sk.publicKey m₁ r' _ dMsg dSess
      cache true rfl hmsgLook₂ hsessSpec hver hforge.2

/-- **EUF-CMA Refutation of LINEture Signature Forgery Security (Table 1 verification)**:
For EVERY dimension `(m, l, q, t)` with `q ≥ 2, t ≥ 1`, EVERY key and coin distribution, and
EVERY pair of distinct messages `m₁ ≠ m₀`, `linetureLinearForger` makes `1` signing query and
`t + 1` hash queries and wins `Cslib.Crypto.Protocols.ROMSignature.eufCmaGame` on
`linetureROMScheme` with probability **1**. -/
theorem lineture_eufCma_break {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (ht : 1 ≤ t) {m₀ m₁ : M} (hne : m₁ ≠ m₀) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ROMSignature.eufCmaGame (linetureROMScheme hq skDist ϖ₁Dist nonceDist)
      (linetureLinearForger hq ht m₀ m₁ r') true = 1 :=
  pmf_bool_true_eq_one_of_support
    (eufCma_support_true_core hq ht hne r' skDist ϖ₁Dist nonceDist false)

/-- **EUF-CMA Refutation of Strengthened LINEture (`S₁ = ⋯ = S_t`)**:
Even when the verifier enforces full shared-secret equality `Bᵢ ψ_{v₁} = Bᵢ ψ_{v₂}` (Section 5,
line 426), the same `1`-signing-query `linetureLinearForger` wins `ROMSignature.eufCmaGame` with
probability **1**. -/
theorem lineture_strong_eufCma_break {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (ht : 1 ≤ t) {m₀ m₁ : M} (hne : m₁ ≠ m₀) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ROMSignature.eufCmaGame (linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist)
      (linetureLinearForger hq ht m₀ m₁ r') true = 1 :=
  pmf_bool_true_eq_one_of_support
    (eufCma_support_true_core hq ht hne r' skDist ϖ₁Dist nonceDist true)

/-- The EUF-CMA success probability `1` strictly exceeds every nontrivial exponential forgery bound
`2^(-k)` (`k ≥ 1`) claimed in Section 5 (`P_{ψ,t} = 2^(-t m²)`, `P_{x,t} = 2^(-m l (t - 1))`,
`P_{S,t} = 2^(-2 m² l (t - 1))`, `P_ψ = 2^(-t m² (q - 1))`). -/
theorem lineture_eufCma_exceeds_claimed_bounds {m l q t k : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) {m₀ m₁ : M} (hne : m₁ ≠ m₀) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ((2 : ENNReal) ^ k)⁻¹ <
      ROMSignature.eufCmaGame (linetureROMScheme hq skDist ϖ₁Dist nonceDist)
        (linetureLinearForger hq ht m₀ m₁ r') true := by
  rw [lineture_eufCma_break hq ht hne r' skDist ϖ₁Dist nonceDist]
  have hgt : (1 : ENNReal) < (2 : ENNReal) ^ k := by
    have hnat : 1 < 2 ^ k := by
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    exact_mod_cast hnat
  have hne : (2 : ENNReal) ^ k ≠ ⊤ := by finiteness
  rw [ENNReal.inv_lt_one]
  exact hgt

/-! ### Key-Only (Zero-Signing-Query) Universal Forgeries (`UF-CMA0`) -/

/-- **Direct linear-system key-only forgery (0 signing queries)**:
Given ONLY the public key `B` and any vector `x : Fin l → Word m` whose top-block evaluation matrix
`U_top (i, p) = evalSubMatrix (topShareBlocks hq (B i)) (x i) p` admits a right inverse `R`
(`U_top * R = 1` — generic whenever `l ≤ m(q - 1)`, covering every row of Tables 3 and 4), setting
`ψ'_v = stackTopBot (R * (Y_msg + U_bot * sessionHash v)) (sessionHash v)` produces a valid Table 1
signature for every target `msgHash`, `t`, and `sessionHash` with zero signing queries. -/
theorem keyOnly_direct_linear_forgery {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (x : Fin l → Word m)
    (R : Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (hR : (Matrix.of fun i p ↦ evalSubMatrix (topShareBlocks hq (B i)) (x i) p) * R = 1)
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) :
    let Ubot : Matrix (Fin l) (Fin m) (ZMod 2) :=
      Matrix.of fun i c ↦ evalSubMatrix (lastShareBlock hq (B i)) (x i) c
    let Ymsg : Matrix (Fin l) (Fin m) (ZMod 2) := Matrix.of msgHash
    let sig : Signature m l q t Nonce := {
      x := x
      psi := fun v ↦ stackTopBot (R * (Ymsg + Ubot * sessionHash v)) (sessionHash v)
      nonce := nonce
    }
    verifySignature hq B msgHash sessionHash sig := by
  intro Ubot Ymsg sig
  rw [verifySignature_iff]
  refine ⟨fun v ↦ lastSessionBlock_stackTopBot hq _ _, fun v i ↦ ?_⟩
  rw [← evalSubMatrix_mul, mul_stackTopBot hq, evalSubMatrix_add, evalSubMatrix_mul,
    evalSubMatrix_mul]
  let Utop : Matrix (Fin l) (Fin (q - 1) × Fin m) (ZMod 2) :=
    Matrix.of fun r p ↦ evalSubMatrix (topShareBlocks hq (B r)) (x r) p
  funext c
  have h1 : (evalSubMatrix (topShareBlocks hq (B i)) (x i) ᵥ*
      (R * (Ymsg + Ubot * sessionHash v))) c =
      ((Utop * R) * (Ymsg + Ubot * sessionHash v)) i c := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Utop, Matrix.of_apply]
  have h2 : (evalSubMatrix (lastShareBlock hq (B i)) (x i) ᵥ* sessionHash v) c =
      (Ubot * sessionHash v) i c := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Ubot, Matrix.of_apply]
  have hUR : Utop * R = 1 := hR
  dsimp only [sig]
  simp only [Pi.add_apply, h1, h2, hUR, Matrix.one_mul, Matrix.add_apply, Ymsg, Matrix.of_apply]
  calc
    msgHash i c + (Ubot * sessionHash v) i c + (Ubot * sessionHash v) i c
      = msgHash i c + ((Ubot * sessionHash v) i c + (Ubot * sessionHash v) i c) := by ring
    _ = msgHash i c + 0 := by rw [CharTwo.add_self_eq_zero]
    _ = msgHash i c := add_zero _

/-- Concrete non-degenerate key-only direct linear-solve forgery on `nondegenerateSecretParams`
(`m = 2, l = 2, q = 3, t = 2`, `l = 2 ≤ 4 = m(q - 1)`): at `x = 0`, the `[2 × 4]` public matrix
`U_top` has explicit right inverse `R`, forging a valid signature with zero signing queries. -/
theorem keyOnly_direct_linear_forgery_example (msgHash : Fin 2 → Word 2)
    (sessionHash : Fin 2 → SquareMatrix 2) (nonce : Fin 2 → ℕ) :
    ∃ (x : Fin 2 → Word 2) (R : Matrix (Fin (3 - 1) × Fin 2) (Fin 2) (ZMod 2)),
      (Matrix.of fun i p ↦
        evalSubMatrix (topShareBlocks (by decide) (nondegenerateSecretParams.publicKey i))
          (x i) p) * R = 1 ∧
      let Ubot : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i c ↦
          evalSubMatrix (lastShareBlock (by decide) (nondegenerateSecretParams.publicKey i))
            (x i) c
      let sig : Signature 2 2 3 2 ℕ := {
        x := x
        psi := fun v ↦
          stackTopBot (R * (Matrix.of msgHash + Ubot * sessionHash v)) (sessionHash v)
        nonce := nonce
      }
      verifySignature (by decide) nondegenerateSecretParams.publicKey msgHash sessionHash sig := by
  let R : Matrix (Fin (3 - 1) × Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun (j, r) c ↦ if j = 1 ∧ r = c then 1 else 0
  have hR : (Matrix.of fun i p ↦
      evalSubMatrix (topShareBlocks (by decide) (nondegenerateSecretParams.publicKey i))
        (0 : Word 2) p) * R = 1 :=
    nondegenerateSecretParams_topEval_rightInv
  exact ⟨fun _ ↦ 0, R, hR, keyOnly_direct_linear_forgery (by decide)
    nondegenerateSecretParams.publicKey (fun _ ↦ 0) R hR msgHash sessionHash nonce⟩

private lemma pmf_bind_congr {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp only [ha, zero_mul]

private lemma ufCma0Game_eq_handler_bind {PK SK M Sig Query Digest : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest)
    (forger : ROMSignature.Forger PK M Sig Query Digest) :
    ROMSignature.ufCma0Game scheme forger = (do
      let keys ← scheme.keyGen
      let s ← forger.coins
      let forged ← (OracleComp.interpret (ROMSignature.handler scheme keys.2)
        (forger.forge keys.1 s)).run ([], [])
      let ⟨⟨msg, sig⟩, cache, signed⟩ := forged
      let verified ← (OracleComp.interpret (ROMSignature.oracle Digest)
        (scheme.verify keys.1 msg sig)).run cache
      return (verified.1 && signed.isEmpty)) := by
  unfold ROMSignature.ufCma0Game
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind]
  refine pmf_bind_congr _ fun keys _ ↦ ?_
  refine pmf_bind_congr _ fun s _ ↦ ?_
  rw [ROMSignature.eval_world_worldRealize_liftOracleForger,
    ← ROMSignature.runWith_world_runLoggedForger_liftOracleForger]
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
  refine pmf_bind_congr _ fun ⟨⟨msig, pairs⟩, cache⟩ _ ↦ ?_
  refine pmf_bind_congr _ fun verified _ ↦ ?_
  simp only [Cslib.Probability.PMF.monad_pure_eq_pure, List.isEmpty_map]

private lemma scheme_keyGen_mem_support {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2))) (nonceDist : PMF (Fin t → Nonce))
    (strong : Bool) {pk : Fin l → ShareMatrix m q} {sk : SecretParams m l q hq}
    (hkeys : (pk, sk) ∈ (if strong then linetureROMSchemeStrong (M := M) hq skDist ϖ₁Dist nonceDist
      else linetureROMScheme (M := M) hq skDist ϖ₁Dist nonceDist).keyGen.support) :
    sk ∈ skDist.support := by
  cases strong
  · exact linetureROMScheme_keyGen_mem_support hq skDist ϖ₁Dist nonceDist hkeys
  · exact linetureROMSchemeStrong_keyGen_mem_support hq skDist ϖ₁Dist nonceDist hkeys

private lemma ufCma0_msgAndSessHash_break_core {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (m₁ : M) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (strong : Bool)
    (mkSig : (Fin l → ShareMatrix m q) → (Fin l → Word m) → (Fin t → SquareMatrix m) →
      Signature m l q t Nonce)
    (hnonce : ∀ pk msgHash sessHash, (mkSig pk msgHash sessHash).nonce = r')
    (hvalid : ∀ sk ∈ skDist.support, ∀ msgHash sessHash,
      if strong then verifySignatureStrong (by omega) sk.publicKey msgHash sessHash
        (mkSig sk.publicKey msgHash sessHash)
      else verifySignature (by omega) sk.publicKey msgHash sessHash
        (mkSig sk.publicKey msgHash sessHash)) :
    let scheme := if strong then linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist
      else linetureROMScheme hq skDist ϖ₁Dist nonceDist
    let forger : ROMSignature.Forger (Fin l → ShareMatrix m q) M (Signature m l q t Nonce)
        (LinetureQuery M Nonce) (LinetureDigest m l) := {
      Coins := Unit
      coins := PMF.pure ()
      forge := fun pk _ ↦ do
        let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
        let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
        return (m₁, mkSig pk dMsg.1 (fun v ↦ (dSess v).2))
    }
    ROMSignature.ufCma0Game scheme forger true = 1 := by
  intro scheme forger
  rw [ufCma0Game_eq_handler_bind scheme forger]
  refine pmf_bool_true_eq_one_of_support fun b hb ↦ ?_
  simp only [forger, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨⟨pk, sk⟩, hkeys, ⟨⟨msg, sig⟩, cache, signed⟩, hforged, ⟨ver, cacheV⟩, hver, rfl⟩ := hb
  have hskMem : sk ∈ skDist.support :=
    scheme_keyGen_mem_support hq skDist ϖ₁Dist nonceDist strong hkeys
  have hpk : pk = sk.publicKey := scheme_keyGen_eq hq skDist ϖ₁Dist nonceDist strong hkeys
  subst hpk
  obtain ⟨dMsg, dSess, hmsig, hsigned, hmsgLook₂, hsessSpec⟩ :=
    msgAndSessHash_forged_spec scheme sk m₁ r'
      (fun dMsg dSess ↦ (m₁, mkSig sk.publicKey dMsg.1 (fun v ↦ (dSess v).2)))
      [] [] hforged
  cases hmsig
  rw [hsigned]
  simp only [List.isEmpty_nil, Bool.and_true]
  exact verify_eq_true_of_cached_core skDist ϖ₁Dist nonceDist sk.publicKey m₁ r' _ dMsg dSess
    cache strong (hnonce sk.publicKey dMsg.1 (fun v ↦ (dSess v).2)) hmsgLook₂ hsessSpec hver
    (hvalid sk hskMem dMsg.1 (fun v ↦ (dSess v).2))

/-- Explicit linear-algebra (`Classical.choose`-free in `forge`) key-only (0-signing-query)
`ROMSignature.Forger` against Table 1 LINEture (`linetureROMScheme`), parameterized by a choice
vector `x` and a public-key right-inverse solver `rightInvSolver` for the `[l × m(q - 1)]`
top-block evaluation matrix `U_top` (`U_top * R = 1`, solvable in polynomial time via `𝔽₂`
Gaussian elimination whenever `rank(U_top) = l`, generic for `l ≤ m(q - 1)`). -/
noncomputable def linetureDirectLinearKeyOnlyForger {m l q t : ℕ} {M Nonce : Type}
    (hq : 1 ≤ q) (x : Fin l → Word m)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce) :
    ROMSignature.Forger (Fin l → ShareMatrix m q) M (Signature m l q t Nonce)
      (LinetureQuery M Nonce) (LinetureDigest m l) where
  Coins := Unit
  coins := PMF.pure ()
  forge := fun pk _ ↦ do
    let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
    let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
    let R := rightInvSolver pk
    let Ubot : Matrix (Fin l) (Fin m) (ZMod 2) :=
      Matrix.of fun i c ↦ evalSubMatrix (lastShareBlock hq (pk i)) (x i) c
    let Ymsg : Matrix (Fin l) (Fin m) (ZMod 2) := Matrix.of dMsg.1
    return (m₁, {
      x := x
      psi := fun v ↦ stackTopBot (R * (Ymsg + Ubot * (dSess v).2)) (dSess v).2
      nonce := r'
    })

/-- Query complexity of `linetureDirectLinearKeyOnlyForger`: `0` signing queries and `t + 1` hash
queries. -/
theorem linetureDirectLinearKeyOnlyForger_callBounded {m l q t : ℕ} {M Nonce : Type}
    (hq : 1 ≤ q) (x : Fin l → Word m)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce) :
    (linetureDirectLinearKeyOnlyForger (m := m) (l := l) hq x rightInvSolver m₁ r').CallBounded
      0 (t + 1) := by
  intro pk _
  let mkOut : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Signature m l q t Nonce :=
    fun dMsg dSess ↦
      (m₁, {
        x := x
        psi := fun v ↦ stackTopBot
          (rightInvSolver pk * (Matrix.of dMsg.1 +
            (Matrix.of fun i c ↦ evalSubMatrix (lastShareBlock hq (pk i)) (x i) c) *
              (dSess v).2))
          (dSess v).2
        nonce := r'
      })
  exact ⟨isCostBounded_msgAndSessHash_signing m₁ r' mkOut,
    isCostBounded_msgAndSessHash_hash m₁ r' mkOut⟩

/-- **Polynomial-time linear-algebra key-only (`UF-CMA0`) break of Table 1 LINEture**:
Whenever `rightInvSolver` returns a right inverse `R` of the `[l × m(q - 1)]` public matrix
`U_top` (`U_top * R = 1`) on the support of `skDist`, the `Classical.choose`-free `0`-signing-query
forger `linetureDirectLinearKeyOnlyForger` wins `ROMSignature.ufCma0Game` on `linetureROMScheme`
with probability **1** using purely explicit `𝔽₂` linear algebra. -/
theorem lineture_directLinear_ufCma0_break {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (x : Fin l → Word m)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (hR : ∀ sk ∈ skDist.support,
      (Matrix.of fun i p ↦ evalSubMatrix (topShareBlocks (by omega) (sk.publicKey i)) (x i) p) *
        rightInvSolver sk.publicKey = 1) :
    ROMSignature.ufCma0Game (linetureROMScheme hq skDist ϖ₁Dist nonceDist)
      (linetureDirectLinearKeyOnlyForger (by omega) x rightInvSolver m₁ r') true = 1 :=
  ufCma0_msgAndSessHash_break_core hq m₁ r' skDist ϖ₁Dist nonceDist false
    (fun pk msgHash sessHash ↦ {
      x := x
      psi := fun v ↦ stackTopBot (rightInvSolver pk * (Matrix.of msgHash +
        (Matrix.of fun i c ↦ evalSubMatrix (lastShareBlock (by omega) (pk i)) (x i) c) *
          sessHash v)) (sessHash v)
      nonce := r'
    })
    (fun _ _ _ ↦ rfl)
    (fun sk hsk msgHash sessHash ↦
      keyOnly_direct_linear_forgery (by omega) sk.publicKey x
        (rightInvSolver sk.publicKey) (hR sk hsk) msgHash sessHash r')

/-- Explicit `Classical.choose`-free `ROMSignature.ufCma0Game` break with probability `1` on
`nondegenerateSecretParams` (`m = 2, l = 2, q = 3`): zero signing queries and zero
`Classical.choose`. -/
theorem lineture_directLinear_ufCma0_break_example {t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (m₁ : M) (r' : Fin t → Nonce)
    (ϖ₁Dist : PMF (GL (Fin 2) (ZMod 2))) (nonceDist : PMF (Fin t → Nonce)) :
    let R : Matrix (Fin (3 - 1) × Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun (j, r) c ↦ if j = 1 ∧ r = c then 1 else 0
    ROMSignature.ufCma0Game
      (linetureROMScheme (by decide) (PMF.pure nondegenerateSecretParams) ϖ₁Dist nonceDist)
      (linetureDirectLinearKeyOnlyForger (by decide) (fun _ ↦ 0) (fun _ ↦ R) m₁ r') true =
      1 := by
  intro R
  refine lineture_directLinear_ufCma0_break (by decide) (fun _ ↦ 0) (fun _ ↦ R) m₁ r'
    (PMF.pure nondegenerateSecretParams) ϖ₁Dist nonceDist ?_
  intro sk hsk
  rw [PMF.support_pure, Set.mem_singleton_iff] at hsk
  subst hsk
  exact nondegenerateSecretParams_topEval_rightInv

/-- **Direct linear-algebra key-only forgery against Strengthened LINEture (`S₁ = ⋯ = S_t`)**:
Given ONLY a public kernel matrix `K` (`Bᵢ K = 0`, `lastSessionBlock K = Iₘ`) and a right
inverse `R` of `U_top` (`U_top * R = 1`), setting
`ψ'_v = stackTopBot (R * Y_msg) 0 + K * sessionHash v` produces a valid signature passing BOTH
Table 1 (`verifySignature`) AND strengthened shared-secret equality (`verifySignatureStrong`)
with zero signing queries and zero `Classical.choose`. -/
theorem keyOnly_direct_linear_strong_forgery {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (x : Fin l → Word m)
    (K : SessionMatrix m q)
    (hKlast : lastSessionBlock hq K = 1)
    (hKker : ∀ i : Fin l, B i * K = 0)
    (R : Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (hR : (Matrix.of fun i p ↦ evalSubMatrix (topShareBlocks hq (B i)) (x i) p) * R = 1)
    (msgHash : Fin l → Word m) (sessionHash : Fin t → SquareMatrix m)
    (nonce : Fin t → Nonce) :
    let Ymsg : Matrix (Fin l) (Fin m) (ZMod 2) := Matrix.of msgHash
    let sig : Signature m l q t Nonce := {
      x := x
      psi := fun v ↦ stackTopBot (R * Ymsg) 0 + K * sessionHash v
      nonce := nonce
    }
    verifySignature hq B msgHash sessionHash sig ∧
    verifySignatureStrong hq B msgHash sessionHash sig := by
  intro Ymsg sig
  have hshared : ∀ v : Fin t, ∀ i : Fin l,
      B i * sig.psi v = B i * stackTopBot (R * Ymsg) 0 := by
    intro v i
    change B i * (stackTopBot (R * Ymsg) 0 + K * sessionHash v) =
      B i * stackTopBot (R * Ymsg) 0
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hKker i, Matrix.zero_mul, add_zero]
  have hver : verifySignature hq B msgHash sessionHash sig := by
    rw [verifySignature_iff]
    refine ⟨fun v ↦ ?_, fun v i ↦ ?_⟩
    · change lastSessionBlock hq (stackTopBot (R * Ymsg) 0 + K * sessionHash v) = sessionHash v
      rw [lastSessionBlock_add, lastSessionBlock_stackTopBot, zero_add,
        lastSessionBlock_mul_right, hKlast, Matrix.one_mul]
    · rw [← evalSubMatrix_mul, hshared v i, mul_stackTopBot hq, Matrix.mul_zero, add_zero,
        evalSubMatrix_mul]
      let Utop : Matrix (Fin l) (Fin (q - 1) × Fin m) (ZMod 2) :=
        Matrix.of fun r p ↦ evalSubMatrix (topShareBlocks hq (B r)) (x r) p
      funext c
      have h1 : (evalSubMatrix (topShareBlocks hq (B i)) (x i) ᵥ* (R * Ymsg)) c =
          ((Utop * R) * Ymsg) i c := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Utop, Matrix.of_apply]
      have hUR : Utop * R = 1 := hR
      rw [h1, hUR, Matrix.one_mul]
      rfl
  refine ⟨hver, ?_⟩
  rw [verifySignatureStrong_iff]
  exact ⟨hver, fun v₁ v₂ i ↦ by rw [hshared v₁ i, hshared v₂ i]⟩

/-- Explicit linear-algebra (`Classical.choose`-free in `forge`) key-only (0-signing-query)
`ROMSignature.Forger` against BOTH Table 1 (`linetureROMScheme`) AND strengthened LINEture
(`linetureROMSchemeStrong`), parameterized by a choice vector `x`, a public kernel solver
`kernelSolver` (`Bᵢ K = 0`, `K_q = Iₘ`), and a right-inverse solver `rightInvSolver` for
`U_top` (`U_top * R = 1`). -/
noncomputable def linetureDirectLinearStrongKeyOnlyForger {m l q t : ℕ} {M Nonce : Type}
    (x : Fin l → Word m)
    (kernelSolver : (Fin l → ShareMatrix m q) → SessionMatrix m q)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce) :
    ROMSignature.Forger (Fin l → ShareMatrix m q) M (Signature m l q t Nonce)
      (LinetureQuery M Nonce) (LinetureDigest m l) where
  Coins := Unit
  coins := PMF.pure ()
  forge := fun pk _ ↦ do
    let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
    let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
    let K := kernelSolver pk
    let R := rightInvSolver pk
    let Ymsg : Matrix (Fin l) (Fin m) (ZMod 2) := Matrix.of dMsg.1
    return (m₁, {
      x := x
      psi := fun v ↦ stackTopBot (R * Ymsg) 0 + K * (dSess v).2
      nonce := r'
    })

/-- Query complexity of `linetureDirectLinearStrongKeyOnlyForger`: `0` signing queries and `t + 1`
hash queries. -/
theorem linetureDirectLinearStrongKeyOnlyForger_callBounded {m l q t : ℕ} {M Nonce : Type}
    (x : Fin l → Word m)
    (kernelSolver : (Fin l → ShareMatrix m q) → SessionMatrix m q)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce) :
    (linetureDirectLinearStrongKeyOnlyForger (m := m) (l := l) x kernelSolver
      rightInvSolver m₁ r').CallBounded 0 (t + 1) := by
  intro pk _
  let mkOut : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Signature m l q t Nonce :=
    fun dMsg dSess ↦
      (m₁, {
        x := x
        psi := fun v ↦ stackTopBot (rightInvSolver pk * Matrix.of dMsg.1) 0 +
          kernelSolver pk * (dSess v).2
        nonce := r'
      })
  exact ⟨isCostBounded_msgAndSessHash_signing m₁ r' mkOut,
    isCostBounded_msgAndSessHash_hash m₁ r' mkOut⟩

/-- **Polynomial-time linear-algebra key-only (`UF-CMA0`) break of BOTH Table 1 and Strengthened
LINEture**: whenever `kernelSolver` solves the public kernel system `Bᵢ K = 0, K_q = Iₘ` and
`rightInvSolver` solves `U_top * R = 1` on `skDist.support`, the `Classical.choose`-free
`0`-signing-query forger `linetureDirectLinearStrongKeyOnlyForger` wins `ROMSignature.ufCma0Game`
with probability **1** on BOTH `linetureROMScheme` and `linetureROMSchemeStrong`. -/
theorem lineture_directLinear_strong_ufCma0_break {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (x : Fin l → Word m)
    (kernelSolver : (Fin l → ShareMatrix m q) → SessionMatrix m q)
    (rightInvSolver : (Fin l → ShareMatrix m q) →
      Matrix (Fin (q - 1) × Fin m) (Fin l) (ZMod 2))
    (m₁ : M) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce))
    (hK : ∀ sk ∈ skDist.support,
      lastSessionBlock (by omega) (kernelSolver sk.publicKey) = 1 ∧
      ∀ i : Fin l, sk.publicKey i * kernelSolver sk.publicKey = 0)
    (hR : ∀ sk ∈ skDist.support,
      (Matrix.of fun i p ↦ evalSubMatrix (topShareBlocks (by omega) (sk.publicKey i)) (x i) p) *
        rightInvSolver sk.publicKey = 1) :
    ROMSignature.ufCma0Game (linetureROMScheme hq skDist ϖ₁Dist nonceDist)
      (linetureDirectLinearStrongKeyOnlyForger x kernelSolver rightInvSolver m₁ r')
      true = 1 ∧
    ROMSignature.ufCma0Game (linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist)
      (linetureDirectLinearStrongKeyOnlyForger x kernelSolver rightInvSolver m₁ r')
      true = 1 := by
  have hgame : ∀ (strong : Bool),
      ROMSignature.ufCma0Game
        (if strong then linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist
          else linetureROMScheme hq skDist ϖ₁Dist nonceDist)
        (linetureDirectLinearStrongKeyOnlyForger x kernelSolver rightInvSolver m₁ r')
        true = 1 := fun strong ↦
    ufCma0_msgAndSessHash_break_core hq m₁ r' skDist ϖ₁Dist nonceDist strong
      (fun pk msgHash sessHash ↦ {
        x := x
        psi := fun v ↦ stackTopBot (rightInvSolver pk * Matrix.of msgHash) 0 +
          kernelSolver pk * sessHash v
        nonce := r'
      })
      (fun _ _ _ ↦ rfl)
      (fun sk hsk msgHash sessHash ↦ by
        have hKsk := hK sk hsk
        have hforge := keyOnly_direct_linear_strong_forgery (by omega) sk.publicKey x
          (kernelSolver sk.publicKey) hKsk.1 hKsk.2 (rightInvSolver sk.publicKey) (hR sk hsk)
          msgHash sessHash r'
        cases strong
        · exact hforge.1
        · exact hforge.2)
  exact ⟨hgame false, hgame true⟩

/-- Explicit `Classical.choose`-free `ROMSignature.ufCma0Game` break with probability `1` against
BOTH Table 1 (`linetureROMScheme`) and strengthened LINEture (`linetureROMSchemeStrong`) on
`nondegenerateSecretParams` (`m = 2, l = 2, q = 3`). -/
theorem lineture_directLinear_strong_ufCma0_break_example {t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce] (m₁ : M) (r' : Fin t → Nonce)
    (ϖ₁Dist : PMF (GL (Fin 2) (ZMod 2))) (nonceDist : PMF (Fin t → Nonce)) :
    let K : SessionMatrix 2 3 := stackBlocks ![0, Matrix.of ![![0, 1], ![1, 1]], 1]
    let R : Matrix (Fin (3 - 1) × Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun (j, r) c ↦ if j = 1 ∧ r = c then 1 else 0
    ROMSignature.ufCma0Game
      (linetureROMScheme (by decide) (PMF.pure nondegenerateSecretParams) ϖ₁Dist nonceDist)
      (linetureDirectLinearStrongKeyOnlyForger (fun _ ↦ 0) (fun _ ↦ K) (fun _ ↦ R)
        m₁ r') true = 1 ∧
    ROMSignature.ufCma0Game
      (linetureROMSchemeStrong (by decide) (PMF.pure nondegenerateSecretParams) ϖ₁Dist nonceDist)
      (linetureDirectLinearStrongKeyOnlyForger (fun _ ↦ 0) (fun _ ↦ K) (fun _ ↦ R)
        m₁ r') true = 1 := by
  intro K R
  refine lineture_directLinear_strong_ufCma0_break (by decide) (fun _ ↦ 0) (fun _ ↦ K)
    (fun _ ↦ R) m₁ r' (PMF.pure nondegenerateSecretParams) ϖ₁Dist nonceDist
    (fun sk hsk ↦ by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hsk
      subst hsk
      exact nondegenerateSecretParams_kernel)
    (fun sk hsk ↦ by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hsk
      subst hsk
      exact nondegenerateSecretParams_topEval_rightInv)

/-- Non-constructive query-model selector of a bijective base session matrix `ψ₀` (guaranteed to
exist for every honest public key via `sk.sessionKey 1 0`). Because
`∃ ψ₀, ∀ i : Fin l, IsUnit (subDiffMat (B i * ψ₀))` is a simultaneous determinantal predicate over
`𝔽₂` rather than a linear system, `findBijectiveBaseSession` uses `Classical.choose` and is not
reduced to polynomial-time computation for arbitrary `l` (though random sampling remains practical
for small `l ≤ 16`). -/
noncomputable def findBijectiveBaseSession {m l q : ℕ} (B : Fin l → ShareMatrix m q) :
    SessionMatrix m q := by
  classical
  exact if h : ∃ ψ₀ : SessionMatrix m q, ∀ i : Fin l, IsUnit (subDiffMat (B i * ψ₀)) then
    Classical.choose h
  else 0

private lemma findBijectiveBaseSession_spec {m l q : ℕ} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) :
    ∀ i : Fin l, IsUnit (subDiffMat (sk.publicKey i * findBijectiveBaseSession sk.publicKey)) := by
  have hex : ∃ ψ₀ : SessionMatrix m q, ∀ i : Fin l, IsUnit (subDiffMat (sk.publicKey i * ψ₀)) := by
    refine ⟨sk.sessionKey 1 0, fun i ↦ ?_⟩
    rw [publicKey_mul_sessionKey]
    exact sharedSecret_isUnit_diffMat sk isUnit_one i
  have hdef : findBijectiveBaseSession sk.publicKey = Classical.choose hex := by
    classical
    simp only [findBijectiveBaseSession, hex, ↓reduceDIte]
  rw [hdef]
  exact Classical.choose_spec hex

/-- Query-model key-only (0-signing-query) `ROMSignature.Forger` against LINEture
(`CallBounded 0 (t + 1)`). Uses `findPublicKernelMatrix` (`𝔽₂` linear system) together with
the non-constructive `findBijectiveBaseSession` selector in `Cslib`'s query-bounded-only
`ROMSignature.ufCma0Game` (which imposes no runtime bound on `Forger`). -/
noncomputable def linetureKeyOnlyForger {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (m₁ : M) (r' : Fin t → Nonce) :
    ROMSignature.Forger (Fin l → ShareMatrix m q) M (Signature m l q t Nonce)
      (LinetureQuery M Nonce) (LinetureDigest m l) where
  Coins := Unit
  coins := PMF.pure ()
  forge := fun pk _ ↦ do
    let dMsg ← OracleComp.query (Sum.inr (LinetureQuery.msgHash m₁))
    let dSess ← liftHashQueryFin (fun v : Fin t ↦ LinetureQuery.sessionHash (r' v) m₁)
    let K := findPublicKernelMatrix pk
    let ψ₀ := findBijectiveBaseSession pk
    return (m₁, forgeFromKernelAndBase (by omega) pk K ψ₀ dMsg.1 (fun v ↦ (dSess v).2) r')

/-- Query complexity of `linetureKeyOnlyForger`: `0` signing queries and `t + 1` hash queries. -/
theorem linetureKeyOnlyForger_callBounded {m l q t : ℕ} {M Nonce : Type}
    (hq : 2 ≤ q) (m₁ : M) (r' : Fin t → Nonce) :
    (linetureKeyOnlyForger (m := m) (l := l) hq m₁ r').CallBounded 0 (t + 1) := by
  intro pk _
  let mkOut : LinetureDigest m l → (Fin t → LinetureDigest m l) → M × Signature m l q t Nonce :=
    fun dMsg dSess ↦
      (m₁, forgeFromKernelAndBase (by omega) pk (findPublicKernelMatrix pk)
        (findBijectiveBaseSession pk) dMsg.1 (fun v ↦ (dSess v).2) r')
  exact ⟨isCostBounded_msgAndSessHash_signing m₁ r' mkOut,
    isCostBounded_msgAndSessHash_hash m₁ r' mkOut⟩

/-- **Query-model Key-Only (`UF-CMA0`) Refutation of LINEture**:
`linetureKeyOnlyForger` (`CallBounded 0 (t + 1)`) makes **0** signing queries and wins
`Cslib`'s query-bounded-only `ROMSignature.ufCma0Game` on both `linetureROMScheme` and
`linetureROMSchemeStrong` with probability **1** for arbitrary `(m, l, q, t)` (`2 ≤ q`).
Note that `findBijectiveBaseSession` uses unbounded `Classical.choose` on the nonlinear
determinantal predicate `∃ ψ₀, ∀ i, IsUnit (subDiffMat (Bᵢ ψ₀))`, so this theorem captures
query-model key-only breakability (and practical sampling for small `l ≤ 16`) rather than an
asymptotically polynomial-time key-only break for general `l` (contrast the polynomial-time
refutations `lineture_eufCma_break`, `lineture_strong_eufCma_break`,
`lineture_directLinear_ufCma0_break`, and `lineture_directLinear_strong_ufCma0_break`). -/
theorem lineture_ufCma0_break {m l q t : ℕ} {M Nonce : Type}
    [DecidableEq M] [DecidableEq Nonce]
    (hq : 2 ≤ q) (m₁ : M) (r' : Fin t → Nonce)
    (skDist : PMF (SecretParams m l q hq))
    (ϖ₁Dist : PMF (GL (Fin m) (ZMod 2)))
    (nonceDist : PMF (Fin t → Nonce)) :
    ROMSignature.ufCma0Game (linetureROMScheme hq skDist ϖ₁Dist nonceDist)
      (linetureKeyOnlyForger hq m₁ r') true = 1 ∧
    ROMSignature.ufCma0Game (linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist)
      (linetureKeyOnlyForger hq m₁ r') true = 1 := by
  have hgame : ∀ (strong : Bool),
      ROMSignature.ufCma0Game
        (if strong then linetureROMSchemeStrong hq skDist ϖ₁Dist nonceDist
          else linetureROMScheme hq skDist ϖ₁Dist nonceDist)
        (linetureKeyOnlyForger hq m₁ r') true = 1 := fun strong ↦
    ufCma0_msgAndSessHash_break_core hq m₁ r' skDist ϖ₁Dist nonceDist strong
      (fun pk msgHash sessHash ↦ forgeFromKernelAndBase (by omega) pk
        (findPublicKernelMatrix pk) (findBijectiveBaseSession pk) msgHash sessHash r')
      (fun _ _ _ ↦ rfl)
      (fun sk _ msgHash sessHash ↦ by
        have hKspec := findPublicKernelMatrix_spec sk
        have hBaseSpec := findBijectiveBaseSession_spec sk
        have hforge := universal_forgery_from_kernel_and_base (by omega) sk.publicKey
          (findPublicKernelMatrix sk.publicKey) (findBijectiveBaseSession sk.publicKey)
          hKspec.1 hKspec.2 hBaseSpec msgHash sessHash r'
        cases strong
        · exact hforge.1
        · exact hforge.2)
  exact ⟨hgame false, hgame true⟩

end Papers.arxiv_2601_07071
