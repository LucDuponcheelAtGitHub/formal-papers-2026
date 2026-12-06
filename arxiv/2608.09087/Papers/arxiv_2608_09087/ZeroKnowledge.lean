module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09087.RangeCheckR1CS
public import PaperLib.Computability.Complexity.Groth16
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Zero-Knowledge Groth16 Security, Poseidon Non-Repudiation, and `ZMod 1009` Counterexamples

This module formalizes the Groth16 security properties (Proposition 6.2), Poseidon commitment
non-repudiation (Section 6.3 Step 4, Eq. (22), Section 9.3), and prime-field lifting analysis for
Section 6 of `arXiv:2608.09087v1` under standard Lean axioms:

1. **Bare paper circuit (`choleskyCertR1CS`) Groth16 security and `ZMod 1009` counterexamples**:
   over arbitrary fields with `2 ≠ 0`, `choleskyCertR1CS K params` satisfies algebraic completeness,
   AGM soundness over infinite fields and `ZMod p` (as an R1CS relation), and perfect
   zero-knowledge. However, over `ZMod 1009`:
   - `counterexample_prop_zk_soundness_zmod1009` exhibits two non-`PosDef` modular-wraparound
     forgeries (`badL31Int2` at `(α = 1, γ = 31)` and `badL2Int2` at `(α = 1, γ = 2)` with entries
     in `[0, 504]` and `(L i i)^2 ≠ 0` in `ZMod 1009`) that generate accepting Groth16 proofs across
     all valid trapdoors, refuting Section 6.3 Step 3 and Proposition 6.2 (ii) on the bare circuit.
   - `counterexample_prop_zk_completeness_zmod1009` exhibits an admissible configuration
     `(α = 11, γ = 1)` with `1 < gammaCert 11 (completeAdjacency 2)` where `11` is a quadratic
     non-residue modulo `1009`, refuting bare-Cholesky completeness (Proposition 6.2 (i)) over
     `ZMod p`.
2. **Repaired bit-decomposed `LDLᵀ` circuit (`choleskyRangeR1CS`) Groth16 security**:
   uniform/existential prime-field completeness (`choleskyRange_groth16_completeness_zmod`,
   `choleskyRange_groth16_uniform_completeness_zmod`) from `γ < gammaCert α A`, unconditional AGM
   spectral soundness over `ZMod p` under `PrimeBound K B scale p`
   (`choleskyRange_groth16_soundness_zmod`) deriving real positive definiteness without smuggled
   bounds, explicit Poseidon commitment binding and non-repudiation
   (`choleskyRange_groth16_nonrepudiation_zmod`), and perfect zero-knowledge.
3. **Concrete `K = 2, B = 2, scale = 1, t = 3, Rf = 1, Rp = 1, p = 1009` witnesses**:
   explicit positive witness (`concrete_K2_positive_witness_zmod1009`), non-repudiation witness
   (`concrete_K2_nonrepudiation_witness_zmod1009`), real negative witness
   (`concrete_K2_negative_witness_real`), and unforgeable `![1, 2, H_pub]` Groth16 soundness gap
   (`concrete_K2_soundness_gap_zmod1009`).
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix
open Computability

/-! ### Section 1: Bare `choleskyCertR1CS` Groth16 Security Properties -/

/-- Algebraic Groth16 completeness for `choleskyCertR1CS` over any field `F` with `2 ≠ 0`: any
valid Cholesky factor and width-`t ≥ 3` Poseidon sponge preimage over `F` admits a degree-bounded
quotient polynomial `h` whose Groth16 proof verifies for all randomizers `(r, s)`. -/
theorem choleskyCert_groth16_completeness_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (htd : td.Valid ((choleskyCertR1CS K params).toQAP pts))
    {A L : Matrix (Fin K) (Fin K) F} {α_self γ key H_pub : F}
    (htri : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    (hLL : L * Lᵀ = α_self • 1 + γ • fieldSymPart A)
    (hhash : poseidonSpongeHash params A γ key = H_pub) :
    ∃ h : Polynomial F, (∀ i ∈ h.support, i < choleskyCertConstraints K t Rf Rp) ∧ ∀ r s : F,
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td)
        ![α_self, γ, H_pub]
        (groth16Prove (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td)
          ![α_self, γ, H_pub] (choleskyCertWitness params A L α_self γ key) h r s) :=
  (choleskyCertR1CS K params).exists_groth16Proof_of_satisfies pts bp td htd
    (choleskyCertR1CS_satisfies_witness h2 params htri hdiag hLL hhash)

/-- AGM knowledge soundness for `choleskyCertR1CS` over any infinite field `F`. -/
theorem choleskyCert_groth16_soundness_infinite {F : Type*} [Field F] [Infinite F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (prover : Groth16AlgProver F (choleskyCertConstraints K t Rf Rp) 3
      (choleskyCertNumWit K t Rf Rp))
    (x : Fin 3 → F)
    (hall : ∀ td : Groth16Trapdoor F, td.Valid ((choleskyCertR1CS K params).toQAP pts) →
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td))) :
    (choleskyCertR1CS K params).Satisfies x prover.extractedWitness :=
  prover.satisfies_extractedWitness_of_infinite bp (choleskyCertR1CS K params) pts x hall

/-- Quantitative finite-field AGM soundness gap for `choleskyCertR1CS` over `ZMod p`. -/
theorem choleskyCert_groth16_soundness_gap_zmod {p K t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyCertConstraints K t Rf Rp) 3
      (choleskyCertNumWit K t Rf Rp))
    {x : Fin 3 → ZMod p} (hx : x ∉ (choleskyCertR1CS K params).language) :
    Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyCertR1CS K params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td))} ≤
      (2 * choleskyCertConstraints K t Rf Rp + 7) * p ^ 4 := by
  simpa [ZMod.card p] using
    prover.natCard_verify_le_of_notMem_language bp (choleskyCertR1CS K params) pts hx

/-- Real-valued soundness error fraction for `choleskyCertR1CS` over `ZMod p`. -/
theorem choleskyCert_groth16_soundness_ratio_zmod {p K t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyCertConstraints K t Rf Rp) 3
      (choleskyCertNumWit K t Rf Rp))
    (hpm : choleskyCertConstraints K t Rf Rp < p)
    {x : Fin 3 → ZMod p} (hx : x ∉ (choleskyCertR1CS K params).language) :
    (Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyCertR1CS K params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td))} : ℝ) /
      (Nat.card {td : Groth16Trapdoor (ZMod p) //
        td.Valid ((choleskyCertR1CS K params).toQAP pts)} : ℝ) ≤
      ((2 * choleskyCertConstraints K t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 2 /
        (((p - 1 : ℕ) : ℝ) ^ 2 * ((p - choleskyCertConstraints K t Rf Rp : ℕ) : ℝ)) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp_prime.one_lt)
  have hpm_pos : (0 : ℝ) < ((p - choleskyCertConstraints K t Rf Rp : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpm)
  have hle_nat := choleskyCert_groth16_soundness_gap_zmod params pts bp prover hx
  have hle_real : (Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyCertR1CS K params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td))} : ℝ) ≤
      ((2 * choleskyCertConstraints K t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 4 := by
    exact_mod_cast hle_nat
  rw [Groth16Trapdoor.natCard_valid, ZMod.card p]
  push_cast
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 *
      ((p - choleskyCertConstraints K t Rf Rp : ℕ) : ℝ) := by positivity
  calc _ ≤ ((2 * choleskyCertConstraints K t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 4 /
        ((p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 *
          ((p - choleskyCertConstraints K t Rf Rp : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hle_real hden_pos.le
    _ = (2 * (choleskyCertConstraints K t Rf Rp : ℝ) + 7) * (p : ℝ) ^ 2 /
        (((p - 1 : ℕ) : ℝ) ^ 2 * ((p - choleskyCertConstraints K t Rf Rp : ℕ) : ℝ)) := by
        push_cast; field_simp [hp_pos.ne', hp1_pos.ne', hpm_pos.ne']

/-- Deterministic finite-field AGM witness extraction for `choleskyCertR1CS` over `ZMod p`. -/
theorem choleskyCert_groth16_soundness_zmod {p K t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyCertConstraints K t Rf Rp) 3
      (choleskyCertNumWit K t Rf Rp))
    (x : Fin 3 → ZMod p)
    (hcard : (2 * choleskyCertConstraints K t Rf Rp + 7) * p ^ 4 <
      p ^ 2 * (p - 1) ^ 2 * (p - choleskyCertConstraints K t Rf Rp))
    (hall : ∀ td : Groth16Trapdoor (ZMod p), td.Valid ((choleskyCertR1CS K params).toQAP pts) →
      groth16Verify bp (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td))) :
    (choleskyCertR1CS K params).Satisfies x prover.extractedWitness :=
  prover.satisfies_extractedWitness_of_forall_valid bp (choleskyCertR1CS K params) pts x
    (by simpa [ZMod.card p] using hcard) hall

/-- Perfect zero-knowledge (proof-set equality, Proposition 6.2 (iii)) for
`choleskyCertR1CS`. -/
theorem choleskyCert_groth16_zeroKnowledge_range {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) (h : Polynomial F)
    (hdeg : ∀ i ∈ h.support, i < choleskyCertConstraints K t Rf Rp)
    (htarg : ((choleskyCertR1CS K params).toQAP pts).targetPoly x w =
      h * ((choleskyCertR1CS K params).toQAP pts).vanishingPoly) :
    Set.range (fun rs : F × F ↦
      groth16Prove (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td) x w h rs.1 rs.2) =
    Set.range (fun uv : F × F ↦
      groth16Simulate bp ((choleskyCertR1CS K params).toQAP pts) td x uv.1 uv.2) :=
  range_groth16Prove_eq_range_simulate bp ((choleskyCertR1CS K params).toQAP pts) td hδ x w h
    hdeg htarg

/-- Perfect zero-knowledge (distributional cardinality equality, Proposition 6.2 (iii)) for
`choleskyCertR1CS`. -/
theorem choleskyCert_groth16_zeroKnowledge_card {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) (h : Polynomial F)
    (hdeg : ∀ i ∈ h.support, i < choleskyCertConstraints K t Rf Rp)
    (htarg : ((choleskyCertR1CS K params).toQAP pts).targetPoly x w =
      h * ((choleskyCertR1CS K params).toQAP pts).vanishingPoly)
    (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td)
        x w h rs.1 rs.2)} =
    Nat.card {uv : F × F //
      P (groth16Simulate bp ((choleskyCertR1CS K params).toQAP pts) td x uv.1 uv.2)} :=
  natCard_groth16Prove_eq_simulate bp ((choleskyCertR1CS K params).toQAP pts) td hδ x w h
    hdeg htarg P

/-- Perfect witness indistinguishability for `choleskyCertR1CS`. -/
theorem choleskyCert_groth16_witness_indistinguishability {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyCertConstraints K t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    {w₁ w₂ : Fin (choleskyCertNumWit K t Rf Rp) → F} {h₁ h₂ : Polynomial F}
    (hdeg₁ : ∀ i ∈ h₁.support, i < choleskyCertConstraints K t Rf Rp)
    (htarg₁ : ((choleskyCertR1CS K params).toQAP pts).targetPoly x w₁ =
      h₁ * ((choleskyCertR1CS K params).toQAP pts).vanishingPoly)
    (hdeg₂ : ∀ i ∈ h₂.support, i < choleskyCertConstraints K t Rf Rp)
    (htarg₂ : ((choleskyCertR1CS K params).toQAP pts).targetPoly x w₂ =
      h₂ * ((choleskyCertR1CS K params).toQAP pts).vanishingPoly)
    (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td)
        x w₁ h₁ rs.1 rs.2)} =
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyCertR1CS K params).toQAP pts) td)
        x w₂ h₂ rs.1 rs.2)} :=
  natCard_groth16Prove_eq_of_witnesses bp ((choleskyCertR1CS K params).toQAP pts) td hδ x
    hdeg₁ htarg₁ hdeg₂ htarg₂ P

/-! ### Section 2: Repaired `choleskyRangeR1CS` Groth16 Completeness, Soundness, Zero-Knowledge -/

/-- **Repaired Groth16 completeness over `ZMod p` (Proposition 6.2 (i))**: for any scaled integer
configuration `(α_int, γ_int, A_int)` satisfying `γ_real < gammaCert α_real A_real` (for
`2 ≤ K`, `0 < scale`, `A_int` nonnegative zero-diagonal with row sums `scale`), there exists a
bit-width threshold `B₀` such that for every `B ≥ B₀`, every prime `p`, every Poseidon parameter set
`params`, every QAP evaluation map and bilinear pairing, and every valid Groth16 trapdoor, an R1CS
witness and accepting Groth16 proof exist for all randomizers `(r, s)`. -/
theorem choleskyRange_groth16_completeness_zmod {K scale : ℕ} (hK : 2 ≤ K) (hscale : 0 < scale)
    {α_int γ_int : ℤ} {A_int : Matrix (Fin K) (Fin K) ℤ}
    (hα_lo : 1 ≤ α_int) (hγ_lo : 0 ≤ γ_int)
    (hA_lo : ∀ i j, 0 ≤ A_int i j) (hA_diag : ∀ i, A_int i i = 0)
    (hA_row : ∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ))
    (hlt : ((γ_int : ℝ) / (scale : ℝ)) < gammaCert ((α_int : ℝ) / (scale : ℝ))
      ((scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ))) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ {p t Rf Rp : ℕ} [Fact (Nat.Prime p)]
      {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
      [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
      (params : PoseidonParams (ZMod p) t Rf Rp)
      (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
      (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ) (td : Groth16Trapdoor (ZMod p))
      (_htd : td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts)) (key : ZMod p),
      let H_pub :=
        poseidonSpongeHash params (A_int.map (Int.cast : ℤ → ZMod p)) (γ_int : ZMod p) key
      ∃ (w : Fin (choleskyRangeNumWit K B t Rf Rp) → ZMod p) (h : Polynomial (ZMod p)),
        extractRangeA w = A_int.map (Int.cast : ℤ → ZMod p) ∧
        extractRangeKey w = key ∧
        (choleskyRangeR1CS K B scale params).Satisfies
          ![(α_int : ZMod p), (γ_int : ZMod p), H_pub] w ∧
        (∀ i ∈ h.support, i < choleskyRangeConstraints K B t Rf Rp) ∧ ∀ r s : ZMod p,
          groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
            ![(α_int : ZMod p), (γ_int : ZMod p), H_pub]
            (groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
              ![(α_int : ZMod p), (γ_int : ZMod p), H_pub] w h r s) := by
  obtain ⟨B₀, hB₀⟩ := exists_ldlt_witness_of_lt_gammaCert hK hscale hα_lo hγ_lo hA_lo hA_diag
    hA_row hlt
  refine ⟨B₀, fun B hB {p t Rf Rp} _ {G₁ G₂ Gₜ} _ _ _ _ _ _ params pts bp td htd key ↦ ?_⟩
  obtain ⟨q_int, L_int, d_int, hα, hγ, hA, hq, hd, hL_tri, hLD, hL_off, hldlt⟩ := hB₀ B hB
  let w := choleskyRangeWitness (B := B) scale params A_int L_int d_int q_int α_int γ_int key
  have hSat := choleskyRangeR1CS_satisfies_witness (F := ZMod p) (B := B) params (key := key)
    hα.1 hα.2 hγ.1 hγ.2 hq.1 hq.2 (fun k ↦ (hd k).1) (fun k ↦ (hd k).2)
    (fun i j ↦ (hA i j).1) (fun i j ↦ (hA i j).2) hA_diag hA_row hL_tri
    (fun i ↦ (hLD i).1) (fun i ↦ (hLD i).2)
    (fun i j hij ↦ (hL_off i j hij).1) (fun i j hij ↦ (hL_off i j hij).2) hldlt rfl
  obtain ⟨h, hdeg, hver⟩ := (choleskyRangeR1CS K B scale params).exists_groth16Proof_of_satisfies
    pts bp td htd hSat
  exact ⟨w, h, by simp [w], by simp [w], hSat, hdeg, hver⟩

/-- Explicit uniform bit-width Groth16 completeness over `ZMod p` for `B_in`-bounded inputs:
any `B ≥ choleskyRangeUniformBitWidth K B_in scale` uniformly accommodates every valid
`B_in`-bit configuration with `γ_real < gammaCert α_real A_real`. -/
theorem choleskyRange_groth16_uniform_completeness_zmod {K B_in scale B : ℕ} (hK : 2 ≤ K)
    (hscale : 0 < scale) (hB : choleskyRangeUniformBitWidth K B_in scale ≤ B)
    {α_int γ_int : ℤ} {A_int : Matrix (Fin K) (Fin K) ℤ}
    (hα_lo : 1 ≤ α_int) (hα_hi : α_int ≤ (2 ^ B_in : ℤ))
    (hγ_lo : 0 ≤ γ_int) (hγ_hi : γ_int < (2 ^ B_in : ℤ))
    (hA_lo : ∀ i j, 0 ≤ A_int i j) (hA_hi : ∀ i j, A_int i j < (2 ^ B_in : ℤ))
    (hA_diag : ∀ i, A_int i i = 0) (hA_row : ∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ))
    (hlt : ((γ_int : ℝ) / (scale : ℝ)) < gammaCert ((α_int : ℝ) / (scale : ℝ))
      ((scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)))
    {p t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ) (td : Groth16Trapdoor (ZMod p))
    (htd : td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts)) (key : ZMod p) :
    let H_pub :=
      poseidonSpongeHash params (A_int.map (Int.cast : ℤ → ZMod p)) (γ_int : ZMod p) key
    ∃ (w : Fin (choleskyRangeNumWit K B t Rf Rp) → ZMod p) (h : Polynomial (ZMod p)),
      extractRangeA w = A_int.map (Int.cast : ℤ → ZMod p) ∧
      extractRangeKey w = key ∧
      (choleskyRangeR1CS K B scale params).Satisfies
        ![(α_int : ZMod p), (γ_int : ZMod p), H_pub] w ∧
      (∀ i ∈ h.support, i < choleskyRangeConstraints K B t Rf Rp) ∧ ∀ r s : ZMod p,
        groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
          ![(α_int : ZMod p), (γ_int : ZMod p), H_pub]
          (groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
            ![(α_int : ZMod p), (γ_int : ZMod p), H_pub] w h r s) := by
  obtain ⟨q_int, L_int, d_int, hα, hγ, hA, hq, hd, hL_tri, hLD, hL_off, hldlt⟩ :=
    exists_uniform_ldlt_witness_of_lt_gammaCert hK hscale hα_lo hα_hi hγ_lo hγ_hi hA_lo hA_hi
      hA_diag hA_row hlt B hB
  let w := choleskyRangeWitness (B := B) scale params A_int L_int d_int q_int α_int γ_int key
  have hSat := choleskyRangeR1CS_satisfies_witness (F := ZMod p) (B := B) params (key := key)
    hα.1 hα.2 hγ.1 hγ.2 hq.1 hq.2 (fun k ↦ (hd k).1) (fun k ↦ (hd k).2)
    (fun i j ↦ (hA i j).1) (fun i j ↦ (hA i j).2) hA_diag hA_row hL_tri
    (fun i ↦ (hLD i).1) (fun i ↦ (hLD i).2)
    (fun i j hij ↦ (hL_off i j hij).1) (fun i j hij ↦ (hL_off i j hij).2) hldlt rfl
  obtain ⟨h, hdeg, hver⟩ := (choleskyRangeR1CS K B scale params).exists_groth16Proof_of_satisfies
    pts bp td htd hSat
  exact ⟨w, h, by simp [w], by simp [w], hSat, hdeg, hver⟩

/-- Quantitative finite-field AGM soundness gap for `choleskyRangeR1CS` over `ZMod p`. -/
theorem choleskyRange_groth16_soundness_gap_zmod {p K B scale t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyRangeConstraints K B t Rf Rp) 3
      (choleskyRangeNumWit K B t Rf Rp))
    {x : Fin 3 → ZMod p} (hx : x ∉ (choleskyRangeR1CS K B scale params).language) :
    Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td))} ≤
      (2 * choleskyRangeConstraints K B t Rf Rp + 7) * p ^ 4 := by
  simpa [ZMod.card p] using
    prover.natCard_verify_le_of_notMem_language bp (choleskyRangeR1CS K B scale params) pts hx

/-- Real-valued soundness error fraction for `choleskyRangeR1CS` over `ZMod p`. -/
theorem choleskyRange_groth16_soundness_ratio_zmod {p K B scale t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyRangeConstraints K B t Rf Rp) 3
      (choleskyRangeNumWit K B t Rf Rp))
    (hpm : choleskyRangeConstraints K B t Rf Rp < p)
    {x : Fin 3 → ZMod p} (hx : x ∉ (choleskyRangeR1CS K B scale params).language) :
    (Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td))} : ℝ) /
      (Nat.card {td : Groth16Trapdoor (ZMod p) //
        td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts)} : ℝ) ≤
      ((2 * choleskyRangeConstraints K B t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 2 /
        (((p - 1 : ℕ) : ℝ) ^ 2 * ((p - choleskyRangeConstraints K B t Rf Rp : ℕ) : ℝ)) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp_prime.one_lt)
  have hpm_pos : (0 : ℝ) < ((p - choleskyRangeConstraints K B t Rf Rp : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpm)
  have hle_nat := choleskyRange_groth16_soundness_gap_zmod params pts bp prover hx (scale := scale)
  have hle_real : (Nat.card {td : Groth16Trapdoor (ZMod p) //
      td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts) ∧
      groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td) x
        (prover.eval (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td))} : ℝ) ≤
      ((2 * choleskyRangeConstraints K B t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 4 := by
    exact_mod_cast hle_nat
  rw [Groth16Trapdoor.natCard_valid, ZMod.card p]
  push_cast
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 *
      ((p - choleskyRangeConstraints K B t Rf Rp : ℕ) : ℝ) := by positivity
  calc _ ≤ ((2 * choleskyRangeConstraints K B t Rf Rp + 7 : ℕ) : ℝ) * (p : ℝ) ^ 4 /
        ((p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 *
          ((p - choleskyRangeConstraints K B t Rf Rp : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hle_real hden_pos.le
    _ = (2 * (choleskyRangeConstraints K B t Rf Rp : ℝ) + 7) * (p : ℝ) ^ 2 /
        (((p - 1 : ℕ) : ℝ) ^ 2 * ((p - choleskyRangeConstraints K B t Rf Rp : ℕ) : ℝ)) := by
        push_cast; field_simp [hp_pos.ne', hp1_pos.ne', hpm_pos.ne']

/-- **Repaired prime-field AGM spectral soundness (Proposition 6.2 (ii))**: under
`PrimeBound K B scale p` and Groth16 threshold
`(2 * m + 7) * p ^ 4 < p ^ 2 * (p - 1) ^ 2 * (p - m)`,
any algebraic prover over `ZMod p` passing verification across all valid trapdoors for
`![α_p, γ_p, H_pub]` satisfies `choleskyRangeR1CS` and lifts unconditionally (with zero external
oracle hypotheses) to an integer matrix `A_int` whose rescaling `A_real = scale⁻¹ • A_int` is
admissible with `0 < α_real`, `0 ≤ γ_real`, `(α_real • 1 + γ_real • symPart A_real).PosDef`,
`γ_real < gammaCert α_real A_real`, and
`poseidonSpongeHash params (extractRangeA prover.extractedWitness) γ_p ... = H_pub`. -/
theorem choleskyRange_groth16_soundness_zmod {p K B scale t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    (hK : 2 ≤ K) (hscale : 0 < scale) (hp : PrimeBound K B scale p)
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyRangeConstraints K B t Rf Rp) 3
      (choleskyRangeNumWit K B t Rf Rp))
    (α_p γ_p H_pub : ZMod p)
    (hcard : (2 * choleskyRangeConstraints K B t Rf Rp + 7) * p ^ 4 <
      p ^ 2 * (p - 1) ^ 2 * (p - choleskyRangeConstraints K B t Rf Rp))
    (hall : ∀ td : Groth16Trapdoor (ZMod p),
      td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts) →
      groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        ![α_p, γ_p, H_pub]
        (prover.eval (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td))) :
    let α_int : ℤ := (ZMod.val α_p : ℤ)
    let γ_int : ℤ := (ZMod.val γ_p : ℤ)
    (choleskyRangeR1CS K B scale params).Satisfies ![α_p, γ_p, H_pub] prover.extractedWitness ∧
    ∃ A_int : Matrix (Fin K) (Fin K) ℤ,
      let α_real : ℝ := (α_int : ℝ) / (scale : ℝ)
      let γ_real : ℝ := (γ_int : ℝ) / (scale : ℝ)
      let A_real : Matrix (Fin K) (Fin K) ℝ := (scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
      (1 ≤ α_int ∧ α_int ≤ (2 ^ B : ℤ)) ∧
      (0 ≤ γ_int ∧ γ_int < (2 ^ B : ℤ)) ∧
      (∀ i j, 0 ≤ A_int i j ∧ A_int i j < (2 ^ B : ℤ)) ∧
      (∀ i, A_int i i = 0) ∧
      (∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ)) ∧
      A_int.map (Int.cast : ℤ → ZMod p) = extractRangeA prover.extractedWitness ∧
      0 < α_real ∧ 0 ≤ γ_real ∧
      IsAdmissibleAdjacency A_real ∧
      (α_real • (1 : Matrix (Fin K) (Fin K) ℝ) + γ_real • symPart A_real).PosDef ∧
      γ_real < gammaCert α_real A_real ∧
      poseidonSpongeHash params (extractRangeA prover.extractedWitness) γ_p
        (extractRangeKey prover.extractedWitness) = H_pub := by
  have hSat := prover.satisfies_extractedWitness_of_forall_valid bp
    (choleskyRangeR1CS K B scale params) pts ![α_p, γ_p, H_pub]
    (by simpa [ZMod.card p] using hcard) hall
  exact ⟨hSat, zmod_choleskyRange_lift hK hscale hp params hSat⟩

/-- **Commitment binding and non-repudiation (Section 6.3 Step 4, Eq. (22), Proposition 6.2,
Section 9.3)**: given a public commitment `H_pub = poseidonSpongeHash params A₀ γ₀ key₀` and an
explicit `PoseidonBindingAt` collision-resistance hypothesis at `(A₀, γ₀, key₀)` and the extracted
opening `(extractRangeA prover.extractedWitness, γ_p, extractRangeKey prover.extractedWitness)`,
any algebraic prover passing Groth16 verification across all valid trapdoors under `PrimeBound`
must open to `(A₀, γ₀)` without substituting `A₀` or `γ₀`, and certifies
`γ_real < gammaCert α_real A_real`. -/
theorem choleskyRange_groth16_nonrepudiation_zmod {p K B scale t Rf Rp : ℕ} [Fact (Nat.Prime p)]
    (hK : 2 ≤ K) (hscale : 0 < scale) (hp : PrimeBound K B scale p)
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂] [AddCommGroup Gₜ] [Module (ZMod p) Gₜ]
    (params : PoseidonParams (ZMod p) t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ ZMod p)
    (bp : BilinearPairing (ZMod p) G₁ G₂ Gₜ)
    (prover : Groth16AlgProver (ZMod p) (choleskyRangeConstraints K B t Rf Rp) 3
      (choleskyRangeNumWit K B t Rf Rp))
    (A₀ : Matrix (Fin K) (Fin K) (ZMod p)) (α_p γ₀ γ_p key₀ : ZMod p)
    (hcard : (2 * choleskyRangeConstraints K B t Rf Rp + 7) * p ^ 4 <
      p ^ 2 * (p - 1) ^ 2 * (p - choleskyRangeConstraints K B t Rf Rp))
    (hbind : PoseidonBindingAt params A₀ (extractRangeA prover.extractedWitness) γ₀ γ_p key₀
      (extractRangeKey prover.extractedWitness))
    (hall : ∀ td : Groth16Trapdoor (ZMod p),
      td.Valid ((choleskyRangeR1CS K B scale params).toQAP pts) →
      groth16Verify bp (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        ![α_p, γ_p, poseidonSpongeHash params A₀ γ₀ key₀]
        (prover.eval (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td))) :
    let α_int : ℤ := (ZMod.val α_p : ℤ)
    let γ_int : ℤ := (ZMod.val γ₀ : ℤ)
    extractRangeA prover.extractedWitness = A₀ ∧
    γ_p = γ₀ ∧
    ∃ A_int : Matrix (Fin K) (Fin K) ℤ,
      let α_real : ℝ := (α_int : ℝ) / (scale : ℝ)
      let γ_real : ℝ := (γ_int : ℝ) / (scale : ℝ)
      let A_real : Matrix (Fin K) (Fin K) ℝ := (scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
      A_int.map (Int.cast : ℤ → ZMod p) = A₀ ∧
      IsAdmissibleAdjacency A_real ∧
      (α_real • (1 : Matrix (Fin K) (Fin K) ℝ) + γ_real • symPart A_real).PosDef ∧
      γ_real < gammaCert α_real A_real := by
  obtain ⟨_, A_int, _, _, _, _, _, hAmap, _, _, hAdm, hpd, hcert, hhash⟩ :=
    choleskyRange_groth16_soundness_zmod hK hscale hp params pts bp prover α_p γ_p
      (poseidonSpongeHash params A₀ γ₀ key₀) hcard hall
  rw [poseidonBindingAt_def] at hbind
  obtain ⟨hAeq, hγeq⟩ := hbind hhash
  refine ⟨hAeq, hγeq, A_int, hAmap.trans hAeq, hAdm, ?_, ?_⟩
  · simpa [hγeq] using hpd
  · simpa [hγeq] using hcert

/-- Perfect zero-knowledge (proof-set equality, Proposition 6.2 (iii)) for
`choleskyRangeR1CS`. -/
theorem choleskyRange_groth16_zeroKnowledge_range {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K B scale t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    (w : Fin (choleskyRangeNumWit K B t Rf Rp) → F) (h : Polynomial F)
    (hdeg : ∀ i ∈ h.support, i < choleskyRangeConstraints K B t Rf Rp)
    (htarg : ((choleskyRangeR1CS K B scale params).toQAP pts).targetPoly x w =
      h * ((choleskyRangeR1CS K B scale params).toQAP pts).vanishingPoly) :
    Set.range (fun rs : F × F ↦
      groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        x w h rs.1 rs.2) =
    Set.range (fun uv : F × F ↦
      groth16Simulate bp ((choleskyRangeR1CS K B scale params).toQAP pts) td x uv.1 uv.2) :=
  range_groth16Prove_eq_range_simulate bp ((choleskyRangeR1CS K B scale params).toQAP pts)
    td hδ x w h hdeg htarg

/-- Perfect zero-knowledge (distributional cardinality equality, Proposition 6.2 (iii)) for
`choleskyRangeR1CS`. -/
theorem choleskyRange_groth16_zeroKnowledge_card {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K B scale t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    (w : Fin (choleskyRangeNumWit K B t Rf Rp) → F) (h : Polynomial F)
    (hdeg : ∀ i ∈ h.support, i < choleskyRangeConstraints K B t Rf Rp)
    (htarg : ((choleskyRangeR1CS K B scale params).toQAP pts).targetPoly x w =
      h * ((choleskyRangeR1CS K B scale params).toQAP pts).vanishingPoly)
    (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        x w h rs.1 rs.2)} =
    Nat.card {uv : F × F //
      P (groth16Simulate bp ((choleskyRangeR1CS K B scale params).toQAP pts) td x uv.1 uv.2)} :=
  natCard_groth16Prove_eq_simulate bp ((choleskyRangeR1CS K B scale params).toQAP pts)
    td hδ x w h hdeg htarg P

/-- Perfect witness indistinguishability for `choleskyRangeR1CS`. -/
theorem choleskyRange_groth16_witness_indistinguishability {F : Type*} [Field F]
    {G₁ G₂ Gₜ : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] {K B scale t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp)
    (pts : Fin (choleskyRangeConstraints K B t Rf Rp) ↪ F) (bp : BilinearPairing F G₁ G₂ Gₜ)
    (td : Groth16Trapdoor F) (hδ : td.δ ≠ 0) (x : Fin 3 → F)
    {w₁ w₂ : Fin (choleskyRangeNumWit K B t Rf Rp) → F} {h₁ h₂ : Polynomial F}
    (hdeg₁ : ∀ i ∈ h₁.support, i < choleskyRangeConstraints K B t Rf Rp)
    (htarg₁ : ((choleskyRangeR1CS K B scale params).toQAP pts).targetPoly x w₁ =
      h₁ * ((choleskyRangeR1CS K B scale params).toQAP pts).vanishingPoly)
    (hdeg₂ : ∀ i ∈ h₂.support, i < choleskyRangeConstraints K B t Rf Rp)
    (htarg₂ : ((choleskyRangeR1CS K B scale params).toQAP pts).targetPoly x w₂ =
      h₂ * ((choleskyRangeR1CS K B scale params).toQAP pts).vanishingPoly)
    (P : Groth16Proof G₁ G₂ → Prop) :
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        x w₁ h₁ rs.1 rs.2)} =
    Nat.card {rs : F × F //
      P (groth16Prove (groth16Setup bp ((choleskyRangeR1CS K B scale params).toQAP pts) td)
        x w₂ h₂ rs.1 rs.2)} :=
  natCard_groth16Prove_eq_of_witnesses bp ((choleskyRangeR1CS K B scale params).toQAP pts)
    td hδ x hdeg₁ htarg₁ hdeg₂ htarg₂ P

/-! ### Section 3: Concrete `ZMod 1009` Counterexamples and Repaired `K = 2` Witnesses -/

/-- Primality fact for the concrete finite field `ZMod 1009`. -/
scoped instance instFactPrime1009 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

open scoped Papers.arxiv_2608_09087

/-- Distinct QAP evaluation nodes `0, 1, …, 202` in `ZMod 1009` for `choleskyCertR1CS 2` with
`t = 3, Rf = 1, Rp = 1`. -/
@[nolint defsWithUnderscore]
def choleskyCertPts1009 : Fin (choleskyCertConstraints 2 3 1 1) ↪ ZMod 1009 :=
  ⟨fun q ↦ (q.1 : ZMod 1009), fun q₁ q₂ h ↦ by
    ext
    have hlt1 : q₁.1 < 1009 := lt_trans q₁.2
      (by rw [choleskyCertConstraints_def, poseidonConstraints_def]; decide)
    have hlt2 : q₂.1 < 1009 := lt_trans q₂.2
      (by rw [choleskyCertConstraints_def, poseidonConstraints_def]; decide)
    have hval := congr_arg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval⟩

/-- Distinct QAP evaluation nodes `0, 1, …, 257` in `ZMod 1009` for `choleskyRangeR1CS 2 2 1` with
`t = 3, Rf = 1, Rp = 1`. -/
@[nolint defsWithUnderscore]
def choleskyRangePts1009 : Fin (choleskyRangeConstraints 2 2 3 1 1) ↪ ZMod 1009 :=
  ⟨fun q ↦ (q.1 : ZMod 1009), fun q₁ q₂ h ↦ by
    ext
    have hlt1 : q₁.1 < 1009 := lt_trans q₁.2
      (by rw [choleskyRangeConstraints_def, poseidonConstraints_def]; decide)
    have hlt2 : q₂.1 < 1009 := lt_trans q₂.2
      (by rw [choleskyRangeConstraints_def, poseidonConstraints_def]; decide)
    have hval := congr_arg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval⟩

/-- Integer adjacency matrix `![![0, 1], ![1, 0]]` representing `completeAdjacency 2`. -/
@[nolint defsWithUnderscore]
def completeAdjInt2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `completeAdjInt2`. -/
@[simp] theorem completeAdjInt2_apply (i j : Fin 2) :
    completeAdjInt2 i j = if i = j then 0 else 1 := by rfl

/-- Forgery lower-triangular factor `![![1, 0], ![31, 7]]` satisfying
`L * Lᵀ ≡ 1 • I₂ + 31 • symPart(completeAdjInt2) (mod 1009)` despite `γ = 31 > 1 = γ_cert`. -/
@[nolint defsWithUnderscore]
def badL31Int2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 31 else 7)

/-- Entrywise evaluation of `badL31Int2`. -/
@[simp] theorem badL31Int2_apply (i j : Fin 2) :
    badL31Int2 i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 31 else 7) := by rfl

/-- Forgery lower-triangular factor `![![1, 0], ![2, 260]]` with all entries in `[0, 504]`
(small positive signed-embedding pivots with `L_{ii}^2 ≠ 0 (mod 1009)`) satisfying
`L * Lᵀ ≡ 1 • I₂ + 2 • symPart(completeAdjInt2) (mod 1009)` despite `γ = 2 > 1 = γ_cert`. -/
@[nolint defsWithUnderscore]
def badL2Int2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 2 else 260)

/-- Entrywise evaluation of `badL2Int2`. -/
@[simp] theorem badL2Int2_apply (i j : Fin 2) :
    badL2Int2 i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 2 else 260) := by rfl

/-- Lower-triangular `LDLᵀ` factor `![![2, 0], ![1, 1]]` for `K = 2, α = 2, γ = 1, scale = 1`. -/
@[nolint defsWithUnderscore]
def choleskyRangeLInt2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 0) else 1

/-- Entrywise evaluation of `choleskyRangeLInt2`. -/
@[simp] theorem choleskyRangeLInt2_apply (i j : Fin 2) :
    choleskyRangeLInt2 i j = if i = 0 then (if j = 0 then 2 else 0) else 1 := by rfl

/-- Diagonal `LDLᵀ` vector `![1, 3]` for `K = 2, α = 2, γ = 1, scale = 1`. -/
@[nolint defsWithUnderscore]
def choleskyRangeDInt2 : Fin 2 → ℤ := ![1, 3]

private lemma completeAdjInt2_map_real :
    completeAdjInt2.map (Int.cast : ℤ → ℝ) = completeAdjacency 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply, completeAdjacency_apply]

/-- **Counterexample to Section 6.3 Step 3 and Proposition 6.2 (ii) over `ZMod 1009`**:
on the bare circuit `choleskyCertR1CS 2 params` with admissible `A = completeAdjacency 2`
(`gammaCert 1 A = 1`), both unstable configurations `(α = 1, γ = 31)` via `badL31Int2` and
`(α = 1, γ = 2)` via `badL2Int2` (whose entries all lie in the positive signed-embedding range
`[0, 504]` with `(L i i : ZMod 1009)^2 ≠ 0`) fail real positive definiteness and `γ < gammaCert`,
yet satisfy `choleskyCertR1CS 2 params` and produce accepting Groth16 proofs for **every** valid
`Groth16Trapdoor (ZMod 1009)`. -/
theorem counterexample_prop_zk_soundness_zmod1009
    (params : PoseidonParams (ZMod 1009) 3 1 1) (key : ZMod 1009)
    (td : Groth16Trapdoor (ZMod 1009))
    (htd : td.Valid ((choleskyCertR1CS 2 params).toQAP choleskyCertPts1009)) :
    let A_p := completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)
    let L31_p := badL31Int2.map (Int.cast : ℤ → ZMod 1009)
    let L2_p := badL2Int2.map (Int.cast : ℤ → ZMod 1009)
    let H31 := poseidonSpongeHash params A_p 31 key
    let H2 := poseidonSpongeHash params A_p 2 key
    IsAdmissibleAdjacency (completeAdjacency 2) ∧
    (¬ ((31 : ℝ) < gammaCert 1 (completeAdjacency 2)) ∧
      ¬ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (31 : ℝ) • symPart (completeAdjacency 2)).PosDef) ∧
    (¬ ((2 : ℝ) < gammaCert 1 (completeAdjacency 2)) ∧
      ¬ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 : ℝ) • symPart (completeAdjacency 2)).PosDef) ∧
    ((∀ i j, 0 ≤ badL2Int2 i j ∧ badL2Int2 i j ≤ 504) ∧
      (∀ i, 1 ≤ badL2Int2 i i ∧ badL2Int2 i i ≤ 504) ∧
      ∀ i, (L2_p i i) ^ 2 ≠ 0) ∧
    ((choleskyCertR1CS 2 params).Satisfies ![1, 31, H31]
      (choleskyCertWitness params A_p L31_p 1 31 key) ∧
      ∃ h : Polynomial (ZMod 1009),
        (∀ i ∈ h.support, i < choleskyCertConstraints 2 3 1 1) ∧ ∀ r s : ZMod 1009,
          groth16Verify (BilinearPairing.self (ZMod 1009))
            (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyCertR1CS 2 params).toQAP choleskyCertPts1009) td)
            ![1, 31, H31]
            (groth16Prove (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyCertR1CS 2 params).toQAP choleskyCertPts1009) td)
              ![1, 31, H31] (choleskyCertWitness params A_p L31_p 1 31 key) h r s)) ∧
    ((choleskyCertR1CS 2 params).Satisfies ![1, 2, H2]
      (choleskyCertWitness params A_p L2_p 1 2 key) ∧
      ∃ h : Polynomial (ZMod 1009),
        (∀ i ∈ h.support, i < choleskyCertConstraints 2 3 1 1) ∧ ∀ r s : ZMod 1009,
          groth16Verify (BilinearPairing.self (ZMod 1009))
            (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyCertR1CS 2 params).toQAP choleskyCertPts1009) td)
            ![1, 2, H2]
            (groth16Prove (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyCertR1CS 2 params).toQAP choleskyCertPts1009) td)
              ![1, 2, H2] (choleskyCertWitness params A_p L2_p 1 2 key) h r s)) := by
  dsimp only
  have hp2 : (2 : ZMod 1009) ≠ 0 := by decide
  have hAdm := isAdmissibleAdjacency_completeAdjacency (K := 2) (by decide)
  have hgc : gammaCert 1 (completeAdjacency 2) = 1 := by
    rw [gammaCert_def, minSymEigenvalue_completeAdjacency (by decide)]
    norm_num
  have hnot31 : ¬ ((31 : ℝ) < gammaCert 1 (completeAdjacency 2)) := by rw [hgc]; norm_num
  have hpd31 : ¬ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (31 : ℝ) • symPart (completeAdjacency 2)).PosDef := by
    rw [← lt_gammaCert_iff_posDef (by decide) one_pos (by norm_num) hAdm]; exact hnot31
  have hnot2 : ¬ ((2 : ℝ) < gammaCert 1 (completeAdjacency 2)) := by rw [hgc]; norm_num
  have hpd2 : ¬ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (2 : ℝ) • symPart (completeAdjacency 2)).PosDef := by
    rw [← lt_gammaCert_iff_posDef (by decide) one_pos (by norm_num) hAdm]; exact hnot2
  have htri31 : (badL31Int2.map (Int.cast : ℤ → ZMod 1009)).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | simp [Matrix.map_apply]
  have hdiag31 : ∀ i : Fin 2, (badL31Int2.map (Int.cast : ℤ → ZMod 1009)) i i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp only [Matrix.map_apply, badL31Int2_apply] <;> decide
  have hLL31 : (badL31Int2.map (Int.cast : ℤ → ZMod 1009)) *
      (badL31Int2.map (Int.cast : ℤ → ZMod 1009))ᵀ =
      (1 : ZMod 1009) • 1 + (31 : ZMod 1009) •
        fieldSymPart (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fieldSymPart_apply, Matrix.map_apply,
        badL31Int2_apply, completeAdjInt2_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul] <;>
      field_simp [hp2] <;> norm_num; decide
  have hSat31 := choleskyCertR1CS_satisfies_witness hp2 params (key := key) htri31 hdiag31 hLL31 rfl
  have hVer31 := choleskyCert_groth16_completeness_field hp2 params choleskyCertPts1009
    (BilinearPairing.self (ZMod 1009)) td htd htri31 hdiag31 hLL31 (key := key) rfl
  have htri2 : (badL2Int2.map (Int.cast : ℤ → ZMod 1009)).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | simp [Matrix.map_apply]
  have hdiag2 : ∀ i : Fin 2, (badL2Int2.map (Int.cast : ℤ → ZMod 1009)) i i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp only [Matrix.map_apply, badL2Int2_apply] <;> decide
  have hLL2 : (badL2Int2.map (Int.cast : ℤ → ZMod 1009)) *
      (badL2Int2.map (Int.cast : ℤ → ZMod 1009))ᵀ =
      (1 : ZMod 1009) • 1 + (2 : ZMod 1009) •
        fieldSymPart (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fieldSymPart_apply, Matrix.map_apply,
        badL2Int2_apply, completeAdjInt2_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul] <;>
      field_simp [hp2] <;> norm_num; decide
  have hSat2 := choleskyCertR1CS_satisfies_witness hp2 params (key := key) htri2 hdiag2 hLL2 rfl
  have hVer2 := choleskyCert_groth16_completeness_field hp2 params choleskyCertPts1009
    (BilinearPairing.self (ZMod 1009)) td htd htri2 hdiag2 hLL2 (key := key) rfl
  refine ⟨hAdm, ⟨hnot31, hpd31⟩, ⟨hnot2, hpd2⟩, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    ⟨hSat31, hVer31⟩, ⟨hSat2, hVer2⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [badL2Int2_apply]
  · fin_cases i <;> norm_num [badL2Int2_apply]
  · fin_cases i <;> simp only [Matrix.map_apply, badL2Int2_apply] <;> decide

/-- **Counterexample to bare prime-field completeness (Proposition 6.2 (i)) over `ZMod 1009`**:
for admissible `A = completeAdjacency 2`, `α_self = 11`, `γ = 1`, we have
`1 < gammaCert 11 (completeAdjacency 2) = 11` over `ℝ`, yet `11` is a quadratic non-residue modulo
`1009` (`11 ^ 504 = -1 ≠ 1`), so no witness `w` with `extractA w = A_p` can satisfy
`choleskyCertR1CS 2 params` over `ZMod 1009` for any `params` and `H_pub`. (See
`choleskyRange_groth16_completeness_zmod` for the square-root-free `LDLᵀ` repair.) -/
theorem counterexample_prop_zk_completeness_zmod1009 :
    IsAdmissibleAdjacency (completeAdjacency 2) ∧
      (1 : ℝ) < gammaCert 11 (completeAdjacency 2) ∧
      ∀ {t Rf Rp : ℕ} (params : PoseidonParams (ZMod 1009) t Rf Rp) (H_pub : ZMod 1009),
        ¬ ∃ w : Fin (choleskyCertNumWit 2 t Rf Rp) → ZMod 1009,
          (choleskyCertR1CS 2 params).Satisfies ![11, 1, H_pub] w ∧
            extractA w = completeAdjInt2.map (Int.cast : ℤ → ZMod 1009) := by
  have hAdm := isAdmissibleAdjacency_completeAdjacency (K := 2) (by decide)
  have hlt : (1 : ℝ) < gammaCert 11 (completeAdjacency 2) := by
    rw [gammaCert_def, minSymEigenvalue_completeAdjacency (by decide)]
    norm_num
  refine ⟨hAdm, hlt, fun {t Rf Rp} params H_pub ⟨w, hSat, hAw⟩ ↦ ?_⟩
  have hp2 : (2 : ZMod 1009) ≠ 0 := by decide
  obtain ⟨hS, -, hdiag, hLL, -⟩ := (choleskyCertR1CS_satisfies_iff hp2 params 11 1 H_pub w).mp hSat
  have h00 := congr_fun₂ (hLL.trans hS) 0 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, fieldSymPart_apply,
    hAw, Matrix.map_apply, completeAdjInt2_apply, Int.cast_zero, add_zero, mul_zero] at h00
  have hL01 : extractL w 0 1 = 0 := by
    obtain ⟨-, htri, -⟩ := (choleskyCertR1CS_satisfies_iff hp2 params 11 1 H_pub w).mp hSat
    exact htri (by decide : (0 : Fin 2) < 1)
  rw [hL01, mul_zero, add_zero, ← sq] at h00
  have hpow : (extractL w 0 0) ^ (1009 - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (hdiag 0)
  have h11 : ((11 : ZMod 1009)) ^ 504 = 1 := by
    calc (11 : ZMod 1009) ^ 504 = ((extractL w 0 0) ^ 2) ^ 504 := by rw [h00]
      _ = (extractL w 0 0) ^ (1009 - 1) := by rw [← pow_mul]
      _ = 1 := hpow
  exact absurd h11 (by decide)

/-- **Concrete `K = 2, B = 2, scale = 1, t = 3, Rf = 1, Rp = 1` positive witness on
`choleskyRangeR1CS` over `ZMod 1009`**: for `A = completeAdjacency 2`, `α = 2`, `γ = 1`,
`L = ![![2, 0], ![1, 1]]`, `d = ![1, 3]`, `q = 1`, `PrimeBound 2 2 1 1009` holds,
`choleskyRangeR1CS 2 2 1 params` is satisfied, `(1 : ℝ) < gammaCert 2 A`, and accepting Groth16
proofs exist for every valid `Groth16Trapdoor (ZMod 1009)`. -/
theorem concrete_K2_positive_witness_zmod1009
    (params : PoseidonParams (ZMod 1009) 3 1 1)
    (td : Groth16Trapdoor (ZMod 1009))
    (htd : td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009)) :
    let A_p := completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)
    let H_p := poseidonSpongeHash params A_p 1 1
    let w_p := choleskyRangeWitness (F := ZMod 1009) (B := 2) 1 params completeAdjInt2
      choleskyRangeLInt2 choleskyRangeDInt2 1 2 1 1
    PrimeBound 2 2 1 1009 ∧
      (choleskyRangeR1CS 2 2 1 params).Satisfies ![2, 1, H_p] w_p ∧
      (1 : ℝ) < gammaCert 2 (completeAdjacency 2) ∧
      ∃ h : Polynomial (ZMod 1009),
        (∀ i ∈ h.support, i < choleskyRangeConstraints 2 2 3 1 1) ∧ ∀ r s : ZMod 1009,
          groth16Verify (BilinearPairing.self (ZMod 1009))
            (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
            ![2, 1, H_p]
            (groth16Prove (groth16Setup (BilinearPairing.self (ZMod 1009))
              ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
              ![2, 1, H_p] w_p h r s) := by
  dsimp only
  have hpb : PrimeBound 2 2 1 1009 := by rw [primeBound_def]; norm_num
  have hldlt : choleskyRangeLInt2 * Matrix.diagonal choleskyRangeDInt2 * choleskyRangeLInt2ᵀ =
      (1 : ℤ) • ((2 * (1 : ℤ) * 2) • 1 + (1 : ℤ) • (completeAdjInt2 + completeAdjInt2ᵀ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, choleskyRangeDInt2, Matrix.ofNat_apply]
  have hSat : (choleskyRangeR1CS 2 2 1 params).Satisfies
      ![((2 : ℤ) : ZMod 1009), ((1 : ℤ) : ZMod 1009),
        poseidonSpongeHash params (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)) 1 1]
      (choleskyRangeWitness (F := ZMod 1009) (B := 2) 1 params completeAdjInt2
        choleskyRangeLInt2 choleskyRangeDInt2 1 2 1 1) :=
    choleskyRangeR1CS_satisfies_witness (F := ZMod 1009) (B := 2) params (key := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [choleskyRangeDInt2])
      (fun k ↦ by fin_cases k <;> norm_num [choleskyRangeDInt2])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two])
      (fun i j hij ↦ by
        have hij' : i < j := hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | simp)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
      hldlt rfl
  have hSat' : (choleskyRangeR1CS 2 2 1 params).Satisfies
      ![2, 1, poseidonSpongeHash params (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)) 1 1]
      (choleskyRangeWitness (F := ZMod 1009) (B := 2) 1 params completeAdjInt2
        choleskyRangeLInt2 choleskyRangeDInt2 1 2 1 1) := by
    simpa only [Int.cast_ofNat, Int.cast_one] using hSat
  have hlt : (1 : ℝ) < gammaCert 2 (completeAdjacency 2) := by
    rw [gammaCert_def, minSymEigenvalue_completeAdjacency (by decide)]
    norm_num
  obtain ⟨h, hdeg, hver⟩ := (choleskyRangeR1CS 2 2 1 params).exists_groth16Proof_of_satisfies
    choleskyRangePts1009 (BilinearPairing.self (ZMod 1009)) td htd hSat'
  exact ⟨hpb, hSat', hlt, h, hdeg, hver⟩

/-- **Unconditional (zero-hypothesis) `K = 2, B = 2, scale = 1, t = 3, Rf = 1, Rp = 1`
non-repudiation witness over `ZMod 1009`**: constructs explicit concrete parameters `params`,
honest algebraic Groth16 prover `prover`, and valid trapdoor `td₀`, verifies `PoseidonBindingAt`
on the extracted opening, and applies `choleskyRange_groth16_nonrepudiation_zmod` unconditionally
to certify `extractRangeA prover.extractedWitness = A₀`, `IsAdmissibleAdjacency A_real`,
`(α_real • 1 + γ_real • symPart A_real).PosDef`, and `γ_real < gammaCert α_real A_real`. -/
theorem concrete_K2_nonrepudiation_witness_zmod1009 :
    ∃ (params : PoseidonParams (ZMod 1009) 3 1 1)
      (prover : Groth16AlgProver (ZMod 1009) (choleskyRangeConstraints 2 2 3 1 1) 3
        (choleskyRangeNumWit 2 2 3 1 1))
      (td₀ : Groth16Trapdoor (ZMod 1009)),
      td₀.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) ∧
      (∀ td : Groth16Trapdoor (ZMod 1009),
        td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) →
        groth16Verify (BilinearPairing.self (ZMod 1009))
          (groth16Setup (BilinearPairing.self (ZMod 1009))
            ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
          ![2, 1, poseidonSpongeHash params
            (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)) 1 1]
          (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
            ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td))) ∧
      PoseidonBindingAt params (completeAdjInt2.map (Int.cast : ℤ → ZMod 1009))
        (extractRangeA prover.extractedWitness) 1 1 1
        (extractRangeKey prover.extractedWitness) ∧
      extractRangeA prover.extractedWitness =
        completeAdjInt2.map (Int.cast : ℤ → ZMod 1009) ∧
      ∃ A_int : Matrix (Fin 2) (Fin 2) ℤ,
        let A_real : Matrix (Fin 2) (Fin 2) ℝ :=
          ((1 : ℕ) : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
        A_int.map (Int.cast : ℤ → ZMod 1009) =
          completeAdjInt2.map (Int.cast : ℤ → ZMod 1009) ∧
        IsAdmissibleAdjacency A_real ∧
        ((((ZMod.val (2 : ZMod 1009) : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (((ZMod.val (1 : ZMod 1009) : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) •
            symPart A_real).PosDef ∧
        (((ZMod.val (1 : ZMod 1009) : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) <
          gammaCert (((ZMod.val (2 : ZMod 1009) : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) A_real := by
  let params : PoseidonParams (ZMod 1009) 3 1 1 :=
    mkPoseidonParams3 (by decide) (by decide) (fun _ _ ↦ 0)
  let A₀ : Matrix (Fin 2) (Fin 2) (ZMod 1009) :=
    completeAdjInt2.map (Int.cast : ℤ → ZMod 1009)
  let H_p : ZMod 1009 := poseidonSpongeHash params A₀ 1 1
  let w_p : Fin (choleskyRangeNumWit 2 2 3 1 1) → ZMod 1009 :=
    choleskyRangeWitness (F := ZMod 1009) (B := 2) 1 params completeAdjInt2
      choleskyRangeLInt2 choleskyRangeDInt2 1 2 1 1
  have hpb : PrimeBound 2 2 1 1009 := by rw [primeBound_def]; norm_num
  have hldlt : choleskyRangeLInt2 * Matrix.diagonal choleskyRangeDInt2 * choleskyRangeLInt2ᵀ =
      (1 : ℤ) • ((2 * (1 : ℤ) * 2) • 1 + (1 : ℤ) • (completeAdjInt2 + completeAdjInt2ᵀ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, choleskyRangeDInt2, Matrix.ofNat_apply]
  have hSat0 := choleskyRangeR1CS_satisfies_witness (F := ZMod 1009) (B := 2) params (key := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by fin_cases k <;> norm_num [choleskyRangeDInt2])
    (fun k ↦ by fin_cases k <;> norm_num [choleskyRangeDInt2])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two])
    (fun i j hij ↦ by
      have hij' : i < j := hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | simp)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
    hldlt rfl
  have hSat : (choleskyRangeR1CS 2 2 1 params).Satisfies ![2, 1, H_p] w_p := by
    simpa only [Int.cast_ofNat, Int.cast_one] using hSat0
  obtain ⟨h_p, hdeg, htarg⟩ :=
    ((choleskyRangeR1CS 2 2 1 params).satisfies_iff_exists_quotient choleskyRangePts1009
      ![2, 1, H_p] w_p).mp hSat
  let prover : Groth16AlgProver (ZMod 1009) (choleskyRangeConstraints 2 2 3 1 1) 3
      (choleskyRangeNumWit 2 2 3 1 1) :=
    Groth16AlgProver.honest ![2, 1, H_p] w_p h_p 0 0
  let td₀ : Groth16Trapdoor (ZMod 1009) := ⟨1, 1, 1, 1, 1008⟩
  have htd₀ : td₀.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) := by
    refine Groth16Trapdoor.valid_iff.mpr ⟨one_ne_zero, one_ne_zero, fun q hq ↦ ?_⟩
    rw [RankOneCS.toQAP_pts] at hq
    have hq_lt : q.1 < 258 := by
      simpa [choleskyRangeConstraints_def, poseidonConstraints_def] using q.2
    have hval := congr_arg ZMod.val hq
    change ZMod.val (1008 : ZMod 1009) = ZMod.val (choleskyRangePts1009 q) at hval
    have hq_val : choleskyRangePts1009 q = (q.1 : ZMod 1009) := rfl
    rw [hq_val, ZMod.val_natCast_of_lt (by omega),
      show ZMod.val (1008 : ZMod 1009) = 1008 by decide] at hval
    omega
  have hall : ∀ td : Groth16Trapdoor (ZMod 1009),
      td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) →
      groth16Verify (BilinearPairing.self (ZMod 1009))
        (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
        ![2, 1, H_p]
        (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)) := by
    intro td htd
    rw [Groth16AlgProver.honest_eval]
    exact groth16Verify_groth16Prove (BilinearPairing.self (ZMod 1009))
      ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td htd
      ![2, 1, H_p] w_p h_p (fun i hi ↦ Nat.lt_of_succ_lt (hdeg i hi)) htarg 0 0
  have hbind : PoseidonBindingAt params A₀ (extractRangeA prover.extractedWitness) 1 1 1
      (extractRangeKey prover.extractedWitness) := by
    rw [poseidonBindingAt_def]
    intro _
    refine ⟨?_, rfl⟩
    rw [Groth16AlgProver.honest_extractedWitness]
    simp [w_p, A₀]
  have hcard : (2 * choleskyRangeConstraints 2 2 3 1 1 + 7) * 1009 ^ 4 <
      1009 ^ 2 * (1009 - 1) ^ 2 * (1009 - choleskyRangeConstraints 2 2 3 1 1) := by
    rw [choleskyRangeConstraints_def, poseidonConstraints_def]; norm_num
  obtain ⟨hAw, -, A_int, hAmap, hAdm, hpd, hcert⟩ :=
    choleskyRange_groth16_nonrepudiation_zmod (by decide) one_pos hpb params choleskyRangePts1009
      (BilinearPairing.self (ZMod 1009)) prover A₀ 2 1 1 1 hcard hbind hall
  exact ⟨params, prover, td₀, htd₀, hall, hbind, hAw, A_int, hAmap, hAdm, hpd, hcert⟩

/-- Concrete `K = 2` negative witness over `ℝ`: for `A = completeAdjacency 2`, `α_self = 4`,
`γ = 5`, we have `¬ (5 < gammaCert 4 (completeAdjacency 2))` and no real R1CS witness with
committed matrix `completeAdjacency 2` can satisfy `choleskyCertR1CS 2 params`. -/
theorem concrete_K2_negative_witness_real {t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) (H_pub : ℝ) :
    ¬ ((5 : ℝ) < gammaCert 4 (completeAdjacency 2)) ∧
      ¬ ∃ w : Fin (choleskyCertNumWit 2 t Rf Rp) → ℝ,
        (choleskyCertR1CS 2 params).Satisfies ![4, 5, H_pub] w ∧
          extractA w = completeAdjacency 2 := by
  have hnot_lt : ¬ ((5 : ℝ) < gammaCert 4 (completeAdjacency 2)) := by
    rw [gammaCert_def, minSymEigenvalue_completeAdjacency (by decide)]
    norm_num
  refine ⟨hnot_lt, ?_⟩
  rintro ⟨w, hSat, hAw⟩
  have hlt := lt_gammaCert_of_choleskyCertR1CS_satisfies_real (K := 2) (by decide) params
    (by norm_num) (by norm_num) hSat
    (by rw [hAw]; exact isAdmissibleAdjacency_completeAdjacency (by decide))
  rw [hAw] at hlt
  exact hnot_lt hlt

/-- **Concrete `K = 2, B = 2, scale = 1, t = 3, Rf = 1, Rp = 1` Groth16 soundness gap over
`ZMod 1009`**: for the **unstable** public statement `![1, 2, H_pub]` (`γ = 2 > 1 = gammaCert 1 A`
for the unique `2 × 2` admissible matrix `completeAdjacency 2`) and **every** `H_pub : ZMod 1009`,
`![1, 2, H_pub] ∉ (choleskyRangeR1CS 2 2 1 params).language`, so every algebraic prover has
strictly fewer accepting trapdoors than total valid trapdoors and fails on at least one valid
trapdoor. -/
theorem concrete_K2_soundness_gap_zmod1009
    (params : PoseidonParams (ZMod 1009) 3 1 1) (H_pub : ZMod 1009)
    (prover : Groth16AlgProver (ZMod 1009) (choleskyRangeConstraints 2 2 3 1 1) 3
      (choleskyRangeNumWit 2 2 3 1 1)) :
    ![(1 : ZMod 1009), 2, H_pub] ∉ (choleskyRangeR1CS 2 2 1 params).language ∧
    Nat.card {td : Groth16Trapdoor (ZMod 1009) //
      td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) ∧
      groth16Verify (BilinearPairing.self (ZMod 1009))
        (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
        ![1, 2, H_pub]
        (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td))} <
      Nat.card {td : Groth16Trapdoor (ZMod 1009) //
        td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009)} ∧
    ∃ td : Groth16Trapdoor (ZMod 1009),
      td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) ∧
      ¬ groth16Verify (BilinearPairing.self (ZMod 1009))
          (groth16Setup (BilinearPairing.self (ZMod 1009))
            ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
          ![1, 2, H_pub]
          (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
            ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)) := by
  have hpb : PrimeBound 2 2 1 1009 := by rw [primeBound_def]; norm_num
  have hnotmem : ![(1 : ZMod 1009), 2, H_pub] ∉ (choleskyRangeR1CS 2 2 1 params).language := by
    rw [RankOneCS.mem_language]
    rintro ⟨w, hSat⟩
    obtain ⟨A_int, _, _, _, hA_diag, hA_row, _, _, _, _, _, hcert, -⟩ :=
      zmod_choleskyRange_lift (by decide) one_pos hpb params hSat
    have hA_eq : A_int = completeAdjInt2 := by
      ext i j
      have hr0 := hA_row 0; have hr1 := hA_row 1
      have hd0 := hA_diag 0; have hd1 := hA_diag 1
      simp only [Fin.sum_univ_two, Nat.cast_one] at hr0 hr1
      fin_cases i <;> fin_cases j <;> simp [completeAdjInt2_apply] <;> linarith
    have hA_real : ((1 : ℕ) : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ) = completeAdjacency 2 := by
      rw [hA_eq, Nat.cast_one, inv_one, one_smul, completeAdjInt2_map_real]
    have hval1 : ((ZMod.val (1 : ZMod 1009) : ℤ) : ℝ) = 1 := by
      rw [show ZMod.val (1 : ZMod 1009) = 1 by decide]; norm_num
    have hval2 : ((ZMod.val (2 : ZMod 1009) : ℤ) : ℝ) = 2 := by
      rw [show ZMod.val (2 : ZMod 1009) = 2 by decide]; norm_num
    rw [hA_real, hval1, hval2] at hcert
    have hgc : gammaCert (1 / ((1 : ℕ) : ℝ)) (completeAdjacency 2) = 1 := by
      rw [gammaCert_def, minSymEigenvalue_completeAdjacency (by decide)]
      norm_num
    rw [hgc] at hcert
    norm_num at hcert
  have hle := choleskyRange_groth16_soundness_gap_zmod params choleskyRangePts1009
    (BilinearPairing.self (ZMod 1009)) prover hnotmem (scale := 1)
  have hlt : Nat.card {td : Groth16Trapdoor (ZMod 1009) //
      td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) ∧
      groth16Verify (BilinearPairing.self (ZMod 1009))
        (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
        ![1, 2, H_pub]
        (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td))} <
      Nat.card {td : Groth16Trapdoor (ZMod 1009) //
        td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009)} := by
    rw [Groth16Trapdoor.natCard_valid, ZMod.card 1009]
    have hnum : (2 * choleskyRangeConstraints 2 2 3 1 1 + 7) * 1009 ^ 4 <
        1009 ^ 2 * (1009 - 1) ^ 2 * (1009 - choleskyRangeConstraints 2 2 3 1 1) := by
      rw [choleskyRangeConstraints_def, poseidonConstraints_def]; norm_num
    exact lt_of_le_of_lt hle hnum
  refine ⟨hnotmem, hlt, ?_⟩
  by_contra hall
  push Not at hall
  have heq : Nat.card {td : Groth16Trapdoor (ZMod 1009) //
      td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) ∧
      groth16Verify (BilinearPairing.self (ZMod 1009))
        (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td)
        ![1, 2, H_pub]
        (prover.eval (groth16Setup (BilinearPairing.self (ZMod 1009))
          ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009) td))} =
      Nat.card {td : Groth16Trapdoor (ZMod 1009) //
        td.Valid ((choleskyRangeR1CS 2 2 1 params).toQAP choleskyRangePts1009)} := by
    refine Nat.card_congr
      ⟨fun ⟨td, htd, _⟩ ↦ ⟨td, htd⟩, fun ⟨td, htd⟩ ↦ ⟨td, htd, hall td htd⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  omega

end Papers.arxiv_2608_09087

end
