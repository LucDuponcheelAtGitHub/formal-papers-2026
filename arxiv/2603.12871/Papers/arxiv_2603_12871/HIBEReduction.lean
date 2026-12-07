module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# HIBE Security Reduction: `PR-HID-CPA` Implies `IND-HID-CPA`

This module formalizes the standard HIBE-KEM security hierarchy step connecting pseudorandomness
of ciphertexts and keys (`PR-HID-CPA`, Blazy et al. 2014, cited at `main.tex:778–821`) to key
indistinguishability (`IND-HID-CPA`, used for Section 6.1 semantic security, `main.tex:690–695`).

## Main definitions

* `Papers.arxiv_2603_12871.HasProductSampleKC`: states that the HIBE public-parameter sampler
  `H.sampleKC n` draws independent `(K, C)` from a product key/ciphertext distribution
  `sampleK n × sampleC n` (`K^FS × C^FS`, `main.tex:757, 780–782`).
* `Papers.arxiv_2603_12871.encPRHIDOp`: 1-bit encoding of `PRHIDOp`.
* `Papers.arxiv_2603_12871.resampleKeyHandler`: stateful oracle handler replacing the challenge
  key `K` with a freshly sampled random key while forwarding `USKGen` unchanged.
* `Papers.arxiv_2603_12871.resampleKeyAdv`: oracle-PPT reduction wrapping any `PRHIDAdversary`
  with `resampleKeyHandler`.

## Main results

* `Papers.arxiv_2603_12871.exists_uniform_oracle_reply_poly`: polynomial length bound on honest
  `H.skGen`, `H.enc`, and `H.sampleKC` oracle replies derived from `H.IsPPT`.
* `Papers.arxiv_2603_12871.isPRHIDCPA_imp_isINDHIDCPA`: every PPT HIBE with product-space
  `sampleKC` that is `PR-HID-CPA` secure is also `IND-HID-CPA` secure.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Product-Space Public-Parameter Sampling (`main.tex:757`) -/

/-- The HIBE public-parameter sampler `H.sampleKC` draws `(K, C)` independently from a product
distribution `sampleK n × sampleC n` (`K^FS × C^FS`, `main.tex:757, 780–782`). -/
def HasProductSampleKC (H : HIBE) (sampleK sampleC : ℕ → ProbComp (List Bool)) : Prop :=
  ∀ n, ProbComp.eval (H.sampleKC n) =
    (ProbComp.eval (sampleK n)).bind fun k =>
      (ProbComp.eval (sampleC n)).map fun c => (k, c)

theorem hasProductSampleKC_iff (H : HIBE) (sampleK sampleC : ℕ → ProbComp (List Bool)) :
    HasProductSampleKC H sampleK sampleC ↔
      ∀ n, ProbComp.eval (H.sampleKC n) =
        (ProbComp.eval (sampleK n)).bind fun k =>
          (ProbComp.eval (sampleC n)).map fun c => (k, c) := by rfl

private theorem pmf_map_const_eq_pure {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  simp only [PMF.map, Function.comp_def, PMF.bind_const]

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

/-- Under `HasProductSampleKC`, the first projection of `H.sampleKC n` equals `sampleK n`. -/
theorem eval_map_fst_sampleKC {H : HIBE} {sampleK sampleC : ℕ → ProbComp (List Bool)}
    (hProd : HasProductSampleKC H sampleK sampleC) (n : ℕ) :
    ProbComp.eval (Prod.fst <$> H.sampleKC n) = ProbComp.eval (sampleK n) := by
  rw [ProbComp.eval_map, hProd n]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_eq_pure, PMF.bind_pure]

/-- Resampling the key coordinate of a product-space sample `(K₀, C₀) ← H.sampleKC n` with an
independent `K₁ ← Prod.fst <$> H.sampleKC n` leaves the distribution `H.sampleKC n` unchanged. -/
theorem resample_fst_sampleKC {H : HIBE} {sampleK sampleC : ℕ → ProbComp (List Bool)}
    (hProd : HasProductSampleKC H sampleK sampleC) (n : ℕ) :
    ((ProbComp.eval (H.sampleKC n)).bind fun kc =>
      (ProbComp.eval (H.sampleKC n)).map fun kRand => (kRand.1, kc.2)) =
      ProbComp.eval (H.sampleKC n) := by
  rw [hProd n]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    pmf_map_const_eq_pure]
  rw [PMF.bind_comm]
  simp only [PMF.bind_const]
  rw [PMF.bind_comm]
  rfl

/-! ### Uniform Polynomial Oracle Reply Bounds -/

/-- Encoding of `PRHIDOp` as a 1-bit word. -/
def encPRHIDOp : PRHIDOp ↪ List Bool where
  toFun
    | PRHIDOp.uskGen => [false]
    | PRHIDOp.enc => [true]
  inj' a b h := by cases a <;> cases b <;> simp_all

private theorem length_dropFrame_le : ∀ w : List Bool, (dropFrame w).length ≤ w.length
  | [] => by simp [dropFrame]
  | [false] => by simp [dropFrame]
  | [true] => by simp [dropFrame]
  | false :: _ :: rest => by simp [dropFrame]
  | true :: _ :: rest => by
    simp only [dropFrame, List.length_cons]
    exact (length_dropFrame_le rest).trans (by omega)

private theorem dropFrame_encPair_bits (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp [encPair_apply, encBits_apply, dropFrame_frame_append]

private theorem mul_pow_le_of_base_le {a k b c d : ℕ} (h : a ≤ k * b) :
    c * a ^ d ≤ c * k ^ d * b ^ d := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

/-- From `H.IsPPT`, extract uniform polynomial parameters `(C, D)` such that
`C * (n + req.length + 1) ^ D` bounds every honest reply length of `H.skGen`, `H.enc`, and
`H.sampleKC` on supported keys from `H.keyGen n` and arbitrary query words `req`. -/
theorem exists_uniform_oracle_reply_poly {H : HIBE} (hH : H.IsPPT) :
    ∃ C D : ℕ,
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ req : List Bool,
          (∀ key ∈ (ProbComp.eval (H.skGen n msk req)).support,
            (encPair encBits encBits key).length ≤ C * (n + req.length + 1) ^ D) ∧
          (∀ kc ∈ (ProbComp.eval (H.enc n pk req)).support,
            (encPair encBits encBits kc).length ≤ C * (n + req.length + 1) ^ D) ∧
          (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
            (encPair encBits encBits kc).length ≤ C * (n + req.length + 1) ^ D)) ∧
      (∀ n, ∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
        (encPair encBits encBits kc).length ≤ C * (n + 1) ^ D) := by
  obtain ⟨ck, dk, hkeyLen⟩ := hH.keyGen.length_le
  obtain ⟨cs, ds, hskLen⟩ := hH.skGen.length_le
  obtain ⟨ce, de, hencLen⟩ := hH.enc.length_le
  obtain ⟨cr, dr, hrandLen⟩ := hH.sampleKC.length_le
  have hpk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      pk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : pk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  have hmsk_le : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      msk.length ≤ ck * (n + 1) ^ dk := by
    intro n pk msk hmem
    have h1 := hkeyLen n (pk, msk) hmem
    have h2 : msk.length ≤ (encPair encBits encBits (pk, msk)).length := by enc_len
    have h3 : (encUnary n).length = n := by enc_len
    rw [h3] at h1
    exact h2.trans h1
  let B : ℕ := 2 * ck + 6
  let D : ℕ := max (max ((dk + 1) * ds) ((dk + 1) * de)) dr
  let C : ℕ := max (max (cs * B ^ ds) (ce * B ^ de)) cr
  refine ⟨C, D, ?_, ?_⟩
  · intro n pk msk hkg req
    have hbase : 1 ≤ n + req.length + 1 := Nat.succ_pos _
    have hmono : n + 1 ≤ n + req.length + 1 := by omega
    have hpow_n : (n + 1) ^ dk ≤ (n + req.length + 1) ^ (dk + 1) :=
      (Nat.pow_le_pow_left hmono dk).trans (Nat.pow_le_pow_right hbase (Nat.le_succ dk))
    have hlin_n : n ≤ (n + req.length + 1) ^ (dk + 1) :=
      (show n ≤ n + req.length + 1 by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero dk) _)
    have hlin_r : req.length ≤ (n + req.length + 1) ^ (dk + 1) :=
      (show req.length ≤ n + req.length + 1 by omega).trans
        (Nat.le_self_pow (Nat.succ_ne_zero dk) _)
    have hone : 1 ≤ (n + req.length + 1) ^ (dk + 1) := Nat.one_le_pow _ _ hbase
    refine ⟨?_, ?_, ?_⟩
    · intro key hkey
      have h1 := hskLen (n, msk, req) key hkey
      have hin : (encPair encUnary (encPair encBits encBits) (n, msk, req)).length + 1 ≤
          B * (n + req.length + 1) ^ (dk + 1) := by
        have hlen : (encPair encUnary (encPair encBits encBits) (n, msk, req)).length =
            2 * n + 1 + (2 * msk.length + 1 + req.length) := by enc_len
        have hmsk := (hmsk_le n pk msk hkg).trans (Nat.mul_le_mul_left ck hpow_n)
        rw [hlen]
        have h2n : 2 * n ≤ 2 * (n + req.length + 1) ^ (dk + 1) := Nat.mul_le_mul_left 2 hlin_n
        have h2m : 2 * msk.length ≤ 2 * ck * (n + req.length + 1) ^ (dk + 1) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hmsk
        have h3 : 3 ≤ 3 * (n + req.length + 1) ^ (dk + 1) := by omega
        calc
          2 * n + 1 + (2 * msk.length + 1 + req.length) + 1
              = 2 * n + 2 * msk.length + req.length + 3 := by omega
          _ ≤ 2 * (n + req.length + 1) ^ (dk + 1) +
              2 * ck * (n + req.length + 1) ^ (dk + 1) +
              (n + req.length + 1) ^ (dk + 1) +
              3 * (n + req.length + 1) ^ (dk + 1) := by omega
          _ = (2 * ck + 6) * (n + req.length + 1) ^ (dk + 1) := by ring
      have h2 := h1.trans (mul_pow_le_of_base_le hin)
      rw [← Nat.pow_mul] at h2
      have hC : cs * B ^ ds ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      have hD : (dk + 1) * ds ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
      exact h2.trans (Nat.mul_le_mul hC (Nat.pow_le_pow_right hbase hD))
    · intro kc hkc
      have h1 := hencLen (n, pk, req) kc hkc
      have hin : (encPair encUnary (encPair encBits encBits) (n, pk, req)).length + 1 ≤
          B * (n + req.length + 1) ^ (dk + 1) := by
        have hlen : (encPair encUnary (encPair encBits encBits) (n, pk, req)).length =
            2 * n + 1 + (2 * pk.length + 1 + req.length) := by enc_len
        have hpk := (hpk_le n pk msk hkg).trans (Nat.mul_le_mul_left ck hpow_n)
        rw [hlen]
        have h2n : 2 * n ≤ 2 * (n + req.length + 1) ^ (dk + 1) := Nat.mul_le_mul_left 2 hlin_n
        have h2p : 2 * pk.length ≤ 2 * ck * (n + req.length + 1) ^ (dk + 1) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hpk
        have h3 : 3 ≤ 3 * (n + req.length + 1) ^ (dk + 1) := by omega
        calc
          2 * n + 1 + (2 * pk.length + 1 + req.length) + 1
              = 2 * n + 2 * pk.length + req.length + 3 := by omega
          _ ≤ 2 * (n + req.length + 1) ^ (dk + 1) +
              2 * ck * (n + req.length + 1) ^ (dk + 1) +
              (n + req.length + 1) ^ (dk + 1) +
              3 * (n + req.length + 1) ^ (dk + 1) := by omega
          _ = (2 * ck + 6) * (n + req.length + 1) ^ (dk + 1) := by ring
      have h2 := h1.trans (mul_pow_le_of_base_le hin)
      rw [← Nat.pow_mul] at h2
      have hC : ce * B ^ de ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hD : (dk + 1) * de ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
      exact h2.trans (Nat.mul_le_mul hC (Nat.pow_le_pow_right hbase hD))
    · intro kc hkc
      have h1 := hrandLen n kc hkc
      have hlen : (encUnary n).length = n := by enc_len
      rw [hlen] at h1
      have hC : cr ≤ C := le_max_right _ _
      have hD : dr ≤ D := le_max_right _ _
      have hpow : (n + 1) ^ dr ≤ (n + req.length + 1) ^ D :=
        (Nat.pow_le_pow_left hmono dr).trans (Nat.pow_le_pow_right hbase hD)
      exact h1.trans (Nat.mul_le_mul hC hpow)
  · intro n kc hkc
    have h1 := hrandLen n kc hkc
    have hlen : (encUnary n).length = n := by enc_len
    rw [hlen] at h1
    have hC : cr ≤ C := le_max_right _ _
    have hD : dr ≤ D := le_max_right _ _
    exact h1.trans (Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos n) hD))

/-! ### Key-Resampling Reduction Adversary -/

/-- Stateful oracle handler for `isPRHIDCPA_imp_isINDHIDCPA`: forwards `uskGen` queries unchanged
(capped at `C * (n + req.length + 1) ^ D`) and intercepts the first `enc` query to replace the
encapsulated key `K` with a fresh key drawn from `Prod.fst <$> H.sampleKC n`, keeping `C`. -/
def resampleKeyHandler (H : HIBE) (C D : ℕ) (caller : ℕ × List Bool)
    (request : PRHIDOp × List Bool) (challenged : Bool) :
    WordOracleComp PRHIDOp (List Bool × Bool) :=
  match request.1 with
  | PRHIDOp.uskGen => do
    let reply ← List.take (C * (caller.1 + request.2.length + 1) ^ D) <$>
      ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
        (PRHIDOp.uskGen, request.2)
    return (reply, challenged)
  | PRHIDOp.enc =>
    if challenged then
      return ([], true)
    else do
      let kcEnc ← List.take (C * (caller.1 + request.2.length + 1) ^ D) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, request.2)
      let kRand ← ProbOracleComp.sample (H.sampleKC caller.1)
      return (encPair encBits encBits (kRand.1, dropFrame kcEnc), true)

/-- Reduction adversary wrapping any `PRHIDAdversary` `A` with `resampleKeyHandler`:
against the real `PR-HID-CPA` oracle it simulates `IND-HID-CPA` (`bit = true`), while against the
random `PR-HID-CPA` oracle it simulates `PR-HID-CPA` (`bit = true`). -/
def resampleKeyAdv (H : HIBE) (C D : ℕ) (A : PRHIDAdversary) : PRHIDAdversary where
  run n pk := Prod.fst <$>
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (resampleKeyHandler H C D (n, pk)))
      (A.run n pk)).run false)

private theorem computableInPolyTime_reqLimit (C D : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool =>
        C * (p.1.1 + p.2.1.2.length + 1) ^ D)
      (encHandlerCall (encPair encUnary encBits) encPRHIDOp encBool) encUnary := by
  let e := encHandlerCall (encPair encUnary encBits) encPRHIDOp encBool
  have hn : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.1.1) e encUnary := by polytime
  have hreq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.2.1.2) e encBits := by polytime
  have hlen : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.2.1.2.length) e encUnary :=
    ComputableInPolyTime.length_bits_comp hreq
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.1.1 + p.2.1.2.length + 1)
      e encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hn hlen)
      (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool =>
        (p.1.1 + p.2.1.2.length + 1) ^ D)
      e encUnary :=
    (ComputableInPolyTime.unary_pow D).comp hsum
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C) hpow

private theorem isOraclePPT_resampleKeyAdv {H : HIBE} (hH : H.IsPPT) {A : PRHIDAdversary}
    (hA : A.IsPPT) (C D : ℕ)
    (hsampleBound : ∀ n, ∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
      (encPair encBits encBits kc).length ≤ C * (n + 1) ^ D) :
    (resampleKeyAdv H C D A).IsPPT := by
  let eIn := encPair encUnary encBits
  let eCall := encHandlerCall eIn encPRHIDOp encBool
  have hLim := computableInPolyTime_reqLimit C D
  have hUskBranch : IsOraclePPTOn (Operation := PRHIDOp) eCall (encPair encBits encBool)
      (fun p => do
        let reply ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.uskGen, p.2.1.2)
        return (reply, p.2.2)) := by
    have hq : IsOraclePPTOn (Operation := PRHIDOp) eCall encBits
        (fun p => List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.uskGen, p.2.1.2)) :=
      IsOraclePPTOn.query_take PRHIDOp.uskGen (by polytime) hLim
    have hmap := hq.map_with (output := encPair encBits encBool)
      (f := fun p reply => (reply, p.2.2)) (by polytime)
    exact hmap.congr fun p State oracle s => by
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have hEncFalse : IsOraclePPTOn (Operation := PRHIDOp) eCall (encPair encBits encBool)
      (fun p => do
        let kcEnc ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, p.2.1.2)
        let kRand ← ProbOracleComp.sample (H.sampleKC p.1.1)
        return (encPair encBits encBits (kRand.1, dropFrame kcEnc), true)) := by
    have hq : IsOraclePPTOn (Operation := PRHIDOp) eCall encBits
        (fun p => List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, p.2.1.2)) :=
      IsOraclePPTOn.query_take PRHIDOp.enc (by polytime) hLim
    have hprepN : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (PRHIDOp × List Bool) × Bool) × List Bool => q.1.1.1)
        (encPair eCall encBits) encUnary := by polytime
    have hsamp : IsOraclePPTOn (Operation := PRHIDOp) (encPair eCall encBits)
        (encPair encBits encBits)
        (fun q => ProbOracleComp.sample (H.sampleKC q.1.1.1)) :=
      (hH.sampleKC.preprocess hprepN).isOraclePPTOn
    have hcomb : IsOraclePPTOn (Operation := PRHIDOp) eCall
        (encPair (encPair eCall encBits) (encPair encBits encBits))
        (fun p => do
          let kcEnc ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, p.2.1.2)
          (fun b => ((p, kcEnc), b)) <$> ProbOracleComp.sample (H.sampleKC p.1.1)) :=
      hq.bind_with (second := fun p kcEnc =>
        (fun b => ((p, kcEnc), b)) <$> ProbOracleComp.sample (H.sampleKC p.1.1)) hsamp.keep_input
    let eMid := encPair (encPair eCall encBits) (encPair encBits encBits)
    have hpost : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × (PRHIDOp × List Bool) × Bool) × List Bool) ×
            (List Bool × List Bool) =>
          (encPair encBits encBits (q.2.1, dropFrame q.1.2), true))
        eMid (encPair encBits encBool) := by
      have hpair : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × (PRHIDOp × List Bool) × Bool) × List Bool) ×
              (List Bool × List Bool) =>
            (q.2.1, dropFrame q.1.2))
          eMid (encPair encBits encBits) := by polytime
      exact hpair.encoding_comp.prod (ComputableInPolyTime.const true)
    exact (hcomb.map hpost).congr fun p State oracle s => by
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have hEncTrue : IsOraclePPTOn (Operation := PRHIDOp) eCall (encPair encBits encBool)
      (fun _ => pure (([], true) : List Bool × Bool)) :=
    (ComputableInPolyTime.const (([], true) : List Bool × Bool)).isOraclePPTOn
  have hEncBranch : IsOraclePPTOn (Operation := PRHIDOp) eCall (encPair encBits encBool)
      (fun p =>
        if p.2.2 then pure ([], true)
        else do
          let kcEnc ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.enc, p.2.1.2)
          let kRand ← ProbOracleComp.sample (H.sampleKC p.1.1)
          return (encPair encBits encBits (kRand.1, dropFrame kcEnc), true)) := by
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.2.2) eCall encBool := by
      polytime
    exact IsOraclePPTOn.cond hcond hEncTrue hEncFalse
  have hHandler : IsOraclePPTOn (Operation := PRHIDOp) eCall (encPair encBits encBool)
      (fun p => resampleKeyHandler H C D p.1 p.2.1 p.2.2) := by
    have htag : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (PRHIDOp × List Bool) × Bool => p.2.1.1)
        eCall encPRHIDOp := by polytime
    have hcases := IsOraclePPTOn.finite_cases htag
      (branch := fun op p => match op with
        | PRHIDOp.uskGen => do
          let reply ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
            ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
              (PRHIDOp.uskGen, p.2.1.2)
          return (reply, p.2.2)
        | PRHIDOp.enc =>
          if p.2.2 then pure ([], true)
          else do
            let kcEnc ← List.take (C * (p.1.1 + p.2.1.2.length + 1) ^ D) <$>
              ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
                (PRHIDOp.enc, p.2.1.2)
            let kRand ← ProbOracleComp.sample (H.sampleKC p.1.1)
            return (encPair encBits encBits (kRand.1, dropFrame kcEnc), true))
      (fun op => by cases op with
        | uskGen => exact hUskBranch
        | enc => exact hEncBranch)
    exact hcases.congr fun p State oracle s => by
      rcases p with ⟨caller, ⟨op, req⟩, ch⟩
      cases op <;> rfl
  let resources : (ℕ × List Bool) → List Bool → ℕ :=
    fun caller req => 3 * (C * (caller.1 + req.length + 1) ^ D) + 2
  have hRes : PolyBounded
      (fun pair : (ℕ × List Bool) × List Bool => (encPair eIn encBits pair).length)
      (fun pair => resources pair.1 pair.2) := by
    refine ⟨fun m => (3 * C + 2) * (m + 1) ^ D,
      Cslib.polynomiallyBounded_iff_le.mpr ⟨3 * C + 2, D, fun _ => le_rfl⟩, fun pair => ?_⟩
    have hbase : pair.1.1 + pair.2.length + 1 ≤ (encPair eIn encBits pair).length + 1 := by
      have hlen : (encPair (encPair encUnary encBits) encBits pair).length =
          2 * (2 * pair.1.1 + 1 + pair.1.2.length) + 1 + pair.2.length := by enc_len
      dsimp only [eIn]
      rw [hlen]
      omega
    have hpow : (pair.1.1 + pair.2.length + 1) ^ D ≤
        ((encPair eIn encBits pair).length + 1) ^ D := Nat.pow_le_pow_left hbase D
    have hone : 1 ≤ ((encPair eIn encBits pair).length + 1) ^ D :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [resources]
    have hmul := Nat.mul_le_mul_left (3 * C) hpow
    calc
      3 * (C * (pair.1.1 + pair.2.length + 1) ^ D) + 2
          = 3 * C * (pair.1.1 + pair.2.length + 1) ^ D + 2 := by ring
      _ ≤ 3 * C * ((encPair eIn encBits pair).length + 1) ^ D +
          2 * ((encPair eIn encBits pair).length + 1) ^ D := by omega
      _ = (3 * C + 2) * ((encPair eIn encBits pair).length + 1) ^ D := by ring
  have hPreserve : ∀ caller request state, True →
      ∀ result ∈ OracleComp.support (resampleKeyHandler H C D caller request state),
        True ∧ result.1.length ≤ resources caller request.2 ∧
        (encBool result.2).length ≤ (encBool state).length + resources caller request.2 := by
    intro caller request state _ result hres
    have hstLen : (encBool result.2).length ≤
        (encBool state).length + resources caller request.2 := by
      have h1 : (encBool result.2).length = 1 := by enc_len
      have h2 : (encBool state).length = 1 := by enc_len
      omega
    refine ⟨trivial, ?_, hstLen⟩
    rcases request with ⟨op, req⟩
    cases op with
    | uskGen =>
      obtain ⟨St, orc, s0, s1, hsupp⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
      simp only [resampleKeyHandler, ← ProbOracleComp.runWith_eq_run_interpret,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hsupp
      obtain ⟨⟨w, s'⟩, ⟨⟨w0, s''⟩, _, hw0⟩, heq⟩ := hsupp
      have hfst : result.1 = w := (Prod.mk.inj (Prod.mk.inj heq).1).1
      have hw : w = List.take (C * (caller.1 + req.length + 1) ^ D) w0 :=
        (Prod.mk.inj hw0).1.symm
      rw [hfst, hw]
      have htake : (List.take (C * (caller.1 + req.length + 1) ^ D) w0).length ≤
          C * (caller.1 + req.length + 1) ^ D := List.length_take_le _ _
      dsimp only [resources]
      omega
    | enc =>
      by_cases hch : state = true
      · subst hch
        obtain ⟨St, orc, s0, s1, hsupp⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
        simp only [resampleKeyHandler, ↓reduceIte, ← ProbOracleComp.runWith_eq_run_interpret,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hsupp
        have hfst : result.1 = [] := (Prod.mk.inj (Prod.mk.inj hsupp).1).1
        rw [hfst]
        simp
      · have hchf : state = false := Bool.eq_false_iff.mpr hch
        subst hchf
        obtain ⟨St, orc, s0, s1, hsupp⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
        simp only [resampleKeyHandler, Bool.false_eq_true, ↓reduceIte,
          ← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hsupp
        obtain ⟨⟨kcEnc, s'⟩, ⟨⟨w0, s''⟩, _, hw0⟩, ⟨⟨kRand, s'''⟩, ⟨kRand', hkRand', hkEq⟩, heq⟩⟩ :=
          hsupp
        have hkcEnc : kcEnc = List.take (C * (caller.1 + req.length + 1) ^ D) w0 :=
          (Prod.mk.inj hw0).1.symm
        have hkEq' : kRand = kRand' := (Prod.mk.inj hkEq).1.symm
        subst hkEq'
        have hres1 : result.1 = encPair encBits encBits (kRand.1, dropFrame kcEnc) :=
          (Prod.mk.inj (Prod.mk.inj heq).1).1
        rw [hres1]
        have hlenPair : (encPair encBits encBits (kRand.1, dropFrame kcEnc)).length =
            2 * kRand.1.length + 1 + (dropFrame kcEnc).length := by enc_len
        have hk1 : kRand.1.length ≤ C * (caller.1 + 1) ^ D := by
          have hb := hsampleBound caller.1 kRand hkRand'
          have hle : kRand.1.length ≤ (encPair encBits encBits kRand).length := by enc_len
          exact hle.trans hb
        have hk2 : C * (caller.1 + 1) ^ D ≤ C * (caller.1 + req.length + 1) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
        have hdrop : (dropFrame kcEnc).length ≤ C * (caller.1 + req.length + 1) ^ D := by
          rw [hkcEnc]
          exact (length_dropFrame_le _).trans (List.length_take_le _ _)
        rw [hlenPair]
        dsimp only [resources]
        omega
  rw [PRHIDAdversary.isPPT_iff] at hA ⊢
  have hRun := hA.run_interpret_preprocess_open_of_polyBounded
    (input := eIn) (operationEncoding := encPRHIDOp) (stateEncoding := encBool)
    (handler := resampleKeyHandler H C D)
    (prepare := id) (initial := fun _ => false) (resources := resources)
    ComputableInPolyTime.id' hHandler (ComputableInPolyTime.const false)
    (fun _ _ => True) (fun _ => trivial) hRes hPreserve
  have hfst : ComputableInPolyTime (fun p : Bool × Bool => p.1) (encPair encBool encBool) encBool :=
    by polytime
  exact (hRun.map hfst).isOraclePPT

private theorem eval_prHIDCPAGame_resampleKeyAdv {H : HIBE}
    {sampleK sampleC : ℕ → ProbComp (List Bool)}
    (hProd : HasProductSampleKC H sampleK sampleC) (C D : ℕ)
    (hBound : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ req : List Bool,
        (∀ key ∈ (ProbComp.eval (H.skGen n msk req)).support,
          (encPair encBits encBits key).length ≤ C * (n + req.length + 1) ^ D) ∧
        (∀ kc ∈ (ProbComp.eval (H.enc n pk req)).support,
          (encPair encBits encBits kc).length ≤ C * (n + req.length + 1) ^ D) ∧
        (∀ kc ∈ (ProbComp.eval (H.sampleKC n)).support,
          (encPair encBits encBits kc).length ≤ C * (n + req.length + 1) ^ D))
    (A : PRHIDAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (prHIDCPAGame H (resampleKeyAdv H C D A) bit n) =
      if bit then ProbComp.eval (prHIDCPAGame H A true n)
      else ProbComp.eval (indHIDCPAGame H A true n) := by
  rw [eval_prHIDCPAGame]
  have hAux : ∀ (pk msk : List Bool), (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      (ProbOracleComp.runWith
        (fun req st => ProbComp.eval (prHIDOracle H bit n pk msk req st))
        ((resampleKeyAdv H C D A).run n pk) { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false) =
      (ProbOracleComp.runWith
        (fun req st =>
          if bit then ProbComp.eval (prHIDOracle H true n pk msk req st)
          else ProbComp.eval (indHIDOracle H true n pk msk req st))
        (A.run n pk) { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false) := by
    intro pk msk hkg
    simp only [resampleKeyAdv]
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
      PMF.map_comp]
    let jointOracle : PRHIDOp × List Bool → StateT (Bool × PRHIDState) PMF (List Bool) :=
      fun q state =>
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (prHIDOracle H bit n pk msk req st))
          (resampleKeyHandler H C D (n, pk) q state.1) state.2).map
            fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    let targetOracle : PRHIDOp × List Bool → StateT PRHIDState PMF (List Bool) :=
      fun req st =>
        if bit then ProbComp.eval (prHIDOracle H true n pk msk req st)
        else ProbComp.eval (indHIDOracle H true n pk msk req st)
    let inv : Bool × PRHIDState → Prop := fun st => st.1 = st.2.challengeId.isSome
    have hsim : (ProbOracleComp.runWith jointOracle (A.run n pk)
          (false, { queriedIds := [], challengeId := none })).map
          (fun (a, s') => (a, s'.2)) =
        ProbOracleComp.runWith targetOracle (A.run n pk)
          { queriedIds := [], challengeId := none } := by
      refine ProbOracleComp.runWith_map_state_of_invariant jointOracle targetOracle Prod.snd inv
        ?_ ?_ (A.run n pk) (false, { queriedIds := [], challengeId := none }) rfl
      · intro ⟨op, req⟩ ⟨ch, ext⟩ hinv a ⟨ch', ext'⟩ hmem
        dsimp only [jointOracle] at hmem
        cases op with
        | uskGen =>
          simp only [resampleKeyHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, prHIDOracle_uskGen,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_map_iff,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
          obtain ⟨⟨⟨a0, ch0⟩, ext0⟩, ⟨⟨w1, ext1⟩, ⟨⟨w2, ext2⟩, ⟨key, _, hkey⟩, hmap⟩, h1⟩, h2⟩ :=
            hmem
          simp only [Prod.mk.injEq, Prod.map_apply, id_eq] at hkey hmap h1 h2
          rcases hkey with ⟨_, rfl⟩
          rcases hmap with ⟨_, rfl⟩
          rcases h1 with ⟨⟨_, rfl⟩, rfl⟩
          rcases h2 with ⟨_, rfl, rfl⟩
          exact hinv
        | enc =>
          by_cases hch : ch = true
          · subst hch
            simp only [resampleKeyHandler, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl, rfl⟩
            exact hinv
          · have hchf : ch = false := Bool.eq_false_iff.mpr hch
            subst hchf
            have hcid : ext.challengeId = none :=
              Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hinv.symm)
            rcases ext with ⟨qs, cid⟩
            dsimp only at hcid
            subst hcid
            simp only [resampleKeyHandler, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, prHIDOracle_enc_none, PMF.mem_support_map_iff,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
            obtain ⟨⟨⟨a0, ch0⟩, ext0⟩,
              ⟨⟨w1, ext1⟩, ⟨⟨w2, ext2⟩, hinner, hmap⟩,
                ⟨⟨kR, ext3⟩, ⟨kR', _, hkR⟩, h1⟩⟩, h2⟩ := hmem
            have hext : ext2 = PRHIDState.mk qs (some req) := by
              cases bit <;>
                simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hinner <;>
                rcases hinner with ⟨_, _, _, heq⟩ <;> exact heq
            simp only [Prod.mk.injEq, Prod.map_apply, id_eq] at hmap hkR h1 h2
            rcases hmap with ⟨_, rfl⟩
            rcases hkR with ⟨_, rfl⟩
            rcases h1 with ⟨⟨_, rfl⟩, rfl⟩
            rcases h2 with ⟨_, rfl, rfl⟩
            rw [hext]
            rfl
      · intro ⟨op, req⟩ ⟨ch, ext⟩ hinv
        dsimp only [jointOracle, targetOracle]
        cases op with
        | uskGen =>
          simp only [resampleKeyHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, prHIDOracle_uskGen,
            indHIDOracle_uskGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, ite_self]
          refine pmf_bind_congr_support _ _ _ fun key hkey => ?_
          have hlen := (hBound n pk msk hkg req).1 key hkey
          rw [List.take_of_length_le hlen]
        | enc =>
          by_cases hch : ch = true
          · subst hch
            have hsome : ext.challengeId.isSome = true := hinv.symm
            rcases ext with ⟨qs, cid⟩
            cases cid with
            | none => simp at hsome
            | some prev =>
              simp only [resampleKeyHandler, ↓reduceIte, ProbOracleComp.runWith_pure,
                PMF.pure_map, prHIDOracle_enc_some, indHIDOracle_enc_some, ProbComp.eval_pure,
                ite_self]
          · have hchf : ch = false := Bool.eq_false_iff.mpr hch
            subst hchf
            have hcid : ext.challengeId = none :=
              Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hinv.symm)
            rcases ext with ⟨qs, cid⟩
            dsimp only at hcid
            subst hcid
            cases bit with
            | false =>
              simp only [resampleKeyHandler, Bool.false_eq_true, ↓reduceIte,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, prHIDOracle_enc_none, indHIDOracle_enc_none,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
                PMF.bind_map, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
                Function.comp_def]
              refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
              have hlen := (hBound n pk msk hkg req).2.1 (k, c) hkc
              rw [List.take_of_length_le hlen, dropFrame_encPair_bits]
            | true =>
              simp only [resampleKeyHandler, Bool.false_eq_true, ↓reduceIte,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, prHIDOracle_enc_none, ProbComp.eval_bind,
                ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_map,
                PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
              have htake : ((ProbComp.eval (H.sampleKC n)).bind fun kc =>
                  (ProbComp.eval (H.sampleKC n)).bind fun kRand =>
                    PMF.pure (encPair encBits encBits
                      (kRand.1, dropFrame (List.take (C * (n + req.length + 1) ^ D)
                        (encPair encBits encBits kc))),
                      PRHIDState.mk qs (some req))) =
                ((ProbComp.eval (H.sampleKC n)).bind fun kc =>
                  (ProbComp.eval (H.sampleKC n)).map fun kRand => (kRand.1, kc.2)).map
                    fun kc' =>
                      (encPair encBits encBits kc', PRHIDState.mk qs (some req)) := by
                rw [PMF.map_bind]
                refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
                have hlen := (hBound n pk msk hkg req).2.2 (k, c) hkc
                rw [List.take_of_length_le hlen, dropFrame_encPair_bits]
                simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
              rw [htake, resample_fst_sampleKC hProd n]
              rfl
    have hfin : ((ProbOracleComp.runWith jointOracle (A.run n pk)
          (false, { queriedIds := [], challengeId := none })).map
          (fun res => if res.2.2.admissible then res.1 else false)) =
        (ProbOracleComp.runWith targetOracle (A.run n pk)
          { queriedIds := [], challengeId := none }).map
          (fun res => if res.2.admissible then res.1 else false) := by
      rw [← hsim, PMF.map_comp]
      rfl
    exact hfin
  cases bit with
  | true =>
    simp only [↓reduceIte, eval_prHIDCPAGame]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    simpa using hAux pk msk hkg
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, eval_indHIDCPAGame]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    simpa using hAux pk msk hkg

/-- **PR-HID-CPA implies IND-HID-CPA**: for any PPT HIBE `H` whose public-parameter sampler
`H.sampleKC` is a product distribution `sampleK × sampleC`, `PR-HID-CPA` security implies
`IND-HID-CPA` (key indistinguishability) security. -/
theorem isPRHIDCPA_imp_isINDHIDCPA {H : HIBE} {sampleK sampleC : ℕ → ProbComp (List Bool)}
    (hH : H.IsPPT) (hProd : HasProductSampleKC H sampleK sampleC) (hPR : H.IsPRHIDCPA) :
    H.IsINDHIDCPA := by
  rw [HIBE.isINDHIDCPA_iff]
  rw [HIBE.isPRHIDCPA_iff] at hPR
  obtain ⟨C, D, hBound, hSampleBound⟩ := exists_uniform_oracle_reply_poly hH
  intro A hA
  let B := resampleKeyAdv H C D A
  have hB : B.IsPPT := isOraclePPT_resampleKeyAdv hH hA C D hSampleBound
  have h1 : Negligible (fun n => Game.advantage
      (ProbComp.eval (prHIDCPAGame H A false n))
      (ProbComp.eval (prHIDCPAGame H A true n))) := hPR A hA
  have h2 : Negligible (fun n => Game.advantage
      (ProbComp.eval (prHIDCPAGame H B false n))
      (ProbComp.eval (prHIDCPAGame H B true n))) := hPR B hB
  refine negligible_of_le (h1.add h2) fun n => ?_
  have hfalse : ProbComp.eval (indHIDCPAGame H A false n) =
      ProbComp.eval (prHIDCPAGame H A false n) := by
    rw [eval_indHIDCPAGame, eval_prHIDCPAGame]
    congr 1; funext keys; congr 1; congr 1
    funext req st
    rcases req with ⟨op, req⟩
    cases op with
    | uskGen => simp only [indHIDOracle_uskGen, prHIDOracle_uskGen]
    | enc =>
      rcases st with ⟨qs, cid⟩
      cases cid with
      | none =>
        simp only [indHIDOracle_enc_none, prHIDOracle_enc_none, Bool.false_eq_true, ↓reduceIte]
      | some prev =>
        simp only [indHIDOracle_enc_some, prHIDOracle_enc_some]
  have hBfalse : ProbComp.eval (prHIDCPAGame H B false n) =
      ProbComp.eval (indHIDCPAGame H A true n) := by
    simpa [B] using eval_prHIDCPAGame_resampleKeyAdv hProd C D hBound A false n
  have hBtrue : ProbComp.eval (prHIDCPAGame H B true n) =
      ProbComp.eval (prHIDCPAGame H A true n) := by
    simpa [B] using eval_prHIDCPAGame_resampleKeyAdv hProd C D hBound A true n
  dsimp only
  rw [hfalse, ← hBfalse]
  calc
    Game.advantage (ProbComp.eval (prHIDCPAGame H A false n))
        (ProbComp.eval (prHIDCPAGame H B false n))
      ≤ Game.advantage (ProbComp.eval (prHIDCPAGame H A false n))
          (ProbComp.eval (prHIDCPAGame H A true n)) +
        Game.advantage (ProbComp.eval (prHIDCPAGame H A true n))
          (ProbComp.eval (prHIDCPAGame H B false n)) :=
      Game.advantage_triangle _ _ _
    _ = Game.advantage (ProbComp.eval (prHIDCPAGame H A false n))
          (ProbComp.eval (prHIDCPAGame H A true n)) +
        Game.advantage (ProbComp.eval (prHIDCPAGame H B false n))
          (ProbComp.eval (prHIDCPAGame H B true n)) := by
      rw [← hBtrue, Game.advantage_comm (ProbComp.eval (prHIDCPAGame H B true n))]

end Papers.arxiv_2603_12871
