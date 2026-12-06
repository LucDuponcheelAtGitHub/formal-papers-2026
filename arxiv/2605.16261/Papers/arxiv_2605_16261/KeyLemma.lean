module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v1,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.MeasureDensity
public import Papers.arxiv_2605_16261.QStructure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.Primrec.List

/-!
# Volume Decomposition, Structural Summary, and the Key Lemma (`arXiv:2605.16261`, §2.4, §4.5–§4.7)

This module proves the three culminating results of Section 4 of `arXiv:2605.16261`:

* **Lemma `lemma:volume_decomposition`** (`volume_decomposition`): splits the extension volumes
  `|T_q(x)|` and `|T_n(⟨q̃, x⟩)|` into their past parts `St^{w_n}` and their future parts
  `|T_q(⟨x, q̃, α⟩)|` and `|T_n(⟨x, q, w_n⟩)|` up to multiplicative constants `2^{O(1)}`.
* **Lemma `lemma:structural_summary`** (`structural_summary_dyadic` and `structural_summary`):
  consolidates the five structural relations linking `C_V(x)`, `|T_q(x)|`, `|T_q(⟨x, q̃, α⟩)|`,
  `K(⟨q̃, x⟩ | n)`, and `|T_n(⟨x, q, w_n⟩)|` in both exact dyadic (`ℕ`) and `Real.logb 2` forms.
* **Key Lemma `lemma:unified_gap`** (`algAStepWith`, `algAStep`, `algA`, `key_lemma_unified_gap`):
  defines the deterministic threshold algorithm `A(n, w, x, q)` and proves that on the true marker
  `w = w_n` (for sufficiently large `n = tower i` and `d`):
  1. `C_V(x) ≤ q → B ≤ |T_n(⟨x, q, w_n⟩)|`, and
  2. `B ≤ |T^{√d}_n(⟨x, q, w_n⟩)| → C_V(x) ≤ q + d / 2`.

## Main definitions

* `Papers.«arxiv-2605.16261».algAStepWith`, `algAStep`, `algA`: the primitive recursive
  step-indexed and partial recursive versions of Algorithm `A`.

## Main results

* `Papers.«arxiv-2605.16261».volume_decomposition` (**Lemma `lemma:volume_decomposition`**)
* `Papers.«arxiv-2605.16261».structural_summary` (**Lemma `lemma:structural_summary`**)
* `Papers.«arxiv-2605.16261».key_lemma_unified_gap` (**Key Lemma `lemma:unified_gap`**)
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable

/-! ### Arithmetic helpers and `waitInBaseVTable` -/

/-- `(2 ^ q).size - 1 = q` for every `q : ℕ`. -/
theorem two_pow_size_sub_one (q : ℕ) : (2 ^ q).size - 1 = q := by
  have hle : (2 ^ q).size ≤ q + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self q))
  have hge : q + 1 ≤ (2 ^ q).size := by
    by_contra hlt
    have := Nat.size_le.mp (show (2 ^ q).size ≤ q by omega)
    omega
  omega

/-- Growth domination: for any `A B C : ℕ`, `A * n ^ Nat.log 2 n + B * n + C < 2 ^ n` for all
sufficiently large `n`. -/
theorem exists_mul_pow_log_add_lt_two_pow (A B C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, A * n ^ Nat.log 2 n + B * n + C < 2 ^ n := by
  obtain ⟨N₀, hN₀⟩ := exists_quad_size_lt 1 (A + B + C + 2)
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hq : n.size ^ 2 + (A + B + C + 2) < n / 2 := by
    have := hN₀ n (le_trans (le_max_right _ _) hn)
    omega
  have hlt_n : n < 2 ^ n.size := Nat.lt_size_self n
  have hlog_le : Nat.log 2 n ≤ n.size :=
    Nat.log_lt_of_lt_pow (by omega) hlt_n |>.le
  have hpow_le : n ^ Nat.log 2 n ≤ 2 ^ (n.size ^ 2) := by
    calc n ^ Nat.log 2 n
        ≤ (2 ^ n.size) ^ Nat.log 2 n := Nat.pow_le_pow_left hlt_n.le _
      _ = 2 ^ (n.size * Nat.log 2 n) := (pow_mul 2 n.size _).symm
      _ ≤ 2 ^ (n.size ^ 2) := Nat.pow_le_pow_right (by decide)
          (by rw [sq]; exact Nat.mul_le_mul_left _ hlog_le)
  have hsz_le : n.size ≤ n.size ^ 2 := by nlinarith
  have hn_le : n ≤ 2 ^ (n.size ^ 2) :=
    hlt_n.le.trans (Nat.pow_le_pow_right (by decide) hsz_le)
  have h1_le : 1 ≤ 2 ^ (n.size ^ 2) := Nat.one_le_pow _ _ (by decide)
  have hsum : A * n ^ Nat.log 2 n + B * n + C ≤ (A + B + C) * 2 ^ (n.size ^ 2) := by
    calc A * n ^ Nat.log 2 n + B * n + C
        ≤ A * 2 ^ (n.size ^ 2) + B * 2 ^ (n.size ^ 2) + C * 2 ^ (n.size ^ 2) := by
          gcongr; exact Nat.le_mul_of_pos_right C (by omega)
      _ = (A + B + C) * 2 ^ (n.size ^ 2) := by ring
  have hcoeff : A + B + C < 2 ^ (A + B + C + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  calc A * n ^ Nat.log 2 n + B * n + C
      ≤ (A + B + C) * 2 ^ (n.size ^ 2) := hsum
    _ < 2 ^ (A + B + C + 1) * 2 ^ (n.size ^ 2) :=
        Nat.mul_lt_mul_of_pos_right hcoeff (by omega)
    _ = 2 ^ (A + B + C + 1 + n.size ^ 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)

/-- Wait until `baseV` halts on `p` with output `out`, and then find the first step `T` where
`(out, p.length) ∈ baseVTable T`. -/
private def waitInBaseVTable (p : List Bool) : Part (List Bool × ℕ) :=
  (Nat.rfind fun k ↦ Part.some (decide (baseVRunFor p k).isSome)).bind fun k ↦
    let out := (baseVRunFor p k).getD []
    (Nat.rfind fun T ↦ Part.some (decide ((out, p.length) ∈ baseVTable T))).map fun T ↦ (out, T)

private theorem partrec_waitInBaseVTable : Partrec waitInBaseVTable := by
  have hfind1 : Partrec fun p : List Bool ↦
      Nat.rfind fun k ↦ Part.some (decide (baseVRunFor p k).isSome) := by
    refine Partrec.rfind ?_
    have his : Primrec fun pk : List Bool × ℕ ↦ (baseVRunFor pk.1 pk.2).isSome :=
      Primrec.option_isSome.comp (primrec₂_baseVRunFor.comp Primrec.fst Primrec.snd)
    exact (primrec_decide_of_pred (Primrec.eq.comp his (Primrec.const true))).of_eq
      (fun pk ↦ by cases (baseVRunFor pk.1 pk.2).isSome <;> rfl) |>.to_comp
  have hout : Primrec fun pk : List Bool × ℕ ↦ (baseVRunFor pk.1 pk.2).getD [] :=
    Primrec.option_getD.comp (primrec₂_baseVRunFor.comp Primrec.fst Primrec.snd)
      (Primrec.const [])
  have hfind2 : Partrec fun pk : List Bool × ℕ ↦
      Nat.rfind fun T ↦
        Part.some (decide (((baseVRunFor pk.1 pk.2).getD [], pk.1.length) ∈ baseVTable T)) := by
    refine Partrec.rfind ?_
    have hpair : Primrec fun pkT : (List Bool × ℕ) × ℕ ↦
        ((baseVRunFor pkT.1.1 pkT.1.2).getD [], pkT.1.1.length) :=
      Primrec.pair (hout.comp Primrec.fst) (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    exact (primrec_decide_of_pred
      (primrecRel_list_mem.comp hpair (primrec_baseVTable.comp Primrec.snd))).to_comp
  have hpost : Primrec fun arg : (List Bool × ℕ) × ℕ ↦
      ((baseVRunFor arg.1.1 arg.1.2).getD [], arg.2) :=
    Primrec.pair (hout.comp Primrec.fst) Primrec.snd
  exact Partrec.bind hfind1 (Partrec.map hfind2 hpost.to_comp.to₂)

private theorem waitInBaseVTable_mem_of_produces {p out : List Bool}
    (h : baseV.Produces p out) :
    ∃ T, (out, T) ∈ waitInBaseVTable p ∧ (out, p.length) ∈ baseVTable T := by
  classical
  obtain ⟨k₀, hk₀⟩ := baseV_produces_iff_exists_baseVRunFor.mp h
  have hex1 : ∃ k, (baseVRunFor p k).isSome = true := ⟨k₀, by simp [hk₀]⟩
  let k₁ := Nat.find hex1
  have hk₁_some : (baseVRunFor p k₁).isSome = true := Nat.find_spec hex1
  obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hk₁_some
  have hout_eq : out' = out := by
    have h1 := baseVRunFor_mono (le_max_left k₁ k₀) hout'
    have h2 := baseVRunFor_mono (le_max_right k₁ k₀) hk₀
    exact Option.some.inj (h1.symm.trans h2)
  rw [hout_eq] at hout'
  obtain ⟨T₀, hT₀⟩ := exists_mem_baseVTable_of_produces h
  have hex2 : ∃ T, (out, p.length) ∈ baseVTable T := ⟨T₀, hT₀⟩
  let T₁ := Nat.find hex2
  have hT₁_mem : (out, p.length) ∈ baseVTable T₁ := Nat.find_spec hex2
  refine ⟨T₁, ?_, hT₁_mem⟩
  simp only [waitInBaseVTable, Part.mem_bind_iff, Part.mem_map_iff]
  refine ⟨k₁, ?_, T₁, ?_, by simp [hout']⟩
  · refine (Nat.mem_rfind (p := fun k ↦ Part.some (decide (baseVRunFor p k).isSome))
      (n := k₁)).mpr ?_
    refine ⟨by simp [hout'], fun {j} hj ↦ ?_⟩
    rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min hex1 hj
  · simp only [hout', Option.getD_some]
    refine (Nat.mem_rfind
      (p := fun T ↦ Part.some (decide ((out, p.length) ∈ baseVTable T))) (n := T₁)).mpr ?_
    refine ⟨by simp [hT₁_mem], fun {j} hj ↦ ?_⟩
    rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min hex2 hj

/-- Uniform prefix-complexity upper bounds showing that every target string arising in the
volume decomposition and structural summary satisfies `K(y | m) + c_pad ≤ 2^m`. -/
private theorem exists_K_bounds_all_targets (c_pad : ℕ) :
    ∃ N_K : ℕ, ∀ (i q : ℕ) (x : List Bool),
      let n := tower i
      N_K ≤ n → n ≤ q → q < n ^ Nat.log 2 n → x.length ≤ n ^ Nat.log 2 n →
      let qTilde := algBStep n (lastPairStep n) q
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      (condUniversalPrefixBits (natBits q)).complexity x + c_pad ≤ 2 ^ q ∧
      (condUniversalPrefixBits (natBits q)).complexity
          (bitPair3 x qTilde (natBits α)) + c_pad ≤ 2 ^ q ∧
      (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x) + c_pad ≤ 2 ^ n ∧
      (condUniversalPrefixBits (natBits n)).complexity
          (bitPair3 x (natBits q) (wPair n)) + c_pad ≤ 2 ^ n := by
  obtain ⟨n_B, c_B, hqB⟩ := q_tilde_properties
  obtain ⟨c_lin, hc_lin⟩ := exists_complexity_condUniversalPrefixBits_le_two_mul_length
  obtain ⟨c_bp, hc_bp⟩ := exists_complexity_condUniversalPrefixBits_bitPair_le
  obtain ⟨c_w, hc_w⟩ := exists_complexity_baseV_wPair_le
  obtain ⟨c_pref, _, _, _, hpref⟩ := prefix_basic_properties_bits
  obtain ⟨c_wn, hc_wn⟩ := exists_abs_complexity_condBaseV_wPair_sub_le
  obtain ⟨N_g, hN_g⟩ := exists_mul_pow_log_add_lt_two_pow 8 8
    (c_pad + 12 * c_lin + 4 * c_bp + 4 * c_wn + c_pref + 100)
  obtain ⟨N_q, hN_q⟩ := exists_quad_size_lt 16 1
  refine ⟨max (max n_B N_g) (max N_q 16), ?_⟩
  intro i q x n hn hnq hqlt hxlen qTilde α
  have hn_B : n_B ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_g : N_g ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_q : N_q ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hB := hqB n (lastPairStep n) q hn_B le_rfl hnq hqlt
  have hqsz : q.size ≤ n.size ^ 2 := size_le_sq_of_lt_pow_log hqlt
  have hquad : 16 * n.size ^ 2 + 1 < n / 2 := hN_q n hn_q
  have hgrow := hN_g n hn_g
  have h2n_le_2q : 2 ^ n ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hnq
  have hqT_len : qTilde.length ≤ 4 * q.size + 5 := hB.1
  have hα_le : α ≤ 2 * qTilde.length + c_lin := hc_lin qTilde (natBits n)
  have hα_sz : α.size ≤ α + 4 := by have := two_mul_size_le_add_four α; omega
  have hK_xq : (condUniversalPrefixBits (natBits q)).complexity x ≤ 2 * x.length + c_lin :=
    hc_lin x (natBits q)
  have hK_xn : (condUniversalPrefixBits (natBits n)).complexity x ≤ 2 * x.length + c_lin :=
    hc_lin x (natBits n)
  have hK_qTq : (condUniversalPrefixBits (natBits q)).complexity qTilde ≤
      2 * qTilde.length + c_lin := hc_lin qTilde (natBits q)
  have hK_qTn : (condUniversalPrefixBits (natBits n)).complexity qTilde ≤
      2 * qTilde.length + c_lin := hc_lin qTilde (natBits n)
  have hK_αq : (condUniversalPrefixBits (natBits q)).complexity (natBits α) ≤
      2 * α.size + c_lin := by simpa [length_natBits] using hc_lin (natBits α) (natBits q)
  have hK_qqn : (condUniversalPrefixBits (natBits n)).complexity (natBits q) ≤
      2 * q.size + c_lin := by simpa [length_natBits] using hc_lin (natBits q) (natBits n)
  have hC_wn : (condBaseV (natBits n)).complexity (wPair n) ≤ n + c_wn := by
    have := (abs_le.mp (hc_wn n)).2; omega
  have hK_wn : (condUniversalPrefixBits (natBits n)).complexity (wPair n) ≤
      2 * n + 2 * c_wn + c_pref + 4 := by
    have h1 := hpref (wPair n) (natBits n)
    have h2 := two_mul_size_le_add_four ((condBaseV (natBits n)).complexity (wPair n))
    omega
  have h3a : (condUniversalPrefixBits (natBits q)).complexity (bitPair3 x qTilde (natBits α)) ≤
      (condUniversalPrefixBits (natBits q)).complexity x +
        (condUniversalPrefixBits (natBits q)).complexity qTilde +
        (condUniversalPrefixBits (natBits q)).complexity (natBits α) + 2 * c_bp := by
    rw [bitPair3_eq]
    have e1 := hc_bp x (bitPair qTilde (natBits α)) (natBits q)
    have e2 := hc_bp qTilde (natBits α) (natBits q)
    omega
  have h3b : (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x) ≤
      (condUniversalPrefixBits (natBits n)).complexity qTilde +
        (condUniversalPrefixBits (natBits n)).complexity x + c_bp := hc_bp qTilde x (natBits n)
  have h3c : (condUniversalPrefixBits (natBits n)).complexity (bitPair3 x (natBits q) (wPair n)) ≤
      (condUniversalPrefixBits (natBits n)).complexity x +
        (condUniversalPrefixBits (natBits n)).complexity (natBits q) +
        (condUniversalPrefixBits (natBits n)).complexity (wPair n) + 2 * c_bp := by
    rw [bitPair3_eq]
    have e1 := hc_bp x (bitPair (natBits q) (wPair n)) (natBits n)
    have e2 := hc_bp (natBits q) (wPair n) (natBits n)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### Lemma `lemma:volume_decomposition`: Volume Decomposition -/

/-- **Lemma `lemma:volume_decomposition` (Volume Decomposition)** (`arXiv:2605.16261`, §4.5):
for all sufficiently large `n = tower i`, `n ≤ q < n ^ Nat.log 2 n`, and `|x| ≤ n ^ Nat.log 2 n`,
with `q̃ = algBStep n (lastPairStep n) q` and `α = K(q̃ | n)`:
1. `|T_q(x)| ≍ |St^{w_n}_q(x)| + |T_q(⟨x, q̃, α⟩)|`,
2. `|T_n(⟨q̃, x⟩)| ≍ |St^{w_n}_n(⟨q̃, x⟩)| + |T_n(⟨x, q, w_n⟩)|`. -/
theorem volume_decomposition :
    ∃ n_V c_V : ℕ, ∀ (i q : ℕ) (x : List Bool),
      let n := tower i
      n_V ≤ n → n ≤ q → q < n ^ Nat.log 2 n → x.length ≤ n ^ Nat.log 2 n →
      let qTilde := algBStep n (lastPairStep n) q
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      ((pastExtSet (lastPairStep n) q x).ncard +
          (extSet q (bitPair3 x qTilde (natBits α))).ncard ≤
        2 ^ c_V * (extSet q x).ncard) ∧
      ((extSet q x).ncard ≤
        2 ^ c_V * ((pastExtSet (lastPairStep n) q x).ncard +
          (extSet q (bitPair3 x qTilde (natBits α))).ncard)) ∧
      ((pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
          (extSet n (bitPair3 x (natBits q) (wPair n))).ncard ≤
        2 ^ c_V * (extSet n (bitPair qTilde x)).ncard) ∧
      ((extSet n (bitPair qTilde x)).ncard ≤
        2 ^ c_V * ((pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
          (extSet n (bitPair3 x (natBits q) (wPair n))).ncard)) := by
  obtain ⟨c_r, hc_r⟩ := exists_extSetRelax_le_two_pow_mul_extSet
  obtain ⟨c_sh, hc_sh⟩ := exists_extSet_le_two_pow_mul_extSet_of_condBaseV
  obtain ⟨n_B, c_B, hqB⟩ := q_tilde_properties
  -- Lower bound 1: extract `x` from `bitPair3 x qTilde (natBits α)`:
  obtain ⟨c_lo1, hc_lo1⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun y _ ↦ Part.some (bitFst y))
    (Partrec.some.comp (primrec_bitFst.comp Primrec.fst).to_comp)
  -- Lower bound 2: reconstruct `bitPair qTilde x` from `bitPair3 x (natBits q) (wPair n)`:
  let recLo2 : List Bool → List Bool →. List Bool := fun z _ ↦
    let x := bitFst z
    let q := bitsToNat (bitFst (bitSnd z))
    let w := bitSnd (bitSnd z)
    (algB (towerFloor q) w q).map fun qT ↦ bitPair qT x
  have hrecLo2 : Partrec₂ recLo2 := by
    have harg : Primrec fun zp : List Bool × List Bool ↦
        ((towerFloor (bitsToNat (bitFst (bitSnd zp.1))), bitSnd (bitSnd zp.1)),
          bitsToNat (bitFst (bitSnd zp.1))) := by
      have hq : Primrec fun zp : List Bool × List Bool ↦ bitsToNat (bitFst (bitSnd zp.1)) :=
        primrec_bitsToNat.comp (primrec_bitFst.comp (primrec_bitSnd.comp Primrec.fst))
      exact Primrec.pair (Primrec.pair (primrec_towerFloor.comp hq)
        (primrec_bitSnd.comp (primrec_bitSnd.comp Primrec.fst))) hq
    have hpost : Primrec fun arg : (List Bool × List Bool) × List Bool ↦
        bitPair arg.2 (bitFst arg.1.1) :=
      primrec₂_bitPair.comp Primrec.snd (primrec_bitFst.comp (Primrec.fst.comp Primrec.fst))
    exact Partrec.map (partrec_algB.comp harg.to_comp) hpost.to_comp.to₂
  obtain ⟨c_lo2, hc_lo2⟩ := exists_complexity_condBaseV_le_of_partrec₂ hrecLo2
  -- Future decoder 1: given `selfDelimitingCode (natBits Δ) ++ p`, recover `Q = |p| + Δ = 2^q`,
  -- `q = Q.size - 1`, `n = towerFloor q`, wait for `(xs, T)`, set `T_w = lastStepBefore n T`,
  -- compute `qT = algBStep n T_w q`, `α = approxK T_w (natBits n) qT`, output
  -- `bitPair (bitPair3 (bitFst xs) qT (natBits α)) (bitSnd xs)`:
  let futureDec1 : List Bool →. List Bool := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun dp ↦
        let q := (dp.2.length + bitsToNat dp.1).size - 1
        let n := towerFloor q
        (waitInBaseVTable dp.2).map fun xsT ↦
          let T_w := lastStepBefore n xsT.2
          let qT := algBStep n T_w q
          let α := approxK T_w (natBits n) qT
          bitPair (bitPair3 (bitFst xsT.1) qT (natBits α)) (bitSnd xsT.1)
  have hfutureDec1 : Partrec futureDec1 := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hwait : Partrec fun arg : List Bool × (List Bool × List Bool) ↦
        waitInBaseVTable arg.2.2 :=
      partrec_waitInBaseVTable.comp (Computable.snd.comp Computable.snd)
    have hpost : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
        let q := (arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1
        let n := towerFloor q
        let T_w := lastStepBefore n arg.2.2
        let qT := algBStep n T_w q
        let α := approxK T_w (natBits n) qT
        bitPair (bitPair3 (bitFst arg.2.1) qT (natBits α)) (bitSnd arg.2.1) := by
      have hsz : Primrec (fun m : ℕ ↦ m.size) :=
        (Primrec.list_length.comp primrec_natBits).of_eq fun m ↦ length_natBits m
      have hq : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          (arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1 :=
        Primrec.nat_sub.comp
          (hsz.comp (Primrec.nat_add.comp
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (primrec_bitsToNat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
          (Primrec.const 1)
      have hn : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1) :=
        primrec_towerFloor.comp hq
      have hTw : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
            arg.2.2 :=
        primrec₂_lastStepBefore.comp hn (Primrec.snd.comp Primrec.snd)
      have hqT : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          algBStep (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
            (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
              arg.2.2)
            ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1) :=
        primrec_algBStep.comp (Primrec.pair (Primrec.pair hn hTw) hq)
      have hα : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          approxK
            (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
              arg.2.2)
            (natBits (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)))
            (algBStep (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
              (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
                arg.2.2)
              ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)) :=
        primrec_approxK.comp (Primrec.pair (Primrec.pair hTw (primrec_natBits.comp hn)) hqT)
      have hbp3 : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          bitPair3 (bitFst arg.2.1)
            (algBStep (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
              (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
                arg.2.2)
              ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
            (natBits (approxK
              (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
                arg.2.2)
              (natBits (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)))
              (algBStep (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
                (lastStepBefore (towerFloor ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1))
                  arg.2.2)
                ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)))) :=
        (primrec₂_bitPair.comp (primrec_bitFst.comp (Primrec.fst.comp Primrec.snd))
          (primrec₂_bitPair.comp hqT (primrec_natBits.comp hα))).of_eq fun _ ↦
            (bitPair3_eq _ _ _).symm
      exact primrec₂_bitPair.comp hbp3 (primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd))
    exact Partrec.bind hopt (Partrec.map hwait hpost.to_comp.to₂)
  obtain ⟨c_f1, hc_f1⟩ := exists_complexity_baseV_le_of_partrec hfutureDec1
  -- Future decoder 2: given `selfDelimitingCode (natBits Δ) ++ p`, recover `n`, wait for `(out, T)`
  -- where `out = ⟨⟨q̃, x⟩, s⟩`, recover `w` via `lastPairBefore n T`, output `⟨⟨x, q, w⟩, s⟩`:
  let futureDec2 : List Bool →. List Bool := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun dp ↦
        let n := (dp.2.length + bitsToNat dp.1).size - 1
        (waitInBaseVTable dp.2).map fun outT ↦
          let qTx := bitFst outT.1
          let s := bitSnd outT.1
          let qT := bitFst qTx
          let x := bitSnd qTx
          let qBits := natBits (bitsToNat (bitFst qT))
          let wp := (lastPairBefore n outT.2).getD ([], 0)
          let w := bitPair wp.1 (natBits wp.2)
          bitPair (bitPair3 x qBits w) s
  have hfutureDec2 : Partrec futureDec2 := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hwait : Partrec fun arg : List Bool × (List Bool × List Bool) ↦
        waitInBaseVTable arg.2.2 :=
      partrec_waitInBaseVTable.comp (Computable.snd.comp Computable.snd)
    have hpost : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
        let n := (arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1
        let qTx := bitFst arg.2.1
        let s := bitSnd arg.2.1
        let qT := bitFst qTx
        let x := bitSnd qTx
        let qBits := natBits (bitsToNat (bitFst qT))
        let wp := (lastPairBefore n arg.2.2).getD ([], 0)
        let w := bitPair wp.1 (natBits wp.2)
        bitPair (bitPair3 x qBits w) s := by
      have hsz : Primrec (fun m : ℕ ↦ m.size) :=
        (Primrec.list_length.comp primrec_natBits).of_eq fun m ↦ length_natBits m
      have hn : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          (arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1 :=
        Primrec.nat_sub.comp
          (hsz.comp (Primrec.nat_add.comp
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (primrec_bitsToNat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
          (Primrec.const 1)
      have hqTx : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          bitFst arg.2.1 := primrec_bitFst.comp (Primrec.fst.comp Primrec.snd)
      have hs : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          bitSnd arg.2.1 := primrec_bitSnd.comp (Primrec.fst.comp Primrec.snd)
      have hqBits : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          natBits (bitsToNat (bitFst (bitFst (bitFst arg.2.1)))) :=
        primrec_natBits.comp (primrec_bitsToNat.comp
          (primrec_bitFst.comp (primrec_bitFst.comp hqTx)))
      have hwp : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          (lastPairBefore ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)
            arg.2.2).getD ([], 0) :=
        Primrec.option_getD.comp
          (primrec₂_lastPairBefore.comp hn (Primrec.snd.comp Primrec.snd))
          (Primrec.const ([], 0))
      have hw : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          bitPair ((lastPairBefore ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)
            arg.2.2).getD ([], 0)).1
            (natBits ((lastPairBefore ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)
              arg.2.2).getD ([], 0)).2) :=
        primrec₂_bitPair.comp (Primrec.fst.comp hwp) (primrec_natBits.comp (Primrec.snd.comp hwp))
      have hbp3 : Primrec fun arg : (List Bool × (List Bool × List Bool)) × (List Bool × ℕ) ↦
          bitPair3 (bitSnd (bitFst arg.2.1))
            (natBits (bitsToNat (bitFst (bitFst (bitFst arg.2.1)))))
            (bitPair ((lastPairBefore ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)
              arg.2.2).getD ([], 0)).1
              (natBits ((lastPairBefore ((arg.1.2.2.length + bitsToNat arg.1.2.1).size - 1)
                arg.2.2).getD ([], 0)).2)) :=
        (primrec₂_bitPair.comp (primrec_bitSnd.comp hqTx)
          (primrec₂_bitPair.comp hqBits hw)).of_eq fun _ ↦ (bitPair3_eq _ _ _).symm
      exact primrec₂_bitPair.comp hbp3 hs
    exact Partrec.bind hopt (Partrec.map hwait hpost.to_comp.to₂)
  obtain ⟨c_f2, hc_f2⟩ := exists_complexity_baseV_le_of_partrec hfutureDec2
  -- Combine constants and K-bounds:
  let c_pad := max c_r c_sh
  obtain ⟨N_K, hN_K⟩ := exists_K_bounds_all_targets c_pad
  let c_V := max (max (4 * c_lo1 + c_sh + 1) (4 * c_lo2 + c_sh + 1))
    (max (2 * (c_f1 + 9) + c_r) (2 * (c_f2 + 9) + c_r))
  refine ⟨max n_B N_K, c_V, ?_⟩
  intro i q x n hn hnq hqlt hxlen qTilde α
  have hn_B : n_B ≤ n := le_trans (le_max_left _ _) hn
  have hn_K : N_K ≤ n := le_trans (le_max_right _ _) hn
  have hB := hqB n (lastPairStep n) q hn_B le_rfl hnq hqlt
  obtain ⟨hK_xq, hK_3q, hK_qTxn, hK_3n⟩ := hN_K i q x hn_K hnq hqlt hxlen
  have htf : towerFloor q = n := towerFloor_eq_of_lt_pow_log hnq hqlt
  -- Part 1a: Lower bound for Item 1:
  have h1_lo : (pastExtSet (lastPairStep n) q x).ncard +
      (extSet q (bitPair3 x qTilde (natBits α))).ncard ≤ 2 ^ c_V * (extSet q x).ncard := by
    have hpast : (pastExtSet (lastPairStep n) q x).ncard ≤ (extSet q x).ncard :=
      Set.ncard_le_ncard (pastExtSet_subset_extSet _ _ _) (finite_extSet q x)
    have hcond : (condBaseV (bitPair3 x qTilde (natBits α))).complexity x ≤ c_lo1 := by
      have := hc_lo1 (bitPair3 x qTilde (natBits α)) [] x (by simp [bitPair3_eq])
      simpa using this
    have hfut : (extSet q (bitPair3 x qTilde (natBits α))).ncard ≤
        2 ^ (4 * c_lo1 + c_sh) * (extSet q x).ncard :=
      hc_sh q c_lo1 x (bitPair3 x qTilde (natBits α)) hcond (by omega)
    have hpow : 1 + 2 ^ (4 * c_lo1 + c_sh) ≤ 2 ^ c_V := by
      have h1 : 1 ≤ 2 ^ (4 * c_lo1 + c_sh) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (4 * c_lo1 + c_sh + 1) ≤ 2 ^ c_V :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at h2; omega
    calc (pastExtSet (lastPairStep n) q x).ncard +
            (extSet q (bitPair3 x qTilde (natBits α))).ncard
        ≤ 1 * (extSet q x).ncard + 2 ^ (4 * c_lo1 + c_sh) * (extSet q x).ncard := by omega
      _ = (1 + 2 ^ (4 * c_lo1 + c_sh)) * (extSet q x).ncard := by ring
      _ ≤ 2 ^ c_V * (extSet q x).ncard := Nat.mul_le_mul_right _ hpow
  -- Part 1b: Upper bound for Item 1:
  have h1_hi : (extSet q x).ncard ≤ 2 ^ c_V * ((pastExtSet (lastPairStep n) q x).ncard +
      (extSet q (bitPair3 x qTilde (natBits α))).ncard) := by
    have hfut_sub : extSet q x \ pastExtSet (lastPairStep n) q x ⊆
        extSetRelax q (c_f1 + 9) (bitPair3 x qTilde (natBits α)) := by
      intro s ⟨hs_ext, hs_npast⟩
      obtain ⟨p, hp, hplen⟩ := exists_length_eq_ecomplexity
        (ecomplexity_baseV_ne_top (bitPair x s))
      have hpl : p.length = baseV.complexity (bitPair x s) :=
        ENat.natCast_inj.mp (hplen.trans (natCast_complexity_baseV _).symm)
      have hple : p.length ≤ 2 ^ q := by
        have := mem_extSet.mp hs_ext; omega
      obtain ⟨T, hT_wait, hT_mem⟩ := waitInBaseVTable_mem_of_produces hp
      have hT_gt : lastPairStep n < T := by
        by_contra hle
        exact hs_npast (mem_pastExtSet.mpr
          ⟨p.length, hple, (baseVTable_prefix (by omega)).subset hT_mem⟩)
      let Δ := 2 ^ q - p.length
      have hmem : bitPair (bitPair3 x qTilde (natBits α)) s ∈
          futureDec1 (selfDelimitingCode (natBits Δ) ++ p) := by
        simp only [futureDec1, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
        refine ⟨(natBits Δ, p), decodeSelfDelimiting?_selfDelimitingCode_append _ _,
          (bitPair x s, T), hT_wait, ?_⟩
        have hsum : p.length + bitsToNat (natBits Δ) = 2 ^ q := by
          rw [bitsToNat_natBits]; dsimp only [Δ]; omega
        have hq_rec : (p.length + bitsToNat (natBits Δ)).size - 1 = q := by
          rw [hsum, two_pow_size_sub_one]
        simp only [hq_rec, htf, lastStepBefore_eq_of_gt hT_gt, bitFst_bitPair, bitSnd_bitPair]
        have hα_rec : approxK (lastPairStep n) (natBits n) qTilde = α := hB.2.2.2.2.1
        dsimp only [qTilde, α] at hα_rec ⊢
        rw [hα_rec]
      have hc := hc_f1 (selfDelimitingCode (natBits Δ) ++ p) _ hmem
      rw [List.length_append, length_selfDelimitingCode, length_natBits] at hc
      have hsz := two_mul_size_le_add_four Δ
      have hsz2 := two_mul_size_le_add_four Δ.size
      rw [mem_extSetRelax]
      dsimp only [Δ] at *
      omega
    have hsplit : (extSet q x).ncard ≤ (pastExtSet (lastPairStep n) q x).ncard +
        (extSet q x \ pastExtSet (lastPairStep n) q x).ncard := by
      have hsub : extSet q x ⊆ pastExtSet (lastPairStep n) q x ∪
          (extSet q x \ pastExtSet (lastPairStep n) q x) := fun s hs ↦ by
        by_cases h : s ∈ pastExtSet (lastPairStep n) q x
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      exact (Set.ncard_le_ncard hsub
        ((finite_pastExtSet _ _ _).union ((finite_extSet _ _).sdiff))).trans
        (Set.ncard_union_le _ _)
    have hrel : (extSet q x \ pastExtSet (lastPairStep n) q x).ncard ≤
        2 ^ (2 * (c_f1 + 9) + c_r) * (extSet q (bitPair3 x qTilde (natBits α))).ncard :=
      (Set.ncard_le_ncard hfut_sub (finite_and_ncard_extSetRelax_lt _ _ _).1).trans
        (hc_r q (c_f1 + 9) (bitPair3 x qTilde (natBits α))
          (by dsimp only [c_pad, n, qTilde, α] at hK_3q ⊢; omega))
    have h1_le : 1 ≤ 2 ^ c_V := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (2 * (c_f1 + 9) + c_r) ≤ 2 ^ c_V :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc (extSet q x).ncard
        ≤ 1 * (pastExtSet (lastPairStep n) q x).ncard +
            2 ^ (2 * (c_f1 + 9) + c_r) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by
          omega
      _ ≤ 2 ^ c_V * (pastExtSet (lastPairStep n) q x).ncard +
            2 ^ c_V * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by gcongr
      _ = 2 ^ c_V * ((pastExtSet (lastPairStep n) q x).ncard +
            (extSet q (bitPair3 x qTilde (natBits α))).ncard) := by ring
  -- Part 2a: Lower bound for Item 2:
  have h2_lo : (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
      (extSet n (bitPair3 x (natBits q) (wPair n))).ncard ≤
      2 ^ c_V * (extSet n (bitPair qTilde x)).ncard := by
    have hpast : (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard ≤
        (extSet n (bitPair qTilde x)).ncard :=
      Set.ncard_le_ncard (pastExtSet_subset_extSet _ _ _) (finite_extSet _ _)
    have hcond : (condBaseV (bitPair3 x (natBits q) (wPair n))).complexity (bitPair qTilde x) ≤
        c_lo2 := by
      have hmem : bitPair qTilde x ∈ recLo2 (bitPair3 x (natBits q) (wPair n)) [] := by
        simp only [recLo2, bitPair3_eq, bitFst_bitPair, bitSnd_bitPair, bitsToNat_natBits, htf,
          Part.mem_map_iff]
        exact ⟨qTilde, algB_wPair_mem n q, rfl⟩
      simpa using hc_lo2 (bitPair3 x (natBits q) (wPair n)) [] (bitPair qTilde x) hmem
    have hfut : (extSet n (bitPair3 x (natBits q) (wPair n))).ncard ≤
        2 ^ (4 * c_lo2 + c_sh) * (extSet n (bitPair qTilde x)).ncard :=
      hc_sh n c_lo2 (bitPair qTilde x) (bitPair3 x (natBits q) (wPair n)) hcond
        (by dsimp only [c_pad, n, qTilde] at hK_qTxn ⊢; omega)
    have hpow : 1 + 2 ^ (4 * c_lo2 + c_sh) ≤ 2 ^ c_V := by
      have h1 : 1 ≤ 2 ^ (4 * c_lo2 + c_sh) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (4 * c_lo2 + c_sh + 1) ≤ 2 ^ c_V :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at h2; omega
    calc (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
            (extSet n (bitPair3 x (natBits q) (wPair n))).ncard
        ≤ 1 * (extSet n (bitPair qTilde x)).ncard +
            2 ^ (4 * c_lo2 + c_sh) * (extSet n (bitPair qTilde x)).ncard := by omega
      _ = (1 + 2 ^ (4 * c_lo2 + c_sh)) * (extSet n (bitPair qTilde x)).ncard := by ring
      _ ≤ 2 ^ c_V * (extSet n (bitPair qTilde x)).ncard := Nat.mul_le_mul_right _ hpow
  -- Part 2b: Upper bound for Item 2:
  have h2_hi : (extSet n (bitPair qTilde x)).ncard ≤
      2 ^ c_V * ((pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
        (extSet n (bitPair3 x (natBits q) (wPair n))).ncard) := by
    have hfut_sub : extSet n (bitPair qTilde x) \
        pastExtSet (lastPairStep n) n (bitPair qTilde x) ⊆
        extSetRelax n (c_f2 + 9) (bitPair3 x (natBits q) (wPair n)) := by
      intro s ⟨hs_ext, hs_npast⟩
      obtain ⟨p, hp, hplen⟩ := exists_length_eq_ecomplexity
        (ecomplexity_baseV_ne_top (bitPair (bitPair qTilde x) s))
      have hpl : p.length = baseV.complexity (bitPair (bitPair qTilde x) s) :=
        ENat.natCast_inj.mp (hplen.trans (natCast_complexity_baseV _).symm)
      have hple : p.length ≤ 2 ^ n := by
        have := mem_extSet.mp hs_ext; omega
      obtain ⟨T, hT_wait, hT_mem⟩ := waitInBaseVTable_mem_of_produces hp
      have hT_gt : lastPairStep n < T := by
        by_contra hle
        exact hs_npast (mem_pastExtSet.mpr
          ⟨p.length, hple, (baseVTable_prefix (by omega)).subset hT_mem⟩)
      let Δ := 2 ^ n - p.length
      have hmem : bitPair (bitPair3 x (natBits q) (wPair n)) s ∈
          futureDec2 (selfDelimitingCode (natBits Δ) ++ p) := by
        simp only [futureDec2, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
        refine ⟨(natBits Δ, p), decodeSelfDelimiting?_selfDelimitingCode_append _ _,
          (bitPair (bitPair qTilde x) s, T), hT_wait, ?_⟩
        have hsum : p.length + bitsToNat (natBits Δ) = 2 ^ n := by
          rw [bitsToNat_natBits]; dsimp only [Δ]; omega
        have hn_rec : (p.length + bitsToNat (natBits Δ)).size - 1 = n := by
          rw [hsum, two_pow_size_sub_one]
        have hqenc : bitsToNat (bitFst qTilde) = q := hB.2.1
        simp only [hn_rec, bitFst_bitPair, bitSnd_bitPair, hqenc, lastPairBefore_eq_of_gt hT_gt,
          Option.getD_some, ← wPair_eq]
      have hc := hc_f2 (selfDelimitingCode (natBits Δ) ++ p) _ hmem
      rw [List.length_append, length_selfDelimitingCode, length_natBits] at hc
      have hsz := two_mul_size_le_add_four Δ
      have hsz2 := two_mul_size_le_add_four Δ.size
      rw [mem_extSetRelax]
      dsimp only [Δ] at *
      omega
    have hsplit : (extSet n (bitPair qTilde x)).ncard ≤
        (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
        (extSet n (bitPair qTilde x) \
          pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard := by
      have hsub : extSet n (bitPair qTilde x) ⊆
          pastExtSet (lastPairStep n) n (bitPair qTilde x) ∪
          (extSet n (bitPair qTilde x) \
            pastExtSet (lastPairStep n) n (bitPair qTilde x)) := fun s hs ↦ by
        by_cases h : s ∈ pastExtSet (lastPairStep n) n (bitPair qTilde x)
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      exact (Set.ncard_le_ncard hsub
        ((finite_pastExtSet _ _ _).union ((finite_extSet _ _).sdiff))).trans
        (Set.ncard_union_le _ _)
    have hrel : (extSet n (bitPair qTilde x) \
          pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard ≤
        2 ^ (2 * (c_f2 + 9) + c_r) * (extSet n (bitPair3 x (natBits q) (wPair n))).ncard :=
      (Set.ncard_le_ncard hfut_sub (finite_and_ncard_extSetRelax_lt _ _ _).1).trans
        (hc_r n (c_f2 + 9) (bitPair3 x (natBits q) (wPair n))
          (by dsimp only [c_pad, n] at hK_3n ⊢; omega))
    have h1_le : 1 ≤ 2 ^ c_V := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (2 * (c_f2 + 9) + c_r) ≤ 2 ^ c_V :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc (extSet n (bitPair qTilde x)).ncard
        ≤ 1 * (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
            2 ^ (2 * (c_f2 + 9) + c_r) *
              (extSet n (bitPair3 x (natBits q) (wPair n))).ncard := by omega
      _ ≤ 2 ^ c_V * (pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
            2 ^ c_V * (extSet n (bitPair3 x (natBits q) (wPair n))).ncard := by gcongr
      _ = 2 ^ c_V * ((pastExtSet (lastPairStep n) n (bitPair qTilde x)).ncard +
            (extSet n (bitPair3 x (natBits q) (wPair n))).ncard) := by ring
  exact ⟨h1_lo, h1_hi, h2_lo, h2_hi⟩

/-! ### Lemma `lemma:structural_summary`: Structural Volume Lemma -/

/-- Exact dyadic bridge between `|extSet m y|` and `2 ^ (2^m - K(y | m))` from the Measure Density
Lemma and Coding Theorem. -/
private theorem exists_extSet_dyadic_equiv :
    ∃ c : ℕ, ∀ (m : ℕ) (y : List Bool),
      let K := (condUniversalPrefixBits (natBits m)).complexity y
      K + c ≤ 2 ^ m →
      2 ^ (2 ^ m) ≤ 2 ^ (K + c) * (extSet m y).ncard ∧
      (extSet m y).ncard * 2 ^ K ≤ 2 ^ (2 ^ m + c) := by
  obtain ⟨c_m1, hm1⟩ := exists_condUniversalProbBits_le_extSet_mul
  obtain ⟨c_m2, hm2⟩ := exists_extSetRelax_mul_le_condUniversalProbBits
  obtain ⟨c_cod, hcod⟩ := cond_levin_coding_bits
  refine ⟨c_m1 + c_m2 + c_cod, ?_⟩
  intro m y K hK
  have h1 := hm1 m y (by omega)
  have h2 := hm2 m 0 y
  rw [← extSet_eq_extSetRelax_zero, mul_zero, add_zero] at h2
  have hc := hcod (natBits m) y
  constructor
  · have hchain : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ) ^ c_m1 * ((extSet m y).ncard : ℝ) *
        (2 : ℝ)⁻¹ ^ (2 ^ m) := hc.1.trans h1
    have hmul := mul_le_mul_of_nonneg_right hchain
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ K)
    have hlhs : (2 : ℝ)⁻¹ ^ K * ((2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ K) = (2 : ℝ) ^ (2 ^ m) := by
      rw [inv_pow, mul_comm ((2 : ℝ) ^ (2 ^ m)), ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    have hrhs : (2 : ℝ) ^ c_m1 * ((extSet m y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ m) *
        ((2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ K) =
        (2 : ℝ) ^ (K + c_m1) * ((extSet m y).ncard : ℝ) := by
      have hcan : (2 : ℝ)⁻¹ ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m) = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      calc (2 : ℝ) ^ c_m1 * ((extSet m y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ m) *
              ((2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ K)
          = (2 : ℝ) ^ K * (2 : ℝ) ^ c_m1 * ((2 : ℝ)⁻¹ ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m)) *
              ((extSet m y).ncard : ℝ) := by ring
        _ = (2 : ℝ) ^ (K + c_m1) * ((extSet m y).ncard : ℝ) := by
            rw [hcan, mul_one, ← pow_add]
    rw [hlhs, hrhs] at hmul
    have hnat : 2 ^ (2 ^ m) ≤ 2 ^ (K + c_m1) * (extSet m y).ncard := by exact_mod_cast hmul
    exact hnat.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · have hchain : ((extSet m y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ m + c_m2) ≤
        (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ K := h2.trans hc.2
    have hmul := mul_le_mul_of_nonneg_right hchain
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ K)
    have hlhs : ((extSet m y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ m + c_m2) *
        ((2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ K) =
        ((extSet m y).ncard : ℝ) * (2 : ℝ) ^ K := by
      have hcan : (2 : ℝ)⁻¹ ^ (2 ^ m + c_m2) * (2 : ℝ) ^ (2 ^ m + c_m2) = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      calc ((extSet m y).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ m + c_m2) *
              ((2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ K)
          = ((extSet m y).ncard : ℝ) *
              ((2 : ℝ)⁻¹ ^ (2 ^ m + c_m2) * (2 : ℝ) ^ (2 ^ m + c_m2)) * (2 : ℝ) ^ K := by ring
        _ = ((extSet m y).ncard : ℝ) * (2 : ℝ) ^ K := by rw [hcan, mul_one]
    have hrhs : (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ K * ((2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ K) =
        (2 : ℝ) ^ (2 ^ m + (c_m2 + c_cod)) := by
      have hcan : (2 : ℝ)⁻¹ ^ K * (2 : ℝ) ^ K = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      calc (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ K * ((2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ K)
          = (2 : ℝ) ^ (2 ^ m + c_m2) * (2 : ℝ) ^ c_cod *
              ((2 : ℝ)⁻¹ ^ K * (2 : ℝ) ^ K) := by ring
        _ = (2 : ℝ) ^ (2 ^ m + (c_m2 + c_cod)) := by
            rw [hcan, mul_one, ← pow_add]; congr 1; omega
    rw [hlhs, hrhs] at hmul
    have hnat : (extSet m y).ncard * 2 ^ K ≤ 2 ^ (2 ^ m + (c_m2 + c_cod)) := by exact_mod_cast hmul
    exact hnat.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Exact dyadic (`ℕ`) form of **Lemma `lemma:structural_summary`** (`arXiv:2605.16261`, §4.6). -/
theorem structural_summary_dyadic :
    ∃ n_S c_S : ℕ, ∀ (i q : ℕ) (x : List Bool),
      let n := tower i
      n_S ≤ n → n ≤ q → q < n ^ Nat.log 2 n → x.length ≤ n ^ Nat.log 2 n →
      let T₀ := lastPairStep n
      let qTilde := algBStep n T₀ q
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      let β := (condUniversalPrefixBits (natBits q)).complexity (bitPair qTilde (natBits α))
      let K_n := (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x)
      let vStr := (pastExtSet T₀ n (bitPair qTilde x)).ncard
      let tFut := (extSet n (bitPair3 x (natBits q) (wPair n))).ncard
      (baseV.complexity x ≤ q → 2 ^ (2 ^ q) ≤ 2 ^ (q + c_S) * (extSet q x).ncard) ∧
      ((pastExtSet T₀ q x).ncard + (extSet q (bitPair3 x qTilde (natBits α))).ncard ≤
        2 ^ c_S * (extSet q x).ncard) ∧
      ((extSet q x).ncard ≤
        2 ^ c_S * ((pastExtSet T₀ q x).ncard +
          (extSet q (bitPair3 x qTilde (natBits α))).ncard)) ∧
      (2 ^ (2 ^ q + α) ≤
        2 ^ (β + K_n + c_S) * (extSet q (bitPair3 x qTilde (natBits α))).ncard) ∧
      ((extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ (β + K_n) ≤
        2 ^ (2 ^ q + α + c_S)) ∧
      (approxK T₀ (natBits n) qTilde = α ∧
        approxK T₀ (natBits q) (bitPair qTilde (natBits α)) = β) ∧
      (2 ^ (2 ^ n) ≤ 2 ^ (K_n + c_S) * (vStr + tFut)) ∧
      ((vStr + tFut) * 2 ^ K_n ≤ 2 ^ (2 ^ n + c_S)) ∧
      (q + α + (4 * c_S + 4) ≤ 2 ^ n + β) := by
  obtain ⟨n_V, c_V, hVD⟩ := volume_decomposition
  obtain ⟨n_B, c_B, hqB⟩ := q_tilde_properties
  obtain ⟨c_sym, hsym⟩ := exists_abs_complexity_symmetry_shift c_B
  obtain ⟨c_dy, hdy⟩ := exists_extSet_dyadic_equiv
  obtain ⟨c_eq1, heq1⟩ := exists_complexity_condUniversalPrefixBits_le_of_baseV_le
  obtain ⟨c_lin, hc_lin⟩ := exists_complexity_condUniversalPrefixBits_le_two_mul_length
  obtain ⟨N_K, hN_K⟩ := exists_K_bounds_all_targets c_dy
  let c_S := max (max c_V (c_eq1 + c_dy)) (max (c_dy + c_sym) (c_dy + c_V))
  obtain ⟨N_head, hN_head⟩ := exists_mul_pow_log_add_lt_two_pow 1 8 (4 * c_S + c_lin + 40)
  obtain ⟨N_q, hN_q⟩ := exists_quad_size_lt 16 1
  refine ⟨max (max (max n_V n_B) (max N_K N_head)) N_q, c_S, ?_⟩
  intro i q x n hn hnq hqlt hxlen T₀ qTilde α β K_n vStr tFut
  have hn_V : n_V ≤ n := by omega
  have hn_B : n_B ≤ n := by omega
  have hn_K : N_K ≤ n := by omega
  have hn_h : N_head ≤ n := by omega
  have hn_q : N_q ≤ n := by omega
  have hB := hqB n T₀ q hn_B le_rfl hnq hqlt
  have hV := hVD i q x hn_V hnq hqlt hxlen
  obtain ⟨hK_xq, hK_3q, hK_qTxn, _⟩ := hN_K i q x hn_K hnq hqlt hxlen
  have hpow_V : 2 ^ c_V ≤ 2 ^ c_S := Nat.pow_le_pow_right (by decide) (by omega)
  -- Item 1:
  have hIt1 : baseV.complexity x ≤ q → 2 ^ (2 ^ q) ≤ 2 ^ (q + c_S) * (extSet q x).ncard := by
    intro hcx
    have hKq := heq1 x q hcx
    have h1 := (hdy q x hK_xq).1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  -- Item 3:
  have hqlt_tow : q < tower (i + 1) := lt_of_lt_of_le hqlt (tower_pow_log_le_tower_succ i)
  have hsym_inst := abs_le.mp (hsym i q qTilde x hnq hqlt_tow hB.2.1 hB.2.2.2.1)
  have hdy3 := hdy q (bitPair3 x qTilde (natBits α)) hK_3q
  set K_q := (condUniversalPrefixBits (natBits q)).complexity (bitPair3 x qTilde (natBits α))
  have hIt3a : 2 ^ (2 ^ q + α) ≤
      2 ^ (β + K_n + c_S) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by
    have hexp : K_q + α + c_dy ≤ β + K_n + c_S := by
      dsimp only [n, T₀, qTilde, K_q, K_n, α, β, c_S] at hsym_inst ⊢; omega
    calc 2 ^ (2 ^ q + α)
        = 2 ^ α * 2 ^ (2 ^ q) := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ α * (2 ^ (K_q + c_dy) * (extSet q (bitPair3 x qTilde (natBits α))).ncard) :=
          Nat.mul_le_mul_left _ hdy3.1
      _ = 2 ^ (K_q + α + c_dy) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (β + K_n + c_S) * (extSet q (bitPair3 x qTilde (natBits α))).ncard :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)
  have hIt3b : (extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ (β + K_n) ≤
      2 ^ (2 ^ q + α + c_S) := by
    have hexp : β + K_n ≤ K_q + α + c_sym := by
      dsimp only [n, T₀, qTilde, K_q, K_n, α, β] at hsym_inst ⊢; omega
    calc (extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ (β + K_n)
        ≤ (extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ (K_q + α + c_sym) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
      _ = ((extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ K_q) * 2 ^ (α + c_sym) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (2 ^ q + c_dy) * 2 ^ (α + c_sym) := Nat.mul_le_mul_right _ hdy3.2
      _ = 2 ^ (2 ^ q + α + (c_dy + c_sym)) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 ^ q + α + c_S) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Item 5:
  have hdy5 := hdy n (bitPair qTilde x) hK_qTxn
  have hIt5a : 2 ^ (2 ^ n) ≤ 2 ^ (K_n + c_S) * (vStr + tFut) := by
    calc 2 ^ (2 ^ n)
        ≤ 2 ^ (K_n + c_dy) * (extSet n (bitPair qTilde x)).ncard := hdy5.1
      _ ≤ 2 ^ (K_n + c_dy) * (2 ^ c_V * (vStr + tFut)) := Nat.mul_le_mul_left _ hV.2.2.2
      _ = 2 ^ (K_n + (c_dy + c_V)) * (vStr + tFut) := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (K_n + c_S) * (vStr + tFut) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hIt5b : (vStr + tFut) * 2 ^ K_n ≤ 2 ^ (2 ^ n + c_S) := by
    calc (vStr + tFut) * 2 ^ K_n
        ≤ (2 ^ c_V * (extSet n (bitPair qTilde x)).ncard) * 2 ^ K_n :=
          Nat.mul_le_mul_right _ hV.2.2.1
      _ = 2 ^ c_V * ((extSet n (bitPair qTilde x)).ncard * 2 ^ K_n) := by ring
      _ ≤ 2 ^ c_V * 2 ^ (2 ^ n + c_dy) := Nat.mul_le_mul_left _ hdy5.2
      _ = 2 ^ (2 ^ n + (c_dy + c_V)) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 ^ n + c_S) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Headroom `q + α + (4 * c_S + 4) ≤ 2 ^ n + β`:
  have hhead : q + α + (4 * c_S + 4) ≤ 2 ^ n + β := by
    have hqsz : q.size ≤ n.size ^ 2 := size_le_sq_of_lt_pow_log hqlt
    have hquad : 16 * n.size ^ 2 + 1 < n / 2 := hN_q n hn_q
    have hqT_len : qTilde.length ≤ 4 * q.size + 5 := hB.1
    have hα_le : α ≤ 2 * qTilde.length + c_lin := hc_lin qTilde (natBits n)
    have hgrow := hN_head n hn_h
    omega
  refine ⟨hIt1, hV.1.trans (Nat.mul_le_mul_right _ hpow_V),
    hV.2.1.trans (Nat.mul_le_mul_right _ hpow_V), hIt3a, hIt3b,
    ⟨hB.2.2.2.2.1, hB.2.2.2.2.2⟩, hIt5a, hIt5b, hhead⟩

/-- Helper converting a two-sided dyadic inequality `2^A ≤ 2^(B+c) * M` and `M * 2^B ≤ 2^(A+c)`
into `|(A : ℝ) - B - Real.logb 2 M| ≤ c`. -/
private theorem abs_sub_logb_le_of_dyadic {A B M c : ℕ}
    (hlo : 2 ^ A ≤ 2 ^ (B + c) * M) (hhi : M * 2 ^ B ≤ 2 ^ (A + c)) :
    |((A : ℝ) - B) - Real.logb 2 M| ≤ c := by
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at hlo
    exact absurd hlo (by have := Nat.two_pow_pos A; omega)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have h1 : (A : ℝ) ≤ (B + c : ℕ) + Real.logb 2 M := by
    have hr : ((2 : ℝ) ^ A) ≤ (2 : ℝ) ^ (B + c) * (M : ℝ) := by exact_mod_cast hlo
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (by positivity) (ne_of_gt hMposR),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    simpa using hlog
  have h2 : Real.logb 2 M + (B : ℝ) ≤ (A + c : ℕ) := by
    have hr : (M : ℝ) * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (A + c) := by exact_mod_cast hhi
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_mul (ne_of_gt hMposR) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    simpa using hlog
  rw [abs_le]
  push_cast at h1 h2
  constructor <;> linarith

/-- **Lemma `lemma:structural_summary` (Structural Volume Lemma)** (`arXiv:2605.16261`, §4.6):
logarithmic and multiplicative consolidation of Items 1–5. -/
theorem structural_summary :
    ∃ n_S c_S : ℕ, ∀ (i q : ℕ) (x : List Bool),
      let n := tower i
      n_S ≤ n → n ≤ q → q < n ^ Nat.log 2 n → x.length ≤ n ^ Nat.log 2 n →
      let T₀ := lastPairStep n
      let qTilde := algBStep n T₀ q
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      let β := (condUniversalPrefixBits (natBits q)).complexity (bitPair qTilde (natBits α))
      let K_n := (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x)
      let vStr := (pastExtSet T₀ n (bitPair qTilde x)).ncard
      let tFut := (extSet n (bitPair3 x (natBits q) (wPair n))).ncard
      (baseV.complexity x ≤ q → 2 ^ (2 ^ q) ≤ 2 ^ (q + c_S) * (extSet q x).ncard) ∧
      ((pastExtSet T₀ q x).ncard + (extSet q (bitPair3 x qTilde (natBits α))).ncard ≤
        2 ^ c_S * (extSet q x).ncard ∧
        (extSet q x).ncard ≤
        2 ^ c_S * ((pastExtSet T₀ q x).ncard +
          (extSet q (bitPair3 x qTilde (natBits α))).ncard)) ∧
      (|-Real.logb 2 ((extSet q (bitPair3 x qTilde (natBits α))).ncard : ℝ) -
          ((β : ℝ) + K_n - α - (2 ^ q : ℕ))| ≤ c_S) ∧
      (approxK T₀ (natBits n) qTilde = α ∧
        approxK T₀ (natBits q) (bitPair qTilde (natBits α)) = β) ∧
      (|(K_n : ℝ) - ((2 ^ n : ℕ) - Real.logb 2 (max vStr tFut : ℕ))| ≤ c_S + 1) := by
  obtain ⟨n_S, c_S, hS⟩ := structural_summary_dyadic
  refine ⟨n_S, c_S, ?_⟩
  intro i q x n hn hnq hqlt hxlen T₀ qTilde α β K_n vStr tFut
  obtain ⟨h1, h2a, h2b, h3a, h3b, h4, h5a, h5b, -⟩ := hS i q x hn hnq hqlt hxlen
  refine ⟨h1, ⟨h2a, h2b⟩, ?_, h4, ?_⟩
  · have hd := abs_sub_logb_le_of_dyadic h3a h3b
    have heq : -Real.logb 2 ((extSet q (bitPair3 x qTilde (natBits α))).ncard : ℝ) -
        ((β : ℝ) + K_n - α - (2 ^ q : ℕ)) =
        (((2 ^ q + α : ℕ) : ℝ) - ((β + K_n : ℕ) : ℝ)) -
          Real.logb 2 ((extSet q (bitPair3 x qTilde (natBits α))).ncard : ℝ) := by
      push_cast; ring
    rw [heq]; exact hd
  · have h5a' : 2 ^ (2 ^ n) ≤ 2 ^ (K_n + (c_S + 1)) * max vStr tFut := by
      have hsum_le : vStr + tFut ≤ 2 * max vStr tFut := by
        have := le_max_left vStr tFut; have := le_max_right vStr tFut; omega
      calc 2 ^ (2 ^ n)
          ≤ 2 ^ (K_n + c_S) * (vStr + tFut) := h5a
        _ ≤ 2 ^ (K_n + c_S) * (2 * max vStr tFut) := Nat.mul_le_mul_left _ hsum_le
        _ = 2 ^ (K_n + (c_S + 1)) * max vStr tFut := by
            rw [← mul_assoc, ← pow_succ, add_assoc]
    have h5b' : max vStr tFut * 2 ^ K_n ≤ 2 ^ (2 ^ n + (c_S + 1)) := by
      have hle : max vStr tFut ≤ vStr + tFut := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ hle).trans
        (h5b.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.le_succ c_S) _)))
    have hd := abs_sub_logb_le_of_dyadic h5a' h5b'
    have heq : (K_n : ℝ) - ((2 ^ n : ℕ) - Real.logb 2 (max vStr tFut : ℕ)) =
        -((((2 ^ n : ℕ) : ℝ) - (K_n : ℝ)) - Real.logb 2 (max vStr tFut : ℕ)) := by ring
    rw [heq, abs_neg]
    exact_mod_cast hd

/-! ### Algorithm `A` and Key Lemma (`lemma:unified_gap`) -/

/-- Total primitive recursive core of Algorithm `A` parameterized by precision margin `lam`
(`arXiv:2605.16261`, §4.7). -/
def algAStepWith (lam n T : ℕ) (x : List Bool) (q : ℕ) : ℕ :=
  let vCheck := pastExtCount T q x
  if 2 ^ (2 ^ q) ≤ 2 ^ (q + lam) * vCheck then 0
  else
    let qTilde := algBStep n T q
    let α := approxK T (natBits n) qTilde
    let β := approxK T (natBits q) (bitPair qTilde (natBits α))
    let vStr := pastExtCount T n (bitPair qTilde x)
    let num := 2 ^ (2 ^ n + β - (q + α + lam))
    if num ≤ vStr then 0 else num

/-- `algAStepWith lam` is primitive recursive in `((n, T), (x, q))`. -/
theorem primrec_algAStepWith (lam : ℕ) :
    Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      algAStepWith lam arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have hn : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hT : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hx : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hq : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hvCheck : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      pastExtCount arg.1.2 arg.2.2 arg.2.1 :=
    primrec_pastExtCount.comp (Primrec.pair (Primrec.pair hT hq) hx)
  have hcond1 : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      2 ^ (2 ^ arg.2.2) ≤ 2 ^ (arg.2.2 + lam) * pastExtCount arg.1.2 arg.2.2 arg.2.1 :=
    Primrec.nat_le.comp (primrec_two_pow.comp (primrec_two_pow.comp hq))
      (Primrec.nat_mul.comp (primrec_two_pow.comp (Primrec.nat_add.comp hq (Primrec.const lam)))
        hvCheck)
  have hqT : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      algBStep arg.1.1 arg.1.2 arg.2.2 :=
    primrec_algBStep.comp (Primrec.pair (Primrec.pair hn hT) hq)
  have hα : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2) :=
    primrec_approxK.comp (Primrec.pair (Primrec.pair hT (primrec_natBits.comp hn)) hqT)
  have hβ : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      approxK arg.1.2 (natBits arg.2.2)
        (bitPair (algBStep arg.1.1 arg.1.2 arg.2.2)
          (natBits (approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2)))) :=
    primrec_approxK.comp (Primrec.pair (Primrec.pair hT (primrec_natBits.comp hq))
      (primrec₂_bitPair.comp hqT (primrec_natBits.comp hα)))
  have hvStr : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      pastExtCount arg.1.2 arg.1.1 (bitPair (algBStep arg.1.1 arg.1.2 arg.2.2) arg.2.1) :=
    primrec_pastExtCount.comp (Primrec.pair (Primrec.pair hT hn) (primrec₂_bitPair.comp hqT hx))
  have hnum : Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      2 ^ (2 ^ arg.1.1 +
        approxK arg.1.2 (natBits arg.2.2)
          (bitPair (algBStep arg.1.1 arg.1.2 arg.2.2)
            (natBits (approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2)))) -
        (arg.2.2 + approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2) + lam)) :=
    primrec_two_pow.comp (Primrec.nat_sub.comp
      (Primrec.nat_add.comp (primrec_two_pow.comp hn) hβ)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hq hα) (Primrec.const lam)))
  have hcond2 : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      2 ^ (2 ^ arg.1.1 +
        approxK arg.1.2 (natBits arg.2.2)
          (bitPair (algBStep arg.1.1 arg.1.2 arg.2.2)
            (natBits (approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2)))) -
        (arg.2.2 + approxK arg.1.2 (natBits arg.1.1) (algBStep arg.1.1 arg.1.2 arg.2.2) + lam)) ≤
      pastExtCount arg.1.2 arg.1.1 (bitPair (algBStep arg.1.1 arg.1.2 arg.2.2) arg.2.1) :=
    Primrec.nat_le.comp hnum hvStr
  exact Primrec.ite hcond1 (Primrec.const 0) (Primrec.ite hcond2 (Primrec.const 0) hnum)

/-- Canonical precision constant `λ` for Algorithm `A` derived from `structural_summary_dyadic`. -/
noncomputable def keyLambda : ℕ :=
  4 * (Classical.choose (Classical.choose_spec structural_summary_dyadic)) + 4

/-- Canonical step-indexed Algorithm `A(n, T, x, q)` (`arXiv:2605.16261`, §4.7). -/
noncomputable def algAStep (n T : ℕ) (x : List Bool) (q : ℕ) : ℕ :=
  algAStepWith keyLambda n T x q

/-- `algAStep` is primitive recursive in `((n, T), (x, q))`. -/
theorem primrec_algAStep :
    Primrec fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦
      algAStep arg.1.1 arg.1.2 arg.2.1 arg.2.2 :=
  primrec_algAStepWith keyLambda

/-- Partial recursive Algorithm `A(n, w, x, q)` (`arXiv:2605.16261`, Lemma `lemma:unified_gap`):
locates the birth step `T` of `w` in `baseVTable` and outputs `algAStep n T x q`. -/
noncomputable def algA (n : ℕ) (w x : List Bool) (q : ℕ) : Part ℕ :=
  (Nat.rfind fun i ↦
    Part.some (decide (baseVTableNew i = some (bitFst w, bitsToNat (bitSnd w))))).map
    fun T ↦ algAStep n T x q

/-- `algA` is partial recursive. -/
theorem partrec_algA :
    Partrec fun arg : (ℕ × List Bool) × (List Bool × ℕ) ↦
      algA arg.1.1 arg.1.2 arg.2.1 arg.2.2 := by
  have hfind : Partrec fun arg : (ℕ × List Bool) × (List Bool × ℕ) ↦
      Nat.rfind fun i ↦ Part.some (decide (baseVTableNew i =
        some (bitFst arg.1.2, bitsToNat (bitSnd arg.1.2)))) := by
    refine Partrec.rfind ?_
    have hpair : Primrec fun z : ((ℕ × List Bool) × (List Bool × ℕ)) × ℕ ↦
        (bitFst z.1.1.2, bitsToNat (bitSnd z.1.1.2)) :=
      Primrec.pair (primrec_bitFst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (primrec_bitsToNat.comp
          (primrec_bitSnd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    exact (primrec_decide_of_pred (Primrec.eq.comp (primrec_baseVTableNew.comp Primrec.snd)
      (Primrec.option_some.comp hpair))).to_comp
  have hpost : Primrec fun arg : ((ℕ × List Bool) × (List Bool × ℕ)) × ℕ ↦
      algAStep arg.1.1.1 arg.2 arg.1.2.1 arg.1.2.2 :=
    primrec_algAStep.comp <| Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  exact Partrec.map hfind hpost.to_comp.to₂

/-- On the true marker `wPair n`, `algA n (wPair n) x q` halts and outputs
`algAStep n (lastPairStep n) x q`. -/
theorem algA_wPair_mem (n : ℕ) (x : List Bool) (q : ℕ) :
    algAStep n (lastPairStep n) x q ∈ algA n (wPair n) x q := by
  simp only [algA, Part.mem_map_iff]
  refine ⟨lastPairStep n, ?_, rfl⟩
  have hxk : (bitFst (wPair n), bitsToNat (bitSnd (wPair n))) = lastPair n := by simp [wPair_eq]
  rw [hxk]
  refine (Nat.mem_rfind (p := fun i ↦ Part.some (decide (baseVTableNew i = some (lastPair n))))
    (n := lastPairStep n)).mpr ?_
  refine ⟨by simp [(baseVTableNew_lastPairStep n).1], fun {j} hj ↦ ?_⟩
  rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
  intro hjeq
  have := eq_lastPairStep_of_baseVTableNew_eq hjeq
  omega

/-- Auxiliary lemma for Property 2 of the Key Lemma: a lower bound
`2 ^ (2 ^ q) ≤ 2 ^ (q + E) * |T_q(x)|` implies `C_V(x) ≤ q + d / 2` whenever `E` is well below
`d / 3` and `d` is sufficiently large. -/
private theorem exists_complexity_le_of_extSet_large :
    ∃ c_red : ℕ, ∀ (q d E : ℕ) (x : List Bool),
      E + 2 * (d / 3).size + c_red ≤ d / 3 →
      c_red ≤ d / 6 →
      2 ^ (2 ^ q) ≤ 2 ^ (q + E) * (extSet q x).ncard →
      baseV.complexity x ≤ q + d / 2 := by
  obtain ⟨c_m2, hm2⟩ := exists_extSetRelax_mul_le_condUniversalProbBits
  obtain ⟨c_cod, hcod⟩ := cond_levin_coding_bits
  obtain ⟨c_tri, htri⟩ := exists_complexity_condUniversalPrefixBits_triangle
  obtain ⟨c_lin, hc_lin⟩ := exists_complexity_condUniversalPrefixBits_le_two_mul_length
  obtain ⟨c_eq2, heq2⟩ := exists_complexity_baseV_le_of_condUniversalPrefixBits_le
  -- Compute `natBits q` from `natBits (q + r)` and `natBits r`:
  obtain ⟨c_sub, hc_sub⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun qd rb ↦ natBits (bitsToNat qd - bitsToNat rb))
    (primrec_natBits.comp (Primrec.nat_sub.comp (primrec_bitsToNat.comp Primrec.fst)
      (primrec_bitsToNat.comp Primrec.snd))).to_comp.to₂
  refine ⟨max c_eq2 (c_m2 + c_cod + c_tri + c_sub + c_lin), fun q d E x hE hd hvol ↦ ?_⟩
  -- Step 1: `K(x | q) ≤ q + E + c_m2 + c_cod`:
  set Kq := (condUniversalPrefixBits (natBits q)).complexity x
  have h1 := hm2 q 0 x
  rw [← extSet_eq_extSetRelax_zero, mul_zero, add_zero] at h1
  have h2 := (hcod (natBits q) x).2
  have hchain : ((extSet q x).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ q + c_m2) ≤
      (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ Kq := h1.trans h2
  have hmul := mul_le_mul_of_nonneg_right hchain
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ Kq)
  have hlhs : ((extSet q x).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ q + c_m2) *
      ((2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ Kq) = ((extSet q x).ncard : ℝ) * (2 : ℝ) ^ Kq := by
    have hcan : (2 : ℝ)⁻¹ ^ (2 ^ q + c_m2) * (2 : ℝ) ^ (2 ^ q + c_m2) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    calc ((extSet q x).ncard : ℝ) * (2 : ℝ)⁻¹ ^ (2 ^ q + c_m2) *
            ((2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ Kq)
        = ((extSet q x).ncard : ℝ) * ((2 : ℝ)⁻¹ ^ (2 ^ q + c_m2) * (2 : ℝ) ^ (2 ^ q + c_m2)) *
            (2 : ℝ) ^ Kq := by ring
      _ = ((extSet q x).ncard : ℝ) * (2 : ℝ) ^ Kq := by rw [hcan, mul_one]
  have hrhs : (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ Kq * ((2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ Kq) =
      (2 : ℝ) ^ (2 ^ q + (c_m2 + c_cod)) := by
    have hcan : (2 : ℝ)⁻¹ ^ Kq * (2 : ℝ) ^ Kq = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    calc (2 : ℝ) ^ c_cod * (2 : ℝ)⁻¹ ^ Kq * ((2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ Kq)
        = (2 : ℝ) ^ (2 ^ q + c_m2) * (2 : ℝ) ^ c_cod * ((2 : ℝ)⁻¹ ^ Kq * (2 : ℝ) ^ Kq) := by ring
      _ = (2 : ℝ) ^ (2 ^ q + (c_m2 + c_cod)) := by rw [hcan, mul_one, ← pow_add]; congr 1; omega
  rw [hlhs, hrhs] at hmul
  have hnat : (extSet q x).ncard * 2 ^ Kq ≤ 2 ^ (2 ^ q + (c_m2 + c_cod)) := by exact_mod_cast hmul
  have hpow : 2 ^ (2 ^ q + Kq) ≤ 2 ^ (2 ^ q + (q + E + c_m2 + c_cod)) := by
    calc 2 ^ (2 ^ q + Kq)
        = 2 ^ (2 ^ q) * 2 ^ Kq := pow_add 2 _ _
      _ ≤ (2 ^ (q + E) * (extSet q x).ncard) * 2 ^ Kq := Nat.mul_le_mul_right _ hvol
      _ = 2 ^ (q + E) * ((extSet q x).ncard * 2 ^ Kq) := by ring
      _ ≤ 2 ^ (q + E) * 2 ^ (2 ^ q + (c_m2 + c_cod)) := Nat.mul_le_mul_left _ hnat
      _ = 2 ^ (2 ^ q + (q + E + c_m2 + c_cod)) := by rw [← pow_add]; congr 1; omega
  have hKq_le : Kq ≤ q + E + c_m2 + c_cod := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow; omega
  -- Step 2: Shift condition from `q` to `q + d / 3`:
  have htri_inst := htri (natBits q) x (natBits (q + d / 3))
  have hq_from_qd : (condUniversalPrefixBits (natBits (q + d / 3))).complexity (natBits q) ≤
      (condUniversalPrefixBits (natBits (q + d / 3))).complexity (natBits (d / 3)) + c_sub := by
    have := hc_sub (natBits (q + d / 3)) (natBits (d / 3))
    simpa [bitsToNat_natBits] using this
  have hd3_len : (condUniversalPrefixBits (natBits (q + d / 3))).complexity (natBits (d / 3)) ≤
      2 * (d / 3).size + c_lin := by
    simpa [length_natBits] using hc_lin (natBits (d / 3)) (natBits (q + d / 3))
  have hKqd : (condUniversalPrefixBits (natBits (q + d / 3))).complexity x ≤ q + d / 3 := by omega
  have hCV := heq2 x (q + d / 3) hKqd
  omega

private theorem two_mul_sqrt_le_div_six {d : ℕ} (hd : 144 ≤ d) : 2 * Nat.sqrt d ≤ d / 6 := by
  have h12 : 12 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
  have hmul : 12 * Nat.sqrt d ≤ d := by nlinarith
  omega

private theorem two_mul_size_div_three_le {d C : ℕ} (hd : 144 ≤ d)
    (hq : (d / 3).size ^ 2 + C < (d / 3) / 2) : 2 * (d / 3).size ≤ d / 12 := by
  by_cases hs : (d / 3).size ≤ 6
  · omega
  · have : 4 * (d / 3).size ≤ (d / 3).size ^ 2 := by nlinarith
    omega

/-- **Key Lemma (`lemma:unified_gap`)** (`arXiv:2605.16261`, §2.4 & §4.7):
there exist thresholds `n₀, d₀ : ℕ` (depending only on `baseV`) such that for every tower index `i`
with `n = tower i ≥ n₀`, every `q` with `n ≤ q < n ^ Nat.log 2 n`, every `x` with
`|x| ≤ n ^ Nat.log 2 n`, and every `d ≥ d₀`, letting `B := algAStep n (lastPairStep n) x q`
(the exact output of `algA n (wPair n) x q`):
1. `C_V(x) ≤ q → B ≤ |T_n(⟨x, q, w_n⟩)|`, and
2. `B ≤ |T^{√d}_n(⟨x, q, w_n⟩)| → C_V(x) ≤ q + d / 2`. -/
theorem key_lemma_unified_gap :
    ∃ n₀ d₀ : ℕ, ∀ (i q d : ℕ) (x : List Bool),
      let n := tower i
      n₀ ≤ n → d₀ ≤ d → n ≤ q → q < n ^ Nat.log 2 n → x.length ≤ n ^ Nat.log 2 n →
      let B := algAStep n (lastPairStep n) x q
      (baseV.complexity x ≤ q → B ≤ (extSet n (bitPair3 x (natBits q) (wPair n))).ncard) ∧
      (B ≤ (extSetRelax n (Nat.sqrt d) (bitPair3 x (natBits q) (wPair n))).ncard →
        baseV.complexity x ≤ q + d / 2) := by
  let n_S := Classical.choose structural_summary_dyadic
  let c_S := Classical.choose (Classical.choose_spec structural_summary_dyadic)
  have hS := Classical.choose_spec (Classical.choose_spec structural_summary_dyadic)
  obtain ⟨c_r, hc_r⟩ := exists_extSetRelax_le_two_pow_mul_extSet
  obtain ⟨N_K, hN_K⟩ := exists_K_bounds_all_targets c_r
  obtain ⟨c_red, hred⟩ := exists_complexity_le_of_extSet_large
  -- Choose `d₀` so that `2 * Nat.sqrt d + 2 * (d / 3).size + C₀ ≤ d / 3` and `c_red ≤ d / 6`:
  let C₀ := keyLambda + c_r + 3 * c_S + c_red
  obtain ⟨N_d, hN_d⟩ := exists_quad_size_lt 1 (C₀ + 4)
  let d₀ := max (max 144 (6 * c_red)) (max (3 * N_d + 3) (12 * C₀ + 48))
  refine ⟨max n_S N_K, d₀, ?_⟩
  intro i q d x n hn hd hnq hqlt hxlen B
  have hn_S : n_S ≤ n := le_trans (le_max_left _ _) hn
  have hn_K : N_K ≤ n := le_trans (le_max_right _ _) hn
  set T₀ := lastPairStep n
  set qTilde := algBStep n T₀ q
  set α := (condUniversalPrefixBits (natBits n)).complexity qTilde
  set β := (condUniversalPrefixBits (natBits q)).complexity (bitPair qTilde (natBits α))
  set K_n := (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x)
  set vStr := (pastExtSet T₀ n (bitPair qTilde x)).ncard
  set tFut := (extSet n (bitPair3 x (natBits q) (wPair n))).ncard
  obtain ⟨h1, h2a, h2b, h3a, h3b, ⟨hα_eq, hβ_eq⟩, h5a, h5b, hhead⟩ :=
    hS i q x hn_S hnq hqlt hxlen
  have hlam : keyLambda = 4 * c_S + 4 := rfl
  have hhead' : q + α + keyLambda ≤ 2 ^ n + β := by rw [hlam]; exact hhead
  have hvc_eq : pastExtCount T₀ q x = (pastExtSet T₀ q x).ncard := pastExtCount_eq_ncard _ _ _
  have hvs_eq : pastExtCount T₀ n (bitPair qTilde x) = vStr := pastExtCount_eq_ncard _ _ _
  set num := 2 ^ (2 ^ n + β - (q + α + keyLambda))
  have hnum_mul : 2 ^ (q + α + keyLambda) * num = 2 ^ (2 ^ n + β) := by
    dsimp only [num]; rw [← pow_add]; congr 1; omega
  have hB_def : B = if 2 ^ (2 ^ q) ≤ 2 ^ (q + keyLambda) * (pastExtSet T₀ q x).ncard then 0
      else if num ≤ vStr then 0 else num := by
    dsimp only [B, algAStep, algAStepWith]
    change (if 2 ^ 2 ^ q ≤ 2 ^ (q + keyLambda) * pastExtCount T₀ q x then 0
      else if 2 ^ (2 ^ n + approxK T₀ (natBits q) (bitPair qTilde
            (natBits (approxK T₀ (natBits n) qTilde))) -
          (q + approxK T₀ (natBits n) qTilde + keyLambda)) ≤
          pastExtCount T₀ n (bitPair qTilde x) then 0
        else 2 ^ (2 ^ n + approxK T₀ (natBits q) (bitPair qTilde
            (natBits (approxK T₀ (natBits n) qTilde))) -
          (q + approxK T₀ (natBits n) qTilde + keyLambda))) = _
    rw [hvc_eq, hα_eq, hβ_eq, hvs_eq]
  constructor
  · -- **Property 1: Low complexity implies high count (`C_V(x) ≤ q → B ≤ tFut`)**:
    intro hcx
    rw [hB_def]
    split_ifs with hstep1 hstep2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · push Not at hstep1 hstep2
      have htot : 2 ^ (2 ^ q) ≤ 2 ^ (q + 2 * c_S) *
          ((pastExtSet T₀ q x).ncard + (extSet q (bitPair3 x qTilde (natBits α))).ncard) := by
        calc 2 ^ (2 ^ q)
            ≤ 2 ^ (q + c_S) * (extSet q x).ncard := h1 hcx
          _ ≤ 2 ^ (q + c_S) * (2 ^ c_S * ((pastExtSet T₀ q x).ncard +
                (extSet q (bitPair3 x qTilde (natBits α))).ncard)) := Nat.mul_le_mul_left _ h2b
          _ = 2 ^ (q + 2 * c_S) * ((pastExtSet T₀ q x).ncard +
                (extSet q (bitPair3 x qTilde (natBits α))).ncard) := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega
      have hpast_small : 2 * (2 ^ (q + 2 * c_S) * (pastExtSet T₀ q x).ncard) < 2 ^ (2 ^ q) := by
        have hpow : 2 * 2 ^ (q + 2 * c_S) ≤ 2 ^ (q + keyLambda) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 * (2 ^ (q + 2 * c_S) * (pastExtSet T₀ q x).ncard)
            = (2 * 2 ^ (q + 2 * c_S)) * (pastExtSet T₀ q x).ncard := by ring
          _ ≤ 2 ^ (q + keyLambda) * (pastExtSet T₀ q x).ncard := Nat.mul_le_mul_right _ hpow
          _ < 2 ^ (2 ^ q) := hstep1
      have hfut_big : 2 ^ (2 ^ q) ≤
          2 ^ (q + 2 * c_S + 1) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by
        have h2mul : 2 * (2 ^ (q + 2 * c_S) * (extSet q (bitPair3 x qTilde (natBits α))).ncard) =
            2 ^ (q + 2 * c_S + 1) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := by
          rw [← mul_assoc, ← pow_succ']
        rw [Nat.mul_add] at htot
        omega
      have hpow_bK : 2 ^ (2 ^ q + (β + K_n)) ≤ 2 ^ (2 ^ q + (q + α + 3 * c_S + 1)) := by
        calc 2 ^ (2 ^ q + (β + K_n))
            = 2 ^ (2 ^ q) * 2 ^ (β + K_n) := pow_add 2 _ _
          _ ≤ (2 ^ (q + 2 * c_S + 1) * (extSet q (bitPair3 x qTilde (natBits α))).ncard) *
                2 ^ (β + K_n) := Nat.mul_le_mul_right _ hfut_big
          _ = 2 ^ (q + 2 * c_S + 1) *
                ((extSet q (bitPair3 x qTilde (natBits α))).ncard * 2 ^ (β + K_n)) := by ring
          _ ≤ 2 ^ (q + 2 * c_S + 1) * 2 ^ (2 ^ q + α + c_S) := Nat.mul_le_mul_left _ h3b
          _ = 2 ^ (2 ^ q + (q + α + 3 * c_S + 1)) := by rw [← pow_add]; congr 1; omega
      have hbK_le : β + K_n ≤ q + α + 3 * c_S + 1 := by
        have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_bK; omega
      have hsum_big : 2 ^ (q + α + keyLambda) * num ≤
          2 ^ (q + α + 4 * c_S + 1) * (vStr + tFut) := by
        calc 2 ^ (q + α + keyLambda) * num
            = 2 ^ (2 ^ n + β) := hnum_mul
          _ = 2 ^ β * 2 ^ (2 ^ n) := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ β * (2 ^ (K_n + c_S) * (vStr + tFut)) := Nat.mul_le_mul_left _ h5a
          _ = 2 ^ (β + K_n + c_S) * (vStr + tFut) := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega
          _ ≤ 2 ^ (q + α + 4 * c_S + 1) * (vStr + tFut) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2num : 2 * num ≤ vStr + tFut := by
        have hfac : 2 ^ (q + α + 4 * c_S + 1) * (2 * num) ≤
            2 ^ (q + α + keyLambda) * num := by
          have : 2 ^ (q + α + 4 * c_S + 1) * (2 * num) =
              2 ^ (q + α + 4 * c_S + 2) * num := by
            rw [← mul_assoc, ← pow_succ]
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.le_of_mul_le_mul_left (hfac.trans hsum_big) (Nat.two_pow_pos _)
      omega
  · -- **Property 2: High count in relaxed set implies low complexity**:
    intro hB_le
    -- First show `2 * Nat.sqrt d + 2 * (d / 3).size + C₀ ≤ d / 3` and `c_red ≤ d / 6`:
    have hd_red : c_red ≤ d / 6 := by omega
    have hsqrt_le : 2 * Nat.sqrt d ≤ d / 6 := two_mul_sqrt_le_div_six (by omega)
    have hsz_le : 2 * (d / 3).size ≤ d / 12 := by
      have hq_d3 := hN_d (d / 3) (by omega)
      exact two_mul_size_div_three_le (by omega) (by simpa only [one_mul] using hq_d3)
    have hE_bound : (2 * Nat.sqrt d + keyLambda + c_r + 3 * c_S) + 2 * (d / 3).size + c_red ≤
        d / 3 := by
      dsimp only [C₀] at *
      omega
    -- Helper: deduce `2 ^ (2 ^ q) ≤ 2 ^ (q + E) * |T_q(x)|` from `num * 2 ^ K_n ≤ 2 ^ (2^n + E₀)`:
    have hfrom_num : ∀ E₀ : ℕ, num * 2 ^ K_n ≤ 2 ^ (2 ^ n + E₀) →
        2 ^ (2 ^ q) ≤ 2 ^ (q + (keyLambda + E₀ + 2 * c_S)) * (extSet q x).ncard := by
      intro E₀ hE₀
      have hpow_bK : 2 ^ (2 ^ n + (β + K_n)) ≤ 2 ^ (2 ^ n + (q + α + keyLambda + E₀)) := by
        calc 2 ^ (2 ^ n + (β + K_n))
            = 2 ^ (2 ^ n + β) * 2 ^ K_n := by rw [← pow_add]; congr 1; omega
          _ = (2 ^ (q + α + keyLambda) * num) * 2 ^ K_n := by rw [hnum_mul]
          _ = 2 ^ (q + α + keyLambda) * (num * 2 ^ K_n) := by ring
          _ ≤ 2 ^ (q + α + keyLambda) * 2 ^ (2 ^ n + E₀) := Nat.mul_le_mul_left _ hE₀
          _ = 2 ^ (2 ^ n + (q + α + keyLambda + E₀)) := by rw [← pow_add]; congr 1; omega
      have hbK_le : β + K_n ≤ q + α + keyLambda + E₀ := by
        have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_bK; omega
      have hq_alpha : 2 ^ α * 2 ^ (2 ^ q) ≤
          2 ^ α * (2 ^ (q + (keyLambda + E₀ + 2 * c_S)) * (extSet q x).ncard) := by
        calc 2 ^ α * 2 ^ (2 ^ q)
            = 2 ^ (2 ^ q + α) := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ (β + K_n + c_S) * (extSet q (bitPair3 x qTilde (natBits α))).ncard := h3a
          _ ≤ 2 ^ (q + α + keyLambda + E₀ + c_S) *
                (extSet q (bitPair3 x qTilde (natBits α))).ncard :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ ≤ 2 ^ (q + α + keyLambda + E₀ + c_S) * (2 ^ c_S * (extSet q x).ncard) :=
              Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left _ _) h2a)
          _ = 2 ^ α * (2 ^ (q + (keyLambda + E₀ + 2 * c_S)) * (extSet q x).ncard) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
      exact Nat.le_of_mul_le_mul_left hq_alpha (Nat.two_pow_pos α)
    rw [hB_def] at hB_le
    split_ifs at hB_le with hstep1 hstep2
    · -- Case 1: Trivial termination at Step 1:
      have hvol : 2 ^ (2 ^ q) ≤ 2 ^ (q + keyLambda) * (extSet q x).ncard :=
        hstep1.trans (Nat.mul_le_mul_left _
          (Set.ncard_le_ncard (pastExtSet_subset_extSet _ _ _) (finite_extSet q x)))
      exact hred q d keyLambda x (by omega) hd_red hvol
    · -- Case 2: Trivial termination at Step 4 (`num ≤ vStr`):
      have hnum_le : num * 2 ^ K_n ≤ 2 ^ (2 ^ n + c_S) :=
        (Nat.mul_le_mul_right _ (hstep2.trans (Nat.le_add_right _ _))).trans h5b
      have hvol := hfrom_num c_S hnum_le
      exact hred q d (keyLambda + c_S + 2 * c_S) x (by omega) hd_red hvol
    · -- Case 3: Non-trivial (`B = num ≤ |T^{√d}_n(x, q, w)|`):
      have hK3n := (hN_K i q x hn_K hnq hqlt hxlen).2.2.2
      have hrel := hc_r n (Nat.sqrt d) (bitPair3 x (natBits q) (wPair n)) hK3n
      have hnum_tFut : num ≤ 2 ^ (2 * Nat.sqrt d + c_r) * (vStr + tFut) :=
        hB_le.trans (hrel.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
      have hnum_le : num * 2 ^ K_n ≤ 2 ^ (2 ^ n + (2 * Nat.sqrt d + c_r + c_S)) := by
        calc num * 2 ^ K_n
            ≤ (2 ^ (2 * Nat.sqrt d + c_r) * (vStr + tFut)) * 2 ^ K_n :=
              Nat.mul_le_mul_right _ hnum_tFut
          _ = 2 ^ (2 * Nat.sqrt d + c_r) * ((vStr + tFut) * 2 ^ K_n) := by ring
          _ ≤ 2 ^ (2 * Nat.sqrt d + c_r) * 2 ^ (2 ^ n + c_S) := Nat.mul_le_mul_left _ h5b
          _ = 2 ^ (2 ^ n + (2 * Nat.sqrt d + c_r + c_S)) := by rw [← pow_add]; congr 1; omega
      have hvol := hfrom_num (2 * Nat.sqrt d + c_r + c_S) hnum_le
      exact hred q d (keyLambda + (2 * Nat.sqrt d + c_r + c_S) + 2 * c_S) x (by omega) hd_red hvol

end Papers.arxiv_2605_16261
