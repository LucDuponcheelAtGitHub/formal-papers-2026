module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import Papers.arxiv_2607_27159.DegenLeaf
public import Papers.arxiv_2607_27159.Stage3Sample

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 3 Evaluators, Decoders, and Step Complexity (`alg:coloring`, `main.tex:409-529`)

This module implements the seeded randomized verifier `stage3Verifier` for Stage 3 of
`Algorithm alg:coloring` (`main.tex:409-529`) and proves:

* Exact base-`k` and binary palette index decoders (`decodeBaseK`, `decodeBitsK`,
  `stage3TargetMask`) and their polynomial-time certificates.
* Exact coin-length function `stage3CoinLen` (depending only on the vertex count `x.G.n`) with
  multi-tape TM complexity whose exponential degree `d_exp3` is independent of all algorithm
  parameters.
* Guarded forcing-query evaluation `stage3Eval` (preventing queries with `|A| < a_fixed`),
  verifier iteration step `stage3VerifierStep`, and full verifier `stage3Verifier`.
* Unconditional soundness (`stage3Verifier_sound`), one-sided rejection error `≤ 3 / 4` on
  Stage-3 yes-instances (`stage3Verifier_complete_prob`), and multi-tape TM complexity
  (`computableInO_stage3Verifier`) with parameter-independent coin-length exponent `d_w`.

The outer verifier `stage3Verifier`, probability analysis, and full complexity live in
`Stage3Verifier.lean`; parameter selection and `stage3_raw` live in `Stage3.lean`.

## Main definitions

* `Papers.arxiv_2607_27159.stage3TargetMask`, `decodeBaseK`, `decodeBitsK`:
  enumerations of target palettes, sample colorings, and palette bitmasks.
* `Papers.arxiv_2607_27159.stage3CoinLen`: exact coin length of Stage 3 (depends only on `G.n`).
* `Papers.arxiv_2607_27159.stage3Eval`, `stage3VerifierStep`, `stage3Verifier`:
  Stage 3 seeded randomized verifier.

## Main results

* `Papers.arxiv_2607_27159.computableInO_stage3CoinLen`: coin-length TM complexity.
* `Papers.arxiv_2607_27159.computableInO_stage3Eval`: guarded forcing query complexity.
* `Papers.arxiv_2607_27159.computableInO_stage3VerifierStep`: iteration step complexity.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Palette target enumeration and base-`k` / binary decoders -/

/-- The `tgt_idx`-th candidate target palette mask of length `k` for a given `R_bits`:
for `tgt_idx < k * k`, the pair `{tgt_idx / k, tgt_idx % k}`; for `k * k ≤ tgt_idx < k * k + k`,
the complement `Rᶜ \ {tgt_idx - k * k}`. -/
def stage3TargetMask (k : ℕ) (R_bits : List Bool) (tgt_idx : ℕ) : List Bool :=
  if tgt_idx < k * k then
    let i := tgt_idx / k
    let j := tgt_idx % k
    (List.range k).map fun c => decide (c = i ∨ c = j)
  else
    let i := tgt_idx - k * k
    (List.range k).map fun c => !R_bits.getD c false && decide (c ≠ i)

/-- Length of `stage3TargetMask` is always `k`. -/
theorem length_stage3TargetMask (k : ℕ) (R_bits : List Bool) (tgt_idx : ℕ) :
    (stage3TargetMask k R_bits tgt_idx).length = k := by
  dsimp only [stage3TargetMask]; split_ifs <;> simp

/-- For any `i j : Fin k`, index `i.val * k + j.val < k * k` produces `paletteBits k {i, j}`. -/
theorem stage3TargetMask_pair {k : ℕ} (R_bits : List Bool) (i j : Fin k) :
    stage3TargetMask k R_bits (i.val * k + j.val) = paletteBits k ({i, j} : Finset (Fin k)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => absurd i.isLt (by omega)
  have hlt : i.val * k + j.val < k * k := by
    have h1 : i.val + 1 ≤ k := i.isLt
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k h1
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  dsimp only [stage3TargetMask]
  rw [ite_eq_left_iff.mpr fun h => absurd hlt h, hdiv, hmod]
  apply List.ext_getElem (by rw [length_paletteBits]; simp)
  intro c hc _
  rw [List.length_map, List.length_range] at hc
  rw [List.getElem_map, List.getElem_range]
  have hget := getD_paletteBits ({i, j} : Finset (Fin k)) ⟨c, hc⟩
  rw [List.getD_eq_getElem _ _ (by rw [length_paletteBits]; exact hc)] at hget
  rw [hget]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- For any `i : Fin k` and `R : Finset (Fin k)`, index `k * k + i.val < k * k + k` produces
`paletteBits k (Rᶜ.erase i)`. -/
theorem stage3TargetMask_erase {k : ℕ} (R : Finset (Fin k)) (i : Fin k) :
    stage3TargetMask k (paletteBits k R) (k * k + i.val) = paletteBits k (Rᶜ.erase i) := by
  have hge : ¬ (k * k + i.val < k * k) := by omega
  have hsub : k * k + i.val - k * k = i.val := by omega
  dsimp only [stage3TargetMask]
  rw [ite_eq_right_iff.mpr fun h => absurd h hge, hsub]
  apply List.ext_getElem (by rw [length_paletteBits]; simp)
  intro c hc _
  rw [List.length_map, List.length_range] at hc
  rw [List.getElem_map, List.getElem_range, getD_paletteBits R ⟨c, hc⟩]
  have hget := getD_paletteBits (Rᶜ.erase i) ⟨c, hc⟩
  rw [List.getD_eq_getElem _ _ (by rw [length_paletteBits]; exact hc)] at hget
  rw [hget]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Finset.mem_erase, Finset.mem_compl, ne_eq, Fin.ext_iff, and_comm]

/-- `stage3TargetMask k` is polynomial-time computable. -/
theorem computableInPolyTime_stage3TargetMask (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => stage3TargetMask k p.1 p.2)
      (encPair encBits encUnary) encBits := by
  let encIn := encPair encBits encUnary
  let encC := encPair encIn encUnary
  have hR : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encIn encBits := fst _ _
  have ht : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encUnary := snd _ _
  have hlt := unary_lt' ht (const (k * k))
  have hc_t := ht.comp (fst encIn encUnary)
  have hc_R := hR.comp (fst encIn encUnary)
  have hc_c : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) encC encUnary := snd _ _
  have hdiv_k := (unary_div_const k).comp hc_t
  have hmod_k : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.2 % k) encC encUnary :=
    (unary_sub' hc_t (unary_mul' hdiv_k (const k))).of_enc_eq fun q => congrArg encUnary (by
      dsimp only [Function.comp_apply]
      have hdm := Nat.div_add_mod q.1.2 k
      have hmul : q.1.2 / k * k = k * (q.1.2 / k) := Nat.mul_comm _ _
      omega)
  have hbr1 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (List.range k).map fun c => decide (c = p.2 / k ∨ c = p.2 % k))
      encIn encBits := by
    have hbit : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ => decide (q.2 = q.1.2 / k ∨ q.2 = q.1.2 % k))
        encC encBool :=
      (bool_or' (unary_beq hc_c hdiv_k) (unary_beq hc_c hmod_k)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    exact (mapToBitsWithInput (const (List.range k)) hbit).of_enc_eq fun _ => rfl
  have hbr2 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (List.range k).map fun c => !p.1.getD c false && decide (c ≠ p.2 - k * k))
      encIn encBits := by
    have hbit : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          !q.1.1.getD q.2 false && decide (q.2 ≠ q.1.2 - k * k))
        encC encBool :=
      (bool_and'
        (bool_not.comp (bitsGetDWithInput hc_R hc_c false))
        (bool_not.comp (unary_beq hc_c (unary_sub' hc_t (const (k * k)))))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    exact (mapToBitsWithInput (const (List.range k)) hbit).of_enc_eq fun _ => rfl
  exact (hlt.ite' hbr1 hbr2).of_enc_eq fun p => congrArg encBits (by
    dsimp only [stage3TargetMask, Function.comp_apply]
    by_cases h : p.2 < k * k <;> simp [h])

/-- Surjectivity of `decodeBaseK` (`DegenBase2.lean`): every function `f : ℕ → ℕ` with values `< k`
on `0 .. m_S - 1` is decoded from some `c_idx < k ^ m_S`. -/
theorem exists_decodeBaseK_eq {k : ℕ} (hk : 1 ≤ k) (m_S : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < m_S, f i < k) :
    ∃ c_idx < k ^ m_S, decodeBaseK k m_S c_idx = (List.range m_S).map f := by
  let cs := (List.range m_S).map f
  have hcs_lt : ∀ c ∈ cs, c < k := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact hf i (List.mem_range.mp hi)
  have hlen : cs.length = m_S := by simp [cs]
  refine ⟨encodeBaseK k cs, ?_, ?_⟩
  · simpa only [hlen] using encodeBaseK_lt hk cs hcs_lt
  · simpa only [hlen] using decodeBaseK_encodeBaseK hk cs hcs_lt

/-- Decode an integer `r_idx` into its `k` least-significant bits (representing a palette). -/
def decodeBitsK (k r_idx : ℕ) : List Bool :=
  (List.range k).map fun c => decide ((r_idx / 2 ^ c) % 2 = 1)

/-- Surjectivity of `decodeBitsK`: every palette `R : Finset (Fin k)` equals `decodeBitsK k r_idx`
for some `r_idx < 2 ^ k`. -/
theorem exists_decodeBitsK_eq {k : ℕ} (R : Finset (Fin k)) :
    ∃ r_idx < 2 ^ k, decodeBitsK k r_idx = paletteBits k R := by
  have hgen : ∀ (m : ℕ) (f : ℕ → Bool),
      ∃ r < 2 ^ m, (List.range m).map (fun c => decide ((r / 2 ^ c) % 2 = 1)) =
        (List.range m).map f := by
    intro m f
    induction m with
    | zero => exact ⟨0, by decide, rfl⟩
    | succ m ih =>
      obtain ⟨r', hr'_lt, hr'_eq⟩ := ih
      let b : ℕ := if f m then 1 else 0
      have hb_lt : b < 2 := by dsimp only [b]; split_ifs <;> omega
      refine ⟨r' + b * 2 ^ m, ?_, ?_⟩
      · have h1 : b + 1 ≤ 2 := hb_lt
        calc r' + b * 2 ^ m < 2 ^ m + b * 2 ^ m := Nat.add_lt_add_right hr'_lt _
          _ = (b + 1) * 2 ^ m := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (m + 1) := by rw [pow_succ']
      · rw [List.range_succ, List.map_append, List.map_append, List.map_singleton,
          List.map_singleton]
        congr 1
        · refine (List.map_congr_left fun c hc => ?_).trans hr'_eq
          have hcm : c < m := List.mem_range.mp hc
          have h2m : 2 ^ m = 2 ^ c * 2 ^ (m - c) := by
            rw [← pow_add, Nat.add_sub_cancel' hcm.le]
          have hpos : 0 < 2 ^ c := Nat.one_le_two_pow
          obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (m - c) := dvd_pow_self 2 (by omega)
          have hdiv : (r' + b * 2 ^ m) / 2 ^ c = r' / 2 ^ c + b * 2 ^ (m - c) := by
            rw [h2m, show b * (2 ^ c * 2 ^ (m - c)) = 2 ^ c * (b * 2 ^ (m - c)) by ring,
              Nat.add_mul_div_left _ _ hpos]
          rw [hdiv, hq, show b * (2 * q) = 2 * (b * q) by ring, Nat.add_mul_mod_self_left]
        · have hpos : 0 < 2 ^ m := Nat.one_le_two_pow
          have hdiv : (r' + b * 2 ^ m) / 2 ^ m = b := by
            rw [Nat.mul_comm b, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr'_lt, zero_add]
          rw [hdiv, Nat.mod_eq_of_lt hb_lt]
          dsimp only [b]
          by_cases hfm : f m = true <;> simp [hfm]
  obtain ⟨r_idx, hr_lt, hr_eq⟩ :=
    hgen k (fun c => decide (∃ h : c < k, (⟨c, h⟩ : Fin k) ∈ R))
  refine ⟨r_idx, hr_lt, ?_⟩
  rw [decodeBitsK, hr_eq]
  apply List.ext_getElem (by rw [length_paletteBits]; simp)
  intro c hc _
  rw [List.length_map, List.length_range] at hc
  rw [List.getElem_map, List.getElem_range]
  have hpal := getD_paletteBits R ⟨c, hc⟩
  rw [List.getD_eq_getElem _ _ (by rw [length_paletteBits]; exact hc)] at hpal
  rw [hpal]
  apply Bool.eq_iff_iff.mpr
  simp [hc]

/-- `decodeBitsK k` is polynomial-time computable on `r_idx` (`encUnary` → `encBits`). -/
theorem computableInPolyTime_decodeBitsK (k : ℕ) :
    ComputableInPolyTime (decodeBitsK k) encUnary encBits := by
  let encQ := encPair encUnary encUnary
  have hqr : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) encQ encUnary := fst _ _
  have hqc : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) encQ encUnary := snd _ _
  have hbit : ComputableInPolyTime
      (fun q : ℕ × ℕ => decide ((q.1 / 2 ^ q.2) % 2 = 1)) encQ encBool :=
    (unary_beq
      (binary_min_unary' (const 2)
        (binary_mod' (binary_div' (unary_to_binary.comp hqr) (binary_pow' (const 2) hqc))
          (const 2)))
      (const 1)).of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr (by
        dsimp only [Function.comp_apply]
        have hmin : min 2 ((q.1 / 2 ^ q.2) % 2) = (q.1 / 2 ^ q.2) % 2 :=
          Nat.min_eq_right (Nat.mod_lt _ (by decide)).le
        simp [hmin, beq_iff_eq]))
  exact (mapToBitsWithInput (const (List.range k)) hbit).of_enc_eq fun _ => rfl

/-! ### Stage 3 coin length `stage3CoinLen` and its multi-tape TM complexity -/

/-- Exact unary coin length of Stage 3: `0` when `x.G.n < N_0` (deterministic base case), and
`m_S * (n + 10) + 2 ^ e_reps * (a_fixed * (2 * n + 10))` for `N_0 ≤ x.G.n`. Depends only on
`x.G.n`. -/
def stage3CoinLen (k D_A T N_0 num_z den_z : ℕ) (x : ProfileInput k) : ℕ :=
  if x.G.n < N_0 then 0
  else
    let n := x.G.n
    let m_S := (2 * (k + 4) * n + T - 1) / T
    let a_fixed := n / D_A
    let e_reps := (num_z * a_fixed + den_z - 1) / den_z
    m_S * (n + 10) + 2 ^ e_reps * (a_fixed * (2 * n + 10))

/-- `stage3CoinLen` vanishes for small graphs `x.G.n < N_0`. -/
theorem stage3CoinLen_of_lt {k D_A T N_0 num_z den_z : ℕ} {x : ProfileInput k} (h : x.G.n < N_0) :
    stage3CoinLen k D_A T N_0 num_z den_z x = 0 := by
  simp [stage3CoinLen, h]

/-- Formula for `stage3CoinLen` when `N_0 ≤ x.G.n`. -/
theorem stage3CoinLen_of_ge {k D_A T N_0 num_z den_z : ℕ} {x : ProfileInput k} (h : N_0 ≤ x.G.n) :
    let n := x.G.n
    let m_S := (2 * (k + 4) * n + T - 1) / T
    let a_fixed := n / D_A
    let e_reps := (num_z * a_fixed + den_z - 1) / den_z
    stage3CoinLen k D_A T N_0 num_z den_z x =
      m_S * (n + 10) + 2 ^ e_reps * (a_fixed * (2 * n + 10)) := by
  have hnot : ¬ (x.G.n < N_0) := by omega
  simp [stage3CoinLen, hnot]

/-- `stage3CoinLen` depends only on the vertex count `x.G.n`. -/
theorem stage3CoinLen_eq_of_eq_n {k D_A T N_0 num_z den_z : ℕ} {x y : ProfileInput k}
    (h : x.G.n = y.G.n) :
    stage3CoinLen k D_A T N_0 num_z den_z x = stage3CoinLen k D_A T N_0 num_z den_z y := by
  simp [stage3CoinLen, h]

/-- Multi-tape TM complexity of `stage3CoinLen`: the exponential degree `d_exp` on
`2 ^ e_reps + 1` is an absolute constant independent of `k, D_A, T, N_0, num_z, den_z`. -/
theorem computableInO_stage3CoinLen :
    ∃ d_exp, ∀ k D_A T N_0 num_z den_z, ∃ d_poly,
      ComputableInO (stage3CoinLen k D_A T N_0 num_z den_z) (encProfileInput k) encUnary
        (fun x =>
          let e_reps := (num_z * (x.G.n / D_A) + den_z - 1) / den_z
          (2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly)
        (fun x =>
          let e_reps := (num_z * (x.G.n / D_A) + den_z - 1) / den_z
          (2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly) := by
  obtain ⟨d_p, hpow⟩ := computableInO_unary_two_pow
  have hmul_p : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2)
      (encPair encUnary encUnary) encUnary :=
    unary_mul' (fst encUnary encUnary) (snd encUnary encUnary)
  have hadd_p : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
      (encPair encUnary encUnary) encUnary :=
    unary_add' (fst encUnary encUnary) (snd encUnary encUnary)
  obtain ⟨d_m, _, hm_deg⟩ := hmul_p.exists_degree
  obtain ⟨d_a, _, ha_deg⟩ := hadd_p.exists_degree
  let d_exp := max d_p (max (d_m + d_a + 1) 1)
  refine ⟨d_exp, fun k D_A T N_0 num_z den_z => ?_⟩
  have hn := computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_profileInput_G k)
  have hlt := unary_lt' hn (const N_0)
  have hmS : ComputableInPolyTime (fun x : ProfileInput k => (2 * (k + 4) * x.G.n + T - 1) / T)
      (encProfileInput k) encUnary :=
    (unary_div_const T).comp (unary_sub' (unary_add' (unary_mul' (const (2 * (k + 4))) hn)
      (const T)) (const 1))
  have ha : ComputableInPolyTime (fun x : ProfileInput k => x.G.n / D_A)
      (encProfileInput k) encUnary := (unary_div_const D_A).comp hn
  have he : ComputableInPolyTime
      (fun x : ProfileInput k => (num_z * (x.G.n / D_A) + den_z - 1) / den_z)
      (encProfileInput k) encUnary :=
    (unary_div_const den_z).comp (unary_sub' (unary_add' (unary_mul' (const num_z) ha)
      (const den_z)) (const 1))
  have hSb := unary_mul' hmS (unary_add' hn (const 10))
  have hAb := unary_mul' ha (unary_add' (unary_mul' (const 2) hn) (const 10))
  obtain ⟨d_lt, _, hlt_deg⟩ := hlt.exists_degree
  obtain ⟨d_e, _, he_deg⟩ := he.exists_degree
  obtain ⟨d_Sb, _, hSb_deg⟩ := hSb.exists_degree
  obtain ⟨d_Ab, _, hAb_deg⟩ := hAb.exists_degree
  have h2e := hpow.comp he_deg.inO
  have hprod := hm_deg.inO.comp (h2e.prod hAb_deg.inO)
  have hsum := ha_deg.inO.comp (hSb_deg.inO.prod hprod)
  have hfin : ComputableInO (stage3CoinLen k D_A T N_0 num_z den_z) (encProfileInput k) encUnary
      _ _ :=
    (ComputableInO.ite hlt_deg.inO
      (ComputableInO.const (encIn := encProfileInput k) (encMid := encUnary) 0) hsum).of_enc_eq
      fun x => congrArg encUnary (by
        dsimp only [stage3CoinLen, Function.comp_apply]
        by_cases h : x.G.n < N_0 <;> simp [h])
  let d_x := max (max d_lt d_e) (max d_Sb d_Ab)
  let d_poly := max (2 * d_x + 2) (2 * (d_m + d_a + 1) + 2)
  let M_c := 2 * (k + 4) + T + 32
  let C_x := (5 * k + 32) ^ (d_x + 1)
  let C_m := (M_c * 32) ^ (d_m + d_a + 2)
  let K := 32 * (C_x + C_m + 1) + 64
  have hbd : ∀ x : ProfileInput k,
      let n := x.G.n
      let m_S := (2 * (k + 4) * n + T - 1) / T
      let a_fixed := n / D_A
      let e_reps := (num_z * a_fixed + den_z - 1) / den_z
      ((encProfileInput k x).length + 1) ^ d_lt +
        (if decide (n < N_0) = true then (encProfileInput k x).length
         else
           (((encProfileInput k x).length + 1) ^ d_Sb +
             ((((encProfileInput k x).length + 1) ^ d_e + (2 ^ e_reps + 1) ^ d_p +
                 ((encProfileInput k x).length + 1) ^ d_Ab) +
               ((encPair encUnary encUnary (2 ^ e_reps, a_fixed * (2 * n + 10))).length + 1) ^
                 d_m)) +
           ((encPair encUnary encUnary
             (m_S * (n + 10), 2 ^ e_reps * (a_fixed * (2 * n + 10)))).length + 1) ^ d_a) ≤
      K * ((2 ^ e_reps + 1) ^ d_exp * (n + 1) ^ d_poly + 1) := by
    intro x
    set n := x.G.n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    set a_fixed := n / D_A
    set e_reps := (num_z * a_fixed + den_z - 1) / den_z
    set A := 2 ^ e_reps + 1
    set N := n + 1
    have hA1 : 1 ≤ A := Nat.succ_pos _
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hA_p : 1 ≤ A ^ d_exp := Nat.one_le_pow _ _ hA1
    have hN_p : 1 ≤ N ^ d_poly := Nat.one_le_pow _ _ hN1
    have hLx := length_encProfileInput_poly k x
    have hLx_p : ∀ q, q ≤ d_x →
        ((encProfileInput k x).length + 1) ^ q ≤ C_x * (A ^ d_exp * N ^ d_poly) := fun q hq => by
      have h1 : ((encProfileInput k x).length + 1) ^ q ≤ C_x * N ^ d_poly := by
        calc _ ≤ ((5 * k + 32) * N ^ 2) ^ q := Nat.pow_le_pow_left hLx q
          _ = (5 * k + 32) ^ q * N ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ C_x * N ^ d_poly :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
                (Nat.pow_le_pow_right hN1 (by omega))
      exact h1.trans (Nat.mul_le_mul_left C_x (Nat.le_mul_of_pos_left _ hA_p))
    have hmS_le : m_S ≤ M_c * N := by
      have h1 : m_S ≤ 2 * (k + 4) * n + T := (Nat.div_le_self _ _).trans (by omega)
      have h2 : T ≤ T * N := Nat.le_mul_of_pos_right T hN1
      have h3 : 2 * (k + 4) * n ≤ 2 * (k + 4) * N :=
        Nat.mul_le_mul_left _ (by dsimp only [N]; omega)
      have hdist : M_c * N = 2 * (k + 4) * N + T * N + 32 * N := by dsimp only [M_c]; ring
      omega
    have ha_le : a_fixed ≤ N := (Nat.div_le_self n D_A).trans (Nat.le_succ n)
    have hSb_le : m_S * (n + 10) ≤ M_c * 10 * N ^ 2 := by
      have h1 : n + 10 ≤ 10 * N := by dsimp only [N]; omega
      calc _ ≤ (M_c * N) * (10 * N) := Nat.mul_le_mul hmS_le h1
        _ = M_c * 10 * N ^ 2 := by ring
    have hAb_le : a_fixed * (2 * n + 10) ≤ 10 * N ^ 2 := by
      have h1 : 2 * n + 10 ≤ 10 * N := by dsimp only [N]; omega
      calc _ ≤ N * (10 * N) := Nat.mul_le_mul ha_le h1
        _ = 10 * N ^ 2 := by ring
    have hMc1 : 1 ≤ M_c := by dsimp only [M_c]; omega
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have hpair1_le : (encPair encUnary encUnary (2 ^ e_reps, a_fixed * (2 * n + 10))).length + 1 ≤
        (M_c * 32) * (A * N ^ 2) := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      have h1 : 2 ^ e_reps ≤ M_c * (A * N ^ 2) :=
        (by dsimp only [A]; omega : 2 ^ e_reps ≤ A).trans
          ((Nat.le_mul_of_pos_right A hN2).trans (Nat.le_mul_of_pos_left _ hMc1))
      have h2 : a_fixed * (2 * n + 10) ≤ 10 * (M_c * (A * N ^ 2)) :=
        hAb_le.trans (Nat.mul_le_mul_left 10
          ((Nat.le_mul_of_pos_left (N ^ 2) hA1).trans (Nat.le_mul_of_pos_left _ hMc1)))
      have h3 : 1 ≤ M_c * (A * N ^ 2) := Nat.mul_pos hMc1 (Nat.mul_pos hA1 hN2)
      have hdist : (M_c * 32) * (A * N ^ 2) = 32 * (M_c * (A * N ^ 2)) := by ring
      omega
    have hpair2_le : (encPair encUnary encUnary
        (m_S * (n + 10), 2 ^ e_reps * (a_fixed * (2 * n + 10)))).length + 1 ≤
        (M_c * 32) * (A * N ^ 2) := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      have h1 : m_S * (n + 10) ≤ 10 * (M_c * (A * N ^ 2)) := by
        have ha1 : M_c * N ^ 2 ≤ M_c * (A * N ^ 2) :=
          Nat.mul_le_mul_left M_c (Nat.le_mul_of_pos_left _ hA1)
        have hdist : M_c * 10 * N ^ 2 = 10 * (M_c * N ^ 2) := by ring
        omega
      have h2 : 2 ^ e_reps * (a_fixed * (2 * n + 10)) ≤ 10 * (M_c * (A * N ^ 2)) := by
        calc _ ≤ A * (10 * N ^ 2) := Nat.mul_le_mul (by dsimp only [A]; omega) hAb_le
          _ = 10 * (A * N ^ 2) := by ring
          _ ≤ 10 * (M_c * (A * N ^ 2)) :=
              Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left _ hMc1)
      have h3 : 1 ≤ M_c * (A * N ^ 2) := Nat.mul_pos hMc1 (Nat.mul_pos hA1 hN2)
      have hdist : (M_c * 32) * (A * N ^ 2) = 32 * (M_c * (A * N ^ 2)) := by ring
      omega
    have hpow_pair : ∀ (v q : ℕ), v ≤ (M_c * 32) * (A * N ^ 2) → q ≤ d_m + d_a + 1 →
        v ^ q ≤ C_m * (A ^ d_exp * N ^ d_poly) := fun v q hv hq => by
      have h1 : ((M_c * 32) * (A * N ^ 2)) ^ q = (M_c * 32) ^ q * (A ^ q * N ^ (2 * q)) := by
        rw [Nat.mul_pow (M_c * 32), Nat.mul_pow A, ← pow_mul]
      calc v ^ q ≤ ((M_c * 32) * (A * N ^ 2)) ^ q := Nat.pow_le_pow_left hv q
        _ = (M_c * 32) ^ q * (A ^ q * N ^ (2 * q)) := h1
        _ ≤ C_m * (A ^ d_exp * N ^ d_poly) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
              (Nat.mul_le_mul (Nat.pow_le_pow_right hA1 (by omega))
                (Nat.pow_le_pow_right hN1 (by omega)))
    have hp1 := hpow_pair _ d_m hpair1_le (by omega)
    have hp2 := hpow_pair _ d_a hpair2_le (by omega)
    have hAp := (Nat.pow_le_pow_right hA1 (by omega : d_p ≤ d_exp)).trans
      (Nat.le_mul_of_pos_right _ hN_p)
    have hlt_b := hLx_p d_lt (by omega)
    have hSb_b := hLx_p d_Sb (by omega)
    have he_b := hLx_p d_e (by omega)
    have hAb_b := hLx_p d_Ab (by omega)
    have hlen_x : (encProfileInput k x).length ≤ C_x * (A ^ d_exp * N ^ d_poly) := by
      have h1 : (5 * k + 32) * N ^ 2 ≤ C_x * N ^ d_poly :=
        Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right hN1 (by omega))
      have h2 : (encProfileInput k x).length + 1 ≤ C_x * (A ^ d_exp * N ^ d_poly) :=
        hLx.trans (h1.trans (Nat.mul_le_mul_left C_x (Nat.le_mul_of_pos_left _ hA_p)))
      omega
    have hK_bd : 8 * (C_x * (A ^ d_exp * N ^ d_poly)) + 8 * (C_m * (A ^ d_exp * N ^ d_poly)) +
        8 * (A ^ d_exp * N ^ d_poly) ≤ K * (A ^ d_exp * N ^ d_poly + 1) := by
      have h1 : 8 * C_x + 8 * C_m + 8 ≤ K := by dsimp only [K]; omega
      calc _ = (8 * C_x + 8 * C_m + 8) * (A ^ d_exp * N ^ d_poly) := by ring
        _ ≤ K * (A ^ d_exp * N ^ d_poly) := Nat.mul_le_mul_right _ h1
        _ ≤ K * (A ^ d_exp * N ^ d_poly + 1) := Nat.mul_le_mul_left K (Nat.le_succ _)
    clear hLx hLx_p hmS_le ha_le hSb_le hAb_le hpair1_le hpair2_le hpow_pair hA1 hN1 hA_p hN_p
      hMc1 hN2
    dsimp only [A, N, e_reps, a_fixed, m_S] at hK_bd hp1 hp2 hAp hlt_b hSb_b he_b hAb_b hlen_x ⊢
    split_ifs <;> omega
  exact ⟨d_poly, hfin.mono K hbd hbd⟩

/-! ### Guarded forcing-query evaluation `stage3Eval` -/

/-- Guarded Stage 3 forcing query: checks `|setOfBits n A_mask| ≥ a_fixed` before invoking
`queryForcing`, guaranteeing worst-case query time `O*((2 ^ (n - a_fixed) + |H|))`. -/
def stage3Eval (k : ℕ) (H : ForcingTable) (x : ProfileInput k) (a_fixed : ℕ)
    (A_mask T_bits : List Bool) : Bool :=
  if a_fixed ≤ ((List.range x.G.n).filter fun v => A_mask.getD v false).length then
    queryForcing k H ⟨x.G, x.p, setOfBits x.G.n A_mask, setOfBits k T_bits⟩
  else false

/-- Equation lemma for `stage3Eval`. -/
theorem stage3Eval_eq (k : ℕ) (H : ForcingTable) (x : ProfileInput k) (a_fixed : ℕ)
    (A_mask T_bits : List Bool) :
    stage3Eval k H x a_fixed A_mask T_bits =
      if a_fixed ≤ ((List.range x.G.n).filter fun v => A_mask.getD v false).length then
        queryForcing k H ⟨x.G, x.p, setOfBits x.G.n A_mask, setOfBits k T_bits⟩
      else false := by rfl

/-- Round-trip recovery of a palette `R : Finset (Fin k)` from `setOfBits k (paletteBits k R)`. -/
theorem setOfBits_paletteBits {k : ℕ} (R : Finset (Fin k)) :
    setOfBits k (paletteBits k R) = R := by
  ext i
  rw [mem_setOfBits_iff, getD_paletteBits, decide_eq_true_eq]

/-- Unconditional soundness of `stage3Eval` on `preprocessForcing`. -/
theorem stage3Eval_sound {k num den : ℕ} {x : ProfileInput k} {a_fixed : ℕ}
    {A_mask T_bits : List Bool}
    (h : stage3Eval k (preprocessForcing k num den x) x a_fixed A_mask T_bits = true) :
    HasProfileColoring x.G.toSimpleGraph x.p := by
  dsimp only [stage3Eval] at h
  split_ifs at h with hge
  obtain ⟨col, hcol, _⟩ := hasConstrainedProfileColoring_iff.mp
    (queryForcing_sound ⟨x.G, x.p, setOfBits x.G.n A_mask, setOfBits k T_bits⟩ h)
  exact hasProfileColoring_iff.mpr ⟨col, hcol⟩

/-- Counting set bits via `List.filter` on `List.range n` matches `(setOfBits n mask).card`. -/
theorem length_filter_getD_eq_card_setOfBits (n : ℕ) (mask : List Bool) :
    ((List.range n).filter fun v => mask.getD v false).length = (setOfBits n mask).card := by
  have hnd : ((List.range n).filter fun v => mask.getD v false).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (v : ℕ) hv => ⟨v, (List.mem_range.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hv)).1)⟩) ?_ ?_ ?_
  · intro v hv
    rw [mem_setOfBits_iff]
    exact (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro v hv
    refine ⟨v.val, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, mem_setOfBits_iff.mp hv⟩), rfl⟩

/-- Multi-tape TM complexity of `stage3Eval`, keeping `H` linear and polynomial overhead on the
small argument cleanly separated. -/
theorem computableInO_stage3Eval (k : ℕ) :
    let encSmall := encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)
    let encIn := encPair encForcingTable encSmall
    ∃ d_arg d_q, ComputableInO
      (fun p : ForcingTable × ((ProfileInput k × ℕ) × (List Bool × List Bool)) =>
        stage3Eval k p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) encIn encBool
      (fun p =>
        (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q +
        ((encSmall p.2).length + 1) ^ d_arg + (encForcingTable p.1).length)
      (fun p =>
        (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q +
        ((encSmall p.2).length + 1) ^ d_arg + (encForcingTable p.1).length) := by
  let encSmall := encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)
  let encIn := encPair encForcingTable encSmall
  let Small := (ProfileInput k × ℕ) × (List Bool × List Bool)
  have hx : ComputableInPolyTime (fun s : Small => s.1.1) encSmall (encProfileInput k) :=
    (fst _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun s : Small => s.1.2) encSmall encUnary :=
    (snd _ _).comp (fst _ _)
  have hA : ComputableInPolyTime (fun s : Small => s.2.1) encSmall encBits :=
    (fst _ _).comp (snd _ _)
  have hT : ComputableInPolyTime (fun s : Small => s.2.2) encSmall encBits :=
    (snd _ _).comp (snd _ _)
  have hn := computableInPolyTime_adjGraph_n_unary.comp
    ((computableInPolyTime_profileInput_G k).comp hx)
  have hcnt : ComputableInPolyTime
      (fun s : Small => ((List.range s.1.1.G.n).filter fun v => s.2.1.getD v false).length)
      encSmall encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp
      (filterWithInput (unary_range' hn)
        (bitsGetDWithInput (hA.comp (fst encSmall encUnary)) (snd encSmall encUnary) false))
  have hcond : ComputableInPolyTime
      (fun s : Small => decide (s.1.2 ≤ ((List.range s.1.1.G.n).filter fun v =>
        s.2.1.getD v false).length)) encSmall encBool :=
    (unary_le' ha hcnt).of_enc_eq fun _ => rfl
  have hnormA : ComputableInPolyTime
      (fun s : Small => bitsOfFinset (setOfBits s.1.1.G.n s.2.1)) encSmall encBits :=
    (mapToBitsWithInput (f := fun (s : Small) (i : ℕ) => s.2.1.getD i false) (unary_range' hn)
      (bitsGetDWithInput (hA.comp (fst encSmall encUnary)) (snd encSmall encUnary) false)).of_enc_eq
      fun s => congrArg encBits (by
        apply List.ext_getElem (by rw [length_bitsOfFinset]; simp)
        intro i hi _
        rw [length_bitsOfFinset] at hi
        rw [List.getElem_map, List.getElem_range]
        have h1 := getD_bitsOfFinset (setOfBits s.1.1.G.n s.2.1) ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ (by rw [length_bitsOfFinset]; exact hi)] at h1
        rw [h1]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, mem_setOfBits_iff])
  have hnormT : ComputableInPolyTime
      (fun s : Small => paletteBits k (setOfBits k s.2.2)) encSmall encBits :=
    (mapToBitsWithInput (f := fun (s : Small) (i : ℕ) => s.2.2.getD i false)
      (const (List.range k))
      (bitsGetDWithInput (hT.comp (fst encSmall encUnary)) (snd encSmall encUnary) false)).of_enc_eq
      fun s => congrArg encBits (by
        apply List.ext_getElem (by rw [length_paletteBits]; simp)
        intro i hi _
        rw [length_paletteBits] at hi
        rw [List.getElem_map, List.getElem_range]
        have h1 := getD_paletteBits (setOfBits k s.2.2) ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ (by rw [length_paletteBits]; exact hi)] at h1
        rw [h1]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, mem_setOfBits_iff])
  have hmkQ : ComputableInPolyTime
      (fun s : Small =>
        (⟨s.1.1.G, s.1.1.p, setOfBits s.1.1.G.n s.2.1, setOfBits k s.2.2⟩ :
          ForcingQueryInput k))
      encSmall (encForcingQueryInput k) :=
    (hx.prod (hnormA.prod hnormT)).of_enc_eq fun s => by
      rw [encForcingQueryInput_apply]
  obtain ⟨d_c, _, hc_deg⟩ := hcond.exists_degree
  obtain ⟨d_m, _, hm_deg⟩ := hmkQ.exists_degree
  obtain ⟨d_q, hqf⟩ := computableInO_queryForcing k
  have hfstH : ComputableInO (fun p : ForcingTable × Small => p.1) encIn encForcingTable
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.fst encForcingTable encSmall
  have hsndS : ComputableInO (fun p : ForcingTable × Small => p.2) encIn encSmall
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.snd encForcingTable encSmall
  have hbrT := hqf.comp (hfstH.prod (hm_deg.inO.comp hsndS))
  have hfin : ComputableInO
      (fun p : ForcingTable × Small => stage3Eval k p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      encIn encBool _ _ :=
    (ComputableInO.ite (hc_deg.inO.comp hsndS) hbrT
      (ComputableInO.const (encIn := encIn) (encMid := encBool) false)).of_enc_eq fun p =>
      congrArg encBool (by
        dsimp only [stage3Eval, Function.comp_apply]
        by_cases h : p.2.1.2 ≤
            ((List.range p.2.1.1.G.n).filter fun v => p.2.2.1.getD v false).length <;> simp)
  let d_arg := max (max d_c d_m) 1
  refine ⟨d_arg, d_q, hfin.mono 16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply, encIn, encSmall]
    have hIn : (encPair encForcingTable
          (encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p).length =
        2 * (encForcingTable p.1).length + 1 +
          ((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length :=
      length_encPair p
    have hS1 : ((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits))
          p.2).length + 1 ≤
        (((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length +
          1) ^ d_arg :=
      Nat.le_self_pow (by omega) _
    have hc_le :
        (((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length +
          1) ^ d_c ≤
        (((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length +
          1) ^ d_arg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hm_le :
        (((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length +
          1) ^ d_m ≤
        (((encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)) p.2).length +
          1) ^ d_arg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    rw [hIn]
    split_ifs with hge hcard
    · have hge' : p.2.1.2 ≤ (setOfBits p.2.1.1.G.n p.2.2.1).card := by
        rw [← length_filter_getD_eq_card_setOfBits]; exact decide_eq_true_eq.mp hge
      have hpow : 2 ^ (p.2.1.1.G.n - (setOfBits p.2.1.1.G.n p.2.2.1).card) ≤
          2 ^ (p.2.1.1.G.n - p.2.1.2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul :
          (2 ^ (p.2.1.1.G.n - (setOfBits p.2.1.1.G.n p.2.2.1).card) + 0 + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q ≤
          (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hge' : p.2.1.2 ≤ (setOfBits p.2.1.1.G.n p.2.2.1).card := by
        rw [← length_filter_getD_eq_card_setOfBits]; exact decide_eq_true_eq.mp hge
      have hpow : 2 ^ (p.2.1.1.G.n - (setOfBits p.2.1.1.G.n p.2.2.1).card) ≤
          2 ^ (p.2.1.1.G.n - p.2.1.2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul :
          (2 ^ (p.2.1.1.G.n - (setOfBits p.2.1.1.G.n p.2.2.1).card) + p.1.length + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q ≤
          (2 ^ (p.2.1.1.G.n - p.2.1.2) + p.1.length + 1) *
          (p.2.1.1.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_q :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

/-! ### Stage 3 verifier iteration step `stage3VerifierStep` and full verifier `stage3Verifier` -/

/-- State type of the Stage 3 iteration loop, keeping the forcing table `H` separate at `st.1` so
all polynomial-time step operations only touch the small state `st.2`. -/
abbrev Stage3Small (k : ℕ) :=
  ((ProfileInput k × (List ℕ × List Bool)) × ((ℕ × ℕ) × ℕ)) × (ℕ × Bool)

/-- One iteration step of Stage 3: decodes `(c_idx, r_idx, tgt_idx, rep)` from the binary counter
`idx`, constructs `(V_R, A_mask, T_bits)`, and invokes `stage3Eval`. -/
def stage3VerifierStep (k : ℕ) (st : ForcingTable × Stage3Small k) :
    ForcingTable × Stage3Small k :=
  let H := st.1
  let ctx := st.2.1
  let idx := st.2.2.1
  let found := st.2.2.2
  if found then (H, (ctx, (idx + 1, true)))
  else
    let x := ctx.1.1
    let S := ctx.1.2.1
    let w_A := ctx.1.2.2
    let m_S := ctx.2.1.1
    let a_fixed := ctx.2.1.2
    let t_reps := ctx.2.2
    let rep := idx % t_reps
    let q1 := idx / t_reps
    let M_t := k * k + k
    let tgt_idx := min M_t (q1 % M_t)
    let q2 := q1 / M_t
    let r_idx := min (2 ^ k) (q2 % (2 ^ k))
    let c_idx := q2 / (2 ^ k)
    let col_S := decodeBaseK k m_S c_idx
    let R_bits := decodeBitsK k r_idx
    let V_R := stage3VertsForPalette k x.G S col_S R_bits
    let b_rep := a_fixed * (2 * x.G.n + 10)
    let off := min w_A.length (rep * b_rep)
    let u_rep := (w_A.drop off).take b_rep
    let A_mask := stage3SampleA x.G.n a_fixed V_R u_rep
    let T_bits := stage3TargetMask k R_bits tgt_idx
    let hit := stage3Eval k H x a_fixed A_mask T_bits
    (H, (ctx, (idx + 1, hit)))

/-- Exact invariant of `j` iterations of `stage3VerifierStep`. -/
theorem stage3VerifierStep_iter_spec (k : ℕ) (H : ForcingTable)
    (ctx : (ProfileInput k × (List ℕ × List Bool)) × ((ℕ × ℕ) × ℕ)) (j : ℕ) :
    let st := (stage3VerifierStep k)^[j] (H, (ctx, (0, false)))
    st.1 = H ∧ st.2.1 = ctx ∧ st.2.2.1 = j ∧
    (st.2.2.2 = true ↔ ∃ idx < j,
      let x := ctx.1.1
      let S := ctx.1.2.1
      let w_A := ctx.1.2.2
      let m_S := ctx.2.1.1
      let a_fixed := ctx.2.1.2
      let t_reps := ctx.2.2
      let rep := idx % t_reps
      let q1 := idx / t_reps
      let M_t := k * k + k
      let tgt_idx := min M_t (q1 % M_t)
      let q2 := q1 / M_t
      let r_idx := min (2 ^ k) (q2 % (2 ^ k))
      let c_idx := q2 / (2 ^ k)
      let col_S := decodeBaseK k m_S c_idx
      let R_bits := decodeBitsK k r_idx
      let V_R := stage3VertsForPalette k x.G S col_S R_bits
      let b_rep := a_fixed * (2 * x.G.n + 10)
      let off := min w_A.length (rep * b_rep)
      let u_rep := (w_A.drop off).take b_rep
      let A_mask := stage3SampleA x.G.n a_fixed V_R u_rep
      let T_bits := stage3TargetMask k R_bits tgt_idx
      stage3Eval k H x a_fixed A_mask T_bits = true) := by
  induction j with
  | zero => simp
  | succ j ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set prev := (stage3VerifierStep k)^[j] (H, (ctx, (0, false)))
    obtain ⟨h1, h2, h3, h4⟩ := ih
    cases hf : prev.2.2.2
    · simp only [stage3VerifierStep, h1, h2, h3, hf, Bool.false_eq_true, ↓reduceIte, true_and]
      constructor
      · intro hhit; exact ⟨j, Nat.lt_succ_self j, hhit⟩
      · rintro ⟨m, hm, hhit⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact absurd (h4.mpr ⟨m, hlt, hhit⟩) (by rw [hf]; decide)
        · exact hhit
    · simp only [stage3VerifierStep, h1, h2, h3, hf, ↓reduceIte, true_and, true_iff]
      obtain ⟨m, hm, hhit⟩ := h4.mp hf
      exact ⟨m, hm.trans (Nat.lt_succ_self j), hhit⟩

/-- Factored multi-tape TM complexity of `stage3VerifierStep`, keeping `H` linear and `d_sm`
completely independent of `D_A, T, N_0, num_z, den_z`. -/
theorem computableInO_stage3VerifierStep (k : ℕ) :
    let encCtx := encPair (encPair (encProfileInput k) (encPair (encList encUnary) encBits))
      (encPair (encPair encUnary encUnary) encNat)
    let encSmall := encPair encCtx (encPair encNat encBool)
    let encSt := encPair encForcingTable encSmall
    ∃ d_sm d_q, ComputableInO (stage3VerifierStep k) encSt encSt
      (fun st =>
        (2 ^ (st.2.1.1.1.G.n - st.2.1.2.1.2) + st.1.length + 1) *
          (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + 1) ^ d_q +
        ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length)
      (fun st =>
        (2 ^ (st.2.1.1.1.G.n - st.2.1.2.1.2) + st.1.length + 1) *
          (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + 1) ^ d_q +
        ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length) := by
  let encCtx := encPair (encPair (encProfileInput k) (encPair (encList encUnary) encBits))
    (encPair (encPair encUnary encUnary) encNat)
  let encSmall := encPair encCtx (encPair encNat encBool)
  let encSt := encPair encForcingTable encSmall
  let Small := Stage3Small k
  have hctx : ComputableInPolyTime (fun s : Small => s.1) encSmall encCtx := fst _ _
  have hidx : ComputableInPolyTime (fun s : Small => s.2.1) encSmall encNat :=
    (fst _ _).comp (snd _ _)
  have hfound : ComputableInPolyTime (fun s : Small => s.2.2) encSmall encBool :=
    (snd _ _).comp (snd _ _)
  have hidx1 : ComputableInPolyTime (fun s : Small => s.2.1 + 1) encSmall encNat :=
    binary_add' hidx (const 1)
  have hbrT_sm : ComputableInPolyTime (fun s : Small => (s.1, (s.2.1 + 1, true)))
      encSmall encSmall := hctx.prod (hidx1.prod (const true))
  have hx : ComputableInPolyTime (fun s : Small => s.1.1.1) encSmall (encProfileInput k) :=
    (fst _ _).comp ((fst _ _).comp hctx)
  have hG := (computableInPolyTime_profileInput_G k).comp hx
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hS : ComputableInPolyTime (fun s : Small => s.1.1.2.1) encSmall (encList encUnary) :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hwA : ComputableInPolyTime (fun s : Small => s.1.1.2.2) encSmall encBits :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hctx))
  have hmS : ComputableInPolyTime (fun s : Small => s.1.2.1.1) encSmall encUnary :=
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hctx))
  have ha : ComputableInPolyTime (fun s : Small => s.1.2.1.2) encSmall encUnary :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hctx))
  have htreps : ComputableInPolyTime (fun s : Small => s.1.2.2) encSmall encNat :=
    (snd _ _).comp ((snd _ _).comp hctx)
  have hrep := binary_mod' hidx htreps
  have hq1 := binary_div' hidx htreps
  let M_t := k * k + k
  have htgt := binary_min_unary' (const M_t) (binary_mod' hq1 (const M_t))
  have hq2 := binary_div' hq1 (const M_t)
  have hridx := binary_min_unary' (const (2 ^ k)) (binary_mod' hq2 (const (2 ^ k)))
  have hcidx := binary_div' hq2 (const (2 ^ k))
  have hcolS := (computableInPolyTime_decodeBaseK k).comp (hmS.prod hcidx)
  have hRbits := (computableInPolyTime_decodeBitsK k).comp hridx
  have hVR := (computableInPolyTime_stage3VertsForPalette k).comp
    ((hG.prod (hS.prod hcolS)).prod hRbits)
  have hbrep := unary_mul' ha (unary_add' (unary_mul' (const 2) hn) (const 10))
  have hwAlen : ComputableInPolyTime (fun s : Small => s.1.1.2.2.length) encSmall encUnary :=
    ((ComputableInPolyTime.length (enc := encBool)).comp bitsToList).comp hwA
  have hoff := binary_min_unary' hwAlen
    (binary_mul.comp (hrep.prod (unary_to_binary.comp hbrep)))
  have hurep := bitsTakeWithInput (bitsDropWithInput hwA hoff) hbrep
  have hAmask := computableInPolyTime_stage3SampleA.comp
    (((hn.prod ha).prod hVR).prod hurep)
  have hTbits := (computableInPolyTime_stage3TargetMask k).comp (hRbits.prod htgt)
  let encEvArg := encPair (encPair (encProfileInput k) encUnary) (encPair encBits encBits)
  have hevArg : ComputableInPolyTime
      (fun s : Small => ((s.1.1.1, s.1.2.1.2),
        (stage3SampleA s.1.1.1.G.n s.1.2.1.2
          (stage3VertsForPalette k s.1.1.1.G s.1.1.2.1
            (decodeBaseK k s.1.2.1.1 ((s.2.1 / s.1.2.2 / M_t) / 2 ^ k))
            (decodeBitsK k (min (2 ^ k) ((s.2.1 / s.1.2.2 / M_t) % 2 ^ k))))
          ((s.1.1.2.2.drop (min s.1.1.2.2.length
              ((s.2.1 % s.1.2.2) * (s.1.2.1.2 * (2 * s.1.1.1.G.n + 10))))).take
            (s.1.2.1.2 * (2 * s.1.1.1.G.n + 10))),
         stage3TargetMask k (decodeBitsK k (min (2 ^ k) ((s.2.1 / s.1.2.2 / M_t) % 2 ^ k)))
          (min M_t ((s.2.1 / s.1.2.2) % M_t)))))
      encSmall encEvArg :=
    ((hx.prod ha).prod (hAmask.prod hTbits)).of_enc_eq fun _ => rfl
  obtain ⟨d_f, _, hf_deg⟩ := hfound.exists_degree
  obtain ⟨d_t, _, ht_deg⟩ := hbrT_sm.exists_degree
  obtain ⟨d_c, _, hc_deg⟩ := hctx.exists_degree
  obtain ⟨d_i, _, hi_deg⟩ := hidx1.exists_degree
  obtain ⟨d_ev, _, hev_deg⟩ := hevArg.exists_degree
  obtain ⟨d_arg, d_q, heval⟩ := computableInO_stage3Eval k
  have hfstH : ComputableInO (fun st : ForcingTable × Small => st.1) encSt encForcingTable
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.fst encForcingTable encSmall
  have hsndS : ComputableInO (fun st : ForcingTable × Small => st.2) encSt encSmall
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.snd encForcingTable encSmall
  have hbrT := hfstH.prod (ht_deg.inO.comp hsndS)
  have hhit := heval.comp (hfstH.prod (hev_deg.inO.comp hsndS))
  have hbrF := hfstH.prod ((hc_deg.inO.comp hsndS).prod ((hi_deg.inO.comp hsndS).prod hhit))
  have hfin : ComputableInO (stage3VerifierStep k) encSt encSt _ _ :=
    (ComputableInO.ite (hf_deg.inO.comp hsndS) hbrT hbrF).of_enc_eq fun _ => rfl
  obtain ⟨c_ev, e_ev, hc_ev⟩ := hevArg.polyBounded_length.exists_le
  let d_sm := max (max (max d_f d_t) (max d_c d_i)) (e_ev * d_arg + d_ev + 2)
  let C_a := c_ev + 2
  have hCa : ∀ s : Small,
      (encEvArg ((s.1.1.1, s.1.2.1.2),
        (stage3SampleA s.1.1.1.G.n s.1.2.1.2
          (stage3VertsForPalette k s.1.1.1.G s.1.1.2.1
            (decodeBaseK k s.1.2.1.1 ((s.2.1 / s.1.2.2 / M_t) / 2 ^ k))
            (decodeBitsK k (min (2 ^ k) ((s.2.1 / s.1.2.2 / M_t) % 2 ^ k))))
          ((s.1.1.2.2.drop (min s.1.1.2.2.length
              ((s.2.1 % s.1.2.2) * (s.1.2.1.2 * (2 * s.1.1.1.G.n + 10))))).take
            (s.1.2.1.2 * (2 * s.1.1.1.G.n + 10))),
         stage3TargetMask k (decodeBitsK k (min (2 ^ k) ((s.2.1 / s.1.2.2 / M_t) % 2 ^ k)))
          (min M_t ((s.2.1 / s.1.2.2) % M_t))))).length + 1 ≤
        C_a * ((encSmall s).length + 1) ^ e_ev := fun s => by
    have h1 := hc_ev s
    have hpow : 1 ≤ ((encSmall s).length + 1) ^ e_ev := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hdist : (c_ev + 2) * ((encSmall s).length + 1) ^ e_ev =
        c_ev * ((encSmall s).length + 1) ^ e_ev + 2 * ((encSmall s).length + 1) ^ e_ev := by ring
    dsimp only [C_a]; omega
  let K := 32 * (C_a ^ d_arg + 1) + 64
  refine ⟨d_sm, d_q, hfin.mono K (fun st => ?_) (fun st => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply, encSt]
    have hSt : (encPair encForcingTable encSmall st).length =
        2 * (encForcingTable st.1).length + 1 + (encSmall st.2).length := length_encPair st
    have hS_p : ∀ q, q ≤ d_sm → ((encSmall st.2).length + 1) ^ q ≤
        ((encSmall st.2).length + 1) ^ d_sm := fun q hq =>
      Nat.pow_le_pow_right (Nat.succ_pos _) hq
    have hS1 : (encSmall st.2).length + 1 ≤ ((encSmall st.2).length + 1) ^ d_sm := by
      simpa only [pow_one] using hS_p 1 (by omega)
    have hf_b := hS_p d_f (by omega)
    have ht_b := hS_p d_t (by omega)
    have hc_b := hS_p d_c (by omega)
    have hi_b := hS_p d_i (by omega)
    have hev_b := hS_p d_ev (by omega)
    have harg_b := hCa st.2
    have harg_pow :
        ((encEvArg ((st.2.1.1.1, st.2.1.2.1.2),
          (stage3SampleA st.2.1.1.1.G.n st.2.1.2.1.2
            (stage3VertsForPalette k st.2.1.1.1.G st.2.1.1.2.1
              (decodeBaseK k st.2.1.2.1.1 ((st.2.2.1 / st.2.1.2.2 / M_t) / 2 ^ k))
              (decodeBitsK k (min (2 ^ k) ((st.2.2.1 / st.2.1.2.2 / M_t) % 2 ^ k))))
            ((st.2.1.1.2.2.drop (min st.2.1.1.2.2.length
                ((st.2.2.1 % st.2.1.2.2) * (st.2.1.2.1.2 * (2 * st.2.1.1.1.G.n + 10))))).take
              (st.2.1.2.1.2 * (2 * st.2.1.1.1.G.n + 10))),
           stage3TargetMask k (decodeBitsK k (min (2 ^ k) ((st.2.2.1 / st.2.1.2.2 / M_t) % 2 ^ k)))
            (min M_t ((st.2.2.1 / st.2.1.2.2) % M_t))))).length + 1) ^ d_arg ≤
        C_a ^ d_arg * ((encSmall st.2).length + 1) ^ d_sm := by
      calc _ ≤ (C_a * ((encSmall st.2).length + 1) ^ e_ev) ^ d_arg :=
            Nat.pow_le_pow_left harg_b d_arg
        _ = C_a ^ d_arg * ((encSmall st.2).length + 1) ^ (e_ev * d_arg) := by
            rw [Nat.mul_pow, ← pow_mul]
        _ ≤ C_a ^ d_arg * ((encSmall st.2).length + 1) ^ d_sm :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    set W_q := (2 ^ (st.2.1.1.1.G.n - st.2.1.2.1.2) + st.1.length + 1) *
      (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + 1) ^ d_q
    set Sm := ((encSmall st.2).length + 1) ^ d_sm
    set EH := (encForcingTable st.1).length
    have hK_bd : 32 * W_q + C_a ^ d_arg * Sm + 32 * Sm + 32 * EH + 32 ≤
        K * (W_q + Sm + EH + 1) := by
      have h1 : C_a ^ d_arg + 32 ≤ K := by dsimp only [K]; omega
      have h2 : 32 ≤ K := by dsimp only [K]; omega
      calc _ = 32 * W_q + (C_a ^ d_arg + 32) * Sm + 32 * EH + 32 := by ring
        _ ≤ K * W_q + K * Sm + K * EH + K :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.mul_le_mul_right W_q h2) (Nat.mul_le_mul_right Sm h1))
              (Nat.mul_le_mul_right EH h2)) h2
        _ = K * (W_q + Sm + EH + 1) := by ring
    rw [hSt]
    dsimp only [encEvArg, Sm, W_q, EH] at hS1 hf_b ht_b hc_b hi_b hev_b harg_pow hK_bd ⊢
    split_ifs <;> omega


end Papers.arxiv_2607_27159
