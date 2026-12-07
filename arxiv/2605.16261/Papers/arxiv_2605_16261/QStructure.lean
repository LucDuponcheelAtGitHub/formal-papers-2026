module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.MeasureDensity
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log

/-!
# The $\tilde{q}$-Structure Lemma and Complexity Symmetry Shift (`arXiv:2605.16261`, §4.2–§4.4)

This module formalizes the fixed-point construction of the structural proxy `q̃ = (q, l*)` and the
Complexity Symmetry Shift identity:

* **Lemma `lemma:fixed_point`** (`exists_fixed_point_betaVal`): existence of `l* < q` with
  `l* ≤ β(l*) ≤ l* + O(1)`.
* **Lemma `lemma:q_tilde`** (`algBStep`, `algB`, `q_tilde_properties`): effective construction of
  `q̃` with `|q̃| = O(log q)`, `C_V(q | q̃) = O(1)`, and
  `K(q̃, α, β | n) = K(q̃ | n) + O(1)`.
* **Lemma `cor:symmetry`** (`exists_abs_complexity_symmetry_shift`):
  `K(x, q̃, α | q) - K(q̃, α | q) = K(q̃, x | n) - K(q̃ | n) + O(1)`.

## Main definitions

* `Papers.«arxiv-2605.16261».qCand`, `alphaVal`, `betaVal`: structural candidate `(q, l)` and its
  prefix complexity components.
* `Papers.«arxiv-2605.16261».algBStep`, `algB`: primitive recursive (given cutoff `T`) and partial
  recursive (given marker `w`) versions of Algorithm `B`.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable

/-! ### Elementary growth and complexity bounds -/

/-- `2 * m.size ≤ m + 4` for every `m : ℕ`. -/
theorem two_mul_size_le_add_four (m : ℕ) : 2 * m.size ≤ m + 4 := by
  by_cases hm : m ≤ 8
  · interval_cases m <;> decide
  · have hge : 4 ≤ m.size := by
      by_contra hlt; have := Nat.size_le.mp (show m.size ≤ 3 by omega); omega
    have hpow : 2 ^ (m.size - 1) ≤ m :=
      Nat.le_of_not_lt fun hlt ↦ by have := Nat.size_le.mpr hlt; omega
    have hlin : ∀ k : ℕ, 2 * (k + 4) ≤ 2 ^ (k + 3) + 4 := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih =>
        have hpos : 8 ≤ 2 ^ (k + 3) :=
          (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; omega
    have := hlin (m.size - 4)
    rw [show m.size - 4 + 4 = m.size by omega, show m.size - 4 + 3 = m.size - 1 by omega] at this
    omega

/-- `s ^ 3 ≤ 2 ^ (s - 1)` for all `s ≥ 12`. -/
theorem cube_le_two_pow_pred {s : ℕ} (hs : 12 ≤ s) : s ^ 3 ≤ 2 ^ (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction k with
  | zero => decide
  | succ k ih =>
    have hprev := ih (by omega)
    set m := k + 12
    have hm : 12 ≤ m := by omega
    have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by nlinarith [sq_nonneg m]
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
    rw [show k + 1 + 12 = m + 1 by omega, hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 hprev)

/-- Quadratic-logarithmic domination: `A * n.size ^ 2 + B < n / 2` for all sufficiently large
`n`. -/
theorem exists_quad_size_lt (A B : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → A * n.size ^ 2 + B < n / 2 := by
  let s₀ := max 12 (4 * A + 4 * B + 8)
  refine ⟨2 ^ s₀, fun n hn ↦ ?_⟩
  have hge : s₀ ≤ n.size := by
    by_contra hlt
    have hlt' : n < 2 ^ (s₀ - 1) := Nat.size_le.mp (by omega)
    have : 2 ^ (s₀ - 1) < 2 ^ s₀ := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hpow : 2 ^ (n.size - 1) ≤ n :=
    Nat.le_of_not_lt fun hlt ↦ by have := Nat.size_le.mpr hlt; omega
  have hcube : n.size ^ 3 ≤ 2 ^ (n.size - 1) :=
    cube_le_two_pow_pred (le_trans (le_max_left _ _) hge)
  have hlin : 4 * (A * n.size ^ 2 + B) + 4 ≤ n.size ^ 3 := by
    have hs1 : 1 ≤ n.size := by omega
    have hs2 : 1 ≤ n.size ^ 2 := by nlinarith
    have hcoeff : 4 * A + 4 * B + 4 ≤ n.size := by omega
    nlinarith
  omega

/-- If `q < n ^ Nat.log 2 n`, then `q.size ≤ n.size ^ 2`. -/
theorem size_le_sq_of_lt_pow_log {n q : ℕ} (hq : q < n ^ Nat.log 2 n) :
    q.size ≤ n.size ^ 2 := by
  have hn_lt : n < 2 ^ n.size := Nat.lt_size_self n
  have hlog_le : Nat.log 2 n ≤ n.size := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact Nat.log_lt_of_lt_pow hn0 hn_lt |>.le
  have hpow : n ^ Nat.log 2 n ≤ 2 ^ (n.size ^ 2) := by
    calc n ^ Nat.log 2 n
        ≤ (2 ^ n.size) ^ Nat.log 2 n := Nat.pow_le_pow_left hn_lt.le _
      _ = 2 ^ (n.size * Nat.log 2 n) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (n.size * n.size) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hlog_le)
      _ = 2 ^ (n.size ^ 2) := by rw [sq]
  exact Nat.size_le.mpr (lt_of_lt_of_le hq hpow)

/-- Linear upper bound `K(a | b) ≤ 2 * |a| + c`. -/
theorem exists_complexity_condUniversalPrefixBits_le_two_mul_length :
    ∃ c : ℕ, ∀ a b : List Bool,
      (condUniversalPrefixBits b).complexity a ≤ 2 * a.length + c := by
  obtain ⟨c_pref, _, _, _, hpref⟩ := prefix_basic_properties_bits
  obtain ⟨c_id, hc_id⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun (_ : List Bool) (p : List Bool) ↦ Part.some p) (Partrec.some.comp Computable.snd)
  refine ⟨2 * c_id + c_pref + 4, fun a b ↦ ?_⟩
  have h1 : (condBaseV b).complexity a ≤ a.length + c_id := hc_id b a a (Part.mem_some a)
  have h2 := hpref a b
  have h3 := two_mul_size_le_add_four ((condBaseV b).complexity a)
  omega

/-- Subadditivity `K(bitPair a b | z) ≤ K(a | z) + K(b | z) + c`. -/
theorem exists_complexity_condUniversalPrefixBits_bitPair_le :
    ∃ c : ℕ, ∀ a b z : List Bool,
      (condUniversalPrefixBits z).complexity (bitPair a b) ≤
        (condUniversalPrefixBits z).complexity a +
          (condUniversalPrefixBits z).complexity b + c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_condUniversalPrefixBits_pair_sub_le
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefixBits_cond_comp_le
    (g := fun s ↦ bitSnd (bitSnd s))
    (primrec_bitSnd.comp primrec_bitSnd).to_comp
  refine ⟨c₁ + c₂, fun a b z ↦ ?_⟩
  have e1 := abs_le.mp (h₁ a b z)
  have e2 := h₂ b (bitPair3 a (natBits ((condUniversalPrefixBits z).complexity a)) z)
  simp only [bitPair3_eq, bitSnd_bitPair] at e1 e2
  omega

/-! ### Structural proxy `q̃ = (q, l)` and Lemma `lemma:fixed_point` -/

/-- Candidate structural proxy `T_l = ⟨q, l⟩` (`arXiv:2605.16261`, §4.4). -/
def qCand (q l : ℕ) : List Bool :=
  bitPair (natBits q) (natBits l)

/-- `qCand` is primitive recursive in `(q, l)`. -/
theorem primrec₂_qCand : Primrec₂ qCand :=
  Primrec₂.mk <| primrec₂_bitPair.comp (primrec_natBits.comp Primrec.fst)
    (primrec_natBits.comp Primrec.snd)

/-- Length bound for `qCand q l` when `l ≤ q`: `|qCand q l| ≤ 4 * q.size + 5`. -/
theorem length_qCand_le {q l : ℕ} (hl : l ≤ q) : (qCand q l).length ≤ 4 * q.size + 5 := by
  have h1 := length_bitPair_le (natBits q) (natBits l)
  rw [length_natBits, length_natBits] at h1
  have h2 : l.size ≤ q.size := Nat.size_le_size hl
  have h3 := two_mul_size_le_add_four q.size
  dsimp only [qCand]
  omega

/-- First structural complexity component `α(l) = K(T_l | n)` (`arXiv:2605.16261`, §4.4). -/
noncomputable def alphaVal (n q l : ℕ) : ℕ :=
  (condUniversalPrefixBits (natBits n)).complexity (qCand q l)

/-- Second structural complexity component `β(l) = K(⟨T_l, α(l)⟩ | q)` (`arXiv:2605.16261`,
§4.4). -/
noncomputable def betaVal (n q l : ℕ) : ℕ :=
  (condUniversalPrefixBits (natBits q)).complexity (bitPair (qCand q l) (natBits (alphaVal n q l)))

/-- Step Lipschitzness of `alphaVal`: `|α(l + 1) - α(l)| ≤ c`. -/
theorem exists_abs_alphaVal_succ_sub_le :
    ∃ c : ℕ, ∀ n q l : ℕ, |(alphaVal n q (l + 1) : ℤ) - alphaVal n q l| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitFst s) (natBits (bitsToNat (bitSnd s) + 1)))
    (primrec₂_bitPair.comp (primrec_bitFst.comp Primrec.snd)
      (primrec_natBits.comp (Primrec.succ.comp (primrec_bitsToNat.comp
        (primrec_bitSnd.comp Primrec.snd))))).to_comp.to₂
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitFst s) (natBits (bitsToNat (bitSnd s) - 1)))
    (primrec₂_bitPair.comp (primrec_bitFst.comp Primrec.snd)
      (primrec_natBits.comp (Primrec.nat_sub.comp (primrec_bitsToNat.comp
        (primrec_bitSnd.comp Primrec.snd)) (Primrec.const 1)))).to_comp.to₂
  refine ⟨max c₁ c₂, fun n q l ↦ ?_⟩
  have e1 : alphaVal n q (l + 1) ≤ alphaVal n q l + c₁ := by
    simpa [alphaVal, qCand] using h₁ (natBits n) (qCand q l)
  have e2 : alphaVal n q l ≤ alphaVal n q (l + 1) + c₂ := by
    simpa [alphaVal, qCand] using h₂ (natBits n) (qCand q (l + 1))
  rw [abs_le]
  constructor <;> omega

/-- Step Lipschitzness of `betaVal`: `|β(l + 1) - β(l)| ≤ c` (`arXiv:2605.16261`, §4.4). -/
theorem exists_abs_betaVal_succ_sub_le :
    ∃ c : ℕ, ∀ n q l : ℕ, |(betaVal n q (l + 1) : ℤ) - betaVal n q l| ≤ c := by
  obtain ⟨c_α, hc_α⟩ := exists_abs_alphaVal_succ_sub_le
  have hshift : ∀ δ : ℕ, ∃ C : ℕ,
      (∀ n q l k : ℕ, (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q (l + 1)) (natBits (k + δ))) ≤
        (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q l) (natBits k)) + C) ∧
      (∀ n q l k : ℕ, (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q (l + 1)) (natBits (k - δ))) ≤
        (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q l) (natBits k)) + C) ∧
      (∀ n q l k : ℕ, (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q l) (natBits (k + δ))) ≤
        (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q (l + 1)) (natBits k)) + C) ∧
      (∀ n q l k : ℕ, (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q l) (natBits (k - δ))) ≤
        (condUniversalPrefixBits (natBits q)).complexity
          (bitPair (qCand q (l + 1)) (natBits k)) + C) := by
    intro δ
    let stepL (inc : Bool) (s : List Bool) : List Bool :=
      let ql := bitFst s
      let l' := if inc then bitsToNat (bitSnd ql) + 1 else bitsToNat (bitSnd ql) - 1
      bitPair (bitFst ql) (natBits l')
    have hstepL (inc : Bool) : Primrec (stepL inc) := by
      have hql : Primrec fun s : List Bool ↦ bitFst s := primrec_bitFst
      have hl : Primrec fun s : List Bool ↦ bitsToNat (bitSnd (bitFst s)) :=
        primrec_bitsToNat.comp (primrec_bitSnd.comp hql)
      have hl' : Primrec fun s : List Bool ↦
          if inc then bitsToNat (bitSnd (bitFst s)) + 1 else bitsToNat (bitSnd (bitFst s)) - 1 := by
        cases inc
        · exact Primrec.nat_sub.comp hl (Primrec.const 1)
        · exact Primrec.succ.comp hl
      exact primrec₂_bitPair.comp (primrec_bitFst.comp hql) (primrec_natBits.comp hl')
    have hmk (incL incK : Bool) : ∃ C : ℕ, ∀ q s : List Bool,
        (condUniversalPrefixBits q).complexity
          (bitPair (stepL incL s)
            (natBits (if incK then bitsToNat (bitSnd s) + δ else bitsToNat (bitSnd s) - δ))) ≤
          (condUniversalPrefixBits q).complexity s + C := by
      have hk : Primrec fun s : List Bool ↦ bitsToNat (bitSnd s) :=
        primrec_bitsToNat.comp primrec_bitSnd
      have hk' : Primrec fun s : List Bool ↦
          if incK then bitsToNat (bitSnd s) + δ else bitsToNat (bitSnd s) - δ := by
        cases incK
        · exact Primrec.nat_sub.comp hk (Primrec.const δ)
        · exact Primrec.nat_add.comp hk (Primrec.const δ)
      exact exists_complexity_condUniversalPrefixBits_comp_le
        (φ := fun _ s ↦ bitPair (stepL incL s)
          (natBits (if incK then bitsToNat (bitSnd s) + δ else bitsToNat (bitSnd s) - δ)))
        ((primrec₂_bitPair.comp (hstepL incL) (primrec_natBits.comp hk')).comp
          Primrec.snd).to_comp.to₂
    obtain ⟨C1, hC1⟩ := hmk true true
    obtain ⟨C2, hC2⟩ := hmk true false
    obtain ⟨C3, hC3⟩ := hmk false true
    obtain ⟨C4, hC4⟩ := hmk false false
    refine ⟨max (max C1 C2) (max C3 C4), ?_, ?_, ?_, ?_⟩
    · intro _ q l k
      have := hC1 (natBits q) (bitPair (qCand q l) (natBits k))
      simp only [stepL, qCand, bitFst_bitPair, bitSnd_bitPair, bitsToNat_natBits,
        ↓reduceIte] at this
      dsimp only [qCand]; omega
    · intro _ q l k
      have := hC2 (natBits q) (bitPair (qCand q l) (natBits k))
      simp only [stepL, qCand, bitFst_bitPair, bitSnd_bitPair, bitsToNat_natBits, ↓reduceIte,
        Bool.false_eq_true] at this
      dsimp only [qCand]; omega
    · intro _ q l k
      have := hC3 (natBits q) (bitPair (qCand q (l + 1)) (natBits k))
      simp only [stepL, qCand, bitFst_bitPair, bitSnd_bitPair, bitsToNat_natBits, ↓reduceIte,
        Bool.false_eq_true, Nat.add_sub_cancel] at this
      dsimp only [qCand]; omega
    · intro _ q l k
      have := hC4 (natBits q) (bitPair (qCand q (l + 1)) (natBits k))
      simp only [stepL, qCand, bitFst_bitPair, bitSnd_bitPair, bitsToNat_natBits, ↓reduceIte,
        Bool.false_eq_true, Nat.add_sub_cancel] at this
      dsimp only [qCand]; omega
  choose Csh hCsh using hshift
  let Cmax := (Finset.range (c_α + 1)).sup Csh
  refine ⟨Cmax, fun n q l ↦ ?_⟩
  have hdiff := abs_le.mp (hc_α n q l)
  set a0 := alphaVal n q l
  set a1 := alphaVal n q (l + 1)
  rw [abs_le]
  rcases le_total a0 a1 with hle | hle
  · set δ := a1 - a0
    have hδ : δ ≤ c_α := by omega
    have hC : Csh δ ≤ Cmax := Finset.le_sup (f := Csh) (Finset.mem_range.mpr (by omega))
    have e1 := (hCsh δ).1 n q l a0
    have e2 := (hCsh δ).2.2.2 n q l a1
    rw [show a0 + δ = a1 by omega] at e1
    rw [show a1 - δ = a0 by omega] at e2
    dsimp only [betaVal, a0, a1] at *
    constructor <;> omega
  · set δ := a0 - a1
    have hδ : δ ≤ c_α := by omega
    have hC : Csh δ ≤ Cmax := Finset.le_sup (f := Csh) (Finset.mem_range.mpr (by omega))
    have e1 := (hCsh δ).2.1 n q l a0
    have e2 := (hCsh δ).2.2.1 n q l a1
    rw [show a0 - δ = a1 by omega] at e1
    rw [show a1 + δ = a0 by omega] at e2
    dsimp only [betaVal, a0, a1] at *
    constructor <;> omega

/-- Boundary upper bound: `β(q) < q` for all sufficiently large `q` (uniformly in `n`). -/
theorem exists_betaVal_self_lt : ∃ q₀ : ℕ, ∀ n q : ℕ, q₀ ≤ q → betaVal n q q < q := by
  obtain ⟨c_lin, hc_lin⟩ := exists_complexity_condUniversalPrefixBits_le_two_mul_length
  obtain ⟨c_comp, hc_comp⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun qb ab ↦ bitPair (bitPair qb qb) ab)
    (primrec₂_bitPair.comp (primrec₂_bitPair.comp Primrec.fst Primrec.fst) Primrec.snd).to_comp.to₂
  -- `betaVal n q q ≤ K(natBits (alphaVal n q q) | natBits q) + c_comp`
  -- `≤ 2 * (alphaVal n q q).size + c_lin + c_comp`:
  have hbound : ∀ n q, betaVal n q q ≤ 2 * (8 * q.size + 10 + c_lin).size + c_lin + c_comp := by
    intro n q
    have h1 : betaVal n q q ≤
        (condUniversalPrefixBits (natBits q)).complexity (natBits (alphaVal n q q)) + c_comp := by
      simpa [betaVal, qCand] using hc_comp (natBits q) (natBits (alphaVal n q q))
    have h2 : (condUniversalPrefixBits (natBits q)).complexity (natBits (alphaVal n q q)) ≤
        2 * (alphaVal n q q).size + c_lin := by
      simpa [length_natBits] using hc_lin (natBits (alphaVal n q q)) (natBits q)
    have h3 : alphaVal n q q ≤ 2 * (qCand q q).length + c_lin := hc_lin (qCand q q) (natBits n)
    have h4 := length_qCand_le (l := q) le_rfl
    have h5 : (alphaVal n q q).size ≤ (8 * q.size + 10 + c_lin).size :=
      Nat.size_le_size (by omega)
    omega
  -- `2 * (8 * q.size + 10 + c_lin).size ≤ 8 * q.size + 10 + c_lin + 4` and `8 * q.size + C < q`
  -- for large `q`:
  let C := 2 * c_lin + c_comp + 18
  obtain ⟨q₀, hq₀⟩ := exists_quad_size_lt 8 C
  refine ⟨q₀, fun n q hq ↦ ?_⟩
  have h1 := hbound n q
  have h2 := two_mul_size_le_add_four (8 * q.size + 10 + c_lin)
  have h3 := hq₀ q hq
  have hsq : q.size ≤ q.size ^ 2 := by nlinarith
  dsimp only [C] at h3
  omega

/-- **Lemma `lemma:fixed_point`** (`arXiv:2605.16261`, §4.4):
there exist constants `c_fp, q₀ : ℕ` such that for every `n` and every `q ≥ q₀`, the largest
`l* ≤ q` satisfying `l* ≤ β(l*)` satisfies `l* < q` and `l* ≤ β(l*) ≤ l* + c_fp`. -/
theorem exists_fixed_point_betaVal :
    ∃ c_fp q₀ : ℕ, ∀ n q : ℕ, q₀ ≤ q →
      let lStar := (((List.range (q + 1)).filter fun l ↦
        decide (l ≤ betaVal n q l)).reverse.head?).getD 0
      lStar < q ∧ lStar ≤ betaVal n q lStar ∧ betaVal n q lStar ≤ lStar + c_fp := by
  obtain ⟨c_β, hc_β⟩ := exists_abs_betaVal_succ_sub_le
  obtain ⟨q₀, hq₀⟩ := exists_betaVal_self_lt
  refine ⟨c_β, q₀, fun n q hq ↦ ?_⟩
  intro lStar
  set L := (List.range (q + 1)).filter fun l ↦ decide (l ≤ betaVal n q l)
  have h0_mem : 0 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp⟩
  have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
  have hlast_mem : lStar ∈ L := by
    have hrev_ne : L.reverse ≠ [] := by simpa using hL_ne
    cases hrev : L.reverse with
    | nil => exact absurd hrev hrev_ne
    | cons a tl =>
      have ha : a ∈ L.reverse := by rw [hrev]; exact List.mem_cons_self
      have heq : lStar = a := by simp [lStar, L, hrev]
      rw [heq]
      exact List.mem_reverse.mp ha
  have hlast_max : ∀ m ∈ L, m ≤ lStar := by
    -- `L` is strictly sorted (filter of `List.range (q + 1)`), so its last element is the maximum:
    have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hrev_sorted : L.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hsorted
    cases hrev : L.reverse with
    | nil =>
      intro m hm
      have : L = [] := List.reverse_eq_nil_iff.mp hrev
      rw [this] at hm; cases hm
    | cons a tl =>
      have heq : lStar = a := by simp [lStar, L, hrev]
      rw [heq]
      rw [hrev, List.pairwise_cons] at hrev_sorted
      intro m hm
      have hm' : m ∈ a :: tl := hrev ▸ List.mem_reverse.mpr hm
      rcases List.mem_cons.mp hm' with rfl | htl
      · exact le_rfl
      · exact le_of_lt (hrev_sorted.1 m htl)
  have hlStar_le_q : lStar ≤ q := by
    have := List.mem_range.mp (List.mem_filter.mp hlast_mem).1; omega
  have hlStar_le_β : lStar ≤ betaVal n q lStar :=
    of_decide_eq_true (List.mem_filter.mp hlast_mem).2
  have hlStar_lt_q : lStar < q := by
    have hlt := hq₀ n q hq
    by_contra hge
    have heq : lStar = q := by omega
    rw [heq] at hlStar_le_β
    omega
  have hsucc_not : lStar + 1 ∉ L := fun hm ↦ by have := hlast_max (lStar + 1) hm; omega
  have hsucc_lt : betaVal n q (lStar + 1) < lStar + 1 := by
    by_contra hge
    exact hsucc_not (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (by omega)⟩)
  have hlip := abs_le.mp (hc_β n q lStar)
  exact ⟨hlStar_lt_q, hlStar_le_β, by omega⟩

/-! ### Effective Algorithm `B` (`algBStep`, `algB`) and Lemma `lemma:q_tilde` -/

/-- Primitive recursive approximation to `α(l)` at cutoff `T`. -/
def approxAlpha (T n q l : ℕ) : ℕ :=
  approxK T (natBits n) (qCand q l)

/-- Primitive recursive approximation to `β(l)` at cutoff `T`. -/
def approxBeta (T n q l : ℕ) : ℕ :=
  approxK T (natBits q) (bitPair (qCand q l) (natBits (approxAlpha T n q l)))

/-- Primitive recursive fixed-point index search for Algorithm `B` at cutoff `T`. -/
def algBIdxStep (n T q : ℕ) : ℕ :=
  (((List.range (q + 1)).filter fun l ↦ decide (l ≤ approxBeta T n q l)).reverse.head?).getD 0

/-- Total primitive recursive version of Algorithm `B` given `(n, T, q)` (`arXiv:2605.16261`,
Lemma `lemma:q_tilde`). -/
def algBStep (n T q : ℕ) : List Bool :=
  qCand q (algBIdxStep n T q)

/-- `approxAlpha` is primitive recursive. -/
theorem primrec_approxAlpha :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × ℕ ↦
      approxAlpha arg.1.1.1 arg.1.1.2 arg.1.2 arg.2 :=
  primrec_approxK.comp <| Primrec.pair
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_natBits.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    (primrec₂_qCand.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- `approxBeta` is primitive recursive. -/
theorem primrec_approxBeta :
    Primrec fun arg : ((ℕ × ℕ) × ℕ) × ℕ ↦
      approxBeta arg.1.1.1 arg.1.1.2 arg.1.2 arg.2 :=
  primrec_approxK.comp <| Primrec.pair
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_natBits.comp (Primrec.snd.comp Primrec.fst)))
    (primrec₂_bitPair.comp
      (primrec₂_qCand.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_natBits.comp primrec_approxAlpha))

/-- `algBIdxStep` is primitive recursive in `((n, T), q)`. -/
theorem primrec_algBIdxStep :
    Primrec fun arg : (ℕ × ℕ) × ℕ ↦ algBIdxStep arg.1.1 arg.1.2 arg.2 := by
  have hcond : PrimrecPred fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦
      z.2 ≤ approxBeta z.1.1.2 z.1.1.1 z.1.2 z.2 :=
    Primrec.nat_le.comp Primrec.snd <|
      primrec_approxBeta.comp <| Primrec.pair
        (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd
  have hflt : Primrec fun arg : (ℕ × ℕ) × ℕ ↦
      (List.range (arg.2 + 1)).flatMap fun l ↦
        if l ≤ approxBeta arg.1.2 arg.1.1 arg.2 l then [l] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  exact (Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp hflt))
    (Primrec.const 0)).of_eq fun arg ↦ by
      dsimp only [algBIdxStep]
      congr 3
      induction List.range (arg.2 + 1) with
      | nil => simp
      | cons a tl ih => by_cases h : a ≤ approxBeta arg.1.2 arg.1.1 arg.2 a <;> simp [h, ih]

/-- `algBStep` is primitive recursive in `((n, T), q)`. -/
theorem primrec_algBStep :
    Primrec fun arg : (ℕ × ℕ) × ℕ ↦ algBStep arg.1.1 arg.1.2 arg.2 :=
  primrec₂_qCand.comp Primrec.snd primrec_algBIdxStep

/-- Partial recursive Algorithm `B` taking `(n, w, q)` (`arXiv:2605.16261`, Lemma
`lemma:q_tilde`): locates the birth step `T` of `w` in `baseVTable` and outputs
`algBStep n T q`. -/
def algB (n : ℕ) (w : List Bool) (q : ℕ) : Part (List Bool) :=
  (Nat.rfind fun i ↦
    Part.some (decide (baseVTableNew i = some (bitFst w, bitsToNat (bitSnd w))))).map
    fun T ↦ algBStep n T q

/-- `algB` is partial recursive. -/
theorem partrec_algB :
    Partrec fun arg : (ℕ × List Bool) × ℕ ↦ algB arg.1.1 arg.1.2 arg.2 := by
  have hfind : Partrec fun arg : (ℕ × List Bool) × ℕ ↦
      Nat.rfind fun i ↦ Part.some (decide (baseVTableNew i =
        some (bitFst arg.1.2, bitsToNat (bitSnd arg.1.2)))) := by
    refine Partrec.rfind ?_
    have hpair : Primrec fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦
        (bitFst z.1.1.2, bitsToNat (bitSnd z.1.1.2)) :=
      Primrec.pair (primrec_bitFst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (primrec_bitsToNat.comp
          (primrec_bitSnd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    exact (primrec_decide_of_pred (Primrec.eq.comp (primrec_baseVTableNew.comp Primrec.snd)
      (Primrec.option_some.comp hpair))).to_comp
  have hpost : Primrec fun arg : ((ℕ × List Bool) × ℕ) × ℕ ↦
      algBStep arg.1.1.1 arg.2 arg.1.2 :=
    primrec_algBStep.comp <| Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  exact Partrec.map hfind hpost.to_comp.to₂

/-- On the true marker `wPair n`, `algB n (wPair n) q` halts and produces
`algBStep n (lastPairStep n) q`. -/
theorem algB_wPair_mem (n q : ℕ) :
    algBStep n (lastPairStep n) q ∈ algB n (wPair n) q := by
  simp only [algB, Part.mem_map_iff]
  refine ⟨lastPairStep n, ?_, rfl⟩
  have hxk : (bitFst (wPair n), bitsToNat (bitSnd (wPair n))) = lastPair n := by
    simp [wPair_eq]
  rw [hxk]
  refine (Nat.mem_rfind (p := fun i ↦ Part.some (decide (baseVTableNew i = some (lastPair n))))
    (n := lastPairStep n)).mpr ?_
  refine ⟨by simp [(baseVTableNew_lastPairStep n).1], fun {j} hj ↦ ?_⟩
  rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
  intro hjeq
  have := eq_lastPairStep_of_baseVTableNew_eq hjeq
  omega

/-- **Lemma `lemma:q_tilde` (The $\tilde{q}$-Structure Lemma)** (`arXiv:2605.16261`, §4.2 & §4.4):
for all sufficiently large `n`, every `T ≥ lastPairStep n`, and every `n ≤ q < n ^ Nat.log 2 n`,
the string `q̃ := algBStep n T q` satisfies:
1. Small length: `|q̃| ≤ 4 * q.size + 5`.
2. Encodes `q`: `bitsToNat (bitFst q̃) = q` and `C_V(q | q̃) ≤ c_B`.
3. Complexity decomposition: `|K(⟨q̃, α, β⟩ | n) - α| ≤ c_B`, where `α = K(q̃ | n)` and
   `β = K(⟨q̃, α⟩ | q)`.
4. Exact computability of `α` and `β` via `approxK T`. -/
theorem q_tilde_properties :
    ∃ n_B c_B : ℕ, ∀ n T q : ℕ,
      n_B ≤ n → lastPairStep n ≤ T → n ≤ q → q < n ^ Nat.log 2 n →
      let qTilde := algBStep n T q
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      let β := (condUniversalPrefixBits (natBits q)).complexity (bitPair qTilde (natBits α))
      qTilde.length ≤ 4 * q.size + 5 ∧
      bitsToNat (bitFst qTilde) = q ∧
      (condBaseV qTilde).complexity (natBits q) ≤ c_B ∧
      |((condUniversalPrefixBits (natBits n)).complexity
          (bitPair3 qTilde (natBits α) (natBits β)) : ℤ) - α| ≤ c_B ∧
      approxK T (natBits n) qTilde = α ∧
      approxK T (natBits q) (bitPair qTilde (natBits α)) = β := by
  obtain ⟨c_fp, q₀, hfp⟩ := exists_fixed_point_betaVal
  obtain ⟨c_lin, hc_lin⟩ := exists_complexity_condUniversalPrefixBits_le_two_mul_length
  obtain ⟨c_ss, hc_ss⟩ := exists_abs_complexity_condUniversalPrefixBits_self_sufficiency
  obtain ⟨c_enc, hc_enc⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun y _ ↦ Part.some (bitFst y))
    (Partrec.some.comp (primrec_bitFst.comp Primrec.fst).to_comp)
  -- Recover `bitPair3 qTilde (natBits α) (natBits (l + δ))` from `bitPair qTilde (natBits α)` for
  -- each `δ ≤ c_fp`:
  have hrec_β : ∀ δ : ℕ, ∃ C : ℕ, ∀ nb qT ab : List Bool,
      (condUniversalPrefixBits nb).complexity
        (bitPair3 qT ab (natBits (bitsToNat (bitSnd qT) + δ))) ≤
        (condUniversalPrefixBits nb).complexity (bitPair qT ab) + C := by
    intro δ
    obtain ⟨C, hC⟩ := exists_complexity_condUniversalPrefixBits_comp_le
      (φ := fun _ s ↦ bitPair (bitFst s)
        (bitPair (bitSnd s) (natBits (bitsToNat (bitSnd (bitFst s)) + δ))))
      ((primrec₂_bitPair.comp (primrec_bitFst.comp Primrec.snd)
        (primrec₂_bitPair.comp (primrec_bitSnd.comp Primrec.snd)
          (primrec_natBits.comp (Primrec.nat_add.comp
            (primrec_bitsToNat.comp (primrec_bitSnd.comp (primrec_bitFst.comp Primrec.snd)))
            (Primrec.const δ))))).to_comp.to₂)
    exact ⟨C, fun nb qT ab ↦ by simpa [bitPair3_eq] using hC nb (bitPair qT ab)⟩
  choose Cβ hCβ using hrec_β
  let Cβmax := (Finset.range (c_fp + 1)).sup Cβ
  obtain ⟨c_drop3, hc_drop3⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitFst s) (bitFst (bitSnd s)))
    ((primrec₂_bitPair.comp (primrec_bitFst.comp Primrec.snd)
      (primrec_bitFst.comp (primrec_bitSnd.comp Primrec.snd))).to_comp.to₂)
  -- Choose `n_B` large enough for `approxKCutoff`, `q₀`, and all length bounds `< n / 2`:
  obtain ⟨N₁, hN₁⟩ := exists_quad_size_lt 16 (2 * c_lin + 40)
  let n_B := max (max approxKCutoff q₀) N₁
  refine ⟨n_B, max c_enc (c_ss + max Cβmax c_drop3), fun n T q hn hT hnq hqlt ↦ ?_⟩
  intro qTilde α β
  have hn_ak : approxKCutoff ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hq_ge : q₀ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hn.trans hnq)
  have hqsz : q.size ≤ n.size ^ 2 := size_le_sq_of_lt_pow_log hqlt
  have hquad : 16 * n.size ^ 2 + (2 * c_lin + 40) < n / 2 :=
    hN₁ n (le_trans (le_max_right _ _) hn)
  -- For every `l ≤ q`, `approxAlpha` and `approxBeta` match `alphaVal` and `betaVal`:
  have hα_eq : ∀ l ≤ q, approxAlpha T n q l = alphaVal n q l := by
    intro l hl
    have hlen1 := length_qCand_le hl
    have hlen2 : (natBits n).length = n.size := length_natBits n
    have hsq : n.size ≤ n.size ^ 2 := by nlinarith
    exact approxK_eq_of_ge_lastPairStep hn_ak hT (by omega)
  have hβ_eq : ∀ l ≤ q, approxBeta T n q l = betaVal n q l := by
    intro l hl
    rw [approxBeta, hα_eq l hl]
    have hlen_qc := length_qCand_le hl
    have hα_le : alphaVal n q l ≤ 2 * (qCand q l).length + c_lin := hc_lin (qCand q l) (natBits n)
    have hα_sz : (alphaVal n q l).size ≤ 4 * q.size + 10 + c_lin := by
      have := two_mul_size_le_add_four (alphaVal n q l); omega
    have hpair := length_bitPair_le (qCand q l) (natBits (alphaVal n q l))
    rw [length_natBits] at hpair
    have hsz_qc : 2 * (qCand q l).length.size ≤ (qCand q l).length + 4 :=
      two_mul_size_le_add_four _
    have hqlen : (natBits q).length = q.size := length_natBits q
    exact approxK_eq_of_ge_lastPairStep hn_ak hT (by omega)
  -- Thus `algBIdxStep n T q` equals the true fixed point `l*` from `exists_fixed_point_betaVal`:
  set lStar := (((List.range (q + 1)).filter fun l ↦
    decide (l ≤ betaVal n q l)).reverse.head?).getD 0
  have hidx_eq : algBIdxStep n T q = lStar := by
    dsimp only [algBIdxStep, lStar]
    congr 3
    refine List.filter_congr fun l hl ↦ ?_
    have hlq : l ≤ q := Nat.lt_succ_iff.mp (List.mem_range.mp hl)
    rw [hβ_eq l hlq]
  have hfp_spec : lStar < q ∧ lStar ≤ betaVal n q lStar ∧ betaVal n q lStar ≤ lStar + c_fp :=
    hfp n q hq_ge
  obtain ⟨hl_lt, hl_le_β, hβ_le⟩ := hfp_spec
  have hqT_eq : qTilde = qCand q lStar := by simp [qTilde, algBStep, hidx_eq]
  have hα_is : α = alphaVal n q lStar := by simp [α, alphaVal, hqT_eq]
  have hβ_is : β = betaVal n q lStar := by simp [β, betaVal, hqT_eq, hα_is]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqT_eq]; exact length_qCand_le hl_lt.le
  · simp [hqT_eq, qCand]
  · have h1 := hc_enc qTilde [] (bitFst qTilde) (Part.mem_some _)
    have hbf : bitFst qTilde = natBits q := by simp [hqT_eq, qCand]
    rw [hbf, List.length_nil, zero_add] at h1
    exact h1.trans (le_max_left _ _)
  · set δ := β - lStar
    have hδ_le : δ ≤ c_fp := by dsimp only [δ]; rw [hβ_is]; omega
    have hδ_eq : bitsToNat (bitSnd qTilde) + δ = β := by
      simp only [hqT_eq, qCand, bitSnd_bitPair, bitsToNat_natBits]
      dsimp only [δ]; rw [hβ_is]; omega
    have hCδ : Cβ δ ≤ Cβmax := Finset.le_sup (f := Cβ) (Finset.mem_range.mpr (by omega))
    have hup : (condUniversalPrefixBits (natBits n)).complexity
        (bitPair3 qTilde (natBits α) (natBits β)) ≤
        (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde (natBits α)) + Cβmax := by
      have := hCβ δ (natBits n) qTilde (natBits α)
      rw [hδ_eq] at this
      omega
    have hdn : (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde (natBits α)) ≤
        (condUniversalPrefixBits (natBits n)).complexity
          (bitPair3 qTilde (natBits α) (natBits β)) + c_drop3 := by
      simpa [bitPair3_eq] using hc_drop3 (natBits n) (bitPair3 qTilde (natBits α) (natBits β))
    have hss := abs_le.mp (hc_ss qTilde (natBits n))
    dsimp only [α, β] at *
    rw [abs_le]
    constructor <;> omega
  · rw [hqT_eq, hα_is]; exact hα_eq lStar hl_lt.le
  · rw [hqT_eq, hα_is, hβ_is, ← hα_eq lStar hl_lt.le]; exact hβ_eq lStar hl_lt.le

/-! ### Lemma `cor:symmetry`: Complexity Symmetry Shift -/

/-- **Lemma `cor:symmetry` (Complexity Symmetry Shift)** (`arXiv:2605.16261`, §4.2):
for any decomposition constant `c_dec`, there exists `c_sym` such that whenever `tower i ≤ q <
tower (i + 1)`, `n = tower i`, `bitsToNat (bitFst q̃) = q`, and
`|K(⟨q̃, α, β⟩ | n) - α| ≤ c_dec` (with `α = K(q̃ | n)`, `β = K(⟨q̃, α⟩ | q)`),
every string `x` satisfies:
`|(K(⟨x, q̃, α⟩ | q) - β) - (K(⟨q̃, x⟩ | n) - α)| ≤ c_sym`. -/
theorem exists_abs_complexity_symmetry_shift (c_dec : ℕ) :
    ∃ c_sym : ℕ, ∀ (i q : ℕ) (qTilde x : List Bool),
      tower i ≤ q → q < tower (i + 1) → bitsToNat (bitFst qTilde) = q →
      let n := tower i
      let α := (condUniversalPrefixBits (natBits n)).complexity qTilde
      let β := (condUniversalPrefixBits (natBits q)).complexity (bitPair qTilde (natBits α))
      |((condUniversalPrefixBits (natBits n)).complexity
          (bitPair3 qTilde (natBits α) (natBits β)) : ℤ) - α| ≤ c_dec →
      |((((condUniversalPrefixBits (natBits q)).complexity
            (bitPair3 x qTilde (natBits α)) : ℤ) - β) -
          (((condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x) : ℤ) - α))| ≤
        c_sym := by
  obtain ⟨c_ch, hc_ch⟩ := exists_abs_complexity_condUniversalPrefixBits_pair_sub_le
  -- Computable condition and target permutations:
  obtain ⟨c_swap, hc_swap⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitSnd s) (bitFst s))
    (primrec₂_bitPair.comp (primrec_bitSnd.comp Primrec.snd)
      (primrec_bitFst.comp Primrec.snd)).to_comp.to₂
  obtain ⟨c_rot, hc_rot⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitPair (bitFst (bitSnd s)) (bitSnd (bitSnd s))) (bitFst s))
    (primrec₂_bitPair.comp
      (primrec₂_bitPair.comp (primrec_bitFst.comp (primrec_bitSnd.comp Primrec.snd))
        (primrec_bitSnd.comp (primrec_bitSnd.comp Primrec.snd)))
      (primrec_bitFst.comp Primrec.snd)).to_comp.to₂
  obtain ⟨c_unrot, hc_unrot⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitSnd s) (bitPair (bitFst (bitFst s)) (bitSnd (bitFst s))))
    (primrec₂_bitPair.comp (primrec_bitSnd.comp Primrec.snd)
      (primrec₂_bitPair.comp (primrec_bitFst.comp (primrec_bitFst.comp Primrec.snd))
        (primrec_bitSnd.comp (primrec_bitFst.comp Primrec.snd)))).to_comp.to₂
  -- Part 1 (`LHS ≤ RHS + O(1)`): compute `(qTilde, α, natBits n)` from `(Y, β, natBits q)` where
  -- `Y = bitPair qTilde (natBits α)` and `n = towerFloor q`:
  obtain ⟨c_p1, hc_p1⟩ := exists_complexity_condUniversalPrefixBits_cond_comp_le
    (g := fun s ↦
      let Y := bitFst s
      let qb := bitSnd (bitSnd s)
      bitPair (bitFst Y) (bitPair (bitSnd Y) (natBits (towerFloor (bitsToNat qb)))))
    (primrec₂_bitPair.comp (primrec_bitFst.comp primrec_bitFst)
      (primrec₂_bitPair.comp (primrec_bitSnd.comp primrec_bitFst)
        (primrec_natBits.comp (primrec_towerFloor.comp
          (primrec_bitsToNat.comp (primrec_bitSnd.comp primrec_bitSnd)))))).to_comp
  -- Part 2 (`RHS ≤ LHS + O(1)`):
  -- Step A: `(qTilde, x)` from `(T, x)` where `T = bitPair3 qTilde (natBits α) (natBits β)`:
  obtain ⟨c_Tx, hc_Tx⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ s ↦ bitPair (bitFst (bitFst s)) (bitSnd s))
    (primrec₂_bitPair.comp (primrec_bitFst.comp (primrec_bitFst.comp Primrec.snd))
      (primrec_bitSnd.comp Primrec.snd)).to_comp.to₂
  -- Step B: compute `(Y, β, natBits q)` from `T = bitPair3 qTilde (natBits α) (natBits β)`:
  obtain ⟨c_TtoLHS, hc_TtoLHS⟩ := exists_complexity_condUniversalPrefixBits_cond_comp_le
    (g := fun T ↦
      let qT := bitFst T
      let αb := bitFst (bitSnd T)
      let βb := bitSnd (bitSnd T)
      bitPair (bitPair qT αb) (bitPair βb (natBits (bitsToNat (bitFst qT)))))
    (primrec₂_bitPair.comp
      (primrec₂_bitPair.comp primrec_bitFst (primrec_bitFst.comp primrec_bitSnd))
      (primrec₂_bitPair.comp (primrec_bitSnd.comp primrec_bitSnd)
        (primrec_natBits.comp
          (primrec_bitsToNat.comp (primrec_bitFst.comp primrec_bitFst))))).to_comp
  -- Step C: `K(x | T, K(T | n), n) ≤ K(x | T) + c_dropT` via `g = bitFst`:
  obtain ⟨c_dropT, hc_dropT⟩ := exists_complexity_condUniversalPrefixBits_cond_comp_le
    (g := fun s ↦ bitFst s) primrec_bitFst.to_comp
  refine ⟨2 * c_ch + c_rot + c_unrot + c_p1 + c_Tx + c_TtoLHS + c_dropT + c_dec,
    fun i q qTilde x hlo hhi hqenc ↦ ?_⟩
  intro n α β hdec
  set Y := bitPair qTilde (natBits α)
  set T := bitPair3 qTilde (natBits α) (natBits β)
  have htf : towerFloor q = n := towerFloor_eq_of_mem hlo hhi
  have hrot1 : (condUniversalPrefixBits (natBits q)).complexity (bitPair Y x) ≤
      (condUniversalPrefixBits (natBits q)).complexity (bitPair3 x qTilde (natBits α)) + c_rot := by
    simpa [Y, bitPair3_eq] using hc_rot (natBits q) (bitPair3 x qTilde (natBits α))
  have hrot2 : (condUniversalPrefixBits (natBits q)).complexity (bitPair3 x qTilde (natBits α)) ≤
      (condUniversalPrefixBits (natBits q)).complexity (bitPair Y x) + c_unrot := by
    simpa [Y, bitPair3_eq] using hc_unrot (natBits q) (bitPair Y x)
  have hch_LHS := abs_le.mp (hc_ch Y x (natBits q))
  have hch_RHS := abs_le.mp (hc_ch qTilde x (natBits n))
  have hch_T := abs_le.mp (hc_ch T x (natBits n))
  have hp1 : (condUniversalPrefixBits (bitPair3 Y (natBits β) (natBits q))).complexity x ≤
      (condUniversalPrefixBits (bitPair3 qTilde (natBits α) (natBits n))).complexity x + c_p1 := by
    simpa [Y, bitPair3_eq, htf] using hc_p1 x (bitPair3 Y (natBits β) (natBits q))
  have hTx : (condUniversalPrefixBits (natBits n)).complexity (bitPair qTilde x) ≤
      (condUniversalPrefixBits (natBits n)).complexity (bitPair T x) + c_Tx := by
    simpa [T, bitPair3_eq] using hc_Tx (natBits n) (bitPair T x)
  have hT_LHS : (condUniversalPrefixBits T).complexity x ≤
      (condUniversalPrefixBits (bitPair3 Y (natBits β) (natBits q))).complexity x + c_TtoLHS := by
    simpa [T, Y, bitPair3_eq, hqenc] using hc_TtoLHS x T
  have hT_drop : (condUniversalPrefixBits
      (bitPair3 T (natBits ((condUniversalPrefixBits (natBits n)).complexity T))
        (natBits n))).complexity x ≤
      (condUniversalPrefixBits T).complexity x + c_dropT := by
    simpa [bitPair3_eq] using hc_dropT x
      (bitPair3 T (natBits ((condUniversalPrefixBits (natBits n)).complexity T)) (natBits n))
  have hdec' := abs_le.mp hdec
  dsimp only [n, α, β, Y, T] at *
  rw [abs_le]
  constructor <;> omega

end Papers.arxiv_2605_16261
