module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.CircuitBasics
public import Papers.arxiv_2605_23805.Defs
public import Papers.arxiv_2605_23805.UniformCircuits
import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Class Closure Properties under `ℓ-ODE₁` and `ℓ-nODE` (`arXiv:2605.23805`)

This module proves that every uniform constant-depth circuit class `InUniformClass B` (`FAC⁰`,
`FAC⁰[n]`, `FTC⁰`) is closed under `ℓ-ODE₁` and that `FAC⁰[n]` is closed under `ℓ-nODE` for every
`n > 1` (Propositions `prop:2ODE`, `prop:3ODE`, `prop:nODE`).

## Main results

* `InUniformClass.ode1`, `inFAC0_of_inACDL`: `ℓ-ODE₁` closure and `ACDL ⊆ FAC⁰`.
* `InFAC0Mod.nODE`, `inFAC0Mod_of_inAlgNODE`: `ℓ-nODE` closure and `InAlgNODE n ⊆ FAC⁰[n]`.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits.Boolean Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### Closure of `InUniformClass B` under `ℓ-ODE₁` -/

private theorem eval_input_eq {B : GateBasis} {p : ℕ} (j : Fin p)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin 1 → Fin N) :
    (UniformGateExpr.input (B := B) j).eval N x v = x j (v 0) := rfl

private theorem eval_foConst_eq {B : GateBasis} {p r : ℕ} (φ : emptyOrderedLang.Formula (Fin r))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    (UniformGateExpr.foConst (B := B) (p := p) φ).eval N x v = true ↔ foRealize N φ v := by
  classical
  simp only [UniformGateExpr.eval_foConst, decide_eq_true_iff]

private theorem eval_foConst_eq_false {B : GateBasis} {p r : ℕ}
    (φ : emptyOrderedLang.Formula (Fin r))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    (UniformGateExpr.foConst (B := B) (p := p) φ).eval N x v = false ↔ ¬ foRealize N φ v := by
  rw [← Bool.not_eq_true, eval_foConst_eq]

private theorem eval_not_eq {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p r)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    e.not.eval N x v = !e.eval N x v := rfl

private theorem eval_relabel_eq {B : GateBasis} {p r s : ℕ} (f : Fin r → Fin s)
    (e : UniformGateExpr B p r)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin s → Fin N) :
    (e.relabel f).eval N x v = e.eval N x (v ∘ f) := rfl

private theorem eval_and_eq_true {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p (r + 1))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    e.and.eval N x v = true ↔ ∀ a : Fin N, e.eval N x (Fin.snoc v a) = true := by
  simp only [UniformGateExpr.eval_and, decide_eq_true_iff]

private theorem eval_or_eq_true {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p (r + 1))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    e.or.eval N x v = true ↔ ∃ a : Fin N, e.eval N x (Fin.snoc v a) = true := by
  simp only [UniformGateExpr.eval_or, decide_eq_true_iff]

private def liftGateExpr {B : GateBasis} {p : ℕ} :
    {r : ℕ} → UniformGateExpr B p r → UniformGateExpr B (p + 1) r
  | _, .input j => .input j.succ
  | _, .foConst φ => .foConst φ
  | _, .not e => .not (liftGateExpr e)
  | _, .or2 e₁ e₂ => .or2 (liftGateExpr e₁) (liftGateExpr e₂)
  | _, .and e => .and (liftGateExpr e)
  | _, .or e => .or (liftGateExpr e)
  | _, .modN hB e => .modN hB (liftGateExpr e)
  | _, .maj hB e => .maj hB (liftGateExpr e)
  | _, .relabel f e => .relabel f (liftGateExpr e)

private theorem eval_liftGateExpr {B : GateBasis} {p : ℕ} :
    ∀ {r : ℕ} (e : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)]
      (x : Fin (p + 1) → Fin N → Bool) (w : Fin r → Fin N),
      (liftGateExpr e).eval N x w = e.eval N (fun j => x j.succ) w
  | _, .input _, _, _, _, _ => rfl
  | _, .foConst _, _, _, _, _ => rfl
  | _, .not e, N, _, x, w => by
    simp only [liftGateExpr, UniformGateExpr.eval_not, eval_liftGateExpr e N x w]
  | _, .or2 e₁ e₂, N, _, x, w => by
    simp only [liftGateExpr, UniformGateExpr.eval_or2, eval_liftGateExpr e₁ N x w,
      eval_liftGateExpr e₂ N x w]
  | _, .and e, N, _, x, w => by
    rw [Bool.eq_iff_iff, liftGateExpr, eval_and_eq_true, eval_and_eq_true]
    exact forall_congr' fun a => by rw [eval_liftGateExpr e N x]
  | _, .or e, N, _, x, w => by
    rw [Bool.eq_iff_iff, liftGateExpr, eval_or_eq_true, eval_or_eq_true]
    exact exists_congr fun a => by rw [eval_liftGateExpr e N x]
  | _, .modN hB e, N, _, x, w => by
    simp only [liftGateExpr, UniformGateExpr.eval_modN]
    congr 1; funext a; exact eval_liftGateExpr e N x _
  | _, .maj hB e, N, _, x, w => by
    simp only [liftGateExpr, UniformGateExpr.eval_maj]
    congr 1; funext a; exact eval_liftGateExpr e N x _
  | _, .relabel f e, N, _, x, w => eval_liftGateExpr e N x (w ∘ f)

private theorem testBit_add_two_pow_mul_of_lt {a b L r : ℕ} (hr : r < L) :
    (a + 2 ^ L * b).testBit r = a.testBit r := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ L = 2 ^ r * 2 ^ (L - r) := by rw [← pow_add, Nat.add_sub_of_le hr.le]
  have heven : 2 ∣ 2 ^ (L - r) := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := heven
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), hk, mul_assoc,
    Nat.add_mul_mod_self_left]

theorem sum_bits_lt_two_pow (L : ℕ) (b : ℕ → Bool) :
    ∑ r ∈ Finset.range L, (b r).toNat * 2 ^ r < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have hb : (b L).toNat * 2 ^ L ≤ 2 ^ L := by cases b L <;> simp
    omega

theorem testBit_sum_bits (L : ℕ) (b : ℕ → Bool) (r : ℕ) :
    (∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j).testBit r = if r < L then b r else false := by
  induction L generalizing r with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    by_cases hr : r < L
    · rw [mul_comm _ (2 ^ L), testBit_add_two_pow_mul_of_lt hr, ih r, ite_eq_left hr,
        ite_eq_left (Nat.lt_succ_of_lt hr)]
    · by_cases heq : r = L
      · subst heq
        have hlt := sum_bits_lt_two_pow r b
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
          Nat.div_eq_of_lt hlt, zero_add, ite_eq_left (Nat.lt_succ_self r)]
        cases b r <;> rfl
      · have hgt : L + 1 ≤ r := by omega
        have hlt : ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j + (b L).toNat * 2 ^ L < 2 ^ r := by
          have h1 := sum_bits_lt_two_pow (L + 1) b
          rw [Finset.sum_range_succ] at h1
          exact h1.trans_le (Nat.pow_le_pow_right (by omega) hgt)
        rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow hlt]

private theorem testBit_ode1_closed_form (gval L : ℕ) (ks : ℕ → ℕ) (hks : ∀ u, ks u ≤ 1) (r : ℕ) :
    (2 ^ L * gval + ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) * ks u).testBit r =
      if r < L then decide (ks (L - 1 - r) ≠ 0) else gval.testBit (r - L) := by
  let b : ℕ → Bool := fun j => decide (ks (L - 1 - j) ≠ 0)
  have hrev : ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) * ks u =
      ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j := by
    refine Finset.sum_bij (fun u _ => L - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_range] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_range] at hu₁ hu₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨L - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u hu
      simp only [Finset.mem_range] at hu
      have hsub : L - 1 - (L - 1 - u) = u := by omega
      have hle := hks u
      simp only [b, hsub]
      rcases (by omega : ks u = 0 ∨ ks u = 1) with h0 | h0 <;> simp [h0, mul_comm]
  rw [hrev, add_comm]
  have hlt := sum_bits_lt_two_pow L b
  by_cases hr : r < L
  · rw [testBit_add_two_pow_mul_of_lt hr, testBit_sum_bits, ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ r = 2 ^ L * 2 ^ (r - L) := by rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hr)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos L),
      Nat.div_eq_of_lt hlt, zero_add]

/-- Every uniform constant-depth circuit class `InUniformClass B` (`FAC⁰`, `FAC⁰[n]`, `FTC⁰`) is
closed under `ℓ-ODE₁`. -/
theorem InUniformClass.ode1 {B : GateBasis} {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InUniformClass B g) (hk : InUniformClass B k) (hf : IsLengthODE1 f g k) :
    InUniformClass B f := by
  obtain ⟨mg, eg, hmg, heg⟩ := hg
  obtain ⟨mk, ek, hmk, hek⟩ := hk
  -- Shift `eg` from `p` inputs (`y`) to `p + 1` inputs (`consArg x y`) by skipping input `0`.
  let egShift : UniformGateExpr B (p + 1) mg := liftGateExpr eg
  have hegShift : ∀ (N : ℕ) [Fact (2 ≤ N)] (x : Fin (p + 1) → Fin N → Bool) (w : Fin mg → Fin N),
      egShift.eval N x w = eg.eval N (fun j => x j.succ) w := fun N _ x w =>
    eval_liftGateExpr eg N x w
  -- `kNonzero : UniformGateExpr B (p + 1) 1` on `(x, y)` at coordinate `u : Fin N`
  -- computes `decide (k (consArg (alpha u.val) (tail x)) ≠ 0)`.
  let ekAlpha : UniformGateExpr B p (1 + mk) := ek.subst0 (alphaExpr B p)
  let ekAlphaShift : UniformGateExpr B (p + 1) (1 + mk) := liftGateExpr ekAlpha
  have hekAlphaShift : ∀ (N : ℕ) [Fact (2 ≤ N)] (x : Fin (p + 1) → Fin N → Bool)
      (u : Fin N) (t : Fin mk → Fin N),
      ekAlphaShift.eval N x (Fin.append (fun _ : Fin 1 => u) t) =
        ek.eval N (Fin.cons (fun b => (alpha u.val).testBit b.val) (fun j => x j.succ)) t := by
    intro N _ x u t
    dsimp only [ekAlphaShift, ekAlpha]
    rw [eval_liftGateExpr, UniformGateExpr.eval_subst0 (alphaExpr B p) ek]
    congr 1
    funext j b
    refine Fin.cases ?_ (fun _ => rfl) j
    exact eval_alphaExpr B p N (fun j => x j.succ) u b
  let kNonzero : UniformGateExpr B (p + 1) 1 := .orMany mk ekAlphaShift
  -- Output width `M = mg + 1`.
  let M := mg + 1
  -- `FO(≤, BIT)` predicates for `w : Fin M → Fin N`:
  -- 1. `w 0 = 0` (meaning `lexRank w < N ^ mg`).
  obtain ⟨φw0, hφw0⟩ := IsFODefinable.natEq (r := M) 0 0
  -- 2. Low-bit relation `(w, h, u)` (`M + 2` vars):
  -- `(∀ i : Fin mg, w i = 0) ∧ u + w mg = h`.
  have hlowRel : IsFODefinable (r := M + 2) (fun _ _ v =>
      (∀ i : Fin mg, (v ⟨i.val, by omega⟩).val = 0) ∧
        (v ⟨M + 1, by omega⟩).val + (v ⟨mg, by omega⟩).val = (v ⟨M, by omega⟩).val) := by
    have hz : ∀ (t : ℕ) (ht : t ≤ mg),
        IsFODefinable (r := M + 2) (fun _ _ v => ∀ i : Fin t, (v ⟨i.val, by omega⟩).val = 0) := by
      intro t ht
      induction t with
      | zero => exact (IsFODefinable.top (M + 2)).of_iff (fun _ _ _ => by simp)
      | succ t iht =>
        exact ((iht (Nat.le_of_succ_le ht)).and (IsFODefinable.natEq 0 ⟨t, by omega⟩)).of_iff
          fun _ _ v => ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
            fun h => ⟨fun i => h i.castSucc, h (Fin.last t)⟩⟩
    exact (hz mg le_rfl).and (IsFODefinable.add ⟨M + 1, by omega⟩ ⟨mg, by omega⟩ ⟨M, by omega⟩)
  obtain ⟨φlow, hφlow⟩ := hlowRel
  -- 3. High-bit relation `(w : 0..M-1, h : M, q : M+1..M+mg)` (`M + 1 + mg` vars):
  -- `lexRank q + (h.val + 1) = lexRank w`!
  have hhiRel : IsFODefinable (r := M + 1 + mg) (fun N _ (v : Fin (M + 1 + mg) → Fin N) =>
      lexRank (fun i : Fin mg => v ⟨M + 1 + i.val, by omega⟩) + ((v ⟨M, by omega⟩).val + 1) =
        lexRank (fun i : Fin M => v ⟨i.val, by omega⟩)) := by
    have haddM : IsFODefinable (r := 3) (fun _ _ (a : Fin 3 → Fin _) =>
        (a 1).val + ((a 2).val + 1) = (a 0).val) := by
      have h := (((IsFODefinable.natEq (r := 5) 1 3).and
        (IsFODefinable.add (r := 5) 2 3 4)).and
        (IsFODefinable.add (r := 5) 1 4 0)).exists_fin.exists_fin
      refine h.of_iff fun K _ a => ?_
      have hK : 2 ≤ K := Fact.out
      have hsn : ∀ (c1 c2 : Fin K),
          (Fin.snoc (Fin.snoc a c1) c2 : Fin 5 → Fin K) 0 = a 0 ∧
          (Fin.snoc (Fin.snoc a c1) c2 : Fin 5 → Fin K) 1 = a 1 ∧
          (Fin.snoc (Fin.snoc a c1) c2 : Fin 5 → Fin K) 2 = a 2 ∧
          (Fin.snoc (Fin.snoc a c1) c2 : Fin 5 → Fin K) 3 = c1 ∧
          (Fin.snoc (Fin.snoc a c1) c2 : Fin 5 → Fin K) 4 = c2 :=
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
      constructor
      · rintro ⟨c1, c2, ⟨h1, h2⟩, h3⟩
        obtain ⟨hs0, hs1, s2, s3, s4⟩ := hsn c1 c2
        rw [s3] at h1; rw [s2, s3, s4] at h2; rw [hs1, s4, hs0] at h3
        omega
      · intro heq
        have hlt : (a 2).val + 1 < K := by have := (a 0).isLt; omega
        refine ⟨⟨1, by omega⟩, ⟨(a 2).val + 1, hlt⟩, ?_⟩
        obtain ⟨hs0, hs1, s2, s3, s4⟩ := hsn ⟨1, by omega⟩ ⟨(a 2).val + 1, hlt⟩
        rw [hs0, hs1, s2, s3, s4]
        exact ⟨⟨rfl, rfl⟩, heq⟩
    have hpb := haddM.pullbackPow (k := M) (by omega)
    let mapIdx : Fin (3 * M) → Fin (M + 1 + mg + 1) := fun idx =>
      match finProdFinEquiv.symm idx with
      | (0, j) => ⟨j.val, by omega⟩
      | (1, j) =>
        if hj : j.val = 0 then ⟨M + 1 + mg, by omega⟩
        else ⟨M + 1 + (j.val - 1), by omega⟩
      | (2, j) =>
        if hj : j.val = mg then ⟨M, by omega⟩
        else ⟨M + 1 + mg, by omega⟩
    have hzero : IsFODefinable (r := M + 1 + mg + 1)
        (fun _ _ v => (v ⟨M + 1 + mg, by omega⟩).val = 0) :=
      IsFODefinable.natEq 0 ⟨M + 1 + mg, by omega⟩
    refine ((hzero.and (hpb.relabel mapIdx)).exists_fin).of_iff fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have hsn_cast : ∀ (z : Fin N) (k : Fin (M + 1 + mg)),
        (Fin.snoc v z : Fin (M + 1 + mg + 1) → Fin N) ⟨k.val, by omega⟩ = v k :=
      fun z k => by
        have hc : (⟨k.val, by omega⟩ : Fin (M + 1 + mg + 1)) = k.castSucc := rfl
        rw [hc, Fin.snoc_castSucc]
    have hsn_last : ∀ (z : Fin N),
        (Fin.snoc v z : Fin (M + 1 + mg + 1) → Fin N) ⟨M + 1 + mg, by omega⟩ = z :=
      fun z => by
        have hc : (⟨M + 1 + mg, by omega⟩ : Fin (M + 1 + mg + 1)) = Fin.last (M + 1 + mg) := rfl
        rw [hc, Fin.snoc_last]
    have h0eq : ∀ z : Fin N,
        lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (0, j))) =
        lexRank (fun i : Fin M => v ⟨i.val, by omega⟩) := fun z => by
      congr 1; funext j
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
      exact hsn_cast z ⟨j.val, by omega⟩
    have h1eq : ∀ z : Fin N, z.val = 0 →
        lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (1, j))) =
        lexRank (fun i : Fin mg => v ⟨M + 1 + i.val, by omega⟩) := fun z hz => by
      rw [lexRank_apply, lexRank_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
      rw [hsn_last z, hz, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hsn_cast z ⟨M + 1 + i.val, by omega⟩]
      congr 2
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    have h2eq : ∀ z : Fin N, z.val = 0 →
        lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (2, j))) =
        (v ⟨M, by omega⟩).val := fun z hz => by
      rw [lexRank_apply, Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin mg, ((Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (2, i.castSucc))).val *
          N ^ (i.castSucc : Fin M).rev.val = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_castSucc,
          dite_eq_right (ne_of_lt i.isLt)]
        rw [hsn_last z, hz, zero_mul]
      rw [hinit, zero_add]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_last, ↓reduceDIte,
        Fin.rev_last, Fin.val_zero, pow_zero, mul_one]
      rw [hsn_cast z ⟨M, by omega⟩]
    constructor
    · rintro ⟨z, hz, heq⟩
      have hz0 : z.val = 0 := by simpa [Fin.snoc] using hz
      change lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (1, j))) +
        (lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (2, j))) + 1) =
        lexRank (fun j : Fin M => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (0, j))) at heq
      rwa [h0eq z, h1eq z hz0, h2eq z hz0] at heq
    · intro heq
      refine ⟨⟨0, by omega⟩, by simp [Fin.snoc], ?_⟩
      change lexRank (fun j : Fin M =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (1, j))) +
        (lexRank (fun j : Fin M =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (2, j))) + 1) =
        lexRank (fun j : Fin M =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (0, j)))
      rwa [h0eq _, h1eq _ rfl, h2eq _ rfl]
  obtain ⟨φhi, hφhi⟩ := hhiRel
  obtain ⟨φltH, hφltH⟩ := IsFODefinable.lt (r := M + 2) ⟨M, by omega⟩ ⟨M + 1, by omega⟩
  -- Build the uniform circuit expression `e : UniformGateExpr B (p + 1) M`.
  let isZeroX : UniformGateExpr B (p + 1) M :=
    .and (.not (.relabel (fun _ : Fin 1 => Fin.last M) (.input 0)))
  let isHighX : UniformGateExpr B (p + 1) (M + 1) :=
    .and2 (.relabel (fun _ : Fin 1 => Fin.last M) (.input 0))
      (.and (.imp2 (.foConst φltH) (.not (.relabel (fun _ : Fin 1 => Fin.last (M +
        1)) (.input 0)))))
  let zeroBranch : UniformGateExpr B (p + 1) M :=
    .and2 isZeroX (.and2 (.foConst φw0) (.relabel (fun i : Fin mg => i.succ) egShift))
  let lowPart : UniformGateExpr B (p + 1) (M + 1) :=
    .or (.and2 (.foConst φlow) (.relabel (fun _ : Fin 1 => Fin.last (M + 1)) kNonzero))
  let hiPart : UniformGateExpr B (p + 1) (M + 1) :=
    .orMany mg (.and2 (.foConst φhi)
      (.relabel (fun i : Fin mg => Fin.natAdd (M + 1) i) egShift))
  let posBranch : UniformGateExpr B (p + 1) M :=
    .or (.and2 isHighX (.or2 lowPart hiPart))
  let e : UniformGateExpr B (p + 1) M := .or2 zeroBranch posBranch
  refine ⟨M, e, Nat.succ_pos mg, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hx0 : x 0 < 2 ^ N := hx 0
  have hxy : ∀ j : Fin p, x j.succ < 2 ^ N := fun j => hx j.succ
  have hgN := heg N (fun j => x j.succ) hxy
  have hlen : len (x 0) ≤ N := len_le_iff_lt_two_pow.mpr hx0
  have hclosed := isLengthODE1_closed_form hf (x 0) (fun j => x j.succ)
  have hcons : consArg (x 0) (fun j => x j.succ) = x := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  rw [hcons] at hclosed
  have hbound : f x < 2 ^ (N ^ M) := by
    rw [hclosed]
    let b : ℕ → Bool :=
      fun j => decide (k (consArg (alpha (len (x 0) - 1 - j)) (fun i => x i.succ)) ≠ 0)
    have hlow_lt : ∑ u ∈ Finset.range (len (x 0)),
        2 ^ (len (x 0) - 1 - u) * k (consArg (alpha u) (fun j => x j.succ)) < 2 ^ len (x 0) := by
      have hrev : ∑ u ∈ Finset.range (len (x 0)),
          2 ^ (len (x 0) - 1 - u) * k (consArg (alpha u) (fun j => x j.succ)) =
          ∑ j ∈ Finset.range (len (x 0)), (b j).toNat * 2 ^ j := by
        refine Finset.sum_bij (fun u _ => len (x 0) - 1 - u)
          (fun u hu => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hu; omega))
          (fun u₁ hu₁ u₂ hu₂ heq => by simp only [Finset.mem_range] at hu₁ hu₂; omega)
          (fun j hj => ⟨len (x 0) - 1 -
            j, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega),
            by simp only [Finset.mem_range] at hj; omega⟩)
          (fun u hu => by
            simp only [Finset.mem_range] at hu
            have hs : len (x 0) - 1 - (len (x 0) - 1 - u) = u := by omega
            have hle := hf.1 (consArg (alpha u) (fun j => x j.succ))
            simp only [b, hs]
            rcases (by omega : k (consArg (alpha u) (fun j => x j.succ)) = 0 ∨
                k (consArg (alpha u) (fun j => x j.succ)) = 1) with h0 | h0 <;>
              simp [h0, mul_comm])
      rw [hrev]; exact sum_bits_lt_two_pow _ b
    have hmul_le : 2 ^ len (x 0) * g (fun j => x j.succ) +
        (2 ^ len (x 0) - 1) < 2 ^ (N ^ mg + N) := by
      have hg1 : g (fun j => x j.succ) + 1 ≤ 2 ^ (N ^ mg) := hgN.1
      have hpow : 2 ^ len (x 0) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hlen
      have h1 : 2 ^ len (x 0) * g (fun j => x j.succ) + 2 ^ len (x 0) =
          (g (fun j => x j.succ) + 1) * 2 ^ len (x 0) := by ring
      have h2 : (g (fun j => x j.succ) + 1) * 2 ^ len (x 0) ≤ 2 ^ (N ^ mg) * 2 ^ N :=
        Nat.mul_le_mul hg1 hpow
      rw [← pow_add] at h2
      have hpos := Nat.two_pow_pos (len (x 0))
      omega
    have hexp_le : N ^ mg + N ≤ N ^ M := by
      have h1 : N ≤ N ^ mg := Nat.le_self_pow hmg.ne' N
      have h2 : N ^ M = N ^ mg * N := by simp [M, Nat.pow_succ]
      nlinarith
    have hpos := Nat.two_pow_pos (len (x 0))
    exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hexp_le)
  refine ⟨hbound, fun w => ?_⟩
  classical
  have hkNz : ∀ u : Fin N,
      kNonzero.eval N (fun j b => (x j).testBit b.val) (fun _ => u) =
        decide (k (consArg (alpha u.val) (fun j => x j.succ)) ≠ 0) := by
    intro u
    simp only [kNonzero, UniformGateExpr.eval_orMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hax : ∀ j : Fin (p + 1), consArg (alpha u.val) (fun i => x i.succ) j < 2 ^ N := fun j =>
      Fin.cases (by
        have hlt : alpha u.val < 2 ^ u.val := by
          rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
        exact hlt.trans_le (Nat.pow_le_pow_right (by omega) u.isLt.le))
        (fun i => hxy i) j
    have hkN := hek N (consArg (alpha u.val) (fun j => x j.succ)) hax
    have harg : Fin.cons (fun b : Fin N => (alpha u.val).testBit b.val)
        (fun j b => (x j.succ).testBit b.val) =
        fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val := by
      funext j b; refine Fin.cases rfl (fun _ => rfl) j
    constructor
    · rintro ⟨t, ht⟩
      rw [hekAlphaShift, harg, ← hkN.2 t] at ht
      intro h0; simp [h0] at ht
    · intro hne
      have hlenk : len (k (consArg (alpha u.val) (fun j => x j.succ))) - 1 < N ^ mk := by
        have := len_le_iff_lt_two_pow.mpr hkN.1
        have := len_pos_of_ne_zero hne; omega
      refine ⟨lexEquiv.symm ⟨len (k (consArg (alpha u.val) (fun j => x j.succ))) - 1, hlenk⟩, ?_⟩
      rw [hekAlphaShift, harg, ← hkN.2]
      have hrk : lexRank (lexEquiv.symm ⟨len (k (consArg (alpha u.val) (fun j => x j.succ))) -
        1, hlenk⟩) =
          len (k (consArg (alpha u.val) (fun j => x j.succ))) - 1 := by simp [lexRank]
      rw [hrk]
      exact testBit_len_sub_one hne
  have hzeroX : isZeroX.eval N (fun j b => (x j).testBit b.val) w = decide (x 0 = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [isZeroX, eval_and_eq_true, eval_not_eq, eval_relabel_eq, eval_input_eq,
      Bool.not_eq_true', Function.comp_apply, Fin.snoc_last]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
      by_cases hi : i < N
      · exact hall ⟨i, hi⟩
      · exact Nat.testBit_lt_two_pow (hx0.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro h0 a; simp [h0]
  have hhighX : ∀ h : Fin N,
      isHighX.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h) = decide (len (x 0) =
        h.val + 1) := by
    intro h
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← isHighestBit_iff hx0 h]
    simp only [isHighX, UniformGateExpr.eval_and2, Bool.and_eq_true, eval_and_eq_true,
      UniformGateExpr.eval_imp2, Bool.or_eq_true, eval_not_eq, eval_relabel_eq, eval_input_eq,
      Bool.not_eq_true', eval_foConst_eq_false, ← imp_iff_not_or, Function.comp_apply,
      Fin.snoc_last, hφltH]
    have hsnM : ∀ a : Fin N,
        (Fin.snoc (Fin.snoc w h) a : Fin (M + 2) → Fin N) ⟨M, by omega⟩ = h := fun a => by
      have hc : (⟨M, by omega⟩ : Fin (M + 2)) = (Fin.last M).castSucc := by ext; rfl
      rw [hc, Fin.snoc_castSucc, Fin.snoc_last]
    have hsnM1 : ∀ a : Fin N,
        (Fin.snoc (Fin.snoc w h) a : Fin (M + 2) → Fin N) ⟨M + 1, by omega⟩ = a := fun a => by
      have hc : (⟨M + 1, by omega⟩ : Fin (M + 2)) = Fin.last (M + 1) := rfl
      rw [hc, Fin.snoc_last]
    simp only [hsnM, hsnM1]
  rw [hclosed, testBit_ode1_closed_form _ _ _ (fun u => hf.1 _)]
  simp only [e, UniformGateExpr.eval_or2]
  by_cases hx0z : x 0 = 0
  · have hlen0 : len (x 0) = 0 := by rw [hx0z, len_zero]
    rw [hlen0, ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero]
    have hposF : posBranch.eval N (fun j b => (x j).testBit b.val) w = false := by
      simp only [posBranch, UniformGateExpr.eval_or, UniformGateExpr.eval_and2, hhighX, hlen0]
      simp
    rw [hposF, Bool.or_false]
    simp only [zeroBranch, UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
      UniformGateExpr.eval_relabel, hzeroX, hx0z, decide_true, Bool.true_and, hφw0, hegShift]
    by_cases hw0 : (w 0).val = 0
    · rw [decide_eq_true hw0, Bool.true_and]
      have hr : lexRank w = lexRank (fun i : Fin mg => w i.succ) := by
        rw [lexRank_apply, lexRank_apply, Fin.sum_univ_succ, hw0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; simp only [Fin.val_rev, Fin.val_succ]; omega
      rw [hr, ← hgN.2]
      rfl
    · rw [decide_eq_false hw0, Bool.false_and]
      have hge : N ^ mg ≤ lexRank w := by
        rw [lexRank_apply, Fin.sum_univ_succ]
        have h1 : 1 ≤ (w 0).val := Nat.pos_of_ne_zero hw0
        have hrev : (0 : Fin M).rev.val = mg := by simp [M]
        rw [hrev]
        have hmul : 1 * N ^ mg ≤ (w 0).val * N ^ mg := Nat.mul_le_mul_right _ h1
        omega
      exact Nat.testBit_lt_two_pow (hgN.1.trans_le (Nat.pow_le_pow_right (by omega) hge))
  · have hzeroF : zeroBranch.eval N (fun j b => (x j).testBit b.val) w = false := by
      simp [zeroBranch, UniformGateExpr.eval_and2, hzeroX, hx0z]
    rw [hzeroF, Bool.false_or]
    have hposlen := len_pos_of_ne_zero hx0z
    let h0 : Fin N := ⟨len (x 0) - 1, by omega⟩
    have hh0 : len (x 0) = h0.val + 1 := by simp [h0]; omega
    simp only [posBranch, UniformGateExpr.eval_or, UniformGateExpr.eval_and2,
      UniformGateExpr.eval_or2, hhighX]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have hex : (∃ h : Fin N, (decide (len (x 0) = h.val + 1) &&
        (lowPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h) ||
         hiPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h))) = true) ↔
        (lowPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h0) = true ∨
         hiPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h0) = true) := by
      constructor
      · rintro ⟨h, hh⟩
        simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true] at hh
        have heq : h = h0 := Fin.ext (by omega)
        rw [← heq]; exact hh.2
      · intro hor
        refine ⟨h0, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true]
        exact ⟨hh0, hor⟩
    rw [hex]
    have hlow_ev : lowPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h0) = true ↔
        lexRank w < len (x 0) ∧
          k (consArg (alpha (len (x 0) - 1 - lexRank w)) (fun j => x j.succ)) ≠ 0 := by
      simp only [lowPart, eval_or_eq_true, UniformGateExpr.eval_and2, Bool.and_eq_true,
        eval_foConst_eq, eval_relabel_eq, hφlow]
      have hsn_i : ∀ (u : Fin N) (i : Fin mg),
          (Fin.snoc (Fin.snoc w h0) u : Fin (M + 2) → Fin N) ⟨i.val, by omega⟩ = w i.castSucc :=
        fun u i => by
          have hc : (⟨i.val, by omega⟩ : Fin (M + 2)) = i.castSucc.castSucc.castSucc := by ext; rfl
          rw [hc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hsn_mg : ∀ (u : Fin N),
          (Fin.snoc (Fin.snoc w h0) u : Fin (M + 2) → Fin N) ⟨mg, by omega⟩ = w (Fin.last mg) :=
        fun u => by
          have hc : (⟨mg, by omega⟩ : Fin (M + 2)) = (Fin.last mg).castSucc.castSucc := by ext; rfl
          rw [hc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hsn_M : ∀ (u : Fin N),
          (Fin.snoc (Fin.snoc w h0) u : Fin (M + 2) → Fin N) ⟨M, by omega⟩ = h0 := fun u => by
        have hc : (⟨M, by omega⟩ : Fin (M + 2)) = (Fin.last M).castSucc := by ext; rfl
        rw [hc, Fin.snoc_castSucc, Fin.snoc_last]
      have hsn_M1 : ∀ (u : Fin N),
          (Fin.snoc (Fin.snoc w h0) u : Fin (M + 2) → Fin N) ⟨M + 1, by omega⟩ = u := fun u => by
        have hc : (⟨M + 1, by omega⟩ : Fin (M + 2)) = Fin.last (M + 1) := rfl
        rw [hc, Fin.snoc_last]
      have hsn_comp : ∀ (u : Fin N),
          (Fin.snoc (Fin.snoc w h0) u ∘ fun _ : Fin 1 => Fin.last (M + 1)) = fun _ => u :=
        fun u => funext fun _ => by
          change Fin.snoc (α := fun _ => Fin N) (Fin.snoc w h0) u (Fin.last (M + 1)) = u
          exact Fin.snoc_last (α := fun _ => Fin N) u (Fin.snoc (α := fun _ => Fin N) w h0)
      simp only [hsn_i, hsn_mg, hsn_M, hsn_M1, hsn_comp]
      constructor
      · rintro ⟨u, ⟨hwi, hadd⟩, hknz⟩
        have hw_eq : lexRank w = (w (Fin.last mg)).val := by
          rw [lexRank_apply, Fin.sum_univ_castSucc]
          have hinit : ∑ i : Fin mg, (w i.castSucc).val * N ^ (i.castSucc : Fin M).rev.val = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hwi i, zero_mul]
          rw [hinit, zero_add]
          simp [M]
        have hu_eq : u.val + lexRank w = h0.val := by rw [hw_eq]; exact hadd
        have hlt : lexRank w < len (x 0) := by omega
        have hu_val : u.val = len (x 0) - 1 - lexRank w := by omega
        rw [hkNz u, decide_eq_true_iff, hu_val] at hknz
        exact ⟨hlt, hknz⟩
      · rintro ⟨hlt, hkne⟩
        have hltN : lexRank w < N := lt_of_lt_of_le hlt hlen
        have hwi : ∀ i : Fin mg, (w i.castSucc).val = 0 := fun i => by
          by_contra hne
          have hge : N ≤ lexRank w := by
            have hterm : (w i.castSucc).val * N ^ (i.castSucc : Fin M).rev.val ≤ lexRank w := by
              rw [lexRank_apply]
              exact Finset.single_le_sum (f := fun j : Fin M => (w j).val * N ^ j.rev.val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
            have hexp : 1 ≤ (i.castSucc : Fin M).rev.val := by simp; omega
            have hpow : N ≤ N ^ (i.castSucc : Fin M).rev.val := by
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ N) hexp
            have h1 : 1 ≤ (w i.castSucc).val := Nat.pos_of_ne_zero hne
            nlinarith
          omega
        have hw_eq : lexRank w = (w (Fin.last mg)).val := by
          rw [lexRank_apply, Fin.sum_univ_castSucc]
          have hinit : ∑ i : Fin mg, (w i.castSucc).val * N ^ (i.castSucc : Fin M).rev.val = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hwi i, zero_mul]
          rw [hinit, zero_add]; simp [M]
        refine ⟨⟨len (x 0) - 1 - lexRank w, by omega⟩, ⟨hwi, ?_⟩, ?_⟩
        · dsimp only; omega
        · rw [hkNz, decide_eq_true_iff]; exact hkne
    have hhi_ev : hiPart.eval N (fun j b => (x j).testBit b.val) (Fin.snoc w h0) = true ↔
        len (x 0) ≤ lexRank w ∧ (g (fun j => x j.succ)).testBit (lexRank w - len (x 0)) = true := by
      simp only [hiPart, UniformGateExpr.eval_orMany, UniformGateExpr.eval_and2,
        UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel, decide_eq_true_iff,
        Bool.and_eq_true, hφhi, hegShift]
      constructor
      · rintro ⟨q, hadd, hge⟩
        have hadd' : lexRank q + len (x 0) = lexRank w := by
          rw [hh0]
          convert hadd using 2
          · congr 1; funext i
            have : (⟨M + 1 + i.val, by omega⟩ : Fin (M + 1 + mg)) = Fin.natAdd (M + 1) i := by
              ext; rfl
            rw [this, Fin.append_right]
          · congr 1
            have : (⟨M, by omega⟩ : Fin (M + 1 + mg)) = Fin.castAdd mg (Fin.last M) := by ext; rfl
            rw [this, Fin.append_left, Fin.snoc_last]
          · funext i
            have : (⟨i.val, by omega⟩ : Fin (M + 1 + mg)) = Fin.castAdd mg i.castSucc := by ext; rfl
            rw [this, Fin.append_left, Fin.snoc_castSucc]
        refine ⟨by omega, ?_⟩
        have hq : lexRank q = lexRank w - len (x 0) := by omega
        rw [← hq, hgN.2 q]
        convert hge using 2
        funext i; exact (Fin.append_right (Fin.snoc w h0) q i).symm
      · rintro ⟨hle, hgb⟩
        have hltg : lexRank w - len (x 0) < N ^ mg := by
          by_contra hge
          have h1 : g (fun j => x j.succ) < 2 ^ (lexRank w - len (x 0)) :=
            hgN.1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
          rw [Nat.testBit_lt_two_pow h1] at hgb; cases hgb
        let q : Fin mg → Fin N := lexEquiv.symm ⟨lexRank w - len (x 0), hltg⟩
        have hq : lexRank q = lexRank w - len (x 0) := by simp [q, lexRank]
        refine ⟨q, ?_, ?_⟩
        · have hadd' : lexRank q + len (x 0) = lexRank w := by omega
          rw [hh0] at hadd'
          convert hadd' using 2
          · congr 1; funext i
            have : (⟨M + 1 + i.val, by omega⟩ : Fin (M + 1 + mg)) = Fin.natAdd (M + 1) i := by
              ext; rfl
            rw [this, Fin.append_right]
          · congr 1
            have : (⟨M, by omega⟩ : Fin (M + 1 + mg)) = Fin.castAdd mg (Fin.last M) := by ext; rfl
            rw [this, Fin.append_left, Fin.snoc_last]
          · funext i
            have : (⟨i.val, by omega⟩ : Fin (M + 1 + mg)) = Fin.castAdd mg i.castSucc := by ext; rfl
            rw [this, Fin.append_left, Fin.snoc_castSucc]
        · have h2 := hgN.2 q
          rw [hq] at h2
          convert h2.symm.trans hgb using 2
          funext i; exact Fin.append_right (Fin.snoc w h0) q i
    rw [hlow_ev, hhi_ev]
    by_cases hlt : lexRank w < len (x 0)
    · simp [hlt]
    · simp [hlt, not_lt.mp hlt]

/-- `ACDL ⊆ FAC⁰` (soundness direction of `ArXiv_ICALP.tex:682`). -/
theorem inFAC0_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InFAC0 f := by
  induction hf with
  | basic hb => exact inFAC0_of_isBasicB0 hb
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact InUniformClass.comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact InUniformClass.ode1 ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

/-! ### Closure of `FAC⁰[n]` under `ℓ-nODE` (Propositions `prop:2ODE`, `prop:3ODE`, `prop:nODE`) -/

/-- Single-bit extractor for `eqConstExpr`: tests bit `j` of `e` (indexed via `lexRank`). -/
private noncomputable def eqBitExpr {B : GateBasis} {p m : ℕ}
    (e : UniformGateExpr B p m) (j : ℕ) : UniformGateExpr B p 0 :=
  .orMany m (.and2
    (.foConst (((emptyTupleInterp m).onFormula
      (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j (Term.var (0 : Fin 1))))
      |>.relabel (fun p : Fin 1 × Fin m => Fin.natAdd 0 p.2)))
    (e.relabel (finCongr (Nat.zero_add m).symm)))

/-- Helper expression matching a `UniformGateExpr` value `< n` against a fixed constant `v < n`. -/
private noncomputable def eqConstExpr {B : GateBasis} {p m : ℕ} (_hm : 0 < m)
    (e : UniformGateExpr B p m) (bnd v : ℕ) : UniformGateExpr B p 0 :=
  Fin.foldl bnd (fun acc j =>
    let bitE : UniformGateExpr B p 0 := eqBitExpr e j.val
    .and2 acc (if v.testBit j.val then bitE else .not bitE))
    (.constTrue B p 0)

private theorem eval_eqConstExpr {B : GateBasis} {p m : ℕ} (hm : 0 < m)
    (e : UniformGateExpr B p m) (bnd v val N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (hbnd : bnd ≤ N ^ m)
    (hval_lt : val < 2 ^ bnd) (hv_lt : v < 2 ^ bnd)
    (he : ∀ u : Fin m → Fin N, val.testBit (lexRank u) = e.eval N x u) :
    (eqConstExpr hm e bnd v).eval N x Fin.elim0 = decide (val = v) := by
  classical
  have hfin : ∀ a : Fin m → Fin N,
      Fin.append (Fin.elim0 : Fin 0 → Fin N) a ∘ finCongr (Nat.zero_add m).symm = a := by
    intro a; funext k
    have hk : finCongr (Nat.zero_add m).symm k = Fin.natAdd 0 k := by ext; simp
    simp [hk]
  have hbitE : ∀ j : Fin bnd,
      (eqBitExpr e j.val).eval N x Fin.elim0 = val.testBit j.val := by
    intro j
    rw [eqBitExpr, UniformGateExpr.eval_orMany, Bool.eq_iff_iff, decide_eq_true_iff]
    have hjlt : j.val < N ^ m := lt_of_lt_of_le j.isLt hbnd
    constructor
    · rintro ⟨a, ha⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, hfin, Bool.and_eq_true] at ha
      have hfo : foRealize N ((emptyTupleInterp m).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1))))
          (fun p => a p.2) := by
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Function.comp_def,
          Fin.append_right] using
          of_decide_eq_true ha.1
      have hrank : lexRank a = j.val := by
        have h1 := (foRealize_pullback hm
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1)))
          N (fun _ => a)).mp hfo
        let _ := emptyLangStruct (Fin (N ^ m))
        let _ : Fact (2 ≤ N ^ m) := ⟨FullTupleInterpretation.two_le_pow (n := N) hm⟩
        simpa [foRealize_iff_realize, realize_natEq, lexRank] using h1
      rw [← hrank, he a]; exact ha.2
    · intro htb
      let a : Fin m → Fin N := lexEquiv.symm ⟨j.val, hjlt⟩
      refine ⟨a, ?_⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, hfin, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_iff]
        have h1 : foRealize N ((emptyTupleInterp m).onFormula
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1))))
            (fun p => a p.2) := by
          apply (foRealize_pullback hm
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1)))
            N (fun _ => a)).mpr
          let _ := emptyLangStruct (Fin (N ^ m))
          let _ : Fact (2 ≤ N ^ m) := ⟨FullTupleInterpretation.two_le_pow (n := N) hm⟩
          simp [foRealize_iff_realize, realize_natEq, a]
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Function.comp_def,
          Fin.append_right] using h1
      · have hrk : lexRank a = j.val := by simp [a, lexRank]
        rw [← he a, hrk]; exact htb
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hgen : ∀ (t : ℕ) (ht : t ≤ bnd),
      (Fin.foldl t (fun acc (j : Fin t) =>
        let bitE : UniformGateExpr B p 0 := eqBitExpr e j.val
        UniformGateExpr.and2 acc (if v.testBit j.val then bitE else .not bitE))
        (UniformGateExpr.constTrue B p 0)).eval N x Fin.elim0 = true ↔
      ∀ j : Fin t, val.testBit j.val = v.testBit j.val := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.foldl_succ_last]
      simp only [UniformGateExpr.eval_and2, Bool.and_eq_true, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le ht)]
      have hlast : (if v.testBit t = true then eqBitExpr e t else .not (eqBitExpr e t)).eval
          N x Fin.elim0 = true ↔ val.testBit t = v.testBit t := by
        have hbe := hbitE ⟨t, ht⟩
        cases hvt : v.testBit t <;> simp [hbe]
      rw [hlast]
      exact ⟨fun ⟨h1, h2⟩ j => Fin.lastCases h2 h1 j,
        fun h => ⟨fun j => h j.castSucc, h (Fin.last t)⟩⟩
  rw [eqConstExpr, hgen bnd le_rfl]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < bnd
    · exact hall ⟨j, hj⟩
    · have hpow : 2 ^ bnd ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hval_lt hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt hpow)]
  · intro heq j; rw [heq]

/-- `FAC⁰[n]` is closed under `ℓ-nODE` for every `n > 1` (Propositions `prop:2ODE`, `prop:3ODE`,
and `prop:nODE`, `ArXiv_ICALP.tex:1164-1180, 1516, 1574-1589`). -/
theorem InFAC0Mod.nODE {n p : ℕ} (hn : 1 < n) {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFAC0Mod n g) (hk : InFAC0Mod n k) (hf : IsLengthNODE n f g k) :
    InFAC0Mod n f := by
  obtain ⟨mg, eg, hmg, heg⟩ := hg
  obtain ⟨mk, ek, hmk, hek⟩ := hk
  -- `K = len n + 1` ensures `n < 2 ^ K ≤ N ^ K` and `0 < K`.
  let K := len n + 1
  have hKpos : 0 < K := Nat.succ_pos _
  -- `M = len n` (`0 < M` since `1 < n`, and `M < N ^ M`, `n < 2 ^ (N ^ M)`).
  let M := len n
  have hMpos : 0 < M := len_pos_of_ne_zero (by omega)
  -- `kBit0 u` computes `k (alpha u, y) = 1` (since `k ≤ 1`).
  let ekAlphaShift : UniformGateExpr (.ac0Mod n) (p + 1) (1 + mk) :=
    liftGateExpr (ek.subst0 (alphaExpr (.ac0Mod n) p))
  -- Read coordinate `0` of `ekAlphaShift` (`lexRank (0,...,0) = 0`):
  let kBit0 : UniformGateExpr (.ac0Mod n) (p + 1) 1 :=
    .orMany mk (.and2
      (UniformGateExpr.relabel (Fin.natAdd 1)
        (UniformGateExpr.foConst (((emptyTupleInterp mk).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
          |>.relabel (fun p : Fin 1 × Fin mk => p.2))))
      ekAlphaShift)
  -- Widen `eg` to `M' = max mg M` so `M ≤ N ^ M'` for `eqConstExpr`.
  let M' := max mg M
  have hM'pos : 0 < M' := lt_of_lt_of_le hMpos (le_max_right _ _)
  let egW : UniformGateExpr (.ac0Mod n) (p + 1) M' :=
    liftGateExpr (eg.widen (le_max_left mg M))
  -- Build the `K + 2`-coordinate wire grid for residue `c : Fin n`:
  -- `(z 0, z 1) = (0, 0)`: `u = z (K+1) < len x ∧ kBit0 u = true` (and `z 2 .. z K = 0`).
  -- `(z 0, z 1) = (0, 1)`: `lexRank (z 2 .. z (K+1)) < g y`.
  -- `(z 0, z 1) = (1, 0)`: `lexRank (z 2 .. z (K+1)) < (n - c) % n`.
  obtain ⟨φb00, hφb00⟩ := (IsFODefinable.natEq (r := K + 2) 0 0).and (IsFODefinable.natEq 0 1)
  obtain ⟨φb01, hφb01⟩ := (IsFODefinable.natEq (r := K + 2) 0 0).and (IsFODefinable.natEq 1 1)
  obtain ⟨φb10, hφb10⟩ := (IsFODefinable.natEq (r := K + 2) 1 0).and (IsFODefinable.natEq 0 1)
  have hmidZero : IsFODefinable (r := K + 2) (fun _ _ v =>
      ∀ i : Fin (K - 1), (v ⟨2 + i.val, by omega⟩).val = 0) := by
    have hstep : ∀ (t : ℕ) (ht : t ≤ K - 1),
        IsFODefinable (r :=
          K + 2) (fun _ _ v => ∀ i : Fin t, (v ⟨2 + i.val, by omega⟩).val = 0) := by
      intro t ht
      induction t with
      | zero => exact (IsFODefinable.top (K + 2)).of_iff (fun _ _ _ => by simp)
      | succ t iht =>
        exact ((iht (Nat.le_of_succ_le ht)).and (IsFODefinable.natEq 0 ⟨2 + t, by omega⟩)).of_iff
          fun _ _ v => ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
            fun h => ⟨fun i => h i.castSucc, h (Fin.last t)⟩⟩
    exact hstep (K - 1) le_rfl
  obtain ⟨φmid0, hφmid0⟩ := hmidZero
  obtain ⟨φleX, hφleX⟩ := IsFODefinable.le (r := K + 3) ⟨K + 1, by omega⟩ ⟨K + 2, by omega⟩
  -- `u < len x ↔ ∃ b : Fin N, u ≤ b ∧ (x 0).testBit b = true`!
  let uLtLenX : UniformGateExpr (.ac0Mod n) (p + 1) (K + 2) :=
    .or (.and2 (.foConst φleX) (.relabel (fun _ : Fin 1 => Fin.last (K + 2)) (.input 0)))
  let block00 : UniformGateExpr (.ac0Mod n) (p + 1) (K + 2) :=
    .and2 (.and2 (.foConst φb00) (.foConst φmid0))
      (.and2 uLtLenX (.relabel (fun _ : Fin 1 => Fin.last (K + 1)) kBit0))
  let tailLt (bound : ℕ) : emptyOrderedLang.Formula (Fin (K + 2)) :=
    ((emptyTupleInterp K).onFormula
      (Cslib.Logic.FO.Ordered.ltNat FirstOrder.Language.empty bound (Term.var (0 : Fin 1))))
      |>.relabel (fun p : Fin 1 × Fin K => (⟨2 + p.2.val, by omega⟩ : Fin (K + 2)))
  let block01 : UniformGateExpr (.ac0Mod n) (p + 1) (K + 2) :=
    .and2 (.foConst φb01)
      (.bigOr fun v : Fin n =>
        .and2 (.relabel Fin.elim0 (eqConstExpr hM'pos egW M v.val))
          (.foConst (tailLt v.val)))
  let block10 (c : Fin n) : UniformGateExpr (.ac0Mod n) (p + 1) (K + 2) :=
    .and2 (.foConst φb10) (.foConst (tailLt ((n - c.val) % n)))
  let wiresBase (c : Fin n) : UniformGateExpr (.ac0Mod n) (p + 1) (K + 2) :=
    .or2 block00 (.or2 block01 (block10 c))
  let wires (c : Fin n) : UniformGateExpr (.ac0Mod n) (p + 1) (0 + (K + 2)) :=
    (wiresBase c).relabel (finCongr (Nat.zero_add (K + 2)).symm)
  let isResidue (c : Fin n) : UniformGateExpr (.ac0Mod n) (p + 1) 0 :=
    .not (.modN rfl (wires c))
  let rankEq (j : ℕ) : emptyOrderedLang.Formula (Fin M) :=
    ((emptyTupleInterp M).onFormula
      (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j (Term.var (0 : Fin 1))))
      |>.relabel (fun p : Fin 1 × Fin M => p.2)
  let e : UniformGateExpr (.ac0Mod n) (p + 1) M :=
    .bigOr fun c : Fin n =>
      .and2 (.relabel Fin.elim0 (isResidue c))
        (.bigOr fun j : Fin M =>
          if c.val.testBit j.val then .foConst (rankEq j.val) else .constFalse (.ac0Mod n) (p +
            1) M)
  refine ⟨M, e, hMpos, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hx0 : x 0 < 2 ^ N := hx 0
  have hxy : ∀ j : Fin p, x j.succ < 2 ^ N := fun j => hx j.succ
  have hgN := heg N (fun j => x j.succ) hxy
  have hclosed := isLengthNODE_closed_form hf (x 0) (fun j => x j.succ)
  have hcons : consArg (x 0) (fun j => x j.succ) = x := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  rw [hcons] at hclosed
  have hbound : f x < 2 ^ (N ^ M) := by
    have h1 : f x < n := isLengthNODE_lt hf x
    have h2 : n < 2 ^ M := lt_two_pow_len n
    have h3 : M ≤ N ^ M := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      exact this.le.trans (Nat.pow_le_pow_left (by omega) M)
    exact (h1.trans h2).trans_le (Nat.pow_le_pow_right (by omega) h3)
  refine ⟨hbound, fun w => ?_⟩
  classical
  -- Evaluate `tailLt`.
  have htailLt : ∀ (bound : ℕ) (z : Fin (K + 2) → Fin N),
      foRealize N (tailLt bound) z ↔
        lexRank (fun j : Fin K => z ⟨2 + j.val, by omega⟩) < bound := by
    intro bound z
    have h1 : foRealize N (tailLt bound) z ↔
        foRealize N ((emptyTupleInterp K).onFormula
          (Cslib.Logic.FO.Ordered.ltNat FirstOrder.Language.empty bound (Term.var (0 : Fin 1))))
          (fun p => z ⟨2 + p.2.val, by omega⟩) := by
      let _ := emptyLangStruct (Fin N)
      simp only [tailLt, foRealize_iff_realize, Formula.realize_relabel]
      rfl
    rw [h1, foRealize_pullback hKpos _ N (fun _ j => z ⟨2 + j.val, by omega⟩)]
    let _ := emptyLangStruct (Fin (N ^ K))
    let _ : Fact (2 ≤ N ^ K) := ⟨FullTupleInterpretation.two_le_pow (n := N) hKpos⟩
    simp [foRealize_iff_realize, realize_ltNat, lexRank]
  -- Evaluate `kBit0`.
  have hkBit0 : ∀ u : Fin N,
      kBit0.eval N (fun j b => (x j).testBit b.val) (fun _ => u) =
        decide (k (consArg (alpha u.val) (fun j => x j.succ)) = 1) := by
    intro u
    simp only [kBit0, UniformGateExpr.eval_orMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hax : ∀ j : Fin (p + 1), consArg (alpha u.val) (fun i => x i.succ) j < 2 ^ N := fun j =>
      Fin.cases (by
        have hlt : alpha u.val < 2 ^ u.val := by
          rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
        exact hlt.trans_le (Nat.pow_le_pow_right (by omega) u.isLt.le))
        (fun i => hxy i) j
    have hkN := hek N (consArg (alpha u.val) (fun j => x j.succ)) hax
    have hkle : k (consArg (alpha u.val) (fun j => x j.succ)) ≤ 1 :=
      hf.2.2.1 (consArg (alpha u.val) (fun j => x j.succ))
    have harg : Fin.cons (fun b : Fin N => (alpha u.val).testBit b.val)
        (fun j b => (x j.succ).testBit b.val) =
        fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val := by
      funext j b; refine Fin.cases rfl (fun _ => rfl) j
    constructor
    · rintro ⟨t, ht⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, Bool.and_eq_true] at ht
      have hfo : foRealize N ((emptyTupleInterp mk).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
          (fun p => t p.2) := by
        let _ := emptyLangStruct (Fin N)
        have h0 := of_decide_eq_true ht.1
        simpa [foRealize_iff_realize, Formula.realize_relabel, Fin.append_right,
          Function.comp_def] using h0
      have hr0 : lexRank t = 0 := by
        have h1 := (foRealize_pullback hmk
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
          N (fun _ => t)).mp hfo
        let _ := emptyLangStruct (Fin (N ^ mk))
        let _ : Fact (2 ≤ N ^ mk) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmk⟩
        simpa [foRealize_iff_realize, realize_natEq, lexRank] using h1
      have hev := ht.2
      dsimp only [ekAlphaShift] at hev
      rw [eval_liftGateExpr, UniformGateExpr.eval_subst0 (alphaExpr (.ac0Mod n) p) ek] at hev
      have hev' : ek.eval N
          (fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val) t = true := by
        convert hev using 2
        rw [← harg]; congr 1; funext b; exact (eval_alphaExpr _ p N _ u b).symm
      rw [← hkN.2 t, hr0] at hev'
      rcases (by omega : k (consArg (alpha u.val) (fun j => x j.succ)) = 0 ∨
          k (consArg (alpha u.val) (fun j => x j.succ)) = 1) with h0 | h1
      · simp [h0] at hev'
      · exact h1
    · intro hk1
      refine ⟨tupleZero (n := N) (k := mk), ?_⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_iff]
        have h1 : foRealize N ((emptyTupleInterp mk).onFormula
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
            (fun p => tupleZero (n := N) (k := mk) p.2) := by
          apply (foRealize_pullback hmk
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
            N (fun _ => tupleZero)).mpr
          let _ := emptyLangStruct (Fin (N ^ mk))
          let _ : Fact (2 ≤ N ^ mk) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmk⟩
          simp only [foRealize_iff_realize, realize_natEq]
          exact lexRank_tupleZero
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Fin.append_right,
          Function.comp_def] using h1
      · dsimp only [ekAlphaShift]
        rw [eval_liftGateExpr, UniformGateExpr.eval_subst0 (alphaExpr (.ac0Mod n) p) ek]
        have h2 := hkN.2 (tupleZero (n := N) (k := mk))
        rw [lexRank_tupleZero, hk1, show Nat.testBit 1 0 = true from rfl] at h2
        convert h2.symm using 2
        rw [← harg]; congr 1; funext b; exact eval_alphaExpr _ p N _ u b
  -- Evaluate `eqConstExpr` on `egW`.
  have hegW : ∀ u : Fin M' → Fin N,
      (g (fun j => x j.succ)).testBit (lexRank u) =
        egW.eval N (fun j b => (x j).testBit b.val) u := by
    intro u
    rw [eval_liftGateExpr, eg.eval_widen (le_max_left mg M)]
    by_cases hz : ∀ i : Fin (M' - mg), (u ⟨i.val, by omega⟩).val = 0
    · rw [ite_eq_left hz, ← hgN.2]
      congr 1
      rw [lexRank_apply, lexRank_apply]
      have hsplit : ∑ i : Fin M', (u i).val * N ^ i.rev.val =
          ∑ i : Fin ((M' - mg) + mg), (u ⟨i.val, by omega⟩).val *
            N ^ ((⟨i.val, by omega⟩ : Fin M').rev.val) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
      rw [hsplit, Fin.sum_univ_add]
      have hfst : ∑ i : Fin (M' - mg), (u ⟨(Fin.castAdd mg i).val, by omega⟩).val *
          N ^ (⟨(Fin.castAdd mg i).val, by omega⟩ : Fin M').rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hz i]
      rw [hfst, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; simp only [Fin.val_rev, Fin.val_natAdd]; omega
    · rw [ite_eq_right hz]
      have hge : N ^ mg ≤ lexRank u := by
        push Not at hz
        obtain ⟨i, hi⟩ := hz
        have hterm : (u ⟨i.val, by omega⟩).val * N ^ (⟨i.val, by omega⟩ : Fin M').rev.val ≤
          lexRank u := by
          rw [lexRank_apply]
          exact Finset.single_le_sum (f := fun j : Fin M' => (u j).val * N ^ j.rev.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i.val, by omega⟩ : Fin M'))
        have hexp : mg ≤ (⟨i.val, by omega⟩ : Fin M').rev.val := by simp; omega
        have hpow : N ^ mg ≤ N ^ (⟨i.val, by omega⟩ : Fin M').rev.val :=
          Nat.pow_le_pow_right (by omega) hexp
        have h1 : 1 ≤ (u ⟨i.val, by omega⟩).val := Nat.pos_of_ne_zero hi
        nlinarith
      exact Nat.testBit_lt_two_pow (hgN.1.trans_le (Nat.pow_le_pow_right (by omega) hge))
  have hMleNM' : M ≤ N ^ M' := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ N ^ M := Nat.pow_le_pow_left (by omega) M
    have h3 : N ^ M ≤ N ^ M' := Nat.pow_le_pow_right (by omega) (le_max_right mg M)
    omega
  -- Count `true` wires of `wires c`.
  have hres : ∀ c : Fin n,
      (isResidue c).eval N (fun j b => (x j).testBit b.val) Fin.elim0 = decide (f x = c.val) := by
    intro c
    simp only [isResidue, UniformGateExpr.eval_not, UniformGateExpr.eval_modN, modGate]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_ne_iff, decide_eq_true_iff]
    -- Compute weight of `wires c` as sum of 3 disjoint blocks!
    let P (z : Fin (K + 2) → Fin N) : Prop :=
      (wiresBase c).eval N (fun j b => (x j).testBit b.val) z = true
    have hfinK : ∀ a : Fin (K + 2) → Fin N,
        Fin.append (Fin.elim0 : Fin 0 → Fin N) a ∘ finCongr (Nat.zero_add (K + 2)).symm = a := by
      intro a; funext i
      have hi : finCongr (Nat.zero_add (K + 2)).symm i = Fin.natAdd 0 i := by ext; simp
      simp [hi]
    have hcard_eq : (Finset.univ.filter fun idx : Fin (N ^ (K + 2)) =>
        (wires c).eval N (fun j b => (x j).testBit b.val)
          (Fin.append Fin.elim0 (lexEquiv.symm idx)) = true).card =
        (Finset.univ.filter fun z : Fin (K + 2) → Fin N => P z).card := by
      refine Finset.card_bij (fun idx _ => lexEquiv.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        simp only [wires, UniformGateExpr.eval_relabel, hfinK] at hidx
        exact hidx
      · intro _ _ _ _ h; exact lexEquiv.symm.injective h
      · intro z hz
        refine ⟨lexEquiv z, ?_, Equiv.symm_apply_apply _ z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simp only [wires, UniformGateExpr.eval_relabel, hfinK, Equiv.symm_apply_apply]
        exact hz
    -- Partition `filter P` into the three disjoint blocks `(0,0)`, `(0,1)`, `(1,0)`.
    let S00 := Finset.univ.filter fun z : Fin (K + 2) → Fin N =>
      block00.eval N (fun j b => (x j).testBit b.val) z = true
    let S01 := Finset.univ.filter fun z : Fin (K + 2) → Fin N =>
      block01.eval N (fun j b => (x j).testBit b.val) z = true
    let S10 := Finset.univ.filter fun z : Fin (K + 2) → Fin N =>
      (block10 c).eval N (fun j b => (x j).testBit b.val) z = true
    have hS_union : (Finset.univ.filter fun z : Fin (K + 2) → Fin N => P z) =
        S00 ∪ (S01 ∪ S10) := by
      ext z
      simp [P, wiresBase, S00, S01, S10]
    have hdisj01 : Disjoint S00 S01 := by
      rw [Finset.disjoint_left]
      intro z hz0 hz1
      simp [S00, S01, block00, block01, Finset.mem_filter, Finset.mem_univ, true_and,
        UniformGateExpr.eval_and2, Bool.and_eq_true, hφb00, hφb01] at hz0 hz1
      omega
    have hdisj02 : Disjoint S00 S10 := by
      rw [Finset.disjoint_left]
      intro z hz0 hz2
      simp [S00, S10, block00, block10, Finset.mem_filter, Finset.mem_univ, true_and,
        UniformGateExpr.eval_and2, Bool.and_eq_true, hφb00, hφb10] at hz0 hz2
      omega
    have hdisj12 : Disjoint S01 S10 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp [S01, S10, block01, block10, Finset.mem_filter, Finset.mem_univ, true_and,
        UniformGateExpr.eval_and2, Bool.and_eq_true, hφb01, hφb10] at hz1 hz2
      omega
    have hS00 : S00.card = ∑ u ∈ Finset.range (len (x 0)),
        k (consArg (alpha u) (fun j => x j.succ)) := by
      -- Map `u ∈ range (len (x 0))` with `k = 1` to `z = (0, 0, ..., 0, u)`.
      have hsum_card : ∑ u ∈ Finset.range (len (x 0)),
          k (consArg (alpha u) (fun j => x j.succ)) =
          ((Finset.range (len (x 0))).filter fun u =>
            k (consArg (alpha u) (fun j => x j.succ)) = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle := hf.2.2.1 (consArg (alpha u) (fun j => x j.succ))
        rcases (by omega : k (consArg (alpha u) (fun j => x j.succ)) = 0 ∨
            k (consArg (alpha u) (fun j => x j.succ)) = 1) with h0 | h0 <;> simp [h0]
      rw [hsum_card]
      refine Finset.card_bij (fun z _ => (z (Fin.last (K + 1))).val) ?_ ?_ ?_
      · intro z hz
        simp only [S00, block00, uLtLenX, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, Bool.and_eq_true, eval_foConst_eq, eval_or_eq_true,
          eval_relabel_eq, eval_input_eq, hφb00, hφmid0, hφleX, Function.comp_apply,
          Fin.snoc_last] at hz
        obtain ⟨_, ⟨⟨b, hle, hxb⟩, hk1⟩⟩ := hz
        have hsn_k1 : (Fin.snoc z b : Fin (K + 3) → Fin N) ⟨K + 1, by omega⟩ =
            z (Fin.last (K + 1)) := by
          have hc : (⟨K + 1, by omega⟩ : Fin (K + 3)) = (Fin.last (K + 1)).castSucc := by ext; rfl
          rw [hc, Fin.snoc_castSucc]
        have hsn_k2 : (Fin.snoc z b : Fin (K + 3) → Fin N) ⟨K + 2, by omega⟩ = b := by
          have hc : (⟨K + 2, by omega⟩ : Fin (K + 3)) = Fin.last (K + 2) := rfl
          rw [hc, Fin.snoc_last]
        rw [hsn_k1, hsn_k2] at hle
        have hlt_len : (z (Fin.last (K + 1))).val < len (x 0) := by
          have hb : b.val < len (x 0) := by
            by_contra hge
            have h1 : x 0 < 2 ^ b.val :=
              (lt_two_pow_len (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
            rw [Nat.testBit_lt_two_pow h1] at hxb; cases hxb
          exact lt_of_le_of_lt hle hb
        have hk' := hkBit0 (z (Fin.last (K + 1)))
        change kBit0.eval N (fun j b => (x j).testBit b.val) (fun _ => z (Fin.last (K + 1))) =
          true at hk1
        rw [hk', decide_eq_true_iff] at hk1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_len, hk1⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S00, block00, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst, Bool.and_eq_true,
          decide_eq_true_iff, hφb00, hφmid0] at hz₁ hz₂
        funext i
        apply Fin.ext
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0; rw [hi, hz₁.1.1.1, hz₂.1.1.1]
        · by_cases h1 : i.val = 1
          · have hi : i = 1 := Fin.ext h1; rw [hi, hz₁.1.1.2, hz₂.1.1.2]
          · by_cases hl : i.val = K + 1
            · have hi : i = Fin.last (K + 1) := Fin.ext hl; rw [hi]; exact heq
            · have hm1 := hz₁.1.2 ⟨i.val - 2, by omega⟩
              have hm2 := hz₂.1.2 ⟨i.val - 2, by omega⟩
              have hi : (⟨2 + (i.val - 2), by omega⟩ : Fin (K + 2)) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hi] at hm1 hm2; omega
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have huN : u < N := lt_of_lt_of_le hu.1 (len_le_iff_lt_two_pow.mpr hx0)
        let z : Fin (K + 2) → Fin N := fun i =>
          if i.val = K + 1 then ⟨u, huN⟩ else ⟨0, by omega⟩
        refine ⟨z, ?_, by simp [z]⟩
        simp only [S00, block00, uLtLenX, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, Bool.and_eq_true, eval_foConst_eq, eval_or_eq_true,
          eval_relabel_eq, eval_input_eq, hφb00, hφmid0, hφleX, Function.comp_apply,
          Fin.snoc_last]
        refine ⟨⟨⟨by simp [z], by simp [z]⟩, fun i => by
          simp only [z]; rw [ite_eq_right (by have := i.isLt; omega)]⟩, ?_, ?_⟩
        · have hne : x 0 ≠ 0 := by intro hz; rw [hz, len_zero] at hu; omega
          have hmsb_lt : len (x 0) - 1 < N := by
            have := len_le_iff_lt_two_pow.mpr hx0; have := len_pos_of_ne_zero hne; omega
          refine ⟨⟨len (x 0) - 1, hmsb_lt⟩, ?_, testBit_len_sub_one hne⟩
          have hsn_k1 : (Fin.snoc z ⟨len (x 0) - 1, hmsb_lt⟩ : Fin (K + 3) → Fin N)
              ⟨K + 1, by omega⟩ = z (Fin.last (K + 1)) := by
            have hc : (⟨K + 1, by omega⟩ : Fin (K + 3)) = (Fin.last (K + 1)).castSucc := by ext; rfl
            rw [hc, Fin.snoc_castSucc]
          have hsn_k2 : (Fin.snoc z ⟨len (x 0) - 1, hmsb_lt⟩ : Fin (K + 3) → Fin N)
              ⟨K + 2, by omega⟩ = ⟨len (x 0) - 1, hmsb_lt⟩ := by
            have hc : (⟨K + 2, by omega⟩ : Fin (K + 3)) = Fin.last (K + 2) := rfl
            rw [hc, Fin.snoc_last]
          rw [hsn_k1, hsn_k2]
          change (z (Fin.last (K + 1))).val ≤ len (x 0) - 1
          simp only [z, Fin.val_last, ↓reduceIte]; omega
        · change kBit0.eval N (fun j b => (x j).testBit b.val) (fun _ => z (Fin.last (K + 1))) =
            true
          rw [hkBit0, decide_eq_true_iff]
          simp only [z, Fin.val_last, ↓reduceIte]; exact hu.2
    have hNK_gt : n < N ^ K := by
      have h1 : n < 2 ^ M := lt_two_pow_len n
      have h2 : 2 ^ M ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ K ≤ N ^ K := Nat.pow_le_pow_left (by omega) K
      omega
    have hS01 : S01.card = g (fun j => x j.succ) := by
      have hglt : g (fun j => x j.succ) < n := hf.2.1 _
      have hglt2 : g (fun j => x j.succ) < 2 ^ M := hglt.trans (lt_two_pow_len n)
      rw [← Finset.card_range (g (fun j => x j.succ))]
      refine Finset.card_bij
        (fun z _ => lexRank (fun j : Fin K => z ⟨2 + j.val, by omega⟩)) ?_ ?_ ?_
      · intro z hz
        simp only [S01, block01, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_bigOr, UniformGateExpr.eval_foConst,
          UniformGateExpr.eval_relabel, Bool.and_eq_true, decide_eq_true_iff, hφb01, htailLt] at hz
        obtain ⟨_, v, hveq, hvlt⟩ := hz
        have hev := eval_eqConstExpr hM'pos egW M v.val (g (fun j => x j.succ)) N
          (fun j b => (x j).testBit b.val) hMleNM' hglt2 (v.isLt.trans (lt_two_pow_len n)) hegW
        rw [show z ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _, hev,
          decide_eq_true_iff] at hveq
        rw [Finset.mem_range, hveq]; exact hvlt
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S01, block01, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst, Bool.and_eq_true,
          decide_eq_true_iff, hφb01] at hz₁ hz₂
        have htail : (fun j : Fin K => z₁ ⟨2 + j.val, by omega⟩) =
            (fun j : Fin K => z₂ ⟨2 + j.val, by omega⟩) := lexEquiv.injective (Fin.ext heq)
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0; rw [hi]; exact Fin.ext (by rw [hz₁.1.1, hz₂.1.1])
        · by_cases h1 : i.val = 1
          · have hi : i = 1 := Fin.ext h1; rw [hi]; exact Fin.ext (by rw [hz₁.1.2, hz₂.1.2])
          · have hi := congrFun htail ⟨i.val - 2, by omega⟩
            have hidx : (⟨2 + (i.val - 2), by omega⟩ : Fin (K + 2)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx] at hi
      · intro r hr
        rw [Finset.mem_range] at hr
        have hrK : r < N ^ K := hr.trans (hglt.trans hNK_gt)
        let t : Fin K → Fin N := lexEquiv.symm ⟨r, hrK⟩
        let z : Fin (K + 2) → Fin N := fun i =>
          if h0 : i.val = 0 then ⟨0, by omega⟩
          else if h1 : i.val = 1 then ⟨1, by omega⟩
          else t ⟨i.val - 2, by omega⟩
        have htz : (fun j : Fin K => z ⟨2 + j.val, by omega⟩) = t := by
          funext j; simp only [z]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; ext; dsimp only; omega
        refine ⟨z, ?_, by rw [htz]; simp [t, lexRank]⟩
        simp only [S01, block01, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_bigOr, UniformGateExpr.eval_foConst,
          Bool.and_eq_true, decide_eq_true_iff, hφb01, htailLt, htz]
        refine ⟨⟨by simp [z], by simp [z]⟩, ⟨g (fun j => x j.succ), hglt⟩, ?_, by simp [t, lexRank,
          hr]⟩
        have hev := eval_eqConstExpr hM'pos egW M (g (fun j => x j.succ)) (g (fun j => x j.succ)) N
          (fun j b => (x j).testBit b.val) hMleNM' hglt2 hglt2 hegW
        have hsub : (UniformGateExpr.relabel Fin.elim0
            (eqConstExpr hM'pos egW M (g (fun j => x j.succ)))).eval
            N (fun j b => (x j).testBit b.val) z = true := by
          simpa [Subsingleton.elim (z ∘ Fin.elim0) Fin.elim0] using hev
        exact hsub
    have hS10 : S10.card = (n - c.val) % n := by
      have hblt : (n - c.val) % n < n := Nat.mod_lt _ (by omega)
      rw [← Finset.card_range ((n - c.val) % n)]
      refine Finset.card_bij
        (fun z _ => lexRank (fun j : Fin K => z ⟨2 + j.val, by omega⟩)) ?_ ?_ ?_
      · intro z hz
        simp only [S10, block10, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst, Bool.and_eq_true,
          decide_eq_true_iff, hφb10, htailLt] at hz
        exact Finset.mem_range.mpr hz.2
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S10, block10, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst, Bool.and_eq_true,
          decide_eq_true_iff, hφb10] at hz₁ hz₂
        have htail : (fun j : Fin K => z₁ ⟨2 + j.val, by omega⟩) =
            (fun j : Fin K => z₂ ⟨2 + j.val, by omega⟩) := lexEquiv.injective (Fin.ext heq)
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = 0 := Fin.ext h0; rw [hi]; exact Fin.ext (by rw [hz₁.1.1, hz₂.1.1])
        · by_cases h1 : i.val = 1
          · have hi : i = 1 := Fin.ext h1; rw [hi]; exact Fin.ext (by rw [hz₁.1.2, hz₂.1.2])
          · have hi := congrFun htail ⟨i.val - 2, by omega⟩
            have hidx : (⟨2 + (i.val - 2), by omega⟩ : Fin (K + 2)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx] at hi
      · intro r hr
        rw [Finset.mem_range] at hr
        have hrK : r < N ^ K := hr.trans (hblt.trans hNK_gt)
        let t : Fin K → Fin N := lexEquiv.symm ⟨r, hrK⟩
        let z : Fin (K + 2) → Fin N := fun i =>
          if h0 : i.val = 0 then ⟨1, by omega⟩
          else if h1 : i.val = 1 then ⟨0, by omega⟩
          else t ⟨i.val - 2, by omega⟩
        have htz : (fun j : Fin K => z ⟨2 + j.val, by omega⟩) = t := by
          funext j; simp only [z]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; ext; dsimp only; omega
        refine ⟨z, ?_, by rw [htz]; simp [t, lexRank]⟩
        simp only [S10, block10, Finset.mem_filter, Finset.mem_univ, true_and,
          UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst, Bool.and_eq_true,
          decide_eq_true_iff, hφb10, htailLt, htz]
        exact ⟨⟨by simp [z], by simp [z]⟩, by simp [t, lexRank, hr]⟩
    have hcard_total : (Finset.univ.filter fun z : Fin (K + 2) → Fin N => P z).card =
        (g (fun j => x j.succ) + ∑ u ∈ Finset.range (len (x 0)),
          k (consArg (alpha u) (fun j => x j.succ))) + (n - c.val) % n := by
      rw [hS_union, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01,
        hdisj02⟩),
        Finset.card_union_of_disjoint hdisj12, hS00, hS01, hS10]
      ring
    rw [hcard_eq, hcard_total, hclosed]
    set S := g (fun j => x j.succ) + ∑ u ∈ Finset.range (len (x 0)),
      k (consArg (alpha u) (fun j => x j.succ))
    have hc : c.val < n := c.isLt
    have hmod_iff : (S + (n - c.val) % n) % n = 0 ↔ S % n = c.val := by
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases hc0 : c.val = 0
      · simp [hc0]
      · have hnc : (n - c.val) % n = n - c.val := Nat.mod_eq_of_lt (by omega)
        rw [hnc]
        have hSm := Nat.mod_lt S (by omega : 0 < n)
        constructor
        · intro h
          have hsum_le : S % n + (n - c.val) < 2 * n := by omega
          have h1 : S % n + (n - c.val) = n := by
            by_cases hzero : S % n + (n - c.val) = 0
            · omega
            · have hdvd : n ∣ S % n + (n - c.val) := Nat.dvd_of_mod_eq_zero h
              obtain ⟨q, hq⟩ := hdvd
              have hq1 : q = 1 := by
                rcases q with _ | _ | q
                · simp at hq; omega
                · rfl
                · have : 2 * n ≤ n * (q + 1 + 1) := by nlinarith
                  omega
              rw [hq1, mul_one] at hq
              omega
          omega
        · intro h; rw [h]; rw [Nat.add_sub_of_le hc.le, Nat.mod_self]
    exact hmod_iff
  -- Assemble the output bits from `isResidue`.
  simp only [e, UniformGateExpr.eval_bigOr, UniformGateExpr.eval_and2,
    UniformGateExpr.eval_relabel]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hrankEq : ∀ (j : ℕ), foRealize N (rankEq j) w ↔ lexRank w = j := fun j => by
    have h1 : foRealize N (rankEq j) w ↔
        foRealize N ((emptyTupleInterp M).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j (Term.var (0 : Fin 1))))
          (fun p => w p.2) := by
      let _ := emptyLangStruct (Fin N)
      simp only [rankEq, foRealize_iff_realize, Formula.realize_relabel]; rfl
    rw [h1, foRealize_pullback hMpos _ N (fun _ => w)]
    let _ := emptyLangStruct (Fin (N ^ M))
    let _ : Fact (2 ≤ N ^ M) := ⟨FullTupleInterpretation.two_le_pow (n := N) hMpos⟩
    simp [foRealize_iff_realize, realize_natEq, lexRank]
  have hfx_lt : f x < n := isLengthNODE_lt hf x
  constructor
  · intro htb
    have hrl : lexRank w < M := by
      by_contra hge
      have h1 : f x < 2 ^ lexRank w :=
        (hfx_lt.trans (lt_two_pow_len n)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
      rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
    refine ⟨⟨f x, hfx_lt⟩, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have := hres ⟨f x, hfx_lt⟩
      simpa [Subsingleton.elim (w ∘ Fin.elim0) Fin.elim0] using this
    · rw [decide_eq_true_iff]
      refine ⟨⟨lexRank w, hrl⟩, ?_⟩
      rw [ite_eq_left htb]
      simp only [UniformGateExpr.eval_foConst, decide_eq_true_iff, hrankEq]
  · rintro ⟨c, hc⟩
    rw [Bool.and_eq_true] at hc
    have hfc : f x = c.val := by
      have := hres c
      have h1 := hc.1
      rw [show w ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _,
        this, decide_eq_true_iff] at h1
      exact h1
    rw [decide_eq_true_iff] at hc
    obtain ⟨j, hj⟩ := hc.2
    split_ifs at hj with hcb
    · simp only [UniformGateExpr.eval_foConst, decide_eq_true_iff, hrankEq] at hj
      rw [hfc, hj]; exact hcb
    · simp at hj

/-- `[ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE] ⊆ FAC⁰[n]` for every `n > 1` (soundness direction of Theorems
`theorem:ACCt`, `lemma:3ODE`, `th:FACCn`). -/
theorem inFAC0Mod_of_inAlgNODE {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ}
    (hf : InAlgNODE n f) : InFAC0Mod n f := by
  induction hf with
  | basic hb => exact InUniformClass.of_inFAC0 (inFAC0_of_isBasicB0 hb)
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact InUniformClass.comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact InUniformClass.ode1 ihg ihk hode
  | extraNODE hS _ _ hode ihg ihk =>
    cases hS
    exact InFAC0Mod.nODE hn ihg ihk hode
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

end Papers.arxiv_2605_23805
