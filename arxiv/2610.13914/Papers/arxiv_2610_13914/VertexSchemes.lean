module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_13914.Polytope
public import Papers.arxiv_2610_13914.RestrictedDemand

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Achievability Schemes for the Fourteen Corner Vertices

Constructs explicit $(2, 4, \mathbf{M}_{\mathrm{exp}}, \mathbf{F}, R)$
$\mathcal{D}_{\mathcal{RS}}$-non-private coded caching schemes for all fourteen corner vertices
$V_1, \dots, V_9, V_3', V_4', V_7', V_8', V_9'$ of the two-user, two-file demand-private capacity
polytope when $F_0 = 6q + r$ and $F_1 = 6q$ ($q, r \in \mathbb{N}$), together with
cache-monotonicity and general $m$-way block concatenation for memory-sharing synthesis.

## Main declarations

- `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.castParams`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.monoCache`,
  `Papers.arxiv_2610_13914.RestrictedDemandNonPrivateScheme.sumFin`: parameter
  reindexing, cache-monotone relaxation, and $m$-fold weighted block concatenation.
- `Papers.arxiv_2610_13914.schemeV1`,
  `Papers.arxiv_2610_13914.schemeV2`,
  `Papers.arxiv_2610_13914.schemeV3`,
  `Papers.arxiv_2610_13914.schemeV4`,
  `Papers.arxiv_2610_13914.schemeV5`,
  `Papers.arxiv_2610_13914.schemeV6`: explicit
  $\mathcal{D}_{\mathcal{RS}}$-non-private schemes for the base and non-trivial vertices.
- `Papers.arxiv_2610_13914.exists_vertex_drs_scheme`: unified realization of all
  fourteen vertices `dpVertex` in `RestrictedDemandNonPrivateScheme`.

## Source correspondence

In `results.tex` and `apdx2.tex`:
- Section IV-A (`results.tex`, Tables I–II): `schemeV3` and vertex table.
- Appendix B (`apdx2.tex`, Subsections B.1–B.4 and trivial schemes):
  `schemeV2` ($V_2$), `schemeV3` ($V_3$), `schemeV4` ($V_4$), `schemeV5` ($V_5$), and
  trivial/symmetric counterparts ($V_1, V_6, V_7, V_8, V_9, V_3', V_4', V_7', V_8', V_9'$) in
  `exists_vertex_drs_scheme`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2610_13914

section BitwiseAlgebra

/-- Bitwise exclusive-or on $q$-bit words in `Fin (2 ^ q)`. -/
@[expose] def bxor {q : ℕ} (x y : Fin (2 ^ q)) : Fin (2 ^ q) :=
  ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩

local infixl:70 " ⊻ " => bxor

@[simp] lemma bxor_val {q : ℕ} (x y : Fin (2 ^ q)) :
    (x ⊻ y).1 = x.1 ^^^ y.1 := rfl

lemma bxor_eq_iff {q : ℕ} (x y : Fin (2 ^ q)) :
    x = y ↔ ∀ i : ℕ, x.1.testBit i = y.1.testBit i :=
  ⟨fun h _ => h ▸ rfl, fun h => Fin.ext (Nat.eq_of_testBit_eq h)⟩

/-- Splits a $2s$-bit word into two $s$-bit blocks. -/
@[expose] def splitTwo (s : ℕ) : Fin (2 ^ (2 * s)) ≃ Fin (2 ^ s) × Fin (2 ^ s) :=
  (finCongr (congrArg (2 ^ ·) (two_mul s))).trans (splitBitsEquiv s s)

/-- Splits a $3s$-bit word into three $s$-bit blocks. -/
@[expose] def splitThree (s : ℕ) :
    Fin (2 ^ (3 * s)) ≃ Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s) :=
  (finCongr (congrArg (2 ^ ·) (show 3 * s = s + (s + s) by omega))).trans
    ((splitBitsEquiv s (s + s)).trans (Equiv.prodCongr (Equiv.refl _) (splitBitsEquiv s s)))

/-- Splits a $4s$-bit word into four $s$-bit blocks. -/
@[expose] def splitFour (s : ℕ) :
    Fin (2 ^ (4 * s)) ≃ (Fin (2 ^ s) × Fin (2 ^ s)) × (Fin (2 ^ s) × Fin (2 ^ s)) :=
  (finCongr (congrArg (2 ^ ·) (show 4 * s = 2 * s + 2 * s by omega))).trans
    ((splitBitsEquiv (2 * s) (2 * s)).trans (Equiv.prodCongr (splitTwo s) (splitTwo s)))

/-- Dependent pair selector on `Fin 2` returning `w₀` at `0` and `w₁` at `1`. -/
@[expose] def decFinTwo {F : Fin 2 → ℕ} (w₀ : Fin (2 ^ F 0)) (w₁ : Fin (2 ^ F 1)) (i : Fin 2) :
    Fin (2 ^ F i) :=
  match i with
  | ⟨0, _⟩ => w₀
  | ⟨1, _⟩ => w₁
  | ⟨n + 2, h⟩ => absurd h (by omega)

@[simp] lemma decFinTwo_zero {F : Fin 2 → ℕ} (w₀ : Fin (2 ^ F 0)) (w₁ : Fin (2 ^ F 1)) :
    decFinTwo w₀ w₁ 0 = w₀ := rfl

@[simp] lemma decFinTwo_one {F : Fin 2 → ℕ} (w₀ : Fin (2 ^ F 0)) (w₁ : Fin (2 ^ F 1)) :
    decFinTwo w₀ w₁ 1 = w₁ := rfl

lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · omega

private lemma drsDemandOfPattern_zero_zero (c₀ c₁ : Fin 2) :
    drsDemandOfPattern (c₀, c₁) (expUserEquiv 2 2 (0, 0)) = c₀ := by
  fin_cases c₀ <;> fin_cases c₁ <;> rw [drsDemandOfPattern_expUserEquiv] <;> decide

private lemma drsDemandOfPattern_zero_one (c₀ c₁ : Fin 2) :
    drsDemandOfPattern (c₀, c₁) (expUserEquiv 2 2 (0, 1)) = 1 - c₀ := by
  fin_cases c₀ <;> fin_cases c₁ <;> rw [drsDemandOfPattern_expUserEquiv] <;> decide

private lemma drsDemandOfPattern_one_zero (c₀ c₁ : Fin 2) :
    drsDemandOfPattern (c₀, c₁) (expUserEquiv 2 2 (1, 0)) = c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> rw [drsDemandOfPattern_expUserEquiv] <;> decide

private lemma drsDemandOfPattern_one_one (c₀ c₁ : Fin 2) :
    drsDemandOfPattern (c₀, c₁) (expUserEquiv 2 2 (1, 1)) = 1 - c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> rw [drsDemandOfPattern_expUserEquiv] <;> decide

end BitwiseAlgebra

local infixl:70 " ⊻ " => bxor

section SchemeCombinators

/-- Reindexes cache, file, and rate parameters of a $\mathcal{D}_{\mathcal{RS}}$-non-private
scheme along pointwise equalities. -/
@[expose] def RestrictedDemandNonPrivateScheme.castParams {N K : ℕ} [NeZero N]
    {M₁ M₂ : Fin K → ℕ} {F₁ F₂ : Fin N → ℕ} {R₁ R₂ : ℕ}
    (hM : ∀ k, M₁ k = M₂ k) (hF : ∀ i, F₁ i = F₂ i) (hR : R₁ = R₂)
    (np : RestrictedDemandNonPrivateScheme N K M₁ F₁ R₁) :
    RestrictedDemandNonPrivateScheme N K M₂ F₂ R₂ :=
  let hM_symm : ∀ k, M₂ k = M₁ k := fun k => (hM k).symm
  let hF_symm : ∀ i, F₂ i = F₁ i := fun i => (hF i).symm
  let hMc : ∀ u : Fin (N * K), 2 ^ expCacheSize M₁ u = 2 ^ expCacheSize M₂ u :=
    fun u => congrArg (2 ^ ·) (by simp only [expCacheSize_def, hM])
  let hMc_symm : ∀ u : Fin (N * K), 2 ^ expCacheSize M₂ u = 2 ^ expCacheSize M₁ u :=
    fun u => (hMc u).symm
  let hR2 : 2 ^ R₁ = 2 ^ R₂ := congrArg (2 ^ ·) hR
  let hR2_symm : 2 ^ R₂ = 2 ^ R₁ := hR2.symm
  { cacheEnc := fun u w => (np.cacheEnc u (castFileLibrary hF_symm w)).cast (hMc u)
    deliveryEnc := fun d w => (np.deliveryEnc d (castFileLibrary hF_symm w)).cast hR2
    dec := fun u d x c =>
      (np.dec u d (x.cast hR2_symm) (c.cast (hMc_symm u))).cast (congrArg (2 ^ ·) (hF (d u)))
    dec_eq := fun u w d hd => by
      have hc : ((np.cacheEnc u (castFileLibrary hF_symm w)).cast (hMc u)).cast (hMc_symm u) =
          np.cacheEnc u (castFileLibrary hF_symm w) := by
        ext; simp only [Fin.val_cast]
      have hx : ((np.deliveryEnc d (castFileLibrary hF_symm w)).cast hR2).cast hR2_symm =
          np.deliveryEnc d (castFileLibrary hF_symm w) := by
        ext; simp only [Fin.val_cast]
      have hdec := np.dec_eq u (castFileLibrary hF_symm w) d hd
      ext
      rw [Fin.val_cast, hc, hx, hdec, castFileLibrary_val] }

/-- Cache-size monotonicity for $\mathcal{D}_{\mathcal{RS}}$-non-private schemes: padding each
user's cache from $M_1(k)$ to $M_2(k) \ge M_1(k)$ preserves decodability at the same rate. -/
@[expose] def RestrictedDemandNonPrivateScheme.monoCache {N K : ℕ} [NeZero N]
    {M₁ M₂ : Fin K → ℕ} {F : Fin N → ℕ} {R : ℕ}
    (hM : ∀ k, M₁ k ≤ M₂ k)
    (np : RestrictedDemandNonPrivateScheme N K M₁ F R) :
    RestrictedDemandNonPrivateScheme N K M₂ F R :=
  let hMc : ∀ u : Fin (N * K), 2 ^ expCacheSize M₁ u ≤ 2 ^ expCacheSize M₂ u :=
    fun u => Nat.pow_le_pow_right (by decide) (by simp only [expCacheSize_def]; exact hM _)
  { cacheEnc := fun u w => Fin.castLE (hMc u) (np.cacheEnc u w)
    deliveryEnc := np.deliveryEnc
    dec := fun u d x c =>
      np.dec u d x ⟨c.1 % 2 ^ expCacheSize M₁ u, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    dec_eq := fun u w d hd => by
      have hc :
          (⟨(Fin.castLE (hMc u) (np.cacheEnc u w)).1 % 2 ^ expCacheSize M₁ u,
            Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ expCacheSize M₁ u)) =
            np.cacheEnc u w := by
        ext
        simp only [Fin.val_castLE]
        exact Nat.mod_eq_of_lt (np.cacheEnc u w).2
      rw [hc]
      exact np.dec_eq u w d hd }

/-- $m$-fold weighted block concatenation of $\mathcal{D}_{\mathcal{RS}}$-non-private schemes
sharing common file sizes $\mathbf{F}$. -/
@[expose] def RestrictedDemandNonPrivateScheme.sumFin {N K : ℕ} [NeZero N] {F : Fin N → ℕ}
    (m : ℕ) (M_v : Fin m → Fin K → ℕ) (R_v : Fin m → ℕ) (c : Fin m → ℕ)
    (np : ∀ r : Fin m, RestrictedDemandNonPrivateScheme N K (M_v r) F (R_v r)) :
    RestrictedDemandNonPrivateScheme N K
      (fun k => ∑ r : Fin m, c r * M_v r k)
      (fun i => (∑ r : Fin m, c r) * F i)
      (∑ r : Fin m, c r * R_v r) :=
  Nat.rec
    (motive := fun m =>
      ∀ (M_v : Fin m → Fin K → ℕ) (R_v : Fin m → ℕ) (c : Fin m → ℕ),
        (∀ r : Fin m, RestrictedDemandNonPrivateScheme N K (M_v r) F (R_v r)) →
        RestrictedDemandNonPrivateScheme N K
          (fun k => ∑ r : Fin m, c r * M_v r k)
          (fun i => (∑ r : Fin m, c r) * F i)
          (∑ r : Fin m, c r * R_v r))
    (fun _ _ _ _ =>
      (RestrictedDemandNonPrivateScheme.zero N K).castParams
        (fun k => by simp) (fun i => by simp) (by simp))
    (fun m ih M_v R_v c np =>
      let head := (np 0).nsmul (c 0)
      let tail := ih (fun r => M_v r.succ) (fun r => R_v r.succ) (fun r => c r.succ)
        (fun r => np r.succ)
      (head.append tail).castParams
        (fun k => (Fin.sum_univ_succ (fun r : Fin (m + 1) => c r * M_v r k)).symm)
        (fun i => by
          rw [Fin.sum_univ_succ (fun r : Fin (m + 1) => c r), Nat.add_mul])
        (Fin.sum_univ_succ (fun r : Fin (m + 1) => c r * R_v r)).symm)
    m M_v R_v c np

end SchemeCombinators

section ExplicitVertices

/-- Uncoded broadcast vertex scheme $(0, 0, F_0 + F_1)$ with zero cache memory at every virtual
user. -/
@[expose] def schemeV1 (F : Fin 2 → ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![0, 0] F (F 0 + F 1) :=
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun _ _ _ => 0)
    (deliveryEnc := fun _ w => (splitBitsEquiv (F 0) (F 1)).symm (w 0, w 1))
    (dec := fun k j d x _ =>
      let p := splitBitsEquiv (F 0) (F 1) x
      decFinTwo p.1 p.2 (d (expUserEquiv 2 2 (k, j))))
    (dec_eq := fun k j w d _ => by
      dsimp only
      rw [Equiv.apply_symm_apply]
      rcases fin_two_eq_zero_or_one (d (expUserEquiv 2 2 (k, j))) with hd | hd <;>
        rw [hd] <;> rfl)

/-- Full-cache vertex scheme $(F_0 + F_1, F_0 + F_1, 0)$ storing both files at every virtual user
with zero transmission rate. -/
@[expose] def schemeV6 (F : Fin 2 → ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![F 0 + F 1, F 0 + F 1] F 0 :=
  let hM : ∀ k : Fin 2, 2 ^ (F 0 + F 1) = 2 ^ ((![F 0 + F 1, F 0 + F 1] : Fin 2 → ℕ) k) :=
    fun k => by fin_cases k <;> rfl
  let hM_symm : ∀ k : Fin 2, 2 ^ ((![F 0 + F 1, F 0 + F 1] : Fin 2 → ℕ) k) = 2 ^ (F 0 + F 1) :=
    fun k => (hM k).symm
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun k _ w => ((splitBitsEquiv (F 0) (F 1)).symm (w 0, w 1)).cast (hM k))
    (deliveryEnc := fun _ _ => 0)
    (dec := fun k j d _ c =>
      let p := splitBitsEquiv (F 0) (F 1) (c.cast (hM_symm k))
      decFinTwo p.1 p.2 (d (expUserEquiv 2 2 (k, j))))
    (dec_eq := fun k j w d _ => by
      have hc : (((splitBitsEquiv (F 0) (F 1)).symm (w 0, w 1)).cast (hM k)).cast (hM_symm k) =
          (splitBitsEquiv (F 0) (F 1)).symm (w 0, w 1) := by
        ext; simp only [Fin.val_cast]
      dsimp only
      rw [hc, Equiv.apply_symm_apply]
      rcases fin_two_eq_zero_or_one (d (expUserEquiv 2 2 (k, j))) with hd | hd <;>
        rw [hd] <;> rfl)

/-- Asymmetric two-way core-splitting $\mathcal{D}_{\mathcal{RS}}$-non-private scheme at
$(M_0, M_1, R) = (3q, 6q, 6q + r) = (\tfrac{1}{2} F_1, F_1, F_0)$ for $F_0 = 6q + r$ and
$F_1 = 6q$, using XOR cache placement and uncoded broadcast of the $r$-bit remainder. -/
@[expose] def schemeV3 (q r : ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![3 * q, 6 * q] ![6 * q + r, 6 * q] (6 * q + r) :=
  let s := 3 * q
  let F : Fin 2 → ℕ := ![6 * q + r, 6 * q]
  let hF0 : F 0 = 2 * s + r := by dsimp [F, s]; omega
  let hF1 : F 1 = 2 * s := by dsimp [F, s]; omega
  let splitA : Fin (2 ^ F 0) → (Fin (2 ^ s) × Fin (2 ^ s)) × Fin (2 ^ r) := fun w0 =>
    let p := splitBitsEquiv (2 * s) r (w0.cast (congrArg (2 ^ ·) hF0))
    (splitTwo s p.1, p.2)
  let mkA : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ r) → Fin (2 ^ F 0) := fun a1 a2 arem =>
    ((splitBitsEquiv (2 * s) r).symm ((splitTwo s).symm (a1, a2), arem)).cast
      (congrArg (2 ^ ·) hF0.symm)
  let splitB : Fin (2 ^ F 1) → Fin (2 ^ s) × Fin (2 ^ s) := fun w1 =>
    splitTwo s (w1.cast (congrArg (2 ^ ·) hF1))
  let mkB : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ F 1) := fun b1 b2 =>
    ((splitTwo s).symm (b1, b2)).cast (congrArg (2 ^ ·) hF1.symm)
  let hM0 : 2 ^ s = 2 ^ ((![3 * q, 6 * q] : Fin 2 → ℕ) 0) :=
    congrArg (2 ^ ·) (by dsimp [s])
  let hM0_symm : 2 ^ ((![3 * q, 6 * q] : Fin 2 → ℕ) 0) = 2 ^ s := hM0.symm
  let hM1 : 2 ^ (2 * s) = 2 ^ ((![3 * q, 6 * q] : Fin 2 → ℕ) 1) :=
    congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hM1_symm : 2 ^ ((![3 * q, 6 * q] : Fin 2 → ℕ) 1) = 2 ^ (2 * s) := hM1.symm
  let hR : 2 ^ (2 * s + r) = 2 ^ (6 * q + r) := congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hR_symm : 2 ^ (6 * q + r) = 2 ^ (2 * s + r) := hR.symm
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun k j w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      match k with
      | ⟨0, _⟩ =>
          let blk := match j with
            | ⟨0, _⟩ => a.1.1 ⊻ b.1
            | ⟨1, _⟩ => a.1.2 ⊻ b.2
            | ⟨n + 2, h⟩ => absurd h (by omega)
          blk.cast hM0
      | ⟨1, _⟩ => ((splitTwo s).symm (a.1.1 ⊻ a.1.2, b.1 ⊻ b.2)).cast hM1
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (deliveryEnc := fun d w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let core := match d (expUserEquiv 2 2 (0, 0)) with
        | ⟨0, _⟩ => (a.1.2, b.1)
        | ⟨1, _⟩ => (a.1.1, b.2)
        | ⟨n + 2, h⟩ => absurd h (by omega)
      ((splitBitsEquiv (2 * s) r).symm ((splitTwo s).symm core, a.2)).cast hR)
    (dec := fun k j d x c =>
      let tx := splitBitsEquiv (2 * s) r (x.cast hR_symm)
      let t := splitTwo s tx.1
      let arem := tx.2
      let c0 := d (expUserEquiv 2 2 (0, 0))
      match k with
      | ⟨0, _⟩ =>
          let ck : Fin (2 ^ s) := c.cast hM0_symm
          match j with
          | ⟨0, _⟩ =>
              match c0 with
              | ⟨0, _⟩ => decFinTwo (mkA (ck ⊻ t.2) t.1 arem) 0 (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩ => decFinTwo 0 (mkB (ck ⊻ t.1) t.2) (d (expUserEquiv 2 2 (0, 0)))
              | ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0 with
              | ⟨0, _⟩ => decFinTwo 0 (mkB t.2 (ck ⊻ t.1)) (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩ => decFinTwo (mkA t.1 (ck ⊻ t.2) arem) 0 (d (expUserEquiv 2 2 (0, 1)))
              | ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨1, _⟩ =>
          let cp := splitTwo s (c.cast hM1_symm)
          let c1 := d (expUserEquiv 2 2 (1, 0))
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (cp.1 ⊻ t.1) t.1 arem) 0 (d (expUserEquiv 2 2 (1, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB t.2 (cp.2 ⊻ t.2)) (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA t.1 (cp.1 ⊻ t.1) arem) 0 (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB (cp.2 ⊻ t.2) t.2) (d (expUserEquiv 2 2 (1, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB t.2 (cp.2 ⊻ t.2)) (d (expUserEquiv 2 2 (1, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (cp.1 ⊻ t.1) t.1 arem) 0 (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (cp.2 ⊻ t.2) t.2) (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA t.1 (cp.1 ⊻ t.1) arem) 0 (d (expUserEquiv 2 2 (1, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (dec_eq := fun k j w d hd => by
      have hmkA : ∀ a1 a2 arem,
          a1 = (splitA (w 0)).1.1 → a2 = (splitA (w 0)).1.2 → arem = (splitA (w 0)).2 →
          mkA a1 a2 arem = w 0 := by
        intro a1 a2 arem h1 h2 h3
        subst h1; subst h2; subst h3
        dsimp only [mkA, splitA]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hmkB : ∀ b1 b2,
          b1 = (splitB (w 1)).1 → b2 = (splitB (w 1)).2 → mkB b1 b2 = w 1 := by
        intro b1 b2 h1 h2
        subst h1; subst h2
        dsimp only [mkB, splitB]
        rw [Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hcastR : ∀ y : Fin (2 ^ (2 * s + r)), (y.cast hR).cast hR_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM0 : ∀ y : Fin (2 ^ s), (y.cast hM0).cast hM0_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM1 : ∀ y : Fin (2 ^ (2 * s)), (y.cast hM1).cast hM1_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have h10 : (1 : Fin 2) - 0 = 1 := rfl
      have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [isRestrictedDemand_fin_two_iff] at hd
      obtain ⟨⟨c₀, c₁⟩, rfl⟩ := hd
      rcases fin_two_eq_zero_or_one k with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₀ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₁ with rfl | rfl <;>
        · simp only [drsDemandOfPattern_zero_zero, drsDemandOfPattern_one_zero,
            hcastR, hcastM0, hcastM1, Equiv.apply_symm_apply]
          first
          | rw [drsDemandOfPattern_zero_zero]
          | rw [drsDemandOfPattern_zero_one, h10]
          | rw [drsDemandOfPattern_zero_one, h11]
          | rw [drsDemandOfPattern_one_zero]
          | rw [drsDemandOfPattern_one_one, h10]
          | rw [drsDemandOfPattern_one_one, h11]
          first
          | rw [decFinTwo_zero]
          | rw [decFinTwo_one]
          first
          | refine hmkA _ _ _ ?_ ?_ rfl <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.testBit i = u2;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.testBit i = v2;
                  decide +revert))
          | refine hmkB _ _ ?_ ?_ <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.testBit i = u2;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.testBit i = v2;
                  decide +revert)))

/-- Asymmetric two-way core-splitting $\mathcal{D}_{\mathcal{RS}}$-non-private scheme at
$(M_0, M_1, R) = (6q + r, 9q + r, 3q) = (F_0, F_0 + \tfrac{1}{2} F_1, \tfrac{1}{2} F_1)$ for
$F_0 = 6q + r$ and $F_1 = 6q$, caching the $r$-bit remainder $A_{\mathrm{rem}}$ together with
two-way coded core blocks. -/
@[expose] def schemeV4 (q r : ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![6 * q + r, 9 * q + r] ![6 * q + r, 6 * q] (3 * q) :=
  let s := 3 * q
  let F : Fin 2 → ℕ := ![6 * q + r, 6 * q]
  let hF0 : F 0 = 2 * s + r := by dsimp [F, s]; omega
  let hF1 : F 1 = 2 * s := by dsimp [F, s]; omega
  let splitA : Fin (2 ^ F 0) → (Fin (2 ^ s) × Fin (2 ^ s)) × Fin (2 ^ r) := fun w0 =>
    let p := splitBitsEquiv (2 * s) r (w0.cast (congrArg (2 ^ ·) hF0))
    (splitTwo s p.1, p.2)
  let mkA : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ r) → Fin (2 ^ F 0) := fun a1 a2 arem =>
    ((splitBitsEquiv (2 * s) r).symm ((splitTwo s).symm (a1, a2), arem)).cast
      (congrArg (2 ^ ·) hF0.symm)
  let splitB : Fin (2 ^ F 1) → Fin (2 ^ s) × Fin (2 ^ s) := fun w1 =>
    splitTwo s (w1.cast (congrArg (2 ^ ·) hF1))
  let mkB : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ F 1) := fun b1 b2 =>
    ((splitTwo s).symm (b1, b2)).cast (congrArg (2 ^ ·) hF1.symm)
  let hM0 : 2 ^ (2 * s + r) = 2 ^ ((![6 * q + r, 9 * q + r] : Fin 2 → ℕ) 0) :=
    congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hM0_symm : 2 ^ ((![6 * q + r, 9 * q + r] : Fin 2 → ℕ) 0) = 2 ^ (2 * s + r) := hM0.symm
  let hM1 : 2 ^ (3 * s + r) = 2 ^ ((![6 * q + r, 9 * q + r] : Fin 2 → ℕ) 1) :=
    congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hM1_symm : 2 ^ ((![6 * q + r, 9 * q + r] : Fin 2 → ℕ) 1) = 2 ^ (3 * s + r) := hM1.symm
  let hR : 2 ^ s = 2 ^ (3 * q) := congrArg (2 ^ ·) (by dsimp [s])
  let hR_symm : 2 ^ (3 * q) = 2 ^ s := hR.symm
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun k j w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      match k with
      | ⟨0, _⟩ =>
          let core := match j with
            | ⟨0, _⟩ => (a.1.1, b.2)
            | ⟨1, _⟩ => (a.1.2, b.1)
            | ⟨n + 2, h⟩ => absurd h (by omega)
          ((splitBitsEquiv (2 * s) r).symm ((splitTwo s).symm core, a.2)).cast hM0
      | ⟨1, _⟩ =>
          ((splitBitsEquiv (3 * s) r).symm
            ((splitThree s).symm (b.1, b.2, a.1.1 ⊻ a.1.2), a.2)).cast hM1
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (deliveryEnc := fun d w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let blk := match d (expUserEquiv 2 2 (0, 0)) with
        | ⟨0, _⟩ => a.1.2 ⊻ b.2
        | ⟨1, _⟩ => a.1.1 ⊻ b.1
        | ⟨n + 2, h⟩ => absurd h (by omega)
      blk.cast hR)
    (dec := fun k j d x c =>
      let t : Fin (2 ^ s) := x.cast hR_symm
      let c0 := d (expUserEquiv 2 2 (0, 0))
      match k with
      | ⟨0, _⟩ =>
          let cp := splitBitsEquiv (2 * s) r (c.cast hM0_symm)
          let ccore := splitTwo s cp.1
          let arem := cp.2
          match j with
          | ⟨0, _⟩ =>
              match c0 with
              | ⟨0, _⟩ => decFinTwo (mkA ccore.1 (t ⊻ ccore.2) arem) 0
                  (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩ => decFinTwo 0 (mkB (t ⊻ ccore.1) ccore.2)
                  (d (expUserEquiv 2 2 (0, 0)))
              | ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0 with
              | ⟨0, _⟩ => decFinTwo 0 (mkB ccore.2 (t ⊻ ccore.1))
                  (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩ => decFinTwo (mkA (t ⊻ ccore.2) ccore.1 arem) 0
                  (d (expUserEquiv 2 2 (0, 1)))
              | ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨1, _⟩ =>
          let cp := splitBitsEquiv (3 * s) r (c.cast hM1_symm)
          let ccore := splitThree s cp.1
          let arem := cp.2
          let b1 := ccore.1
          let b2 := ccore.2.1
          let ca := ccore.2.2
          let c1 := d (expUserEquiv 2 2 (1, 0))
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (ca ⊻ (t ⊻ b2)) (t ⊻ b2) arem) 0 (d (expUserEquiv 2 2 (1, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB b1 b2) (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (t ⊻ b1) (ca ⊻ (t ⊻ b1)) arem) 0 (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB b1 b2) (d (expUserEquiv 2 2 (1, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB b1 b2) (d (expUserEquiv 2 2 (1, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (ca ⊻ (t ⊻ b2)) (t ⊻ b2) arem) 0 (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB b1 b2) (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (t ⊻ b1) (ca ⊻ (t ⊻ b1)) arem) 0 (d (expUserEquiv 2 2 (1, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (dec_eq := fun k j w d hd => by
      have hmkA : ∀ a1 a2 arem,
          a1 = (splitA (w 0)).1.1 → a2 = (splitA (w 0)).1.2 → arem = (splitA (w 0)).2 →
          mkA a1 a2 arem = w 0 := by
        intro a1 a2 arem h1 h2 h3
        subst h1; subst h2; subst h3
        dsimp only [mkA, splitA]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hmkB : ∀ b1 b2,
          b1 = (splitB (w 1)).1 → b2 = (splitB (w 1)).2 → mkB b1 b2 = w 1 := by
        intro b1 b2 h1 h2
        subst h1; subst h2
        dsimp only [mkB, splitB]
        rw [Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hcastR : ∀ y : Fin (2 ^ s), (y.cast hR).cast hR_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM0 : ∀ y : Fin (2 ^ (2 * s + r)), (y.cast hM0).cast hM0_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM1 : ∀ y : Fin (2 ^ (3 * s + r)), (y.cast hM1).cast hM1_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have h10 : (1 : Fin 2) - 0 = 1 := rfl
      have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [isRestrictedDemand_fin_two_iff] at hd
      obtain ⟨⟨c₀, c₁⟩, rfl⟩ := hd
      rcases fin_two_eq_zero_or_one k with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₀ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₁ with rfl | rfl <;>
        · simp only [drsDemandOfPattern_zero_zero, drsDemandOfPattern_one_zero,
            hcastR, hcastM0, hcastM1, Equiv.apply_symm_apply]
          first
          | rw [drsDemandOfPattern_zero_zero]
          | rw [drsDemandOfPattern_zero_one, h10]
          | rw [drsDemandOfPattern_zero_one, h11]
          | rw [drsDemandOfPattern_one_zero]
          | rw [drsDemandOfPattern_one_one, h10]
          | rw [drsDemandOfPattern_one_one, h11]
          first
          | rw [decFinTwo_zero]
          | rw [decFinTwo_one]
          first
          | refine hmkA _ _ _ ?_ ?_ rfl <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.testBit i = u2;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.testBit i = v2;
                  decide +revert))
          | refine hmkB _ _ ?_ ?_ <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.testBit i = u2;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.testBit i = v2;
                  decide +revert)))

/-- Symmetric three-way core-splitting $\mathcal{D}_{\mathcal{RS}}$-non-private scheme at
$(M_0, M_1, R) = (2q, 2q, 8q + r) = (\tfrac{1}{3} F_1, \tfrac{1}{3} F_1, F_0 + \tfrac{1}{3} F_1)$
for $F_0 = 6q + r$ and $F_1 = 6q$, using single-block XOR caches and four-block core broadcasts
plus the $r$-bit remainder. -/
@[expose] def schemeV2 (q r : ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![2 * q, 2 * q] ![6 * q + r, 6 * q] (8 * q + r) :=
  let s := 2 * q
  let F : Fin 2 → ℕ := ![6 * q + r, 6 * q]
  let hF0 : F 0 = 3 * s + r := by dsimp [F, s]; omega
  let hF1 : F 1 = 3 * s := by dsimp [F, s]; omega
  let splitA : Fin (2 ^ F 0) → (Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s)) × Fin (2 ^ r) :=
    fun w0 =>
      let p := splitBitsEquiv (3 * s) r (w0.cast (congrArg (2 ^ ·) hF0))
      (splitThree s p.1, p.2)
  let mkA : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ r) → Fin (2 ^ F 0) :=
    fun a1 a2 a3 arem =>
      ((splitBitsEquiv (3 * s) r).symm ((splitThree s).symm (a1, a2, a3), arem)).cast
        (congrArg (2 ^ ·) hF0.symm)
  let splitB : Fin (2 ^ F 1) → Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s) := fun w1 =>
    splitThree s (w1.cast (congrArg (2 ^ ·) hF1))
  let mkB : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ F 1) := fun b1 b2 b3 =>
    ((splitThree s).symm (b1, b2, b3)).cast (congrArg (2 ^ ·) hF1.symm)
  let hM0 : 2 ^ s = 2 ^ ((![2 * q, 2 * q] : Fin 2 → ℕ) 0) := congrArg (2 ^ ·) (by dsimp [s])
  let hM0_symm : 2 ^ ((![2 * q, 2 * q] : Fin 2 → ℕ) 0) = 2 ^ s := hM0.symm
  let hM1 : 2 ^ s = 2 ^ ((![2 * q, 2 * q] : Fin 2 → ℕ) 1) := congrArg (2 ^ ·) (by dsimp [s])
  let hM1_symm : 2 ^ ((![2 * q, 2 * q] : Fin 2 → ℕ) 1) = 2 ^ s := hM1.symm
  let hR : 2 ^ (4 * s + r) = 2 ^ (8 * q + r) := congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hR_symm : 2 ^ (8 * q + r) = 2 ^ (4 * s + r) := hR.symm
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun k j w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let a1 := a.1.1; let a2 := a.1.2.1; let a3 := a.1.2.2
      let b1 := b.1; let b2 := b.2.1; let b3 := b.2.2
      match k with
      | ⟨0, _⟩ =>
          let blk := match j with
            | ⟨0, _⟩ => a1 ⊻ b1
            | ⟨1, _⟩ => a3 ⊻ b3
            | ⟨n + 2, h⟩ => absurd h (by omega)
          blk.cast hM0
      | ⟨1, _⟩ =>
          let blk := match j with
            | ⟨0, _⟩ => a2 ⊻ b2
            | ⟨1, _⟩ => a1 ⊻ a2 ⊻ a3 ⊻ b1 ⊻ b2 ⊻ b3
            | ⟨n + 2, h⟩ => absurd h (by omega)
          blk.cast hM1
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (deliveryEnc := fun d w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let a1 := a.1.1; let a2 := a.1.2.1; let a3 := a.1.2.2
      let b1 := b.1; let b2 := b.2.1; let b3 := b.2.2
      let c0 := d (expUserEquiv 2 2 (0, 0))
      let c1 := d (expUserEquiv 2 2 (1, 0))
      let core := match c0, c1 with
        | ⟨0, _⟩, ⟨0, _⟩ => ((b1, b2), (a3, a1 ⊻ a2 ⊻ a3))
        | ⟨0, _⟩, ⟨1, _⟩ => ((a2, a3), (b1, b1 ⊻ b2 ⊻ b3))
        | ⟨1, _⟩, ⟨0, _⟩ => ((b2, b3), (a1, a1 ⊻ a2 ⊻ a3))
        | ⟨1, _⟩, ⟨1, _⟩ => ((a1, a2), (b3, b1 ⊻ b2 ⊻ b3))
        | ⟨n + 2, h⟩, _ => absurd h (by omega)
        | _, ⟨n + 2, h⟩ => absurd h (by omega)
      ((splitBitsEquiv (4 * s) r).symm ((splitFour s).symm core, a.2)).cast hR)
    (dec := fun k j d x c =>
      let tx := splitBitsEquiv (4 * s) r (x.cast hR_symm)
      let t := splitFour s tx.1
      let t1 := t.1.1; let t2 := t.1.2; let t3 := t.2.1; let t4 := t.2.2
      let arem := tx.2
      let c0 := d (expUserEquiv 2 2 (0, 0))
      let c1 := d (expUserEquiv 2 2 (1, 0))
      match k with
      | ⟨0, _⟩ =>
          let ck : Fin (2 ^ s) := c.cast hM0_symm
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (ck ⊻ t1) (t4 ⊻ (ck ⊻ t1) ⊻ t3) t3 arem) 0
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (ck ⊻ t3) t1 t2 arem) 0
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (ck ⊻ t3) t1 t2)
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB (ck ⊻ t1) (t4 ⊻ (ck ⊻ t1) ⊻ t3) t3)
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB t1 t2 (ck ⊻ t3))
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB t3 (t4 ⊻ t3 ⊻ (ck ⊻ t2)) (ck ⊻ t2))
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA t3 (t4 ⊻ t3 ⊻ (ck ⊻ t2)) (ck ⊻ t2) arem) 0
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA t1 t2 (ck ⊻ t3) arem) 0
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨1, _⟩ =>
          let ck : Fin (2 ^ s) := c.cast hM1_symm
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (t4 ⊻ (ck ⊻ t2) ⊻ t3) (ck ⊻ t2) t3 arem) 0
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB t3 (ck ⊻ t1) (t4 ⊻ t3 ⊻ (ck ⊻ t1)))
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA t3 (ck ⊻ t1) (t4 ⊻ t3 ⊻ (ck ⊻ t1)) arem) 0
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB (t4 ⊻ (ck ⊻ t2) ⊻ t3) (ck ⊻ t2) t3)
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB t1 t2 (ck ⊻ t4 ⊻ t1 ⊻ t2))
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (ck ⊻ t4 ⊻ t1 ⊻ t2) t1 t2 arem) 0
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (ck ⊻ t4 ⊻ t1 ⊻ t2) t1 t2)
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA t1 t2 (ck ⊻ t4 ⊻ t1 ⊻ t2) arem) 0
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (dec_eq := fun k j w d hd => by
      have hmkA : ∀ a1 a2 a3 arem,
          a1 = (splitA (w 0)).1.1 → a2 = (splitA (w 0)).1.2.1 →
          a3 = (splitA (w 0)).1.2.2 → arem = (splitA (w 0)).2 →
          mkA a1 a2 a3 arem = w 0 := by
        intro a1 a2 a3 arem h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4
        dsimp only [mkA, splitA]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hmkB : ∀ b1 b2 b3,
          b1 = (splitB (w 1)).1 → b2 = (splitB (w 1)).2.1 →
          b3 = (splitB (w 1)).2.2 → mkB b1 b2 b3 = w 1 := by
        intro b1 b2 b3 h1 h2 h3
        subst h1; subst h2; subst h3
        dsimp only [mkB, splitB]
        rw [Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hcastR : ∀ y : Fin (2 ^ (4 * s + r)), (y.cast hR).cast hR_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM0 : ∀ y : Fin (2 ^ s), (y.cast hM0).cast hM0_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM1 : ∀ y : Fin (2 ^ s), (y.cast hM1).cast hM1_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have h10 : (1 : Fin 2) - 0 = 1 := rfl
      have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [isRestrictedDemand_fin_two_iff] at hd
      obtain ⟨⟨c₀, c₁⟩, rfl⟩ := hd
      rcases fin_two_eq_zero_or_one k with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₀ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₁ with rfl | rfl <;>
        · simp only [drsDemandOfPattern_zero_zero, drsDemandOfPattern_one_zero,
            hcastR, hcastM0, hcastM1, Equiv.apply_symm_apply]
          first
          | rw [drsDemandOfPattern_zero_zero]
          | rw [drsDemandOfPattern_zero_one, h10]
          | rw [drsDemandOfPattern_zero_one, h11]
          | rw [drsDemandOfPattern_one_zero]
          | rw [drsDemandOfPattern_one_one, h10]
          | rw [drsDemandOfPattern_one_one, h11]
          first
          | rw [decFinTwo_zero]
          | rw [decFinTwo_one]
          first
          | refine hmkA _ _ _ _ ?_ ?_ ?_ rfl <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.1.testBit i = u2;
                  generalize (splitA (w 0)).1.2.2.1.testBit i = u3;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.1.testBit i = v2;
                  generalize (splitB (w 1)).2.2.1.testBit i = v3;
                  decide +revert))
          | refine hmkB _ _ _ ?_ ?_ ?_ <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.1.testBit i = u2;
                  generalize (splitA (w 0)).1.2.2.1.testBit i = u3;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.1.testBit i = v2;
                  generalize (splitB (w 1)).2.2.1.testBit i = v3;
                  decide +revert)))

/-- Symmetric high-cache three-way core-splitting $\mathcal{D}_{\mathcal{RS}}$-non-private scheme
at $(M_0, M_1, R) = (8q + r, 8q + r, 2q) = (F_0 + \tfrac{1}{3} F_1, F_0 + \tfrac{1}{3} F_1,
\tfrac{1}{3} F_1)$ for $F_0 = 6q + r$ and $F_1 = 6q$, caching $A_{\mathrm{rem}}$ plus four
three-way coded core blocks and broadcasting a single coded core block. -/
@[expose] def schemeV5 (q r : ℕ) :
    RestrictedDemandNonPrivateScheme 2 2 ![8 * q + r, 8 * q + r] ![6 * q + r, 6 * q] (2 * q) :=
  let s := 2 * q
  let F : Fin 2 → ℕ := ![6 * q + r, 6 * q]
  let hF0 : F 0 = 3 * s + r := by dsimp [F, s]; omega
  let hF1 : F 1 = 3 * s := by dsimp [F, s]; omega
  let splitA : Fin (2 ^ F 0) → (Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s)) × Fin (2 ^ r) :=
    fun w0 =>
      let p := splitBitsEquiv (3 * s) r (w0.cast (congrArg (2 ^ ·) hF0))
      (splitThree s p.1, p.2)
  let mkA : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ r) → Fin (2 ^ F 0) :=
    fun a1 a2 a3 arem =>
      ((splitBitsEquiv (3 * s) r).symm ((splitThree s).symm (a1, a2, a3), arem)).cast
        (congrArg (2 ^ ·) hF0.symm)
  let splitB : Fin (2 ^ F 1) → Fin (2 ^ s) × Fin (2 ^ s) × Fin (2 ^ s) := fun w1 =>
    splitThree s (w1.cast (congrArg (2 ^ ·) hF1))
  let mkB : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ F 1) := fun b1 b2 b3 =>
    ((splitThree s).symm (b1, b2, b3)).cast (congrArg (2 ^ ·) hF1.symm)
  let hM0 : 2 ^ (4 * s + r) = 2 ^ ((![8 * q + r, 8 * q + r] : Fin 2 → ℕ) 0) :=
    congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hM0_symm : 2 ^ ((![8 * q + r, 8 * q + r] : Fin 2 → ℕ) 0) = 2 ^ (4 * s + r) := hM0.symm
  let hM1 : 2 ^ (4 * s + r) = 2 ^ ((![8 * q + r, 8 * q + r] : Fin 2 → ℕ) 1) :=
    congrArg (2 ^ ·) (by dsimp [s]; omega)
  let hM1_symm : 2 ^ ((![8 * q + r, 8 * q + r] : Fin 2 → ℕ) 1) = 2 ^ (4 * s + r) := hM1.symm
  let hR : 2 ^ s = 2 ^ (2 * q) := congrArg (2 ^ ·) (by dsimp [s])
  let hR_symm : 2 ^ (2 * q) = 2 ^ s := hR.symm
  RestrictedDemandNonPrivateScheme.ofProd
    (cacheEnc := fun k j w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let a1 := a.1.1; let a2 := a.1.2.1; let a3 := a.1.2.2
      let b1 := b.1; let b2 := b.2.1; let b3 := b.2.2
      match k with
      | ⟨0, _⟩ =>
          let core := match j with
            | ⟨0, _⟩ => ((a2, a1 ⊻ a3), (b1, b3))
            | ⟨1, _⟩ => ((a1, a3), (b2, b1 ⊻ b3))
            | ⟨n + 2, h⟩ => absurd h (by omega)
          ((splitBitsEquiv (4 * s) r).symm ((splitFour s).symm core, a.2)).cast hM0
      | ⟨1, _⟩ =>
          let core := match j with
            | ⟨0, _⟩ => ((a3, a1 ⊻ a2), (b1, b2))
            | ⟨1, _⟩ => ((a1, a2), (b3, b1 ⊻ b2))
            | ⟨n + 2, h⟩ => absurd h (by omega)
          ((splitBitsEquiv (4 * s) r).symm ((splitFour s).symm core, a.2)).cast hM1
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (deliveryEnc := fun d w =>
      let a := splitA (w 0)
      let b := splitB (w 1)
      let a1 := a.1.1; let a2 := a.1.2.1; let a3 := a.1.2.2
      let b1 := b.1; let b2 := b.2.1; let b3 := b.2.2
      let c0 := d (expUserEquiv 2 2 (0, 0))
      let c1 := d (expUserEquiv 2 2 (1, 0))
      let blk := match c0, c1 with
        | ⟨0, _⟩, ⟨0, _⟩ => a1 ⊻ b1
        | ⟨0, _⟩, ⟨1, _⟩ => a3 ⊻ b3
        | ⟨1, _⟩, ⟨0, _⟩ => a2 ⊻ b2
        | ⟨1, _⟩, ⟨1, _⟩ => a1 ⊻ a2 ⊻ a3 ⊻ b1 ⊻ b2 ⊻ b3
        | ⟨n + 2, h⟩, _ => absurd h (by omega)
        | _, ⟨n + 2, h⟩ => absurd h (by omega)
      blk.cast hR)
    (dec := fun k j d x c =>
      let t : Fin (2 ^ s) := x.cast hR_symm
      let c0 := d (expUserEquiv 2 2 (0, 0))
      let c1 := d (expUserEquiv 2 2 (1, 0))
      match k with
      | ⟨0, _⟩ =>
          let cp := splitBitsEquiv (4 * s) r (c.cast hM0_symm)
          let cc := splitFour s cp.1
          let c1_b := cc.1.1; let c2_b := cc.1.2; let c3_b := cc.2.1; let c4_b := cc.2.2
          let arem := cp.2
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (t ⊻ c3_b) c1_b (c2_b ⊻ (t ⊻ c3_b)) arem) 0
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA (c2_b ⊻ (t ⊻ c4_b)) c1_b (t ⊻ c4_b) arem) 0
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB c3_b (t ⊻ c1_b) c4_b)
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB c3_b (t ⊻ c1_b ⊻ c2_b ⊻ c3_b ⊻ c4_b) c4_b)
                    (d (expUserEquiv 2 2 (0, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (t ⊻ c1_b) c3_b (c4_b ⊻ (t ⊻ c1_b)))
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB (c4_b ⊻ (t ⊻ c2_b)) c3_b (t ⊻ c2_b))
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA c1_b (t ⊻ c3_b) c2_b arem) 0
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA c1_b (t ⊻ c1_b ⊻ c2_b ⊻ c3_b ⊻ c4_b) c2_b arem) 0
                    (d (expUserEquiv 2 2 (0, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨1, _⟩ =>
          let cp := splitBitsEquiv (4 * s) r (c.cast hM1_symm)
          let cc := splitFour s cp.1
          let c1_b := cc.1.1; let c2_b := cc.1.2; let c3_b := cc.2.1; let c4_b := cc.2.2
          let arem := cp.2
          match j with
          | ⟨0, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (t ⊻ c3_b) (c2_b ⊻ (t ⊻ c3_b)) c1_b arem) 0
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB c3_b c4_b (t ⊻ c1_b))
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo (mkA (c2_b ⊻ (t ⊻ c4_b)) (t ⊻ c4_b) c1_b arem) 0
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo 0 (mkB c3_b c4_b (t ⊻ c1_b ⊻ c2_b ⊻ c3_b ⊻ c4_b))
                    (d (expUserEquiv 2 2 (1, 0)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨1, _⟩ =>
              match c0, c1 with
              | ⟨0, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (t ⊻ c1_b) (c4_b ⊻ (t ⊻ c1_b)) c3_b)
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨0, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA c1_b c2_b (t ⊻ c3_b) arem) 0
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨0, _⟩ =>
                  decFinTwo 0 (mkB (c4_b ⊻ (t ⊻ c2_b)) (t ⊻ c2_b) c3_b)
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨1, _⟩, ⟨1, _⟩ =>
                  decFinTwo (mkA c1_b c2_b (t ⊻ c1_b ⊻ c2_b ⊻ c3_b ⊻ c4_b) arem) 0
                    (d (expUserEquiv 2 2 (1, 1)))
              | ⟨n + 2, h⟩, _ => absurd h (by omega)
              | _, ⟨n + 2, h⟩ => absurd h (by omega)
          | ⟨n + 2, h⟩ => absurd h (by omega)
      | ⟨n + 2, h⟩ => absurd h (by omega))
    (dec_eq := fun k j w d hd => by
      have hmkA : ∀ a1 a2 a3 arem,
          a1 = (splitA (w 0)).1.1 → a2 = (splitA (w 0)).1.2.1 →
          a3 = (splitA (w 0)).1.2.2 → arem = (splitA (w 0)).2 →
          mkA a1 a2 a3 arem = w 0 := by
        intro a1 a2 a3 arem h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4
        dsimp only [mkA, splitA]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hmkB : ∀ b1 b2 b3,
          b1 = (splitB (w 1)).1 → b2 = (splitB (w 1)).2.1 →
          b3 = (splitB (w 1)).2.2 → mkB b1 b2 b3 = w 1 := by
        intro b1 b2 b3 h1 h2 h3
        subst h1; subst h2; subst h3
        dsimp only [mkB, splitB]
        rw [Equiv.symm_apply_apply]
        ext; simp only [Fin.val_cast]
      have hcastR : ∀ y : Fin (2 ^ s), (y.cast hR).cast hR_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM0 : ∀ y : Fin (2 ^ (4 * s + r)), (y.cast hM0).cast hM0_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have hcastM1 : ∀ y : Fin (2 ^ (4 * s + r)), (y.cast hM1).cast hM1_symm = y := fun y => by
        ext; simp only [Fin.val_cast]
      have h10 : (1 : Fin 2) - 0 = 1 := rfl
      have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [isRestrictedDemand_fin_two_iff] at hd
      obtain ⟨⟨c₀, c₁⟩, rfl⟩ := hd
      rcases fin_two_eq_zero_or_one k with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₀ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one c₁ with rfl | rfl <;>
        · simp only [drsDemandOfPattern_zero_zero, drsDemandOfPattern_one_zero,
            hcastR, hcastM0, hcastM1, Equiv.apply_symm_apply]
          first
          | rw [drsDemandOfPattern_zero_zero]
          | rw [drsDemandOfPattern_zero_one, h10]
          | rw [drsDemandOfPattern_zero_one, h11]
          | rw [drsDemandOfPattern_one_zero]
          | rw [drsDemandOfPattern_one_one, h10]
          | rw [drsDemandOfPattern_one_one, h11]
          first
          | rw [decFinTwo_zero]
          | rw [decFinTwo_one]
          first
          | refine hmkA _ _ _ _ ?_ ?_ ?_ rfl <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.1.testBit i = u2;
                  generalize (splitA (w 0)).1.2.2.1.testBit i = u3;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.1.testBit i = v2;
                  generalize (splitB (w 1)).2.2.1.testBit i = v3;
                  decide +revert))
          | refine hmkB _ _ _ ?_ ?_ ?_ <;>
              (rw [bxor_eq_iff]; intro i; simp only [bxor_val, Nat.testBit_xor];
               first
               | done
               | (generalize (splitA (w 0)).1.1.1.testBit i = u1;
                  generalize (splitA (w 0)).1.2.1.1.testBit i = u2;
                  generalize (splitA (w 0)).1.2.2.1.testBit i = u3;
                  generalize (splitB (w 1)).1.1.testBit i = v1;
                  generalize (splitB (w 1)).2.1.1.testBit i = v2;
                  generalize (splitB (w 1)).2.2.1.testBit i = v3;
                  decide +revert)))

/-- Unified realization of all fourteen corner vertices: for any $q, r \in \mathbb{N}$ and file
sizes $F_0 = 6q + r$, $F_1 = 6q$, every vertex `dpVertex F₀ F₁ v` ($v \in \{0, \dots, 13\}$) is
achieved by an explicit $\mathcal{D}_{\mathcal{RS}}$-non-private scheme. -/
theorem exists_vertex_drs_scheme (q r : ℕ) (v : Fin 14) :
    ∃ (M_v : Fin 2 → ℕ) (R_v : ℕ),
      (M_v 0 : ℝ) = (dpVertex ((6 * q + r : ℕ) : ℝ) ((6 * q : ℕ) : ℝ) v).1 ∧
      (M_v 1 : ℝ) = (dpVertex ((6 * q + r : ℕ) : ℝ) ((6 * q : ℕ) : ℝ) v).2.1 ∧
      (R_v : ℝ) = (dpVertex ((6 * q + r : ℕ) : ℝ) ((6 * q : ℕ) : ℝ) v).2.2 ∧
      Nonempty (RestrictedDemandNonPrivateScheme 2 2 M_v ![6 * q + r, 6 * q] R_v) := by
  let a := 6 * q + r
  let b := 6 * q
  have hF0 : (![6 * q + r, 6 * q] : Fin 2 → ℕ) 0 = a := rfl
  have hF1 : (![6 * q + r, 6 * q] : Fin 2 → ℕ) 1 = b := rfl
  fin_cases v
  · -- v = 0: V₁ = (0, 0, a + b)
    refine ⟨![0, 0], a + b, ?_, ?_, ?_, ⟨schemeV1 ![6 * q + r, 6 * q]⟩⟩
    · rw [dpVertex_def]; simp
    · rw [dpVertex_def]; simp
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
  · -- v = 1: V₂ = (2q, 2q, a + 2q)
    refine ⟨![2 * q, 2 * q], 8 * q + r, ?_, ?_, ?_, ⟨schemeV2 q r⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
  · -- v = 2: V₃ = (3q, 6q, a)
    refine ⟨![3 * q, 6 * q], 6 * q + r, ?_, ?_, ?_, ⟨schemeV3 q r⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]
  · -- v = 3: V₄ = (a, a + 3q, 3q)
    refine ⟨![6 * q + r, 9 * q + r], 3 * q, ?_, ?_, ?_, ⟨schemeV4 q r⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
  · -- v = 4: V₅ = (a + 2q, a + 2q, 2q)
    refine ⟨![8 * q + r, 8 * q + r], 2 * q, ?_, ?_, ?_, ⟨schemeV5 q r⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
  · -- v = 5: V₆ = (a + b, a + b, 0)
    refine ⟨![a + b, a + b], 0, ?_, ?_, ?_, ⟨schemeV6 ![6 * q + r, 6 * q]⟩⟩
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; simp
  · -- v = 6: V₇ = (0, a + b, a + b)
    refine ⟨![0, a + b], a + b, ?_, ?_, ?_,
      ⟨(schemeV1 ![6 * q + r, 6 * q]).monoCache (fun k => by fin_cases k <;> simp [a, b])⟩⟩
    · rw [dpVertex_def]; simp
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
  · -- v = 7: V₈ = (3q, a + b, a)
    refine ⟨![3 * q, a + b], 6 * q + r, ?_, ?_, ?_,
      ⟨(schemeV3 q r).monoCache (fun k => by fin_cases k <;> simp [a, b])⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]
  · -- v = 8: V₉ = (a, a + b, 3q)
    refine ⟨![6 * q + r, a + b], 3 * q, ?_, ?_, ?_,
      ⟨(schemeV4 q r).monoCache (fun k => by fin_cases k <;> simp [a, b]; omega)⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
  · -- v = 9: V₃' = (6q, 3q, a)
    refine ⟨![6 * q, 3 * q], 6 * q + r, ?_, ?_, ?_, ⟨(schemeV3 q r).swapStacks⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]
  · -- v = 10: V₄' = (a + 3q, a, 3q)
    refine ⟨![9 * q + r, 6 * q + r], 3 * q, ?_, ?_, ?_, ⟨(schemeV4 q r).swapStacks⟩⟩
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
  · -- v = 11: V₇' = (a + b, 0, a + b)
    refine ⟨![a + b, 0], a + b, ?_, ?_, ?_,
      ⟨((schemeV1 ![6 * q + r, 6 * q]).monoCache
        (fun k => by fin_cases k <;> simp [a, b])).swapStacks⟩⟩
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; simp
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
  · -- v = 12: V₈' = (a + b, 3q, a)
    refine ⟨![a + b, 3 * q], 6 * q + r, ?_, ?_, ?_,
      ⟨((schemeV3 q r).monoCache
        (fun k => by fin_cases k <;> simp [a, b])).swapStacks⟩⟩
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]
  · -- v = 13: V₉' = (a + b, a, 3q)
    refine ⟨![a + b, 6 * q + r], 3 * q, ?_, ?_, ?_,
      ⟨((schemeV4 q r).monoCache
        (fun k => by fin_cases k <;> simp [a, b]; omega)).swapStacks⟩⟩
    · rw [dpVertex_def]; dsimp only [a, b]; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring
    · rw [dpVertex_def]; dsimp only; push_cast; ring

end ExplicitVertices

end Papers.arxiv_2610_13914
end
