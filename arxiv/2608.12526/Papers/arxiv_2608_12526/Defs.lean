module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Ring

/-!
# Cyclic and Generalized Pile Shuffle Groups: Core Definitions and Residual Decomposition

This module defines the fundamental permutation carriers, subgroup constructions, and arithmetic
residual decomposition parameters for perfect shuffles on a deck of $k n$ cards indexed by
$\mathrm{Fin}(k \cdot n)$:

1. **Perfect shuffle and pile permutations**:
   - `shufflePerm` ($\sigma$): sends $a n + b$ ($0 \le a < k$, $0 \le b < n$) to
     $k b + a$, with inverse sending $y$ to $(y \bmod k) n + \lfloor y / k \rfloor$.
   - `pilePerm` ($\rho_\tau$) and bundled `pilePermHom`: applies
     $\tau \in \mathrm{Sym}(\mathrm{Fin}(k))$ to the pile coordinate $a$ while preserving the
     depth coordinate $b$.
   - `pileCyclePerm` ($\rho$): cyclic pile shift induced by `finRotate k`, of order
     $k$ when $1 \le k$ and $1 \le n$.
2. **Shuffle groups**:
   - `cyclicPileGroup` ($C_k = \langle \mathrm{finRotate}(k) \rangle$).
   - `cyclicShuffleGroup` ($H_{k, n} = \langle \sigma, \rho \rangle$).
   - `pileShuffleGroup` ($J_{P, n} = \mathrm{Sh}(P, n) =
     \langle \sigma \rho_\tau : \tau \in P \rangle$), with equivalence to
     $\langle \sigma, \rho_\tau : \tau \in P \rangle$, identification $H_{k, n} = J_{C_k, n}$,
     and monotonicity.
3. **Residual decomposition**:
   - `residualExp` ($s = \nu_k(n)$), `residualPart` ($t = n / k^s$),
     and `residualCycleLength` ($\lambda(k, t) = k / \gcd(k, t)$), together with
     existence, non-divisibility, uniqueness, and parity/lower-bound properties.

## Main declarations

- `Papers.arxiv_2608_12526.shufflePerm`,
  `Papers.arxiv_2608_12526.shufflePerm_apply_add_mul`,
  `Papers.arxiv_2608_12526.shufflePerm_symm_apply`.
- `Papers.arxiv_2608_12526.pilePerm`, `Papers.arxiv_2608_12526.pilePermHom`,
  `Papers.arxiv_2608_12526.pilePermHom_injective`,
  `Papers.arxiv_2608_12526.pileCyclePerm`,
  `Papers.arxiv_2608_12526.pileCyclePerm_apply_add_mul`,
  `Papers.arxiv_2608_12526.orderOf_pileCyclePerm`.
- `Papers.arxiv_2608_12526.cyclicPileGroup`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup`,
  `Papers.arxiv_2608_12526.pileShuffleGroup`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_eq_closure`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_eq_pileShuffleGroup`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_eq_closure_shuffle_mul_pileCycle`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_le_pileShuffleGroup`.
- `Papers.arxiv_2608_12526.residualExp`, `Papers.arxiv_2608_12526.residualPart`,
  `Papers.arxiv_2608_12526.pow_residualExp_mul_residualPart`,
  `Papers.arxiv_2608_12526.not_dvd_residualPart`,
  `Papers.arxiv_2608_12526.residualExp_eq_and_residualPart_eq_of_eq_pow_mul`,
  `Papers.arxiv_2608_12526.residualCycleLength`,
  `Papers.arxiv_2608_12526.three_le_residualCycleLength_of_odd`.

## Source correspondence

`main.tex` (`arXiv:2608.12526`):
- Section 1:
  - `\label{eq:shuffle}`: `shufflePerm`, `shufflePerm_apply_add_mul`.
  - `\label{eq:pile-cycle}`: `pileCyclePerm`, `pileCyclePerm_apply_add_mul`,
    `orderOf_pileCyclePerm`.
  - `\label{eq:cyclic-shuffle-group}`: `cyclicShuffleGroup`, `cyclicPileGroup`,
    `cyclicShuffleGroup_eq_closure_shuffle_mul_pileCycle`,
    `cyclicShuffleGroup_eq_pileShuffleGroup`.
  - `\label{eq:residual-decomposition}`: `residualExp`, `residualPart`,
    `pow_residualExp_mul_residualPart`, `not_dvd_residualPart`,
    `residualExp_eq_and_residualPart_eq_of_eq_pow_mul`.
  - `\label{eq:residual-cycle-length}`: `residualCycleLength`,
    `one_lt_residualCycleLength`, `three_le_residualCycleLength_of_odd`.
- Section 4:
  - `\label{eq:inverse-shuffle}`: `shufflePerm_symm_apply`, `val_shufflePerm_symm_apply`.
- Section 9:
  - `pilePerm`, `pilePermHom`, `pileShuffleGroup`, `pileShuffleGroup_eq_closure`,
    `cyclicShuffleGroup_le_pileShuffleGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Deck size, `finRotate` arithmetic, and coordinate bounds -/

/-- Positivity of $k$ and $n$ whenever $\mathrm{Fin}(k \cdot n)$ is inhabited by $x < k n$. -/
theorem pos_of_lt_deck {k n x : ℕ} (hx : x < k * n) : 0 < k ∧ 0 < n := by
  refine ⟨Nat.pos_of_ne_zero fun hk ↦ ?_, Nat.pos_of_ne_zero fun hn ↦ ?_⟩ <;> simp_all

/-- Coordinate bound $a n + b < k n$ for $a < k$ and $b < n$. -/
theorem add_mul_lt_deck {k n a b : ℕ} (ha : a < k) (hb : b < n) : a * n + b < k * n := by
  calc
    a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := (Nat.succ_mul a n).symm
    _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)

/-- Coordinate bound $k b + a < k n$ for $a < k$ and $b < n$. -/
theorem mul_add_lt_deck {k n a b : ℕ} (ha : a < k) (hb : b < n) : k * b + a < k * n := by
  calc
    k * b + a < k * b + k := Nat.add_lt_add_left ha _
    _ = k * (b + 1) := (Nat.mul_succ k b).symm
    _ ≤ k * n := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hb)

/-- The deck $\mathrm{Fin}(k \cdot n)$ is nonempty whenever $1 \le k$ and $1 \le n$. -/
theorem nonempty_deck {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : Nonempty (Fin (k * n)) :=
  ⟨⟨0, Nat.mul_pos hk hn⟩⟩

/-- The deck $\mathrm{Fin}(k \cdot n)$ is nontrivial whenever $2 \le k \cdot n$. -/
theorem nontrivial_deck {k n : ℕ} (hkn : 2 ≤ k * n) : Nontrivial (Fin (k * n)) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h⟩

/-- Value of `finRotate k i` in modular arithmetic: `(finRotate k i).val = (i.val + 1) % k`. -/
theorem val_finRotate_apply (k : ℕ) (i : Fin k) : (finRotate k i).val = (i.val + 1) % k := by
  match k with
  | 0 => exact i.elim0
  | 1 => simp [finRotate_one]
  | m + 2 =>
    by_cases hlast : i = Fin.last (m + 1)
    · subst hlast
      rw [finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]
    · have hlt : i.val < m + 1 := Fin.val_lt_last hlast
      rw [coe_finRotate_of_ne_last hlast, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]

/-- Value of an iterated cyclic shift `(finRotate k ^ m) i` modulo `k`. -/
theorem val_finRotate_pow_apply (k m : ℕ) (i : Fin k) :
    ((finRotate k ^ m) i).val = (i.val + m) % k := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate_apply, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- The cyclic shift `finRotate k` has order `k` whenever `1 ≤ k`. -/
theorem orderOf_finRotate {k : ℕ} (hk : 1 ≤ k) : orderOf (finRotate k) = k := by
  rw [orderOf_eq_iff hk]
  refine ⟨Equiv.ext fun i ↦ Fin.ext ?_, fun m hlt hmpos hEq ↦ ?_⟩
  · rw [val_finRotate_pow_apply, Equiv.Perm.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin k) ↦ (σ ⟨0, hk⟩).val) hEq
    simp only [val_finRotate_pow_apply, Nat.zero_add, Equiv.Perm.one_apply,
      Nat.mod_eq_of_lt hlt] at h0
    omega

/-! ### 2. The perfect shuffle permutation -/

/-- The $k$-pile perfect shuffle permutation $\sigma$ on $\mathrm{Fin}(k \cdot n)$, sending
$x = a n + b$ ($0 \le a < k$, $0 \le b < n$) to $k b + a$ and with inverse sending $y$ to
$(y \bmod k) n + \lfloor y / k \rfloor$. -/
def shufflePerm (k n : ℕ) : Equiv.Perm (Fin (k * n)) where
  toFun x :=
    ⟨k * (x.val % n) + x.val / n,
      mul_add_lt_deck x.divNat.isLt (Nat.mod_lt x.val (pos_of_lt_deck x.isLt).2)⟩
  invFun y :=
    ⟨(y.val % k) * n + y.val / k,
      add_mul_lt_deck (Nat.mod_lt y.val (pos_of_lt_deck y.isLt).1)
        (Nat.div_lt_of_lt_mul y.isLt)⟩
  left_inv x := by
    obtain ⟨hk, _⟩ := pos_of_lt_deck x.isLt
    have ha : x.val / n < k := x.divNat.isLt
    ext
    dsimp only
    have hmod : (k * (x.val % n) + x.val / n) % k = x.val / n := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (k * (x.val % n) + x.val / n) / k = x.val % n := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hmod, hdiv, Nat.div_add_mod']
  right_inv y := by
    obtain ⟨_, hn⟩ := pos_of_lt_deck y.isLt
    have hb : y.val / k < n := Nat.div_lt_of_lt_mul y.isLt
    ext
    dsimp only
    have hmod : ((y.val % k) * n + y.val / k) % n = y.val / k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    have hdiv : ((y.val % k) * n + y.val / k) / n = y.val % k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, Nat.div_add_mod]

/-- Explicit characterization of `shufflePerm k n x`. -/
theorem shufflePerm_def (k n : ℕ) (x : Fin (k * n)) :
    shufflePerm k n x =
      ⟨k * (x.val % n) + x.val / n,
        mul_add_lt_deck x.divNat.isLt (Nat.mod_lt x.val (pos_of_lt_deck x.isLt).2)⟩ := by
  unfold shufflePerm; rfl

/-- Explicit characterization of `(shufflePerm k n).symm y`:
$\sigma^{-1}(y) = (y \bmod k) n + \lfloor y / k \rfloor$. -/
theorem shufflePerm_symm_apply (k n : ℕ) (y : Fin (k * n)) :
    (shufflePerm k n).symm y =
      ⟨(y.val % k) * n + y.val / k,
        add_mul_lt_deck (Nat.mod_lt y.val (pos_of_lt_deck y.isLt).1)
          (Nat.div_lt_of_lt_mul y.isLt)⟩ := by
  unfold shufflePerm; rfl

/-- Coordinate value of `shufflePerm k n x`. -/
@[simp, grind =]
theorem val_shufflePerm_apply (k n : ℕ) (x : Fin (k * n)) :
    (shufflePerm k n x).val = k * (x.val % n) + x.val / n := by
  unfold shufflePerm; rfl

/-- Coordinate value of `(shufflePerm k n).symm y`. -/
@[simp, grind =]
theorem val_shufflePerm_symm_apply (k n : ℕ) (y : Fin (k * n)) :
    ((shufflePerm k n).symm y).val = (y.val % k) * n + y.val / k := by
  unfold shufflePerm; rfl

/-- Coordinate value of `(shufflePerm k n)⁻¹ y`. -/
theorem val_shufflePerm_inv_apply (k n : ℕ) (y : Fin (k * n)) :
    ((shufflePerm k n)⁻¹ y).val = (y.val % k) * n + y.val / k := by
  change ((shufflePerm k n).symm y).val = _
  exact val_shufflePerm_symm_apply k n y

/-- Action of `shufflePerm k n` on pile-depth coordinates $a n + b$ ($a < k$, $b < n$). -/
@[simp, grind =]
theorem shufflePerm_apply_add_mul {k n a b : ℕ} (ha : a < k) (hb : b < n)
    {h : a * n + b < k * n} :
    shufflePerm k n ⟨a * n + b, h⟩ = ⟨k * b + a, mul_add_lt_deck ha hb⟩ := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  ext
  rw [val_shufflePerm_apply]
  have hmod : (a * n + b) % n = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdiv : (a * n + b) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [hmod, hdiv]

/-- Action of `(shufflePerm k n).symm` on depth-first coordinates $k b + a$ ($a < k$, $b < n$). -/
@[simp, grind =]
theorem shufflePerm_symm_apply_mul_add {k n a b : ℕ} (ha : a < k) (hb : b < n)
    {h : k * b + a < k * n} :
    (shufflePerm k n).symm ⟨k * b + a, h⟩ = ⟨a * n + b, add_mul_lt_deck ha hb⟩ :=
  (shufflePerm k n).symm_apply_eq.mpr
    (shufflePerm_apply_add_mul ha hb (h := add_mul_lt_deck ha hb)).symm

/-- `shufflePerm k n` fixes the top card $0$. -/
@[simp]
theorem shufflePerm_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    shufflePerm k n ⟨0, Nat.mul_pos hk hn⟩ = ⟨0, Nat.mul_pos hk hn⟩ := by
  ext
  simp

/-- On a single-card-per-pile deck ($n = 1$), the perfect shuffle is the identity. -/
@[simp]
theorem shufflePerm_one_right (k : ℕ) : shufflePerm k 1 = 1 := by
  ext x
  simp [Nat.mod_one, Nat.div_one]

/-- On a single-pile deck ($k = 1$), the perfect shuffle is the identity. -/
@[simp]
theorem shufflePerm_one_left (n : ℕ) : shufflePerm 1 n = 1 := by
  ext x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact x.elim0
  · have hx : x.val < n := by simpa using x.isLt
    simp [Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]

/-! ### 3. Pile permutations and the cyclic pile shift -/

/-- The pile permutation $\rho_\tau$ on $\mathrm{Fin}(k \cdot n)$ induced by
$\tau \in \mathrm{Sym}(\mathrm{Fin}(k))$, sending $a n + b$ to $\tau(a) n + b$. -/
def pilePerm (k n : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k * n)) where
  toFun x :=
    ⟨(τ x.divNat).val * n + x.val % n,
      add_mul_lt_deck (τ x.divNat).isLt (Nat.mod_lt x.val (pos_of_lt_deck x.isLt).2)⟩
  invFun y :=
    ⟨(τ.symm y.divNat).val * n + y.val % n,
      add_mul_lt_deck (τ.symm y.divNat).isLt (Nat.mod_lt y.val (pos_of_lt_deck y.isLt).2)⟩
  left_inv x := by
    obtain ⟨_, hn⟩ := pos_of_lt_deck x.isLt
    have hb : x.val % n < n := Nat.mod_lt x.val hn
    let z : Fin (k * n) :=
      ⟨(τ x.divNat).val * n + x.val % n,
        add_mul_lt_deck (τ x.divNat).isLt (Nat.mod_lt x.val (pos_of_lt_deck x.isLt).2)⟩
    have hzdiv : z.divNat = τ x.divNat := by
      ext
      change ((τ x.divNat).val * n + x.val % n) / n = (τ x.divNat).val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hzmod : z.val % n = x.val % n := by
      change ((τ x.divNat).val * n + x.val % n) % n = x.val % n
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    ext
    change (τ.symm z.divNat).val * n + z.val % n = x.val
    rw [hzdiv, Equiv.symm_apply_apply, hzmod]
    exact Nat.div_add_mod' x.val n
  right_inv y := by
    obtain ⟨_, hn⟩ := pos_of_lt_deck y.isLt
    have hb : y.val % n < n := Nat.mod_lt y.val hn
    let z : Fin (k * n) :=
      ⟨(τ.symm y.divNat).val * n + y.val % n,
        add_mul_lt_deck (τ.symm y.divNat).isLt (Nat.mod_lt y.val (pos_of_lt_deck y.isLt).2)⟩
    have hzdiv : z.divNat = τ.symm y.divNat := by
      ext
      change ((τ.symm y.divNat).val * n + y.val % n) / n = (τ.symm y.divNat).val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hzmod : z.val % n = y.val % n := by
      change ((τ.symm y.divNat).val * n + y.val % n) % n = y.val % n
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    ext
    change (τ z.divNat).val * n + z.val % n = y.val
    rw [hzdiv, Equiv.apply_symm_apply, hzmod]
    exact Nat.div_add_mod' y.val n

/-- Explicit characterization of `pilePerm k n τ x`. -/
theorem pilePerm_def (k n : ℕ) (τ : Equiv.Perm (Fin k)) (x : Fin (k * n)) :
    pilePerm k n τ x =
      ⟨(τ x.divNat).val * n + x.val % n,
        add_mul_lt_deck (τ x.divNat).isLt (Nat.mod_lt x.val (pos_of_lt_deck x.isLt).2)⟩ := by
  unfold pilePerm; rfl

/-- Coordinate value of `pilePerm k n τ x`. -/
@[simp, grind =]
theorem val_pilePerm_apply (k n : ℕ) (τ : Equiv.Perm (Fin k)) (x : Fin (k * n)) :
    (pilePerm k n τ x).val = (τ x.divNat).val * n + x.val % n := by
  unfold pilePerm; rfl

/-- Action of `pilePerm k n τ` on pile-depth coordinates $a n + b$ ($a < k$, $b < n$). -/
@[simp, grind =]
theorem pilePerm_apply_add_mul {k n a b : ℕ} (τ : Equiv.Perm (Fin k)) (ha : a < k) (hb : b < n)
    {h : a * n + b < k * n} :
    pilePerm k n τ ⟨a * n + b, h⟩ =
      ⟨(τ ⟨a, ha⟩).val * n + b, add_mul_lt_deck (τ ⟨a, ha⟩).isLt hb⟩ := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  let x : Fin (k * n) := ⟨a * n + b, h⟩
  have hxdiv : x.divNat = ⟨a, ha⟩ := by
    ext
    change (a * n + b) / n = a
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hxmod : x.val % n = b := by
    change (a * n + b) % n = b
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  ext
  change (pilePerm k n τ x).val = (τ ⟨a, ha⟩).val * n + b
  rw [val_pilePerm_apply, hxdiv, hxmod]

/-- `pilePerm k n` maps the identity permutation to `1`. -/
@[simp, grind =]
theorem pilePerm_one (k n : ℕ) : pilePerm k n 1 = 1 := by
  ext x
  exact Nat.div_add_mod' x.val n

/-- `pilePerm k n` preserves multiplication of permutations. -/
@[simp, grind =]
theorem pilePerm_mul (k n : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin k)) :
    pilePerm k n (τ₁ * τ₂) = pilePerm k n τ₁ * pilePerm k n τ₂ := by
  ext x
  obtain ⟨_, hn⟩ := pos_of_lt_deck x.isLt
  have hb : x.val % n < n := Nat.mod_lt x.val hn
  have hdiv : (pilePerm k n τ₂ x).divNat = τ₂ x.divNat := by
    ext
    change ((τ₂ x.divNat).val * n + x.val % n) / n = (τ₂ x.divNat).val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hmod : (pilePerm k n τ₂ x).val % n = x.val % n := by
    change ((τ₂ x.divNat).val * n + x.val % n) % n = x.val % n
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [Equiv.Perm.mul_apply, val_pilePerm_apply, val_pilePerm_apply, hdiv, hmod,
    Equiv.Perm.mul_apply]

/-- Symmetry of `pilePerm k n τ` equals `pilePerm k n τ.symm`. -/
@[simp, grind =]
theorem pilePerm_symm (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    (pilePerm k n τ).symm = pilePerm k n τ.symm := by
  unfold pilePerm; rfl

/-- `pilePerm k n` commutes with group inversion. -/
@[simp, grind =]
theorem pilePerm_inv (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    pilePerm k n τ⁻¹ = (pilePerm k n τ)⁻¹ := by
  change pilePerm k n τ.symm = (pilePerm k n τ).symm
  exact (pilePerm_symm k n τ).symm

/-- Bundled monoid homomorphism $\tau \mapsto \rho_\tau$ embedding pile permutations into
deck permutations. -/
def pilePermHom (k n : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k * n)) where
  toFun := pilePerm k n
  map_one' := pilePerm_one k n
  map_mul' := pilePerm_mul k n

/-- Unfolding equality for `pilePermHom k n`. -/
theorem pilePermHom_def (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    pilePermHom k n τ = pilePerm k n τ := by
  unfold pilePermHom; rfl

/-- Evaluation of `pilePermHom k n` at `τ`. -/
@[simp, grind =]
theorem pilePermHom_apply (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    pilePermHom k n τ = pilePerm k n τ := by
  unfold pilePermHom; rfl

/-- `pilePerm k n` is injective whenever `1 ≤ n`. -/
theorem pilePerm_injective {k n : ℕ} (hn : 1 ≤ n) : Function.Injective (pilePerm k n) := by
  intro τ₁ τ₂ hEq
  ext a
  have hbound : a.val * n + 0 < k * n := add_mul_lt_deck a.isLt hn
  have h := congrArg Fin.val (Equiv.congr_fun hEq ⟨a.val * n + 0, hbound⟩)
  rw [pilePerm_apply_add_mul τ₁ a.isLt hn, pilePerm_apply_add_mul τ₂ a.isLt hn] at h
  simp only [Fin.eta, Nat.add_zero] at h
  exact Nat.eq_of_mul_eq_mul_right hn h

/-- `pilePermHom k n` is injective whenever `1 ≤ n`. -/
theorem pilePermHom_injective {k n : ℕ} (hn : 1 ≤ n) : Function.Injective (pilePermHom k n) :=
  pilePerm_injective hn

/-- Under `finProdFinEquiv : Fin k × Fin n ≃ Fin (k * n)`, `pilePerm k n τ` acts as
`τ` on the first factor and the identity on the second factor. -/
theorem pilePerm_eq_permCongr (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    pilePerm k n τ = finProdFinEquiv.permCongr (τ.prodCongr (Equiv.refl (Fin n))) := by
  ext x
  change (τ x.divNat).val * n + x.val % n = x.modNat.val + n * (τ x.divNat).val
  have hmod : x.modNat.val = x.val % n := rfl
  rw [hmod]
  ring

/-- The standard cyclic pile shift permutation $\rho$ on $\mathrm{Fin}(k \cdot n)$, induced by
`finRotate k`. -/
def pileCyclePerm (k n : ℕ) : Equiv.Perm (Fin (k * n)) :=
  pilePerm k n (finRotate k)

/-- Unfolding equality for `pileCyclePerm k n`. -/
theorem pileCyclePerm_def (k n : ℕ) : pileCyclePerm k n = pilePerm k n (finRotate k) := by
  unfold pileCyclePerm; rfl

/-- Coordinate value of `pileCyclePerm k n x`. -/
@[simp, grind =]
theorem val_pileCyclePerm_apply (k n : ℕ) (x : Fin (k * n)) :
    (pileCyclePerm k n x).val = ((x.val / n + 1) % k) * n + x.val % n := by
  rw [pileCyclePerm_def, val_pilePerm_apply, val_finRotate_apply]
  rfl

/-- Action of `pileCyclePerm k n` on pile-depth coordinates $a n + b$ ($a < k$, $b < n$). -/
@[simp, grind =]
theorem pileCyclePerm_apply_add_mul {k n a b : ℕ} (ha : a < k) (hb : b < n)
    {h : a * n + b < k * n} :
    pileCyclePerm k n ⟨a * n + b, h⟩ =
      ⟨((a + 1) % k) * n + b, add_mul_lt_deck (Nat.mod_lt _ (Nat.zero_lt_of_lt ha)) hb⟩ := by
  rw [pileCyclePerm_def, pilePerm_apply_add_mul _ ha hb]
  ext
  dsimp only
  rw [val_finRotate_apply]

/-- Action of an iterated power `pileCyclePerm k n ^ m` on pile-depth coordinates $a n + b$. -/
@[simp, grind =]
theorem pileCyclePerm_pow_apply_add_mul {k n a b : ℕ} (m : ℕ) (ha : a < k) (hb : b < n)
    {h : a * n + b < k * n} :
    (pileCyclePerm k n ^ m) ⟨a * n + b, h⟩ =
      ⟨((a + m) % k) * n + b, add_mul_lt_deck (Nat.mod_lt _ (Nat.zero_lt_of_lt ha)) hb⟩ := by
  have hpow : pileCyclePerm k n ^ m = pilePerm k n (finRotate k ^ m) := by
    rw [pileCyclePerm_def, ← pilePermHom_apply, ← map_pow, pilePermHom_apply]
  rw [hpow, pilePerm_apply_add_mul _ ha hb]
  ext
  dsimp only
  rw [val_finRotate_pow_apply]

/-- The cyclic pile permutation `pileCyclePerm k n` has order `k` whenever `1 ≤ k` and `1 ≤ n`. -/
theorem orderOf_pileCyclePerm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    orderOf (pileCyclePerm k n) = k := by
  rw [pileCyclePerm_def, ← pilePermHom_apply,
    orderOf_injective (pilePermHom k n) (pilePermHom_injective hn) (finRotate k),
    orderOf_finRotate hk]

/-! ### 4. Cyclic and generalized pile shuffle groups -/

/-- The standard cyclic pile subgroup $C_k = \langle \mathrm{finRotate}(k) \rangle \le
\mathrm{Sym}(\mathrm{Fin}(k))$. -/
def cyclicPileGroup (k : ℕ) : Subgroup (Equiv.Perm (Fin k)) :=
  Subgroup.zpowers (finRotate k)

/-- Unfolding equality for `cyclicPileGroup k`. -/
theorem cyclicPileGroup_def (k : ℕ) : cyclicPileGroup k = Subgroup.zpowers (finRotate k) := by
  unfold cyclicPileGroup; rfl

/-- Membership characterization for `cyclicPileGroup k`. -/
@[simp, grind =]
theorem mem_cyclicPileGroup_iff {k : ℕ} {τ : Equiv.Perm (Fin k)} :
    τ ∈ cyclicPileGroup k ↔ τ ∈ Subgroup.zpowers (finRotate k) := by
  unfold cyclicPileGroup; rfl

/-- `finRotate k` belongs to `cyclicPileGroup k`. -/
theorem finRotate_mem_cyclicPileGroup (k : ℕ) : finRotate k ∈ cyclicPileGroup k :=
  Subgroup.mem_zpowers (finRotate k)

/-- Cardinality of `cyclicPileGroup k` equals `k` for `1 ≤ k`. -/
theorem natCard_cyclicPileGroup {k : ℕ} (hk : 1 ≤ k) : Nat.card (cyclicPileGroup k) = k := by
  rw [cyclicPileGroup_def, Nat.card_zpowers, orderOf_finRotate hk]

/-- The cyclic shuffle group $H_{k, n} = \langle \sigma, \rho \rangle \le
\mathrm{Sym}(\mathrm{Fin}(k \cdot n))$. -/
def cyclicShuffleGroup (k n : ℕ) : Subgroup (Equiv.Perm (Fin (k * n))) :=
  Subgroup.closure {shufflePerm k n, pileCyclePerm k n}

/-- Unfolding equality for `cyclicShuffleGroup k n`. -/
theorem cyclicShuffleGroup_def (k n : ℕ) :
    cyclicShuffleGroup k n = Subgroup.closure {shufflePerm k n, pileCyclePerm k n} := by
  unfold cyclicShuffleGroup; rfl

/-- `shufflePerm k n` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem shufflePerm_mem_cyclicShuffleGroup (k n : ℕ) :
    shufflePerm k n ∈ cyclicShuffleGroup k n :=
  Subgroup.subset_closure (by simp)

/-- `pileCyclePerm k n` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem pileCyclePerm_mem_cyclicShuffleGroup (k n : ℕ) :
    pileCyclePerm k n ∈ cyclicShuffleGroup k n :=
  Subgroup.subset_closure (by simp)

/-- The generalized shuffle group $J_{P, n} = \mathrm{Sh}(P, n) =
\langle \sigma \rho_\tau : \tau \in P \rangle \le \mathrm{Sym}(\mathrm{Fin}(k \cdot n))$ attached
to a pile group $P \le \mathrm{Sym}(\mathrm{Fin}(k))$. -/
def pileShuffleGroup {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) :
    Subgroup (Equiv.Perm (Fin (k * n))) :=
  Subgroup.closure (Set.range fun τ : P ↦ shufflePerm k n * pilePerm k n τ.1)

/-- Unfolding equality for `pileShuffleGroup P n`. -/
theorem pileShuffleGroup_def {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) :
    pileShuffleGroup P n =
      Subgroup.closure (Set.range fun τ : P ↦ shufflePerm k n * pilePerm k n τ.1) := by
  unfold pileShuffleGroup; rfl

/-- Every composite shuffle $\sigma \rho_\tau$ ($\tau \in P$) belongs to `pileShuffleGroup P n`. -/
@[simp]
theorem shufflePerm_mul_pilePerm_mem_pileShuffleGroup {k : ℕ}
    (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ P) :
    shufflePerm k n * pilePerm k n τ ∈ pileShuffleGroup P n :=
  Subgroup.subset_closure ⟨⟨τ, hτ⟩, rfl⟩

/-- `shufflePerm k n` belongs to `pileShuffleGroup P n` (via the identity element of `P`). -/
@[simp]
theorem shufflePerm_mem_pileShuffleGroup {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) :
    shufflePerm k n ∈ pileShuffleGroup P n := by
  simpa using shufflePerm_mul_pilePerm_mem_pileShuffleGroup P n P.one_mem

/-- Every pile permutation $\rho_\tau$ with $\tau \in P$ belongs to `pileShuffleGroup P n`. -/
@[simp]
theorem pilePerm_mem_pileShuffleGroup {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ)
    {τ : Equiv.Perm (Fin k)} (hτ : τ ∈ P) :
    pilePerm k n τ ∈ pileShuffleGroup P n := by
  have hmul : (shufflePerm k n)⁻¹ * (shufflePerm k n * pilePerm k n τ) ∈ pileShuffleGroup P n :=
    mul_mem (inv_mem (shufflePerm_mem_pileShuffleGroup P n))
      (shufflePerm_mul_pilePerm_mem_pileShuffleGroup P n hτ)
  simpa using hmul

/-- Equivalence of generating sets for the generalized shuffle group:
$J_{P, n} = \langle \sigma, \rho_\tau : \tau \in P \rangle$. -/
theorem pileShuffleGroup_eq_closure {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) :
    pileShuffleGroup P n =
      Subgroup.closure
        ({shufflePerm k n} ∪ (pilePermHom k n '' (P : Set (Equiv.Perm (Fin k))))) := by
  apply le_antisymm
  · rw [pileShuffleGroup_def, Subgroup.closure_le]
    rintro _ ⟨⟨τ, hτ⟩, rfl⟩
    refine mul_mem (Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))) ?_
    exact Subgroup.subset_closure (Set.mem_union_right _ ⟨τ, hτ, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · exact shufflePerm_mem_pileShuffleGroup P n
    · exact pilePerm_mem_pileShuffleGroup P n hτ

/-- Monotonicity of `pileShuffleGroup` in the pile subgroup $P$. -/
theorem pileShuffleGroup_mono {k : ℕ} {P Q : Subgroup (Equiv.Perm (Fin k))} (hPQ : P ≤ Q) (n : ℕ) :
    pileShuffleGroup P n ≤ pileShuffleGroup Q n := by
  rw [pileShuffleGroup_def, Subgroup.closure_le]
  rintro _ ⟨⟨τ, hτ⟩, rfl⟩
  exact shufflePerm_mul_pilePerm_mem_pileShuffleGroup Q n (hPQ hτ)

/-- Alternative two-element generation $H_{k, n} = \langle \sigma, \sigma \rho \rangle$. -/
theorem cyclicShuffleGroup_eq_closure_shuffle_mul_pileCycle (k n : ℕ) :
    cyclicShuffleGroup k n =
      Subgroup.closure {shufflePerm k n, shufflePerm k n * pileCyclePerm k n} := by
  apply le_antisymm
  · rw [cyclicShuffleGroup_def, Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact Subgroup.subset_closure (by simp)
    · rw [Set.mem_singleton_iff.mp hg']
      have hσ : shufflePerm k n ∈
          Subgroup.closure {shufflePerm k n, shufflePerm k n * pileCyclePerm k n} :=
        Subgroup.subset_closure (by simp)
      have hσρ : shufflePerm k n * pileCyclePerm k n ∈
          Subgroup.closure {shufflePerm k n, shufflePerm k n * pileCyclePerm k n} :=
        Subgroup.subset_closure (by simp)
      simpa using mul_mem (inv_mem hσ) hσρ
  · rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact shufflePerm_mem_cyclicShuffleGroup k n
    · rw [Set.mem_singleton_iff.mp hg']
      exact mul_mem (shufflePerm_mem_cyclicShuffleGroup k n)
        (pileCyclePerm_mem_cyclicShuffleGroup k n)

/-- Identification of the cyclic shuffle group with the generalized shuffle group of the cyclic
pile group: $H_{k, n} = \mathrm{Sh}(C_k, n)$. -/
theorem cyclicShuffleGroup_eq_pileShuffleGroup (k n : ℕ) :
    cyclicShuffleGroup k n = pileShuffleGroup (cyclicPileGroup k) n := by
  rw [pileShuffleGroup_eq_closure]
  apply le_antisymm
  · rw [cyclicShuffleGroup_def, Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hg', pileCyclePerm_def]
      exact Subgroup.subset_closure
        (Set.mem_union_right _ ⟨finRotate k, finRotate_mem_cyclicPileGroup k, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · exact shufflePerm_mem_cyclicShuffleGroup k n
    · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
      rw [map_zpow, pilePermHom_apply, ← pileCyclePerm_def]
      exact zpow_mem (pileCyclePerm_mem_cyclicShuffleGroup k n) z

/-- Whenever the pile group $P$ contains the standard cycle $C_k$, the cyclic shuffle group
$H_{k, n}$ is contained in $J_{P, n}$. -/
theorem cyclicShuffleGroup_le_pileShuffleGroup {k n : ℕ} {P : Subgroup (Equiv.Perm (Fin k))}
    (hP : cyclicPileGroup k ≤ P) :
    cyclicShuffleGroup k n ≤ pileShuffleGroup P n := by
  rw [cyclicShuffleGroup_eq_pileShuffleGroup]
  exact pileShuffleGroup_mono hP n

/-! ### 5. Residual decomposition and residual cycle length -/

/-- Maximal exponent $s = \nu_k(n)$ such that $k^s$ divides $n$ (defaulting to $0$ when
$k \le 1$ or $n = 0$). -/
def residualExp (k n : ℕ) : ℕ :=
  padicValNat k n

/-- Unfolding equality for `residualExp k n`. -/
theorem residualExp_def (k n : ℕ) : residualExp k n = padicValNat k n := by
  unfold residualExp; rfl

/-- Residual factor $t = n / k^{\nu_k(n)}$ after dividing out the maximal power of $k$. -/
def residualPart (k n : ℕ) : ℕ :=
  n / k ^ padicValNat k n

/-- Unfolding equality for `residualPart k n`. -/
theorem residualPart_def (k n : ℕ) : residualPart k n = n / k ^ padicValNat k n := by
  unfold residualPart; rfl

/-- Agreement of `residualPart k n` with `Nat.divMaxPow n k`. -/
theorem residualPart_eq_divMaxPow (k n : ℕ) : residualPart k n = n.divMaxPow k := by
  have hpos : 0 < k ^ padicValNat k n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [padicValNat]
    · exact Nat.pow_pos hk
  have hmul := Nat.divMaxPow_mul_pow_padicValNat k n
  rw [residualPart_def]
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm)

/-- Multiplicative decomposition $k^s \cdot t = n$ for all $k, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem pow_residualExp_mul_residualPart (k n : ℕ) :
    k ^ residualExp k n * residualPart k n = n := by
  rw [residualExp_def, residualPart_eq_divMaxPow, Nat.mul_comm,
    Nat.divMaxPow_mul_pow_padicValNat]

/-- Positivity of the residual part $t$ when $1 \le n$. -/
theorem residualPart_pos {k n : ℕ} (hn : 1 ≤ n) : 0 < residualPart k n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h := pow_residualExp_mul_residualPart k n
  rw [h0, Nat.mul_zero] at h
  omega

/-- Non-divisibility $k \nmid t$ of the residual part when $2 \le k$ and $1 \le n$. -/
theorem not_dvd_residualPart {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ¬ k ∣ residualPart k n := by
  rw [residualPart_eq_divMaxPow]
  exact Nat.not_dvd_divMaxPow hk (by omega)

/-- Uniqueness of the residual decomposition $n = k^s t$ with $k \nmid t$ for $1 \le n$. -/
theorem residualExp_eq_and_residualPart_eq_of_eq_pow_mul {k n s t : ℕ} (hn : 1 ≤ n)
    (hEq : n = k ^ s * t) (hndvd : ¬ k ∣ t) :
    residualExp k n = s ∧ residualPart k n = t := by
  have hpair := Nat.maxPowDvdDiv_of_pow_mul_eq (by omega : n ≠ 0) hEq.symm hndvd
  have hfst : padicValNat k n = s := congrArg Prod.fst hpair
  have hsnd : n.divMaxPow k = t := congrArg Prod.snd hpair
  rw [residualExp_def, residualPart_eq_divMaxPow, hfst, hsnd]
  exact ⟨rfl, rfl⟩

/-- For $2 \le k$ and $1 \le n$, the residual part equals $1$ if and only if $n$ is a power of
$k$. -/
theorem residualPart_eq_one_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    residualPart k n = 1 ↔ ∃ f : ℕ, n = k ^ f := by
  refine ⟨fun h1 ↦ ⟨residualExp k n, ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · simpa [h1] using (pow_residualExp_mul_residualPart k n).symm
  · have hndvd : ¬ k ∣ 1 := fun hdvd ↦ by
      have hle := Nat.le_of_dvd Nat.one_pos hdvd
      omega
    exact (residualExp_eq_and_residualPart_eq_of_eq_pow_mul hn
      (by rw [hf, Nat.mul_one]) hndvd).2

/-- For $2 \le k$ and $1 \le n$, $1 < \mathrm{residualPart}(k, n)$ if and only if $n$ is not a
power of $k$. -/
theorem one_lt_residualPart_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    1 < residualPart k n ↔ ∀ f : ℕ, n ≠ k ^ f := by
  have hpos := residualPart_pos (k := k) hn
  have hne : residualPart k n ≠ 1 ↔ ∀ f : ℕ, n ≠ k ^ f := by
    simpa [not_exists] using (residualPart_eq_one_iff hk hn).not
  exact ⟨fun hgt ↦ hne.mp (by omega), fun hall ↦ by have := hne.mpr hall; omega⟩

/-- Residual support-graph cycle length $\lambda(k, t) = k / \gcd(k, t)$. -/
def residualCycleLength (k t : ℕ) : ℕ :=
  k / Nat.gcd k t

/-- Unfolding equality for `residualCycleLength k t`. -/
theorem residualCycleLength_def (k t : ℕ) : residualCycleLength k t = k / Nat.gcd k t := by
  unfold residualCycleLength; rfl

/-- Exact division identity $\lambda(k, t) \cdot \gcd(k, t) = k$. -/
@[simp, grind =]
theorem residualCycleLength_mul_gcd (k t : ℕ) :
    residualCycleLength k t * Nat.gcd k t = k :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left k t)

/-- Positivity of $\lambda(k, t)$ for $1 \le k$. -/
theorem residualCycleLength_pos {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : 0 < residualCycleLength k t := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h := residualCycleLength_mul_gcd k t
  rw [h0, Nat.zero_mul] at h
  omega

/-- Strict lower bound $1 < \lambda(k, t)$ whenever $1 \le k$ and $k \nmid t$. -/
theorem one_lt_residualCycleLength {k t : ℕ} (hk : 1 ≤ k) (hndvd : ¬ k ∣ t) :
    1 < residualCycleLength k t := by
  have hpos := residualCycleLength_pos hk t
  have hne : residualCycleLength k t ≠ 1 := fun h1 ↦ by
    have hgcd : Nat.gcd k t = k := by
      simpa [h1] using residualCycleLength_mul_gcd k t
    exact hndvd (hgcd ▸ Nat.gcd_dvd_right k t)
  omega

/-- When $k$ is odd, $\lambda(k, t)$ is odd. -/
theorem odd_residualCycleLength_of_odd {k : ℕ} (hk : Odd k) (t : ℕ) :
    Odd (residualCycleLength k t) := by
  rw [← residualCycleLength_mul_gcd k t] at hk
  exact (Nat.odd_mul.mp hk).1

/-- When $k$ is odd and $k \nmid t$, $\lambda(k, t) \ge 3$. -/
theorem three_le_residualCycleLength_of_odd {k t : ℕ} (hk : Odd k) (hndvd : ¬ k ∣ t) :
    3 ≤ residualCycleLength k t := by
  obtain ⟨m, hm⟩ := odd_residualCycleLength_of_odd hk t
  have hgt : 1 < residualCycleLength k t :=
    one_lt_residualCycleLength (by obtain ⟨c, rfl⟩ := hk; omega) hndvd
  omega

end Papers.arxiv_2608_12526
