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

public import Papers.arxiv_2608_12526.Defs
public import Papers.arxiv_2608_12526.ResidualCommutator
public import Papers.arxiv_2608_12526.BlockPropagation
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Residual Cycles and Universal Two-Transitivity

This module formalizes Section 6 (`\label{sec:antipodal}`, Proposition 6.1) and the main
two-transitivity theorem Theorem 1.2 of Benjamin Marsh,
*Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification*
(`arXiv:2608.12526`):

1. **Antipodal automorphisms**:
   When $k = 2h$ ($h \ge 1$) and $t = \mathrm{residualPart}(k, n) = h(2m + 1)$:
   - `antipodalEta`: $\eta = \rho^{-h} u_d$ fixes $(a, B)$ and shifts $X$ by $m$ (for $a < h$)
     or $m + 1$ (for $h \le a$) modulo $t$.
   - `antipodalEtaStar`: $\eta^* = \rho^h \eta \rho^{-h}$ fixes $(a, B)$ and shifts $X$ by
     $m + 1$ (for $a < h$) or $m$ (for $h \le a$) modulo $t$.
   - `antipodalTheta`: $\theta = \eta^{m + 1} (\eta^*)^{-m}$ acts as the identity on piles
     $0 \le a < h$ (hence fixes card `0`) and shifts $X$ by $u = 2m + 1 \pmod t$ on piles
     $h \le a < 2h$.
2. **Antipodal two-transitivity (Proposition 6.1)**:
   - `two_pretransitive_of_antipodal`: proves 2-transitivity of `cyclicShuffleGroup k n` when
     $k = 2h$ ($h \ge 2$), $t > 1$, and $\gcd(k, t) = h$, splitting into $u = 1$ ($m = 0$, full
     unit gates via $\theta$ on $a \ge h$ and safe edge commutators) and $u \ge 3$ ($m \ge 1$,
     filling all safe blocks $w_0 \notin \{0, h\}$ via $1^d$ and forward $\sigma$ steps, then
     filling pile $h$ for $h \ge 3$ via $\sigma^d$ and $\theta$, and for $h = 2$ via parity of
     $Y$ using $\sigma^{-1}$ and $\theta$).
3. **Universal two-transitivity (Theorem 1.2)**:
   - `cyclicShuffleGroup_two_pretransitive`: for every $k \ge 3$ and $n \ge 1$ not a power of
     $k$, `cyclicShuffleGroup k n` acts 2-transitively on `Fin (k * n)`, together with concrete
     antipodal non-vacuity checks at `(k, n) = (4, 2)`, `(4, 6)`, and `(6, 9)`.

## Main declarations

- `Papers.arxiv_2608_12526.antipodalEta`,
  `Papers.arxiv_2608_12526.antipodalEtaStar`,
  `Papers.arxiv_2608_12526.antipodalTheta`,
  `Papers.arxiv_2608_12526.antipodalTheta_mem`,
  `Papers.arxiv_2608_12526.antipodalTheta_apply`,
  `Papers.arxiv_2608_12526.antipodalTheta_fix_zero`
- `Papers.arxiv_2608_12526.two_pretransitive_of_antipodal`
- `Papers.arxiv_2608_12526.cyclicShuffleGroup_two_pretransitive`
- `Papers.arxiv_2608_12526.cyclicShuffleGroup_four_two_two_pretransitive`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_four_six_two_pretransitive`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_six_nine_two_pretransitive`

## Source correspondence

- `main.tex` (`arXiv:2608.12526`):
  - Section 6:
    - `\label{eq:antipodal-hypothesis}`, `\label{eq:antipodal-residual}`:
      `antipodal_residual_decomposition`
    - `\label{eq:eta-definitions}`, `\label{eq:eta-star-action}`:
      `antipodalEta`, `antipodalEtaStar`, `antipodalEta_apply`, `antipodalEtaStar_apply`
    - `\label{eq:theta-definition}`, `\label{eq:theta-action}`:
      `antipodalTheta`, `antipodalTheta_apply`, `antipodalTheta_fix_zero`
    - `\label{prop:antipodal}`: `two_pretransitive_of_antipodal`
  - Section 1:
    - `\label{thm:two-transitive}`: `cyclicShuffleGroup_two_pretransitive`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Antipodal parameters and automorphisms -/

/-- Under the antipodal hypothesis `k = 2 * h` (`2 ≤ h`), `1 ≤ n`, and `gcd k t = h`,
`residualPart k n` factors as `h * (2 * m + 1)`. -/
theorem antipodal_residual_decomposition {k n h : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (hgcd : Nat.gcd k (residualPart k n) = h) :
    ∃ m : ℕ, residualPart k n = h * (2 * m + 1) := by
  have hdvd_h : h ∣ residualPart k n := hgcd ▸ Nat.gcd_dvd_right k (residualPart k n)
  obtain ⟨u, hu⟩ := hdvd_h
  have hndvd_k : ¬ k ∣ residualPart k n := not_dvd_residualPart (by omega) hn
  have hu_odd : u % 2 = 1 := by
    by_contra heven
    have hmod : u % 2 = 0 := by omega
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    exact hndvd_k ⟨q, by rw [hu, hk]; ring⟩
  refine ⟨u / 2, ?_⟩
  rw [hu]
  have hdiv : 2 * (u / 2) + 1 = u := by omega
  rw [hdiv]

/-- The half-rotation residual shift $\eta = \rho^{-h} u_d$. -/
def antipodalEta (k n h : ℕ) : Equiv.Perm (Fin (k * n)) :=
  (pileCyclePerm k n)⁻¹ ^ h * digitConj k n (residualDepth k n)

/-- Unfolding equality for `antipodalEta k n h`. -/
theorem antipodalEta_def (k n h : ℕ) :
    antipodalEta k n h = (pileCyclePerm k n)⁻¹ ^ h * digitConj k n (residualDepth k n) := by
  unfold antipodalEta; rfl

/-- `antipodalEta k n h` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem antipodalEta_mem (k n h : ℕ) : antipodalEta k n h ∈ cyclicShuffleGroup k n := by
  rw [antipodalEta_def]
  exact mul_mem (pow_mem (inv_mem (pileCyclePerm_mem_cyclicShuffleGroup k n)) h)
    (digitConj_mem_cyclicShuffleGroup k n (residualDepth k n))

/-- The conjugated half-rotation shift $\eta^* = \rho^h \eta \rho^{-h}$. -/
def antipodalEtaStar (k n h : ℕ) : Equiv.Perm (Fin (k * n)) :=
  pileCyclePerm k n ^ h * antipodalEta k n h * (pileCyclePerm k n)⁻¹ ^ h

/-- Unfolding equality for `antipodalEtaStar k n h`. -/
theorem antipodalEtaStar_def (k n h : ℕ) :
    antipodalEtaStar k n h =
      pileCyclePerm k n ^ h * antipodalEta k n h * (pileCyclePerm k n)⁻¹ ^ h := by
  unfold antipodalEtaStar; rfl

/-- `antipodalEtaStar k n h` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem antipodalEtaStar_mem (k n h : ℕ) :
    antipodalEtaStar k n h ∈ cyclicShuffleGroup k n := by
  rw [antipodalEtaStar_def]
  exact mul_mem
    (mul_mem (pow_mem (pileCyclePerm_mem_cyclicShuffleGroup k n) h)
      (antipodalEta_mem k n h))
    (pow_mem (inv_mem (pileCyclePerm_mem_cyclicShuffleGroup k n)) h)

/-- The antipodal block-shift commutator $\theta = \eta^{m + 1} (\eta^*)^{-m}$. -/
def antipodalTheta (k n h m : ℕ) : Equiv.Perm (Fin (k * n)) :=
  antipodalEta k n h ^ (m + 1) * (antipodalEtaStar k n h)⁻¹ ^ m

/-- Unfolding equality for `antipodalTheta k n h m`. -/
theorem antipodalTheta_def (k n h m : ℕ) :
    antipodalTheta k n h m = antipodalEta k n h ^ (m + 1) * (antipodalEtaStar k n h)⁻¹ ^ m := by
  unfold antipodalTheta; rfl

/-- `antipodalTheta k n h m` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem antipodalTheta_mem (k n h m : ℕ) :
    antipodalTheta k n h m ∈ cyclicShuffleGroup k n := by
  rw [antipodalTheta_def]
  exact mul_mem (pow_mem (antipodalEta_mem k n h) (m + 1))
    (pow_mem (inv_mem (antipodalEtaStar_mem k n h)) m)

private lemma pileCyclePerm_pow_half {k n h : ℕ} (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (pileCyclePerm k n ^ h) ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm
        (⟨(a.val + h) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩, B, X) := by
  rw [pileCyclePerm_pow_digitResidual]
  congr 1
  refine Prod.ext (Fin.ext ?_) rfl
  exact val_finRotate_pow_apply k h a

private lemma pileCyclePerm_inv_pow_half {k n h : ℕ} (hk : k = 2 * h) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    ((pileCyclePerm k n)⁻¹ ^ h) ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm
        (⟨(a.val + h) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩, B, X) := by
  rw [inv_pow]
  apply (pileCyclePerm k n ^ h).symm_apply_eq.mpr
  symm
  rw [pileCyclePerm_pow_half]
  congr 1
  refine Prod.ext (Fin.ext ?_) rfl
  dsimp only
  have hk_add : a.val + h + h = a.val + k := by omega
  rw [Nat.mod_add_mod, hk_add, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Explicit action of `antipodalEta k n h`:
fixes `(a, B)` and adds `m` (if `a < h`) or `m + 1` (if `h ≤ a`) to `X` modulo `t`. -/
theorem antipodalEta_apply {k n h m : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    antipodalEta k n h ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm
          (a, B, ⟨(X.val + m) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + (m + 1)) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  have hk_pos : 0 < k := by omega
  have ht_eq : residualPart k n = k * m + h := by rw [hm, hk]; ring
  have hr_eq : residualPart k n % k = h := by
    rw [ht_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv_eq : residualPart k n / k = m := by
    rw [ht_eq, Nat.add_comm, Nat.add_mul_div_left _ _ hk_pos,
      Nat.div_eq_of_lt (by omega : h < k), Nat.zero_add]
  rw [antipodalEta_def, Equiv.Perm.mul_apply, digitConj_depth_apply,
    pileCyclePerm_inv_pow_half hk]
  have ha_eq : (⟨((a.val + residualPart k n % k) % k + h) % k,
      Nat.mod_lt _ hk_pos⟩ : Fin k) = a := by
    ext
    dsimp only
    have hk_add : a.val + h + h = a.val + k := by omega
    rw [hr_eq, Nat.mod_add_mod, hk_add, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  rw [ha_eq]
  split_ifs with hlt
  · have hε : (a.val + residualPart k n % k) / k = 0 := by
      rw [hr_eq]; exact Nat.div_eq_of_lt (by omega)
    rw [hdiv_eq, hε, Nat.add_zero]
  · have ha_ge : h ≤ a.val := by omega
    have ha_lt : a.val < 2 * h := hk ▸ a.isLt
    have hε : (a.val + residualPart k n % k) / k = 1 := by
      rw [hr_eq]
      have hk_le : k ≤ a.val + h := by omega
      have hsub_lt : a.val + h - k < k := by omega
      have hsub := Nat.add_mul_div_left (a.val + h - k) 1 hk_pos
      rw [Nat.mul_one, Nat.sub_add_cancel hk_le, Nat.div_eq_of_lt hsub_lt,
        Nat.zero_add] at hsub
      exact hsub
    rw [hdiv_eq, hε, Nat.add_assoc]

/-- Explicit action of `antipodalEtaStar k n h`:
fixes `(a, B)` and adds `m + 1` (if `a < h`) or `m` (if `h ≤ a`) to `X` modulo `t`. -/
theorem antipodalEtaStar_apply {k n h m : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    antipodalEtaStar k n h ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + (m + 1)) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm
          (a, B, ⟨(X.val + m) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  have hk_pos : 0 < k := by omega
  have ha_lt : a.val < 2 * h := hk ▸ a.isLt
  have hk_add : a.val + h + h = a.val + k := by omega
  rw [antipodalEtaStar_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    pileCyclePerm_inv_pow_half hk, antipodalEta_apply hk hh hm]
  split_ifs with h1 h2 h2
  · exfalso
    have hmod : (a.val + h) % k = a.val + h := Nat.mod_eq_of_lt (by omega)
    have hv : (a.val + h) % k < h := h1
    rw [hmod] at hv
    omega
  · rw [pileCyclePerm_pow_half]
    have ha_back : (⟨((a.val + h) % k + h) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = a := by
      ext; dsimp only
      rw [Nat.mod_add_mod, hk_add, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    rw [ha_back]
  · rw [pileCyclePerm_pow_half]
    have ha_back : (⟨((a.val + h) % k + h) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = a := by
      ext; dsimp only
      rw [Nat.mod_add_mod, hk_add, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    rw [ha_back]
  · exfalso
    have hge : h ≤ a.val := by omega
    have hmod : (a.val + h) % k = a.val - h := by
      have heq : a.val + h = (a.val - h) + 1 * k := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hv : ¬ (a.val + h) % k < h := h1
    rw [hmod] at hv
    omega

private lemma antipodalEta_pow_apply {k n h m r : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    (antipodalEta k n h ^ r) ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm
          (a, B, ⟨(X.val + r * m) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + r * (m + 1)) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt X.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    split_ifs with hlt
    · rw [antipodalEta_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod, show X.val + r * m + m = X.val + (r + 1) * m by ring]
    · rw [antipodalEta_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod, show X.val + r * (m + 1) + (m + 1) = X.val + (r + 1) * (m + 1) by ring]

private lemma antipodalEtaStar_pow_apply {k n h m r : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    (antipodalEtaStar k n h ^ r) ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + r * (m + 1)) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + r * m) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt X.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    split_ifs with hlt
    · rw [antipodalEtaStar_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod, show X.val + r * (m + 1) + (m + 1) = X.val + (r + 1) * (m + 1) by ring]
    · rw [antipodalEtaStar_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod, show X.val + r * m + m = X.val + (r + 1) * m by ring]

/-- Explicit action of `antipodalTheta k n h m`:
fixes `(a, B, X)` for `a < h`, and translates `X` by `u = 2 * m + 1` modulo `t` for `h ≤ a`. -/
theorem antipodalTheta_apply {k n h m : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    antipodalTheta k n h m ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm (a, B, X)
      else
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + (2 * m + 1)) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  have ht_pos : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
  have hge_m1 : m + 1 ≤ residualPart k n := by
    rw [hm]
    calc m + 1 ≤ 2 * m + 1 := by omega
      _ = 1 * (2 * m + 1) := (Nat.one_mul _).symm
      _ ≤ h * (2 * m + 1) := Nat.mul_le_mul_right _ hh
  rw [antipodalTheta_def, Equiv.Perm.mul_apply, inv_pow]
  split_ifs with hlt
  · let Z : Fin (residualPart k n) :=
      ⟨(X.val + m * (residualPart k n - (m + 1))) % residualPart k n, Nat.mod_lt _ ht_pos⟩
    have hstar : (antipodalEtaStar k n h ^ m) ((digitResidualEquiv k n).symm (a, B, Z)) =
        (digitResidualEquiv k n).symm (a, B, X) := by
      rw [antipodalEtaStar_pow_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      dsimp only [Z]
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hge_m1,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt X.isLt]
    have hinv : (antipodalEtaStar k n h ^ m)⁻¹ ((digitResidualEquiv k n).symm (a, B, X)) =
        (digitResidualEquiv k n).symm (a, B, Z) :=
      (antipodalEtaStar k n h ^ m).symm_apply_eq.mpr hstar.symm
    rw [hinv, antipodalEta_pow_apply hk hh hm]
    simp only [hlt, ↓reduceIte]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    dsimp only [Z]
    rw [Nat.mod_add_mod, Nat.add_assoc, show (m + 1) * m = m * (m + 1) by ring,
      ← Nat.mul_add, Nat.sub_add_cancel hge_m1, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt X.isLt]
  · let Z : Fin (residualPart k n) :=
      ⟨(X.val + m * (residualPart k n - m)) % residualPart k n, Nat.mod_lt _ ht_pos⟩
    have hstar : (antipodalEtaStar k n h ^ m) ((digitResidualEquiv k n).symm (a, B, Z)) =
        (digitResidualEquiv k n).symm (a, B, X) := by
      rw [antipodalEtaStar_pow_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      dsimp only [Z]
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt X.isLt]
    have hinv : (antipodalEtaStar k n h ^ m)⁻¹ ((digitResidualEquiv k n).symm (a, B, X)) =
        (digitResidualEquiv k n).symm (a, B, Z) :=
      (antipodalEtaStar k n h ^ m).symm_apply_eq.mpr hstar.symm
    rw [hinv, antipodalEta_pow_apply hk hh hm]
    simp only [hlt, ↓reduceIte]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    dsimp only [Z]
    rw [Nat.mod_add_mod]
    have hid : m * (residualPart k n - m) + (m + 1) * (m + 1) =
        (2 * m + 1) + m * residualPart k n := by
      calc m * (residualPart k n - m) + (m + 1) * (m + 1)
          = (m * (residualPart k n - m) + m * m) + (2 * m + 1) := by ring
        _ = m * ((residualPart k n - m) + m) + (2 * m + 1) := by rw [← Nat.mul_add]
        _ = m * residualPart k n + (2 * m + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (2 * m + 1) + m * residualPart k n := by ring
    rw [Nat.add_assoc, hid, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

private lemma antipodalTheta_pow_apply {k n h m r : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h)
    (hm : residualPart k n = h * (2 * m + 1)) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    (antipodalTheta k n h m ^ r) ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val < h then
        (digitResidualEquiv k n).symm (a, B, X)
      else
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + r * (2 * m + 1)) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt X.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    split_ifs with hlt
    · rw [antipodalTheta_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
    · rw [antipodalTheta_apply hk hh hm]
      simp only [hlt, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod,
        show X.val + r * (2 * m + 1) + (2 * m + 1) = X.val + (r + 1) * (2 * m + 1) by ring]

/-- Card `0` lies in pile `0 < h`, so `antipodalTheta k n h m` fixes card `0`. -/
theorem antipodalTheta_fix_zero {k n h m : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (hm : residualPart k n = h * (2 * m + 1)) :
    antipodalTheta k n h m ⟨0, Nat.mul_pos (by omega) hn⟩ =
      ⟨0, Nat.mul_pos (by omega) hn⟩ := by
  rw [← digitResidualEquiv_symm_zero (by omega) hn, antipodalTheta_apply hk hh hm]
  have h0 : (⟨0, by omega⟩ : Fin k).val < h := hh
  simp only [h0, ↓reduceIte]

/-- `antipodalTheta k n h m` belongs to `MulAction.stabilizer (cyclicShuffleGroup k n) 0`. -/
theorem antipodalTheta_mem_stabilizer {k n h m : ℕ} (hk : k = 2 * h) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (hm : residualPart k n = h * (2 * m + 1)) :
    (⟨antipodalTheta k n h m, antipodalTheta_mem k n h m⟩ : cyclicShuffleGroup k n) ∈
      MulAction.stabilizer (cyclicShuffleGroup k n)
        (⟨0, Nat.mul_pos (by omega) hn⟩ : Fin (k * n)) :=
  MulAction.mem_stabilizer_iff.mpr (antipodalTheta_fix_zero hk hh hn hm)

/-! ### 2. Antipodal two-transitivity (Proposition 6.1) -/

private lemma smul_mem_orbit {G α : Type*} [Group G] [MulAction G α] (g : G) {x y : α}
    (hx : x ∈ MulAction.orbit G y) : g • x ∈ MulAction.orbit G y := by
  obtain ⟨h, hh⟩ := hx
  dsimp only at hh
  exact ⟨g * h, by change (g * h) • y = g • x; rw [mul_smul, hh]⟩

private lemma antipodal_safe_hasResidualUnitGate {k n h m : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h)
    (hn : 1 ≤ n) (hm : residualPart k n = h * (2 * m + 1))
    {L : Subgroup (Equiv.Perm (Fin (k * n)))}
    (hL_edge : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ h → edgeCommutator k n a ∈ L)
    (a : Fin k) (ha0 : a.val ≠ 0) (hah : a.val ≠ h) :
    HasResidualUnitGate k n L a := by
  have hkn0 : 0 < k * n := Nat.mul_pos (by omega) hn
  have hr_eq : residualPart k n % k = h := by
    have ht_eq : residualPart k n = k * m + h := by rw [hm, hk]; ring
    rw [ht_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have har0 : (a.val + residualPart k n % k) % k ≠ 0 := by
    rw [hr_eq]
    intro hdvd0
    have hlt : a.val + h < 3 * h := by have := a.isLt; omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdvd0
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq1, Nat.mul_one] at hq
    omega
  rw [hasResidualUnitGate_def]
  refine ⟨hkn0, edgeCommutator k n a, hL_edge a ha0 hah,
    edgeCommutator_zero (by omega) hn a ha0 har0, false, fun B X ↦ ?_⟩
  rw [edgeCommutator_apply_cases (by omega) a a B X]
  simp only [↓reduceIte, Bool.false_eq_true]
  congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
  rw [Nat.add_sub_assoc (Nat.zero_lt_of_lt X.isLt)]

private lemma antipodal_orbit_all_ones {k n h m : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (hm : residualPart k n = h * (2 * m + 1)) (ht : 1 < residualPart k n)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hσ : shufflePerm k n ∈ L)
    (hgate_one : HasResidualUnitGate k n L ⟨1, by omega⟩) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (fun _ ↦ ⟨1, by omega⟩, X) ∈
        MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  let prefixOnes : ℕ → Fin d → Fin k := fun r i ↦
    if i.val ≤ r then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hpo_le : ∀ r (i : Fin d), i.val ≤ r → prefixOnes r i = ⟨1, by omega⟩ :=
    fun r i hi ↦ by dsimp only [prefixOnes]; split_ifs; rfl
  have hpo_gt : ∀ r (i : Fin d), ¬ i.val ≤ r → prefixOnes r i = ⟨0, by omega⟩ :=
    fun r i hi ↦ by dsimp only [prefixOnes]; split_ifs; rfl
  have hseed : (wordResidualEquiv k n).symm (prefixOnes 0, ⟨0, by omega⟩) ∈
      MulAction.orbit L oneCard := by
    have hinv_eq : (shufflePerm k n)⁻¹ oneCard =
        (wordResidualEquiv k n).symm (prefixOnes 0, ⟨0, by omega⟩) := by
      ext
      rw [val_shufflePerm_inv_apply, val_wordResidualEquiv_symm]
      have hw0 : prefixOnes 0 = Fin.cons ⟨1, by omega⟩ (fun _ : Fin s ↦ ⟨0, by omega⟩) := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [prefixOnes]
      rw [hw0, val_baseWordEquiv_symm_cons]
      have hzero : ((baseWordEquiv k s).symm (fun _ : Fin s ↦ ⟨0, by omega⟩)).val = 0 := by
        induction s with
        | zero =>
          have hlt : ((baseWordEquiv k 0).symm (fun _ ↦ ⟨0, by omega⟩)).val < 1 :=
            ((baseWordEquiv k 0).symm _).isLt.trans_eq (Nat.pow_zero k)
          omega
        | succ q ih =>
          have hcons : (fun _ : Fin (q + 1) ↦ (⟨0, by omega⟩ : Fin k)) =
              Fin.cons ⟨0, by omega⟩ (fun _ : Fin q ↦ ⟨0, by omega⟩) := by
            funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [hcons, val_baseWordEquiv_symm_cons, ih]
          simp
      rw [hzero]
      dsimp [oneCard]
      simp only [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.div_eq_of_lt (by omega : 1 < k),
        Nat.one_mul, Nat.add_zero, pow_residualExp_mul_residualPart]
    rw [← hinv_eq]
    change ((⟨shufflePerm k n, hσ⟩ : L)⁻¹) • oneCard ∈ MulAction.orbit L oneCard
    exact smul_mem_orbit _ (MulAction.mem_orbit_self oneCard)
  have hrec : ∀ r ≤ s, ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (prefixOnes r, X) ∈ MulAction.orbit L oneCard := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have hhead : prefixOnes 0 0 = ⟨1, by omega⟩ := hpo_le 0 0 (by simp)
      exact orbit_wordResidual_of_hasResidualUnitGate (prefixOnes 0) (hhead ▸ hgate_one)
        ⟨0, by omega⟩ oneCard hseed X
    | succ r ih =>
      intro hrs X
      have hprev := ih (Nat.le_of_lt hrs) ⟨1, ht⟩
      have hmove : (shufflePerm k n)⁻¹ ((wordResidualEquiv k n).symm (prefixOnes r, ⟨1, ht⟩)) =
          (wordResidualEquiv k n).symm (prefixOnes (r + 1), ⟨1 / k, Nat.div_lt_of_lt_mul (by
            have : 1 < k * residualPart k n := by nlinarith
            omega)⟩) := by
        rw [shufflePerm_inv_wordResidual]
        have hnot : ¬ (Fin.last s).val ≤ r := by rw [Fin.val_last]; omega
        have hlast : prefixOnes r (Fin.last s) = ⟨0, by omega⟩ := hpo_gt r (Fin.last s) hnot
        congr 1
        refine Prod.ext ?_ (Fin.ext ?_)
        · funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · dsimp only
            rw [Fin.cons_zero, hpo_le (r + 1) 0 (by simp)]
            ext; dsimp only; rw [hlast]
            simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
          · change (Fin.init (prefixOnes r)) j = prefixOnes (r + 1) j.succ
            dsimp only [Fin.init]
            have hiff : j.castSucc.val ≤ r ↔ j.succ.val ≤ r + 1 := by simp
            by_cases hj : j.castSucc.val ≤ r
            · rw [hpo_le r j.castSucc hj, hpo_le (r + 1) j.succ (hiff.mp hj)]
            · rw [hpo_gt r j.castSucc hj, hpo_gt (r + 1) j.succ (mt hiff.mpr hj)]
        · dsimp only; rw [hlast]; simp
      have hin : (wordResidualEquiv k n).symm
          (prefixOnes (r + 1), ⟨1 / k, Nat.div_lt_of_lt_mul (by nlinarith)⟩) ∈
          MulAction.orbit L oneCard := by
        rw [← hmove]
        change ((⟨shufflePerm k n, hσ⟩ : L)⁻¹) •
          (wordResidualEquiv k n).symm (prefixOnes r, ⟨1, ht⟩) ∈ MulAction.orbit L oneCard
        exact smul_mem_orbit _ hprev
      have hhead : prefixOnes (r + 1) 0 = ⟨1, by omega⟩ := hpo_le (r + 1) 0 (by simp)
      exact orbit_wordResidual_of_hasResidualUnitGate (prefixOnes (r + 1)) (hhead ▸ hgate_one) _
        oneCard hin X
  have hs_all : prefixOnes s = fun _ ↦ ⟨1, by omega⟩ := by
    funext i
    rw [hpo_le s i (Nat.le_of_lt_succ i.isLt)]
  intro X
  rw [← hs_all]
  exact hrec s le_rfl X

private lemma exists_residual_from_one_of_lt {k t : ℕ} (hk : 4 ≤ k) (hkt : k < t) (q : Fin k) :
    ∃ X : Fin t, (k * X.val + 1) / t = q.val := by
  let M : ℕ := q.val * t + k - 2
  have hM_eq : M = q.val * t + k - 2 := rfl
  have hM_lt : M < k * t := by
    have h1 : M < q.val * t + t := by omega
    have h2 : q.val * t + t = (q.val + 1) * t := (Nat.succ_mul q.val t).symm
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right t (Nat.succ_le_of_lt q.isLt))
  let X : Fin t := ⟨M / k, Nat.div_lt_of_lt_mul hM_lt⟩
  have hdivmod : k * X.val + M % k = M := Nat.div_add_mod M k
  have hmod_lt : M % k < k := Nat.mod_lt M (by omega)
  have hge : q.val * t ≤ k * X.val + 1 := by omega
  have hlt : k * X.val + 1 < (q.val + 1) * t := by
    have h1 : k * X.val ≤ M := by omega
    have h2 : (q.val + 1) * t = q.val * t + t := Nat.succ_mul q.val t
    omega
  refine ⟨X, ?_⟩
  have hrem : k * X.val + 1 - q.val * t < t := by
    have : (q.val + 1) * t = q.val * t + t := Nat.succ_mul q.val t
    omega
  have h := Nat.add_mul_div_right (k * X.val + 1 - q.val * t) q.val (by omega : 0 < t)
  rw [Nat.sub_add_cancel hge, Nat.div_eq_of_lt hrem, Nat.zero_add] at h
  exact h

private lemma antipodal_orbit_safe_block {k n h m : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (hm : residualPart k n = h * (2 * m + 1)) (hm1 : 1 ≤ m)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hσ : shufflePerm k n ∈ L)
    (hgate_safe : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ h → HasResidualUnitGate k n L a)
    (w : Fin (residualDepth k n) → Fin k) (hw0_ne : (w 0).val ≠ 0) (hw0_neh : (w 0).val ≠ h) :
    ∀ X : Fin (residualPart k n),
      (wordResidualEquiv k n).symm (w, X) ∈ MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  have hd_eq : d = s + 1 := rfl
  let t : ℕ := residualPart k n
  have hkt : k < t := by
    have ht_ge : 3 * h ≤ t := by
      dsimp only [t]
      rw [hm]
      calc 3 * h = h * 3 := Nat.mul_comm 3 h
        _ ≤ h * (2 * m + 1) := Nat.mul_le_mul_left h (by omega)
    omega
  have ht1 : 1 < t := by omega
  choose Xstep hstep_div using
    fun i : Fin d ↦ exists_residual_from_one_of_lt (k := k) (t := t) (by omega) hkt (w i)
  let fwdWord : ℕ → Fin d → Fin k := fun r i ↦
    if i.val + r < d then ⟨1, by omega⟩
    else if hr2 : i.val + r - d < d then w ⟨i.val + r - d, hr2⟩
    else ⟨1, by omega⟩
  have hfw_lt : ∀ r (i : Fin d), i.val + r < d → fwdWord r i = ⟨1, by omega⟩ :=
    fun r i hi ↦ by dsimp only [fwdWord]; split_ifs; rfl
  have hfw_ge : ∀ r (i : Fin d), ¬ i.val + r < d → ∀ hr2 : i.val + r - d < d,
      fwdWord r i = w ⟨i.val + r - d, hr2⟩ :=
    fun r i hi hr2 ↦ by dsimp only [fwdWord]; split_ifs; rfl
  have hstep : ∀ r ≤ d, ∀ X : Fin t,
      (wordResidualEquiv k n).symm (fwdWord r, X) ∈ MulAction.orbit L oneCard := by
    intro r
    induction r with
    | zero =>
      intro _ X
      have h0 : fwdWord 0 = fun _ ↦ ⟨1, by omega⟩ := by
        funext i
        exact hfw_lt 0 i (by simp)
      rw [h0]
      exact antipodal_orbit_all_ones hk hh hn hm ht1 hσ (hgate_safe ⟨1, by omega⟩ (by simp)
        (by dsimp only; omega)) X
    | succ r ih =>
      intro hrd X
      have hr_lt : r < d := by omega
      let Xr := Xstep ⟨r, hr_lt⟩
      have hprev := ih (Nat.le_of_lt hr_lt) Xr
      have hbr0 : fwdWord r 0 = ⟨1, by omega⟩ := hfw_lt r 0 (by simpa using hr_lt)
      have hfwd := shufflePerm_wordResidual k n (fwdWord r) Xr
      have hq_eq : (⟨(k * Xr.val + (fwdWord r 0).val) / t,
          Nat.div_lt_of_lt_mul (by
            calc k * Xr.val + (fwdWord r 0).val < k * Xr.val + k :=
                Nat.add_lt_add_left (fwdWord r 0).isLt _
              _ = k * (Xr.val + 1) := (Nat.mul_succ k Xr.val).symm
              _ ≤ k * t := Nat.mul_le_mul_left k (Nat.succ_le_of_lt Xr.isLt)
              _ = t * k := Nat.mul_comm k t)⟩ : Fin k) = w ⟨r, hr_lt⟩ := by
        ext; dsimp only; rw [hbr0]; exact hstep_div ⟨r, hr_lt⟩
      have hsnoc : Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail (fwdWord r)) (w ⟨r, hr_lt⟩) =
          fwdWord (r + 1) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last, hfw_ge (r + 1) (Fin.last s)
            (by rw [Fin.val_last, hd_eq]; omega) (by rw [Fin.val_last, hd_eq]; omega)]
          congr 1; exact Fin.ext (by simp only [Fin.val_last]; rw [hd_eq]; omega)
        · rw [Fin.snoc_castSucc]
          dsimp only [Fin.tail]
          have hiff : j.succ.val + r < d ↔ j.castSucc.val + (r + 1) < d := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          by_cases hj : j.succ.val + r < d
          · rw [hfw_lt r j.succ hj, hfw_lt (r + 1) j.castSucc (hiff.mp hj)]
          · have h2a : j.succ.val + r - d < d := by
              have hjlt := j.isLt
              simp only [Fin.val_succ]; rw [hd_eq] at *; omega
            have h2b : j.castSucc.val + (r + 1) - d < d := by
              have hjlt := j.isLt
              simp only [Fin.val_castSucc]; rw [hd_eq] at *; omega
            rw [hfw_ge r j.succ hj h2a, hfw_ge (r + 1) j.castSucc (mt hiff.mpr hj) h2b]
            congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      rw [hq_eq, hsnoc] at hfwd
      let R : Fin t :=
        ⟨(k * Xr.val + (fwdWord r 0).val) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt Xr.isLt)⟩
      have hin :
          (wordResidualEquiv k n).symm (fwdWord (r + 1), R) ∈ MulAction.orbit L oneCard := by
        rw [← hfwd]
        change (⟨shufflePerm k n, hσ⟩ : L) •
          (wordResidualEquiv k n).symm (fwdWord r, Xr) ∈ MulAction.orbit L oneCard
        exact smul_mem_orbit _ hprev
      have hhead : (fwdWord (r + 1) 0).val ≠ 0 ∧ (fwdWord (r + 1) 0).val ≠ h := by
        by_cases hlt : (0 : Fin d).val + (r + 1) < d
        · rw [hfw_lt (r + 1) 0 hlt]; dsimp only; omega
        · have hlt2 : (0 : Fin d).val + (r + 1) - d < d := by
            simp only [Fin.val_zero, Nat.zero_add]; rw [hd_eq] at *; omega
          rw [hfw_ge (r + 1) 0 hlt hlt2]
          have hidx0 : (⟨(0 : Fin d).val + (r + 1) - d, hlt2⟩ : Fin d) = 0 := by
            ext; simp only [Fin.val_zero, Nat.zero_add] at *; rw [hd_eq] at *; omega
          rw [hidx0]
          exact ⟨hw0_ne, hw0_neh⟩
      exact orbit_wordResidual_of_hasResidualUnitGate (fwdWord (r + 1))
        (hgate_safe _ hhead.1 hhead.2) _ oneCard hin X
  have hd : fwdWord d = w := by
    funext i
    rw [hfw_ge d i (by omega) (by simp)]
    congr 1; exact Fin.ext (by simp)
  intro X
  rw [← hd]
  exact hstep d le_rfl X

private lemma shufflePerm_pow_step {k n W X : ℕ} (hk : 1 ≤ k) (hW : W < k ^ residualDepth k n)
    (hX : X < residualPart k n) :
    ∀ r ≤ residualDepth k n,
      ((shufflePerm k n ^ r)
        ⟨W * residualPart k n + X, by
          have hmul : k ^ residualDepth k n * residualPart k n = k * n :=
            pow_residualDepth_mul_residualPart k n
          calc W * residualPart k n + X < (W + 1) * residualPart k n := by
                rw [Nat.succ_mul]; exact Nat.add_lt_add_left hX _
            _ ≤ k ^ residualDepth k n * residualPart k n :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hW)
            _ = k * n := hmul⟩).val =
        (W % k ^ (residualDepth k n - r)) * (k ^ r * residualPart k n) +
          (k ^ r * X + W / k ^ (residualDepth k n - r)) := by
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  let t : ℕ := residualPart k n
  have hmul : k ^ d * t = k * n := pow_residualDepth_mul_residualPart k n
  have hlt_kn : W * t + X < k * n := by
    calc W * t + X < (W + 1) * t := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hX _
      _ ≤ k ^ d * t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hW)
      _ = k * n := hmul
  intro r
  induction r with
  | zero =>
    intro _
    simp [Nat.mod_eq_of_lt hW, Nat.div_eq_of_lt hW]
  | succ r ih =>
    intro hrd
    have hr_le : r ≤ d := Nat.le_of_lt hrd
    have ihr := ih hr_le
    let d' : ℕ := d - (r + 1)
    have hdr : d - r = d' + 1 := by omega
    have hpow_dr : k ^ (d - r) = k * k ^ d' := by rw [hdr, pow_succ']
    have hpow_d'k : k ^ (d - r) = k ^ d' * k := by rw [hdr, pow_succ]
    let b_r := W % k ^ (d - r)
    let q_r := W / k ^ (d - r)
    let a := b_r / k ^ d'
    let b' := b_r % k ^ d'
    have hd'_pos : 0 < k ^ d' := Nat.pow_pos hk
    have ha_lt : a < k := by
      apply Nat.div_lt_of_lt_mul
      rw [← hpow_d'k]
      exact Nat.mod_lt W (Nat.pow_pos hk)
    have hb'_eq : b' = W % k ^ d' :=
      Nat.mod_mod_of_dvd W ⟨k, by rw [hdr, pow_succ]⟩
    have hb'_lt : b' < k ^ d' := Nat.mod_lt _ hd'_pos
    have hq_next : W / k ^ d' = q_r * k + a := by
      have h1 : k ^ (d - r) * q_r + b_r = W := Nat.div_add_mod W _
      have h2 : k ^ d' * a + b' = b_r := Nat.div_add_mod b_r _
      have hW_eq : (q_r * k + a) * k ^ d' + b' = W := by
        calc (q_r * k + a) * k ^ d' + b'
            = (k * k ^ d') * q_r + (k ^ d' * a + b') := by ring
          _ = k ^ (d - r) * q_r + b_r := by rw [hpow_dr, h2]
          _ = W := h1
      rw [← hW_eq, Nat.add_comm _ b', Nat.add_mul_div_right _ _ hd'_pos,
        Nat.div_eq_of_lt hb'_lt, Nat.zero_add]
    have hqr_lt : q_r < k ^ r := by
      apply Nat.div_lt_of_lt_mul
      have hpow_d : k ^ (d - r) * k ^ r = k ^ d := by
        rw [← pow_add, show d - r + r = d by omega]
      exact hpow_d.symm ▸ hW
    have hd'r_eq : d' + r = s := by
      have hd_def : d = s + 1 := rfl
      dsimp only [d']
      omega
    have hprod_n : k ^ d' * (k ^ r * t) = n := by
      rw [← Nat.mul_assoc, ← pow_add, hd'r_eq, pow_residualExp_mul_residualPart]
    let rem : ℕ := b' * (k ^ r * t) + (k ^ r * X + q_r)
    have hrem_lt : rem < n := by
      have hkX : k ^ r * X + q_r < k ^ r * t := by
        calc k ^ r * X + q_r < k ^ r * X + k ^ r := Nat.add_lt_add_left hqr_lt _
          _ = k ^ r * (X + 1) := (Nat.mul_succ _ _).symm
          _ ≤ k ^ r * t := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hX)
      calc rem = b' * (k ^ r * t) + (k ^ r * X + q_r) := rfl
        _ < b' * (k ^ r * t) + k ^ r * t := Nat.add_lt_add_left hkX _
        _ = (b' + 1) * (k ^ r * t) := (Nat.succ_mul _ _).symm
        _ ≤ k ^ d' * (k ^ r * t) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb'_lt)
        _ = n := hprod_n
    have hsplit_prev : b_r * (k ^ r * t) + (k ^ r * X + q_r) = a * n + rem := by
      have h2 : k ^ d' * a + b' = b_r := Nat.div_add_mod b_r _
      calc b_r * (k ^ r * t) + (k ^ r * X + q_r)
          = (k ^ d' * a + b') * (k ^ r * t) + (k ^ r * X + q_r) := by rw [h2]
        _ = a * (k ^ d' * (k ^ r * t)) + (b' * (k ^ r * t) + (k ^ r * X + q_r)) := by ring
        _ = a * n + rem := by rw [hprod_n]
    have hprev_eq : (shufflePerm k n ^ r) ⟨W * t + X, hlt_kn⟩ =
        ⟨a * n + rem, add_mul_lt_deck ha_lt hrem_lt⟩ :=
      Fin.ext (ihr.trans hsplit_prev)
    rw [pow_succ', Equiv.Perm.mul_apply, hprev_eq, shufflePerm_apply_add_mul ha_lt hrem_lt]
    dsimp only
    change k * rem + a =
      (W % k ^ d') * (k ^ (r + 1) * t) + (k ^ (r + 1) * X + W / k ^ d')
    rw [← hb'_eq, hq_next]
    calc k * rem + a
        = k * (b' * (k ^ r * t) + (k ^ r * X + q_r)) + a := rfl
      _ = b' * ((k ^ r * k) * t) + ((k ^ r * k) * X + (q_r * k + a)) := by ring
      _ = b' * (k ^ (r + 1) * t) + (k ^ (r + 1) * X + (q_r * k + a)) := by rw [pow_succ]

private lemma val_shufflePerm_pow_depth {k n W X : ℕ} (hk : 1 ≤ k)
    (hW : W < k ^ residualDepth k n) (hX : X < residualPart k n) :
    ((shufflePerm k n ^ residualDepth k n)
      ⟨W * residualPart k n + X, by
        have := pow_residualDepth_mul_residualPart k n; nlinarith⟩).val =
      k ^ residualDepth k n * X + W := by
  have h := shufflePerm_pow_step hk hW hX (residualDepth k n) le_rfl
  simpa [Nat.sub_self, Nat.mod_one, Nat.div_one] using h

private lemma antipodal_orbit_pile_h_of_three_le_h {k n h m : ℕ} (hk : k = 2 * h) (hh : 3 ≤ h)
    (hn : 1 ≤ n) (hm : residualPart k n = h * (2 * m + 1)) (hm1 : 1 ≤ m)
    {L : Subgroup (Equiv.Perm (Fin (k * n)))} (hσ : shufflePerm k n ∈ L)
    (hθ : antipodalTheta k n h m ∈ L)
    (hgate_safe : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ h → HasResidualUnitGate k n L a)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (digitResidualEquiv k n).symm (⟨h, by omega⟩, B, X) ∈
      MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < k * n := by nlinarith
  let oneCard : Fin (k * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp k n
  let d : ℕ := residualDepth k n
  let t : ℕ := residualPart k n
  let u : ℕ := 2 * m + 1
  have hu_pos : 0 < u := by omega
  have ht_eq : t = h * u := hm
  let x' : ℕ := X.val % u
  let j₀ : ℕ := X.val / u
  have hx'_lt : x' < u := Nat.mod_lt _ hu_pos
  have hj₀_lt : j₀ < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← ht_eq]; exact X.isLt)
  have hX_split : j₀ * u + x' = X.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod X.val u
  let j : ℕ := if u ≤ 2 * x' + 1 then 0 else 1
  have hj_lt : j < 2 := by dsimp [j]; split_ifs <;> omega
  have hXstar_lt : x' + j * u < t := by
    calc x' + j * u < u + j * u := Nat.add_lt_add_right hx'_lt _
      _ = (j + 1) * u := by ring
      _ ≤ 2 * u := Nat.mul_le_mul_right u (by omega)
      _ ≤ h * u := Nat.mul_le_mul_right u (by omega)
      _ = t := ht_eq.symm
  let Xstar : Fin t := ⟨x' + j * u, hXstar_lt⟩
  let a_h : Fin k := ⟨h, by omega⟩
  let x_star : Fin (k * n) := (digitResidualEquiv k n).symm (a_h, B, Xstar)
  let W : ℕ := h * k ^ s + B.val
  have hW_lt : W < k ^ d := by
    calc W = h * k ^ s + B.val := rfl
      _ < h * k ^ s + k ^ s := Nat.add_lt_add_left B.isLt _
      _ = (h + 1) * k ^ s := (Nat.succ_mul _ _).symm
      _ ≤ k * k ^ s := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ d := (pow_succ' k s).symm
  have hxstar_val : x_star.val = W * t + Xstar.val := val_digitResidualEquiv_symm k n a_h B Xstar
  let y : Fin (k * n) := (shufflePerm k n ^ d) x_star
  have hy_val : y.val = k ^ d * Xstar.val + W := by
    have hx_lt_kn : W * t + Xstar.val < k * n := by
      have hmul : k ^ d * t = k * n := pow_residualDepth_mul_residualPart k n
      calc W * t + Xstar.val < (W + 1) * t := by
            rw [Nat.succ_mul]; exact Nat.add_lt_add_left Xstar.isLt _
        _ ≤ k ^ d * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hW_lt)
        _ = k * n := hmul
    have hx_eq : x_star = ⟨W * t + Xstar.val, hx_lt_kn⟩ := Fin.ext hxstar_val
    change ((shufflePerm k n ^ d) x_star).val = _
    rw [hx_eq]
    exact val_shufflePerm_pow_depth (by omega) hW_lt Xstar.isLt
  have hn_eq : u * (h * k ^ s) = n := by
    have hmul : k ^ s * t = n := pow_residualExp_mul_residualPart k n
    calc u * (h * k ^ s) = k ^ s * (h * u) := by ring
      _ = k ^ s * t := by rw [← ht_eq]
      _ = n := hmul
  have hy_decomp : y.val =
      (2 * j + (2 * x' + 1) / u) * n +
        (((2 * x' + 1) % u) * (h * k ^ s) + B.val) := by
    have hkd : k ^ d = 2 * h * k ^ s := by
      rw [show d = s + 1 by rfl, pow_succ', hk, Nat.mul_assoc]
    have hdivmod : u * ((2 * x' + 1) / u) + (2 * x' + 1) % u = 2 * x' + 1 :=
      Nat.div_add_mod (2 * x' + 1) u
    rw [hy_val]
    calc k ^ d * (x' + j * u) + (h * k ^ s + B.val)
        = (2 * h * k ^ s) * (x' + j * u) + h * k ^ s + B.val := by rw [hkd]; ring
      _ = 2 * j * (u * (h * k ^ s)) + (2 * x' + 1) * (h * k ^ s) + B.val := by ring
      _ = 2 * j * (u * (h * k ^ s)) +
            (u * ((2 * x' + 1) / u) + (2 * x' + 1) % u) * (h * k ^ s) + B.val := by
          rw [hdivmod]
      _ = (2 * j + (2 * x' + 1) / u) * (u * (h * k ^ s)) +
            (((2 * x' + 1) % u) * (h * k ^ s) + B.val) := by ring
      _ = (2 * j + (2 * x' + 1) / u) * n +
            (((2 * x' + 1) % u) * (h * k ^ s) + B.val) := by rw [hn_eq]
  have hrem_lt : ((2 * x' + 1) % u) * (h * k ^ s) + B.val < n := by
    have hmod_lt : (2 * x' + 1) % u < u := Nat.mod_lt _ hu_pos
    have hB_lt : B.val < h * k ^ s :=
      lt_of_lt_of_le B.isLt (Nat.le_mul_of_pos_left _ (by omega))
    calc ((2 * x' + 1) % u) * (h * k ^ s) + B.val
        < ((2 * x' + 1) % u) * (h * k ^ s) + h * k ^ s := Nat.add_lt_add_left hB_lt _
      _ = ((2 * x' + 1) % u + 1) * (h * k ^ s) := (Nat.succ_mul _ _).symm
      _ ≤ u * (h * k ^ s) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hmod_lt)
      _ = n := hn_eq
  have hy_pile : (digitResidualEquiv k n y).1.val = 2 * j + (2 * x' + 1) / u := by
    rw [val_fst_digitResidualEquiv, hy_decomp, Nat.add_comm,
      Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hy_pile_safe : (digitResidualEquiv k n y).1.val ≠ 0 ∧
      (digitResidualEquiv k n y).1.val ≠ h := by
    rw [hy_pile]
    dsimp [j]
    split_ifs with hu_le
    · have hq : (2 * x' + 1) / u = 1 := by
        have hsub_lt : 2 * x' + 1 - u < u := by omega
        have h1 := Nat.add_mul_div_left (2 * x' + 1 - u) 1 hu_pos
        rw [Nat.mul_one, Nat.sub_add_cancel hu_le, Nat.div_eq_of_lt hsub_lt,
          Nat.zero_add] at h1
        exact h1
      rw [hq]; omega
    · have hq : (2 * x' + 1) / u = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq]; omega
  obtain ⟨⟨wy, Yy⟩, hy_eq⟩ := (wordResidualEquiv k n).symm.surjective y
  have hwy0 : wy 0 = (digitResidualEquiv k n y).1 := by
    have h1 : (wordResidualEquiv k n y).1 0 = (digitResidualEquiv k n y).1 := by
      ext; rw [val_wordResidualEquiv_zero, val_fst_digitResidualEquiv]
    calc wy 0 = (wordResidualEquiv k n ((wordResidualEquiv k n).symm (wy, Yy))).1 0 := by
          rw [Equiv.apply_symm_apply]
      _ = (wordResidualEquiv k n y).1 0 := by rw [hy_eq]
      _ = (digitResidualEquiv k n y).1 := h1
  have hy_orbit : y ∈ MulAction.orbit L oneCard := by
    rw [← hy_eq]
    exact antipodal_orbit_safe_block hk (by omega) hn hm hm1 hσ hgate_safe wy
      (hwy0 ▸ hy_pile_safe.1) (hwy0 ▸ hy_pile_safe.2) Yy
  have hxstar_orbit : x_star ∈ MulAction.orbit L oneCard := by
    have hpow : (((⟨shufflePerm k n, hσ⟩ : L)⁻¹) ^ d) • y = x_star := by
      change ((shufflePerm k n)⁻¹ ^ d) ((shufflePerm k n ^ d) x_star) = x_star
      rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [← hpow]
    exact smul_mem_orbit _ hy_orbit
  let r : ℕ := h - j + j₀
  have hx_eq : ((⟨antipodalTheta k n h m, hθ⟩ : L) ^ r) • x_star =
      (digitResidualEquiv k n).symm (a_h, B, X) := by
    change (antipodalTheta k n h m ^ r) ((digitResidualEquiv k n).symm (a_h, B, Xstar)) =
      (digitResidualEquiv k n).symm (a_h, B, X)
    rw [antipodalTheta_pow_apply hk (by omega) hm]
    have hnot : ¬ a_h.val < h := by dsimp [a_h]; omega
    simp only [hnot, ↓reduceIte]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    dsimp only [Xstar, r]
    have hid : x' + j * u + (h - j + j₀) * u = X.val + t := by
      calc x' + j * u + (h - j + j₀) * u
          = x' + j₀ * u + (j + (h - j)) * u := by ring
        _ = (j₀ * u + x') + h * u := by rw [Nat.add_sub_cancel' (by omega)]; ring
        _ = X.val + t := by rw [hX_split, ← ht_eq]
    rw [hid, Nat.add_mod_right, Nat.mod_eq_of_lt X.isLt]
  rw [← hx_eq]
  exact smul_mem_orbit _ hxstar_orbit

private lemma antipodal_orbit_pile_two_of_h_two {n m : ℕ} (hn : 1 ≤ n)
    (hm : residualPart 4 n = 2 * (2 * m + 1)) (hm1 : 1 ≤ m)
    {L : Subgroup (Equiv.Perm (Fin (4 * n)))} (hσ : shufflePerm 4 n ∈ L)
    (hθ : antipodalTheta 4 n 2 m ∈ L)
    (hgate_safe : ∀ a : Fin 4, a.val ≠ 0 → a.val ≠ 2 → HasResidualUnitGate 4 n L a)
    (w : Fin (residualDepth 4 n) → Fin 4) (hw0 : (w 0).val = 2)
    (Y : Fin (residualPart 4 n)) :
    (wordResidualEquiv 4 n).symm (w, Y) ∈ MulAction.orbit L ⟨1, by nlinarith⟩ := by
  have hkn1 : 1 < 4 * n := by nlinarith
  let oneCard : Fin (4 * n) := ⟨1, hkn1⟩
  let s : ℕ := residualExp 4 n
  let t : ℕ := residualPart 4 n
  let u : ℕ := 2 * m + 1
  have ht_pos : 0 < t := Nat.zero_lt_of_lt Y.isLt
  have ht_eq : t = 2 * u := hm
  have hodd : ∀ Z : Fin t, Z.val % 2 = 1 →
      (wordResidualEquiv 4 n).symm (w, Z) ∈ MulAction.orbit L oneCard := by
    intro Z hZ_odd
    let zlast : Fin 4 := w (Fin.last s)
    let M : ℕ := zlast.val * t + Z.val
    have hM_lt : M < 4 * t := by
      calc M = zlast.val * t + Z.val := rfl
        _ < zlast.val * t + t := Nat.add_lt_add_left Z.isLt _
        _ = (zlast.val + 1) * t := (Nat.succ_mul _ _).symm
        _ ≤ 4 * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt zlast.isLt)
    let a : Fin 4 := ⟨M % 4, Nat.mod_lt _ (by decide)⟩
    let X : Fin t := ⟨M / 4, Nat.div_lt_of_lt_mul hM_lt⟩
    have ha_odd : a.val % 2 = 1 := by
      have hdiv2 : M % 2 = 1 := by
        have hmul_t : zlast.val * t = 2 * (zlast.val * u) :=
          (congrArg (zlast.val * ·) ht_eq).trans (Nat.mul_left_comm zlast.val 2 u)
        have hM_eq : M = 2 * (zlast.val * u) + Z.val := by
          change zlast.val * t + Z.val = 2 * (zlast.val * u) + Z.val
          rw [hmul_t]
        omega
      have h4 : (M % 4) % 2 = M % 2 := Nat.mod_mod_of_dvd M ⟨2, rfl⟩
      dsimp only [a]; omega
    have ha_safe : a.val ≠ 0 ∧ a.val ≠ 2 := by omega
    let w' : Fin (residualDepth 4 n) → Fin 4 := Fin.cons a (Fin.init w)
    have hw'_orbit : (wordResidualEquiv 4 n).symm (w', X) ∈ MulAction.orbit L oneCard :=
      antipodal_orbit_safe_block (k := 4) (n := n) (h := 2) rfl (by decide) hn hm hm1 hσ
        hgate_safe w' (by simpa [w'] using ha_safe.1) (by simpa [w'] using ha_safe.2) X
    have hmove : shufflePerm 4 n ((wordResidualEquiv 4 n).symm (w', X)) =
        (wordResidualEquiv 4 n).symm (w, Z) := by
      rw [shufflePerm_wordResidual]
      have h4X : 4 * X.val + (w' 0).val = M := by
        change 4 * (M / 4) + M % 4 = M
        exact Nat.div_add_mod M 4
      congr 1
      refine Prod.ext ?_ (Fin.ext ?_)
      · have hq : (⟨(4 * X.val + (w' 0).val) / t,
            Nat.div_lt_of_lt_mul (by
              calc 4 * X.val + (w' 0).val < 4 * X.val + 4 :=
                  Nat.add_lt_add_left (w' 0).isLt _
                _ = 4 * (X.val + 1) := (Nat.mul_succ 4 X.val).symm
                _ ≤ 4 * t := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt X.isLt)
                _ = t * 4 := Nat.mul_comm 4 t)⟩ : Fin 4) = zlast := by
          ext; dsimp only; rw [h4X]
          change (zlast.val * t + Z.val) / t = zlast.val
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht_pos, Nat.div_eq_of_lt Z.isLt,
            Nat.zero_add]
        rw [hq]
        change Fin.snoc (Fin.init w) (w (Fin.last s)) = w
        exact Fin.snoc_init_self w
      · dsimp only; rw [h4X]
        change (zlast.val * t + Z.val) % t = Z.val
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt Z.isLt]
    rw [← hmove]
    change (⟨shufflePerm 4 n, hσ⟩ : L) • (wordResidualEquiv 4 n).symm (w', X) ∈
      MulAction.orbit L oneCard
    exact smul_mem_orbit _ hw'_orbit
  rcases Nat.mod_two_eq_zero_or_one Y.val with hY_even | hY_odd
  · let Y' : Fin t := ⟨(Y.val + u) % t, Nat.mod_lt _ ht_pos⟩
    have hY'_odd : Y'.val % 2 = 1 := by
      have h2t : (Y.val + u) % t % 2 = (Y.val + u) % 2 :=
        Nat.mod_mod_of_dvd (Y.val + u) ⟨u, ht_eq⟩
      dsimp only [Y']
      rw [h2t]
      omega
    have hY'_orbit : (wordResidualEquiv 4 n).symm (w, Y') ∈ MulAction.orbit L oneCard :=
      hodd Y' hY'_odd
    let B : Fin (4 ^ s) := (baseWordEquiv 4 s).symm (Fin.tail w)
    have hstep : antipodalTheta 4 n 2 m ((wordResidualEquiv 4 n).symm (w, Y')) =
        (wordResidualEquiv 4 n).symm (w, Y) := by
      conv_lhs => rw [← Fin.cons_self_tail w, wordResidualEquiv_symm_cons]
      rw [antipodalTheta_apply (k := 4) (n := n) (h := 2) rfl (by decide) hm]
      have hnot : ¬ (w 0).val < 2 := by rw [hw0]; omega
      simp only [hnot, ↓reduceIte]
      conv_rhs => rw [← Fin.cons_self_tail w, wordResidualEquiv_symm_cons]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      dsimp only [Y']
      have hYadd : Y.val + u + (2 * m + 1) = Y.val + t := by
        rw [ht_eq]; dsimp [u]; ring
      rw [Nat.mod_add_mod, hYadd, Nat.add_mod_right, Nat.mod_eq_of_lt Y.isLt]
    rw [← hstep]
    change (⟨antipodalTheta 4 n 2 m, hθ⟩ : L) • (wordResidualEquiv 4 n).symm (w, Y') ∈
      MulAction.orbit L oneCard
    exact smul_mem_orbit _ hY'_orbit
  · exact hodd Y hY_odd

/-- **Proposition 6.1**:
If `k = 2 * h` with `2 ≤ h`, `1 ≤ n`, `1 < residualPart k n`, and
`Nat.gcd k (residualPart k n) = h`, then `cyclicShuffleGroup k n` is 2-transitive on
`Fin (k * n)`. -/
theorem two_pretransitive_of_antipodal {k n h : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) (hgcd : Nat.gcd k (residualPart k n) = h) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 := by
  obtain ⟨m, hm⟩ := antipodal_residual_decomposition hk hh hn hgcd
  have hkn0 : 0 < k * n := Nat.mul_pos (by omega) hn
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have ht_h : residualPart k n = h := by simpa using hm
    refine two_pretransitive_of_hasResidualUnitGate (by omega) hn ht fun a ha0 ↦ ?_
    by_cases hah : a.val = h
    · rw [hasResidualUnitGate_def]
      refine ⟨hkn0, antipodalTheta k n h 0, antipodalTheta_mem k n h 0,
        antipodalTheta_fix_zero hk (by omega) hn hm, true, fun B X ↦ ?_⟩
      rw [antipodalTheta_apply hk (by omega) hm]
      have hnot : ¬ a.val < h := by omega
      simp only [hnot, ↓reduceIte]
    · exact antipodal_safe_hasResidualUnitGate hk hh hn hm
        (fun b _ _ ↦ edgeCommutator_mem_cyclicShuffleGroup k n b) a ha0 hah
  · let zeroCard : Fin (k * n) := ⟨0, hkn0⟩
    let L : Subgroup (Equiv.Perm (Fin (k * n))) :=
      cyclicShuffleGroup k n ⊓ MulAction.stabilizer (Equiv.Perm (Fin (k * n))) zeroCard
    have hL_sub : L ≤ cyclicShuffleGroup k n := inf_le_left
    have hL_fix : ∀ g ∈ L, g zeroCard = zeroCard :=
      fun _ hg ↦ MulAction.mem_stabilizer_iff.mp hg.2
    have hσ_L : shufflePerm k n ∈ L :=
      ⟨shufflePerm_mem_cyclicShuffleGroup k n,
        MulAction.mem_stabilizer_iff.mpr (shufflePerm_zero (by omega) hn)⟩
    have hθ_L : antipodalTheta k n h m ∈ L :=
      ⟨antipodalTheta_mem k n h m,
        MulAction.mem_stabilizer_iff.mpr (antipodalTheta_fix_zero hk (by omega) hn hm)⟩
    have hL_edge : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ h → edgeCommutator k n a ∈ L := by
      intro a ha0 hah
      have hr_eq : residualPart k n % k = h := by
        have ht_eq : residualPart k n = k * m + h := by rw [hm, hk]; ring
        rw [ht_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have har0 : (a.val + residualPart k n % k) % k ≠ 0 := by
        rw [hr_eq]
        intro hdvd0
        have hlt : a.val + h < 3 * h := by have := a.isLt; omega
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdvd0
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
        have hq_lt : q < 2 := by nlinarith
        have hq1 : q = 1 := by omega
        rw [hq1, Nat.mul_one] at hq
        omega
      exact ⟨edgeCommutator_mem_cyclicShuffleGroup k n a,
        MulAction.mem_stabilizer_iff.mpr (edgeCommutator_zero (by omega) hn a ha0 har0)⟩
    have hgate_safe : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ h → HasResidualUnitGate k n L a :=
      antipodal_safe_hasResidualUnitGate hk hh hn hm hL_edge
    refine two_pretransitive_of_orbit_nonzero_piles (by omega) hn hL_sub hL_fix ?_
    intro x hx
    obtain ⟨⟨w, X⟩, hwx⟩ := (wordResidualEquiv k n).symm.surjective x
    have hw0 : (w 0).val ≠ 0 := by
      have h0 : ((wordResidualEquiv k n x).1 0).val ≠ 0 := by
        rw [val_wordResidualEquiv_zero, ← val_fst_digitResidualEquiv k n x]
        exact hx
      rw [← hwx, Equiv.apply_symm_apply] at h0
      exact h0
    rw [← hwx]
    by_cases hw0_h : (w 0).val = h
    · rcases eq_or_lt_of_le hh with rfl | hh3
      · subst hk
        exact antipodal_orbit_pile_two_of_h_two hn hm hm1 hσ_L hθ_L hgate_safe w hw0_h X
      · have hw0_fin : w 0 = ⟨h, by omega⟩ := Fin.ext hw0_h
        have hcons : (wordResidualEquiv k n).symm (w, X) =
            (digitResidualEquiv k n).symm
              (⟨h, by omega⟩, (baseWordEquiv k (residualExp k n)).symm (Fin.tail w), X) := by
          conv_lhs => rw [← Fin.cons_self_tail w]
          rw [wordResidualEquiv_symm_cons, hw0_fin]
        rw [hcons]
        exact antipodal_orbit_pile_h_of_three_le_h hk hh3 hn hm hm1 hσ_L hθ_L hgate_safe
          ((baseWordEquiv k (residualExp k n)).symm (Fin.tail w)) X
    · exact antipodal_orbit_safe_block hk hh hn hm hm1 hσ_L hgate_safe w hw0 hw0_h X

/-! ### 3. Universal two-transitivity (Theorem 1.2) and non-vacuity benchmarks -/

/-- **Theorem 1.2**:
For all `k ≥ 3` and `n ≥ 1` such that `n` is not a power of `k`, the cyclic shuffle group
`cyclicShuffleGroup k n` acts 2-transitively on `Fin (k * n)`. -/
theorem cyclicShuffleGroup_two_pretransitive {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hnpow : ∀ f : ℕ, n ≠ k ^ f) :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup k n) (Fin (k * n)) 2 := by
  have ht : 1 < residualPart k n := (one_lt_residualPart_iff (by omega) hn).mpr hnpow
  have hndvd : ¬ k ∣ residualPart k n := not_dvd_residualPart (by omega) hn
  have hlam : 1 < residualCycleLength k (residualPart k n) :=
    one_lt_residualCycleLength (by omega) hndvd
  rcases le_or_gt 3 (residualCycleLength k (residualPart k n)) with hge3 | hlt3
  · exact two_pretransitive_of_three_le_residualCycleLength hk hn ht hge3
  · have hlam2 : residualCycleLength k (residualPart k n) = 2 := by omega
    let h : ℕ := Nat.gcd k (residualPart k n)
    have hk_eq : k = 2 * h := by
      have hmul := residualCycleLength_mul_gcd k (residualPart k n)
      rw [hlam2] at hmul
      exact hmul.symm
    have hh : 2 ≤ h := by omega
    exact two_pretransitive_of_antipodal hk_eq hh hn ht rfl

/-- Non-vacuity witness for the antipodal `u = 1` regime (`k = 4, n = 2`, `h = 2, m = 0`):
`cyclicShuffleGroup 4 2` is 2-transitive on `Fin (4 * 2)`. -/
theorem cyclicShuffleGroup_four_two_two_pretransitive :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 4 2) (Fin (4 * 2)) 2 := by
  refine cyclicShuffleGroup_two_pretransitive (by decide) (by decide) fun f h ↦ ?_
  match f with
  | 0 => norm_num at h
  | f + 1 =>
    have h4 : 4 ^ 1 ≤ 4 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness for the antipodal `h = 2, u ≥ 3` regime (`k = 4, n = 6`, `h = 2, m = 1`):
`cyclicShuffleGroup 4 6` is 2-transitive on `Fin (4 * 6)`. -/
theorem cyclicShuffleGroup_four_six_two_pretransitive :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 4 6) (Fin (4 * 6)) 2 := by
  refine cyclicShuffleGroup_two_pretransitive (by decide) (by decide) fun f h ↦ ?_
  match f with
  | 0 => norm_num at h
  | 1 => norm_num at h
  | f + 2 =>
    have h16 : 4 ^ 2 ≤ 4 ^ (f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Non-vacuity witness for the antipodal `3 ≤ h, u ≥ 3` regime (`k = 6, n = 9`, `h = 3, m = 1`):
`cyclicShuffleGroup 6 9` is 2-transitive on `Fin (6 * 9)`. -/
theorem cyclicShuffleGroup_six_nine_two_pretransitive :
    MulAction.IsMultiplyPretransitive (cyclicShuffleGroup 6 9) (Fin (6 * 9)) 2 := by
  refine cyclicShuffleGroup_two_pretransitive (by decide) (by decide) fun f h ↦ ?_
  match f with
  | 0 => norm_num at h
  | 1 => norm_num at h
  | f + 2 =>
    have h36 : 6 ^ 2 ≤ 6 ^ (f + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end Papers.arxiv_2608_12526
