module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   generalized Stirling operators of the first kind arising from generalized Heisenberg
   algebra", arXiv:2606.09015, https://arxiv.org/abs/2606.09015v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09015.Defs

/-!
# Commutation Relations and Product Factorization in $\mathrm{GHA}_f$

Shift laws, commutator identities, normal-ordering step reductions, and the ascending and
descending product factorizations for $(a^\dagger)^k a^k$ in a generalized Heisenberg algebra
$\mathrm{GHA}_f$.

## Main declarations

- `a_pow_mul_zpow_H`, `zpow_H_mul_aDag_pow`: iterated shift laws for $f^j(H)$ past $a^m$ and
  $(a^\dagger)^m$.
- `a_pow_mul_quantumOpFirst`, `quantumOpFirst_mul_aDag_pow`, `a_pow_mul_quantumOpSecond`,
  `quantumOpSecond_mul_aDag_pow`: shift laws for $[n]_f(f^j(H))$ and $(n)_f[f^j(H)]$.
- `a_mul_aDag_pow_sub`, `a_pow_mul_aDag_sub`, `commute_quantumOpFirst_numberOp`,
  `commute_quantumOpSecond_numberOp`: power commutators and commutativity with $a^\dagger a$.
- `aDag_pow_mul_a`, `aDag_pow_mul_a_sum_eq`, `aDag_pow_mul_a_expansion`,
  `aDag_pow_succ_mul_a_pow_succ`: normal-ordering reduction identities.
- `commute_numberOp_sub_quantumOpSecond`, `theorem_3_1`, `theorem_3_1_reverse`: pairwise
  commutativity of the factorization factors and both orderings of the product formula for
  $(a^\dagger)^k a^k$.

## Source correspondence

Compiled source `TK_Kim_151.tex` (Section 2, compiled Eqs. (9)--(11), lines 165--173, and
Section 3, compiled Eqs. (17)--(18), (23)--(24), lines 219--282, Theorem 3.1):

- Shift and commutator identities compiled Eqs. (9)--(11): `a_pow_mul_quantumOpFirst`,
  `quantumOpFirst_mul_aDag_pow`, `a_mul_aDag_pow_sub`, `a_pow_mul_aDag_sub`,
  `commute_quantumOpFirst_numberOp`.
- Step reductions compiled Eqs. (17), (23)--(24): `aDag_pow_mul_a`, `aDag_pow_mul_a_sum_eq`,
  `aDag_pow_mul_a_expansion`, `aDag_pow_succ_mul_a_pow_succ`.
- Product factorization Theorem 3.1 / compiled Eq. (18) (lines 234--240):
  `commute_numberOp_sub_quantumOpSecond`, `theorem_3_1`, `theorem_3_1_reverse`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 3.4.
-/

public section

namespace Papers.arxiv_2606_09015

open Finset

/-! ### Commutation and shift rules -/

section CommutationRules

universe v

variable {𝒜 : Type v} [Ring 𝒜] {a aDag H : 𝒜} {f : Equiv.Perm 𝒜}

/-- Iterated annihilation shift $a^m f^j(H) = f^{m+j}(H) a^m$ for $m \in \mathbb{N}$. -/
theorem a_pow_mul_zpow_H (hG : IsGenHeisenbergTriple a aDag H f) (m : ℕ) (j : ℤ) :
    a ^ m * (f ^ j) H = (f ^ ((m : ℤ) + j)) H * a ^ m := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hidx : ((m : ℤ) + j) + 1 = ((m + 1 : ℕ) : ℤ) + j := by omega
    rw [pow_succ', mul_assoc, ih j, ← mul_assoc, hG.a_mul_zpow_H ((m : ℤ) + j), hidx, mul_assoc,
      ← pow_succ']

/-- Iterated creation shift $f^j(H) (a^\dagger)^m = (a^\dagger)^m f^{j+m}(H)$ for
$m \in \mathbb{N}$. -/
theorem zpow_H_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f) (m : ℕ) (j : ℤ) :
    (f ^ j) H * aDag ^ m = aDag ^ m * (f ^ (j + (m : ℤ))) H := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    have hidx : (j + (m : ℤ)) + 1 = j + ((m + 1 : ℕ) : ℤ) := by omega
    rw [pow_succ, ← mul_assoc, ih j, mul_assoc, hG.zpow_H_mul_aDag (j + (m : ℤ)), hidx, ← mul_assoc,
      ← pow_succ]

/-- Shift of $[n]_f(f^j(H))$ past $a^m$:
$a^m [n]_f(f^j(H)) = [n]_f(f^{m+j}(H)) a^m$. -/
theorem a_pow_mul_quantumOpFirst (hG : IsGenHeisenbergTriple a aDag H f)
    (m : ℕ) (n j : ℤ) :
    a ^ m * quantumOpFirst f n ((f ^ j) H) =
      quantumOpFirst f n ((f ^ ((m : ℤ) + j)) H) * a ^ m := by
  have hidx : (m : ℤ) + (n + j) = n + ((m : ℤ) + j) := by omega
  rw [quantumOpFirst_def, quantumOpFirst_def, ← Equiv.Perm.mul_apply, ← zpow_add,
    ← Equiv.Perm.mul_apply, ← zpow_add, mul_sub, sub_mul, a_pow_mul_zpow_H hG,
    a_pow_mul_zpow_H hG, hidx]

/-- Shift of $[n]_f(f^j(H))$ past $(a^\dagger)^m$:
$[n]_f(f^j(H)) (a^\dagger)^m = (a^\dagger)^m [n]_f(f^{j+m}(H))$. -/
theorem quantumOpFirst_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f)
    (m : ℕ) (n j : ℤ) :
    quantumOpFirst f n ((f ^ j) H) * aDag ^ m =
      aDag ^ m * quantumOpFirst f n ((f ^ (j + (m : ℤ))) H) := by
  have hidx : (n + j) + (m : ℤ) = n + (j + (m : ℤ)) := by omega
  rw [quantumOpFirst_def, quantumOpFirst_def, ← Equiv.Perm.mul_apply, ← zpow_add,
    ← Equiv.Perm.mul_apply, ← zpow_add, sub_mul, mul_sub, zpow_H_mul_aDag_pow hG,
    zpow_H_mul_aDag_pow hG, hidx]

/-- Shift of $(n)_f[f^j(H)]$ past $a^m$:
$a^m (n)_f[f^j(H)] = (n)_f[f^{m+j}(H)] a^m$. -/
theorem a_pow_mul_quantumOpSecond (hG : IsGenHeisenbergTriple a aDag H f)
    (m : ℕ) (n j : ℤ) :
    a ^ m * quantumOpSecond f n ((f ^ j) H) =
      quantumOpSecond f n ((f ^ ((m : ℤ) + j)) H) * a ^ m := by
  have hidx : (m : ℤ) + (-n + j) = -n + ((m : ℤ) + j) := by omega
  rw [quantumOpSecond_eq_sub, quantumOpSecond_eq_sub, ← Equiv.Perm.mul_apply, ← zpow_add,
    ← Equiv.Perm.mul_apply, ← zpow_add, mul_sub, sub_mul, a_pow_mul_zpow_H hG,
    a_pow_mul_zpow_H hG, hidx]

/-- Shift of $(n)_f[f^j(H)]$ past $(a^\dagger)^m$:
$(n)_f[f^j(H)] (a^\dagger)^m = (a^\dagger)^m (n)_f[f^{j+m}(H)]$. -/
theorem quantumOpSecond_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f)
    (m : ℕ) (n j : ℤ) :
    quantumOpSecond f n ((f ^ j) H) * aDag ^ m =
      aDag ^ m * quantumOpSecond f n ((f ^ (j + (m : ℤ))) H) := by
  have hidx : (-n + j) + (m : ℤ) = -n + (j + (m : ℤ)) := by omega
  rw [quantumOpSecond_eq_sub, quantumOpSecond_eq_sub, ← Equiv.Perm.mul_apply, ← zpow_add,
    ← Equiv.Perm.mul_apply, ← zpow_add, sub_mul, mul_sub, zpow_H_mul_aDag_pow hG,
    zpow_H_mul_aDag_pow hG, hidx]

/-- Commutator $[a, (a^\dagger)^{k+1}] = (a^\dagger)^k [k+1]_f(H)$. -/
theorem a_mul_aDag_pow_sub (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    a * aDag ^ (k + 1) - aDag ^ (k + 1) * a =
      aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H := by
  induction k with
  | zero =>
    simp [quantumOpFirst_one, hG.comm_a_aDag]
  | succ k ih =>
    have hstep : a * aDag ^ (k + 1) =
        aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H + aDag ^ (k + 1) * a :=
      sub_eq_iff_eq_add.mp ih
    have haaDag : a * aDag = quantumOpFirst f 1 H + aDag * a := by
      rw [quantumOpFirst_one]
      exact sub_eq_iff_eq_add.mp hG.comm_a_aDag
    have hshift : quantumOpFirst f ((k + 1 : ℕ) : ℤ) H * aDag =
        aDag * quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) := by
      simpa using quantumOpFirst_mul_aDag_pow hG 1 ((k + 1 : ℕ) : ℤ) 0
    have hcombine : quantumOpFirst f 1 H + quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) =
        quantumOpFirst f ((k + 2 : ℕ) : ℤ) H := by
      have hidx : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
      have h1 : (f ^ ((k + 1 : ℕ) : ℤ)) (f H) = (f ^ ((k + 2 : ℕ) : ℤ)) H := by
        calc
          (f ^ ((k + 1 : ℕ) : ℤ)) (f H)
              = (f ^ ((k + 1 : ℕ) : ℤ)) ((f ^ (1 : ℤ)) H) := by rw [zpow_one]
          _ = (f ^ (((k + 1 : ℕ) : ℤ) + 1)) H := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
          _ = (f ^ ((k + 2 : ℕ) : ℤ)) H := by rw [hidx]
      rw [quantumOpFirst_def, quantumOpFirst_def, quantumOpFirst_def, zpow_one, h1]
      abel
    have hp1 : aDag ^ (k + 2) = aDag ^ (k + 1) * aDag := pow_succ aDag (k + 1)
    have hp0 : aDag ^ (k + 1) = aDag ^ k * aDag := pow_succ aDag k
    calc
      a * aDag ^ (k + 2) - aDag ^ (k + 2) * a
          = (a * aDag ^ (k + 1)) * aDag - aDag ^ (k + 2) * a := by
              rw [hp1, ← mul_assoc]
      _ = (aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H + aDag ^ (k + 1) * a) * aDag -
            aDag ^ (k + 2) * a := by rw [hstep]
      _ = aDag ^ k * (quantumOpFirst f ((k + 1 : ℕ) : ℤ) H * aDag) +
            aDag ^ (k + 1) * (a * aDag) - aDag ^ (k + 2) * a := by
          simp only [add_mul, mul_assoc]
      _ = aDag ^ k * (aDag * quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H)) +
            aDag ^ (k + 1) * (quantumOpFirst f 1 H + aDag * a) - aDag ^ (k + 2) * a := by
          rw [haaDag, hshift]
      _ = (aDag ^ (k + 1) * quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) +
            aDag ^ (k + 1) * quantumOpFirst f 1 H + aDag ^ (k + 2) * a) - aDag ^ (k + 2) * a := by
          rw [mul_add, ← mul_assoc, ← hp0, ← mul_assoc, ← hp1, ← add_assoc]
      _ = (aDag ^ (k + 1) * (quantumOpFirst f 1 H + quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H)) +
            aDag ^ (k + 2) * a) - aDag ^ (k + 2) * a := by
          rw [add_comm (aDag ^ (k + 1) * quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H)), ← mul_add]
      _ = aDag ^ (k + 1) * quantumOpFirst f ((k + 2 : ℕ) : ℤ) H := by
          rw [add_sub_cancel_right, hcombine]

/-- Commutator $[a, (a^\dagger)^k] = (a^\dagger)^{k-1} [k]_f(H)$ for positive $k$. -/
theorem a_mul_aDag_pow_sub_of_pos (hG : IsGenHeisenbergTriple a aDag H f)
    {k : ℕ} (hk : 0 < k) :
    a * aDag ^ k - aDag ^ k * a = aDag ^ (k - 1) * quantumOpFirst f (k : ℤ) H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact a_mul_aDag_pow_sub hG m

/-- Commutator $[a^{k+1}, a^\dagger] = [k+1]_f(H) a^k$. -/
theorem a_pow_mul_aDag_sub (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    a ^ (k + 1) * aDag - aDag * a ^ (k + 1) =
      quantumOpFirst f ((k + 1 : ℕ) : ℤ) H * a ^ k := by
  induction k with
  | zero =>
    simp [quantumOpFirst_one, hG.comm_a_aDag]
  | succ k ih =>
    have hstep : a ^ (k + 1) * aDag =
        quantumOpFirst f ((k + 1 : ℕ) : ℤ) H * a ^ k + aDag * a ^ (k + 1) :=
      sub_eq_iff_eq_add.mp ih
    have haaDag : a * aDag = quantumOpFirst f 1 H + aDag * a := by
      rw [quantumOpFirst_one]
      exact sub_eq_iff_eq_add.mp hG.comm_a_aDag
    have hshift : a * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H =
        quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) * a := by
      simpa using a_pow_mul_quantumOpFirst hG 1 ((k + 1 : ℕ) : ℤ) 0
    have hcombine : quantumOpFirst f 1 H + quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) =
        quantumOpFirst f ((k + 2 : ℕ) : ℤ) H := by
      have hidx : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
      have h1 : (f ^ ((k + 1 : ℕ) : ℤ)) (f H) = (f ^ ((k + 2 : ℕ) : ℤ)) H := by
        calc
          (f ^ ((k + 1 : ℕ) : ℤ)) (f H)
              = (f ^ ((k + 1 : ℕ) : ℤ)) ((f ^ (1 : ℤ)) H) := by rw [zpow_one]
          _ = (f ^ (((k + 1 : ℕ) : ℤ) + 1)) H := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
          _ = (f ^ ((k + 2 : ℕ) : ℤ)) H := by rw [hidx]
      rw [quantumOpFirst_def, quantumOpFirst_def, quantumOpFirst_def, zpow_one, h1]
      abel
    have hp1 : a ^ (k + 2) = a * a ^ (k + 1) := pow_succ' a (k + 1)
    have hp0 : a ^ (k + 1) = a * a ^ k := pow_succ' a k
    calc
      a ^ (k + 2) * aDag - aDag * a ^ (k + 2)
          = a * (a ^ (k + 1) * aDag) - aDag * a ^ (k + 2) := by
              rw [hp1, mul_assoc]
      _ = a * (quantumOpFirst f ((k + 1 : ℕ) : ℤ) H * a ^ k + aDag * a ^ (k + 1)) -
            aDag * a ^ (k + 2) := by rw [hstep]
      _ = (a * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H) * a ^ k +
            (a * aDag) * a ^ (k + 1) - aDag * a ^ (k + 2) := by
          simp only [mul_add, mul_assoc]
      _ = (quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) * a) * a ^ k +
            (quantumOpFirst f 1 H + aDag * a) * a ^ (k + 1) - aDag * a ^ (k + 2) := by
          rw [haaDag, hshift]
      _ = ((quantumOpFirst f 1 H + quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H)) * a ^ (k + 1) +
            aDag * a ^ (k + 2)) - aDag * a ^ (k + 2) := by
          rw [add_mul, mul_assoc aDag, ← hp1, mul_assoc, ← hp0, ← add_assoc,
            add_comm (quantumOpFirst f ((k + 1 : ℕ) : ℤ) (f H) * a ^ (k + 1)), ← add_mul]
      _ = quantumOpFirst f ((k + 2 : ℕ) : ℤ) H * a ^ (k + 1) := by
          rw [add_sub_cancel_right, hcombine]

/-- Commutator $[a^k, a^\dagger] = [k]_f(H) a^{k-1}$ for positive $k$. -/
theorem a_pow_mul_aDag_sub_of_pos (hG : IsGenHeisenbergTriple a aDag H f)
    {k : ℕ} (hk : 0 < k) :
    a ^ k * aDag - aDag * a ^ k = quantumOpFirst f (k : ℤ) H * a ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact a_pow_mul_aDag_sub hG m

/-- Shifted Hamiltonians $f^j(H)$ commute with the number operator $N_f = a^\dagger a$. -/
theorem commute_zpow_H_numberOp (hG : IsGenHeisenbergTriple a aDag H f) (j : ℤ) :
    Commute ((f ^ j) H) (aDag * a) := by
  calc
    (f ^ j) H * (aDag * a) = ((f ^ j) H * aDag) * a := by rw [← mul_assoc]
    _ = (aDag * (f ^ (j + 1)) H) * a := by rw [hG.zpow_H_mul_aDag j]
    _ = aDag * ((f ^ (j + 1)) H * a) := by rw [mul_assoc]
    _ = aDag * (a * (f ^ j) H) := by rw [hG.a_mul_zpow_H j]
    _ = (aDag * a) * (f ^ j) H := by rw [← mul_assoc]

/-- Quantum operator functions $[k]_f(H)$ commute with $N_f = a^\dagger a$. -/
theorem commute_quantumOpFirst_numberOp (hG : IsGenHeisenbergTriple a aDag H f) (k : ℤ) :
    Commute (quantumOpFirst f k H) (aDag * a) := by
  rw [quantumOpFirst_def]
  exact (commute_zpow_H_numberOp hG k).sub_left (by simpa using commute_zpow_H_numberOp hG 0)

/-- Quantum operator functions $(k)_f[H]$ commute with $N_f = a^\dagger a$. -/
theorem commute_quantumOpSecond_numberOp (hG : IsGenHeisenbergTriple a aDag H f) (k : ℤ) :
    Commute (quantumOpSecond f k H) (aDag * a) := by
  have h0 : Commute H (aDag * a) := by simpa using commute_zpow_H_numberOp hG 0
  rw [quantumOpSecond_eq_sub]
  exact h0.sub_left (commute_zpow_H_numberOp hG (-k))

end CommutationRules

/-! ### Normal-ordering reductions and product factorization -/

section NormalOrdering

universe v

variable {𝒜 : Type v} [Ring 𝒜] {a aDag H : 𝒜} {f : Equiv.Perm 𝒜}

private theorem aDag_pow_mul_a_comm (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    aDag ^ (k + 1) * a =
      a * aDag ^ (k + 1) - aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H := by
  have h := sub_eq_iff_eq_add.mp (a_mul_aDag_pow_sub hG k)
  exact eq_sub_of_add_eq (by rw [add_comm, ← h])

/-- Single-annihilation normal-ordering reduction
$(a^\dagger)^{k+1} a = (a^\dagger a - (k)_f[H]) (a^\dagger)^k$. -/
theorem aDag_pow_mul_a (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    aDag ^ (k + 1) * a = (aDag * a - quantumOpSecond f (k : ℤ) H) * aDag ^ k := by
  have hshift : quantumOpFirst f ((k + 1 : ℕ) : ℤ) ((f ^ (-(k : ℤ))) H) * aDag ^ k =
      aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H := by
    have h0 := quantumOpFirst_mul_aDag_pow hG k ((k + 1 : ℕ) : ℤ) (-(k : ℤ))
    have hzero : -(k : ℤ) + (k : ℤ) = 0 := neg_add_cancel _
    simpa [hzero] using h0
  have haaDag : a * aDag = aDag * a + quantumOpFirst f 1 H := by
    rw [quantumOpFirst_one, add_comm]
    exact sub_eq_iff_eq_add.mp hG.comm_a_aDag
  have hdiff : quantumOpFirst f 1 H - quantumOpFirst f ((k + 1 : ℕ) : ℤ) ((f ^ (-(k : ℤ))) H) =
      -quantumOpSecond f (k : ℤ) H := by
    have h1 : ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 := by omega
    rw [quantumOpFirst_def, quantumOpFirst_def, quantumOpSecond_eq_sub,
      ← Equiv.Perm.mul_apply, ← zpow_add, h1, zpow_one]
    abel
  calc
    aDag ^ (k + 1) * a
        = a * aDag ^ (k + 1) - aDag ^ k * quantumOpFirst f ((k + 1 : ℕ) : ℤ) H :=
          aDag_pow_mul_a_comm hG k
    _ = (a * aDag) * aDag ^ k -
          quantumOpFirst f ((k + 1 : ℕ) : ℤ) ((f ^ (-(k : ℤ))) H) * aDag ^ k := by
        rw [pow_succ' aDag k, ← mul_assoc, hshift]
    _ = (aDag * a + quantumOpFirst f 1 H -
          quantumOpFirst f ((k + 1 : ℕ) : ℤ) ((f ^ (-(k : ℤ))) H)) * aDag ^ k := by
        rw [haaDag, ← sub_mul]
    _ = (aDag * a - quantumOpSecond f (k : ℤ) H) * aDag ^ k := by
        rw [add_sub_assoc, hdiff, ← sub_eq_add_neg]

/-- Explicit shifted-sum expansion
$(a^\dagger)^{n+1} a = a (a^\dagger)^{n+1} -
\left(\sum_{l=0}^{n} [1]_f(f^{-l}(H))\right) (a^\dagger)^n$. -/
theorem aDag_pow_mul_a_sum_eq (hG : IsGenHeisenbergTriple a aDag H f) (n : ℕ) :
    aDag ^ (n + 1) * a =
      a * aDag ^ (n + 1) -
        (∑ l ∈ Finset.range (n + 1), quantumOpFirst f 1 ((f ^ (-(l : ℤ))) H)) * aDag ^ n := by
  induction n with
  | zero =>
    have h0 : aDag * a = a * aDag - quantumOpFirst f 1 H := by
      rw [quantumOpFirst_one]
      exact eq_sub_of_add_eq (by rw [add_comm, ← sub_eq_iff_eq_add.mp hG.comm_a_aDag])
    rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
      Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq, h0]
  | succ n ih =>
    have haaDag : aDag * a = a * aDag - quantumOpFirst f 1 H := by
      rw [quantumOpFirst_one]
      exact eq_sub_of_add_eq (by rw [add_comm, ← sub_eq_iff_eq_add.mp hG.comm_a_aDag])
    have hshift :
        aDag ^ (n + 1) * quantumOpFirst f 1 H =
          quantumOpFirst f 1 ((f ^ (-((n + 1 : ℕ) : ℤ))) H) * aDag ^ (n + 1) := by
      have h0 := quantumOpFirst_mul_aDag_pow hG (n + 1) 1 (-((n + 1 : ℕ) : ℤ))
      have hzero : -((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) = 0 := neg_add_cancel _
      simpa [hzero] using h0.symm
    calc
      aDag ^ (n + 2) * a
          = aDag ^ (n + 1) * (aDag * a) := by rw [pow_succ aDag (n + 1), mul_assoc]
      _ = (aDag ^ (n + 1) * a) * aDag - aDag ^ (n + 1) * quantumOpFirst f 1 H := by
          rw [haaDag, mul_sub, mul_assoc]
      _ = (a * aDag ^ (n + 1) -
            (∑ l ∈ Finset.range (n + 1),
              quantumOpFirst f 1 ((f ^ (-(l : ℤ))) H)) * aDag ^ n) * aDag -
            quantumOpFirst f 1 ((f ^ (-((n + 1 : ℕ) : ℤ))) H) * aDag ^ (n + 1) := by
          rw [ih, hshift]
      _ = (a * aDag ^ (n + 2) -
            (∑ l ∈ Finset.range (n + 1),
              quantumOpFirst f 1 ((f ^ (-(l : ℤ))) H)) * aDag ^ (n + 1)) -
            quantumOpFirst f 1 ((f ^ (-((n + 1 : ℕ) : ℤ))) H) * aDag ^ (n + 1) := by
          rw [sub_mul, mul_assoc, mul_assoc, ← pow_succ aDag (n + 1), ← pow_succ aDag n]
      _ = a * aDag ^ (n + 2) -
            (∑ l ∈ Finset.range (n + 2),
              quantumOpFirst f 1 ((f ^ (-(l : ℤ))) H)) * aDag ^ (n + 1) := by
          rw [sub_sub, ← add_mul, ← Finset.sum_range_succ]

/-- Collapsed expansion
$(a^\dagger)^{n+1} a = a (a^\dagger)^{n+1} - (n+1)_f[f(H)] (a^\dagger)^n$. -/
theorem aDag_pow_mul_a_expansion (hG : IsGenHeisenbergTriple a aDag H f) (n : ℕ) :
    aDag ^ (n + 1) * a =
      a * aDag ^ (n + 1) - quantumOpSecond f ((n + 1 : ℕ) : ℤ) (f H) * aDag ^ n := by
  have hsum :
      ∑ l ∈ Finset.range (n + 1), quantumOpFirst f 1 ((f ^ (-(l : ℤ))) H) =
        quantumOpSecond f ((n + 1 : ℕ) : ℤ) (f H) := by
    rw [← sum_quantumOpFirst_one_zpow f (f H) (n + 1)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpt : (f ^ (-(l : ℤ))) H = (f ^ (-((l : ℤ) + 1))) (f H) := by
      have hidx : -(l : ℤ) = -((l : ℤ) + 1) + 1 := by omega
      calc
        (f ^ (-(l : ℤ))) H = (f ^ (-((l : ℤ) + 1) + 1)) H := by rw [hidx]
        _ = (f ^ (-((l : ℤ) + 1))) ((f ^ (1 : ℤ)) H) := by rw [zpow_add, Equiv.Perm.mul_apply]
        _ = (f ^ (-((l : ℤ) + 1))) (f H) := by rw [zpow_one]
    rw [hpt]
  rw [aDag_pow_mul_a_sum_eq hG n, hsum]

/-- Step relation $(a^\dagger)^{n+1} a^{n+1} = (a^\dagger a - (n)_f[H]) (a^\dagger)^n a^n$. -/
theorem aDag_pow_succ_mul_a_pow_succ (hG : IsGenHeisenbergTriple a aDag H f) (n : ℕ) :
    aDag ^ (n + 1) * a ^ (n + 1) =
      (aDag * a - quantumOpSecond f (n : ℤ) H) * (aDag ^ n * a ^ n) := by
  calc
    aDag ^ (n + 1) * a ^ (n + 1)
        = (aDag ^ (n + 1) * a) * a ^ n := by rw [pow_succ' a n, ← mul_assoc]
    _ = ((aDag * a - quantumOpSecond f (n : ℤ) H) * aDag ^ n) * a ^ n := by
        rw [aDag_pow_mul_a hG n]
    _ = (aDag * a - quantumOpSecond f (n : ℤ) H) * (aDag ^ n * a ^ n) := by
        rw [mul_assoc]

/-- Pairwise commutativity of the factorization factors
$a^\dagger a - (s)_f[H]$ and $a^\dagger a - (t)_f[H]$. -/
theorem commute_numberOp_sub_quantumOpSecond (hG : IsGenHeisenbergTriple a aDag H f)
    (s t : ℤ) :
    Commute (aDag * a - quantumOpSecond f s H) (aDag * a - quantumOpSecond f t H) := by
  have h1 : Commute (aDag * a) (aDag * a - quantumOpSecond f t H) :=
    (Commute.refl _).sub_right (commute_quantumOpSecond_numberOp hG t).symm
  have h2 : Commute (quantumOpSecond f s H) (aDag * a - quantumOpSecond f t H) :=
    (commute_quantumOpSecond_numberOp hG s).sub_right (hG.commute_quantumOpSecond s t)
  exact h1.sub_left h2

/-- Ascending product factorization of normally ordered monomials:
$(a^\dagger)^k a^k = \prod_{l=0}^{k-1} (a^\dagger a - (l)_f[H])$ for all $k \in \mathbb{N}$. -/
theorem theorem_3_1 (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    aDag ^ k * a ^ k =
      ((List.range k).map fun (l : ℕ) ↦ aDag * a - quantumOpSecond f (l : ℤ) H).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aDag_pow_succ_mul_a_pow_succ hG k, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    refine Commute.list_prod_right _ _ fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
    exact commute_numberOp_sub_quantumOpSecond hG k l

/-- Descending product factorization of normally ordered monomials:
$(a^\dagger)^k a^k = (a^\dagger a - (k-1)_f[H]) \cdots (a^\dagger a - (0)_f[H])$
for all $k \in \mathbb{N}$. -/
theorem theorem_3_1_reverse (hG : IsGenHeisenbergTriple a aDag H f) (k : ℕ) :
    aDag ^ k * a ^ k =
      ((List.range k).reverse.map fun (l : ℕ) ↦
        aDag * a - quantumOpSecond f (l : ℤ) H).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aDag_pow_succ_mul_a_pow_succ hG k, ih, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.map_cons, List.prod_cons]

end NormalOrdering

end Papers.arxiv_2606_09015
