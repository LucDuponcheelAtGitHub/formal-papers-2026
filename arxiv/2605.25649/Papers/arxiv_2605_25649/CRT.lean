module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Nurowski, "What if we decompose a
   simple tone? The Chinese remainder theorem and structured Levi graphs in music",
   arXiv:2605.25649v1, https://arxiv.org/abs/2605.25649v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# Chinese Remainder Decomposition for $n$-TET Pitch Spaces

This module formalizes Section 2 (`\label{sec:crt}`) of Paweł Nurowski's *"What if we decompose
a simple tone? The Chinese remainder theorem and structured Levi graphs in music"*
(`arXiv:2605.25649`):

- The general multi-factor Chinese Remainder Theorem ring isomorphism
  $\Phi : \mathbb{Z}_n \xrightarrow{\sim} \prod_{i} \mathbb{Z}_{n_i}$ for positive pairwise
  coprime moduli $n_i$ with $n = \prod_i n_i$.
- Existence and uniqueness of the primitive basis tones mapping to $(1, 0)$ and $(0, 1)$ in any
  two-factor coprime decomposition $n = p \cdot q$.
- The 12-TET decomposition $\mathbb{Z}_{12} \cong \mathbb{Z}_3 \times \mathbb{Z}_4$, showing that
  $4 \mapsto (1, 0)$, $9 \mapsto (0, 1)$, $1 \mapsto (1, 1)$, and verifying all 12 coordinates of
  Figure 1.
- The 10-TET decomposition $\mathbb{Z}_{10} \cong \mathbb{Z}_2 \times \mathbb{Z}_5$, showing that
  $5 \mapsto (1, 0)$, $6 \mapsto (0, 1)$, $1 \mapsto (1, 1)$, and verifying all 10 coordinates of
  Figure 2.

## Main declarations

- `Papers.«arxiv-2605.25649».chineseRemainderPi`: general $k$-factor CRT ring isomorphism.
- `Papers.«arxiv-2605.25649».existsUnique_crt_basis`: unique primitive basis tones for $p \cdot q$.
- `Papers.«arxiv-2605.25649».crt12`, `crt12_table`: 12-TET $\mathbb{Z}_3 \times \mathbb{Z}_4$ grid.
- `Papers.«arxiv-2605.25649».crt10`, `crt10_table`: 10-TET $\mathbb{Z}_2 \times \mathbb{Z}_5$ grid.

## Source correspondence

- `\label{sec:crt}` (Theorem 1, eqs. (1)--(3), Figures 1--2): all declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2605_25649

section GeneralCRT

/-- **Theorem 1 (Chinese Remainder Theorem).** Let $n_i$ ($i \in \iota$) be positive integers that
are pairwise coprime, and let $n = \prod_i n_i$. Then $x \mapsto (x \bmod n_i)_{i \in \iota}$ is a
ring isomorphism $\mathbb{Z}_n \xrightarrow{\sim} \prod_i \mathbb{Z}_{n_i}$. -/
noncomputable def chineseRemainderPi {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hpos : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) :
    ZMod (∏ i, n i) ≃+* Π i, ZMod (n i) := by
  classical
  let _ : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'⟩
  let _ : ∀ i, NeZero (n i) := fun i ↦ ⟨(hpos i).ne'⟩
  let φ : ZMod (∏ i, n i) →+* Π i, ZMod (n i) :=
    RingHom.pi fun i ↦ ZMod.castHom (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) (ZMod (n i))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdvd : ∀ i ∈ (Finset.univ : Finset ι), n i ∣ x.val := by
      intro i _
      have hxi : (φ x) i = 0 := congrFun hx i
      change (ZMod.cast x : ZMod (n i)) = 0 at hxi
      rw [← ZMod.natCast_zmod_val x,
        ZMod.cast_natCast (Finset.dvd_prod_of_mem n (Finset.mem_univ i))] at hxi
      exact (ZMod.natCast_eq_zero_iff x.val (n i)).mp hxi
    have hprod_aux : ∀ (s : Finset ι),
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (n i).Coprime (n j)) →
        (∀ i ∈ s, n i ∣ x.val) → (∏ i ∈ s, n i) ∣ x.val := by
      intro s
      induction s using Finset.induction with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hs hds
        rw [Finset.prod_insert ha]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hds a (Finset.mem_insert_self a s)) ?_
        · exact Nat.Coprime.prod_right fun j hj ↦
            hs a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
              (ne_of_mem_of_not_mem hj ha).symm
        · exact ih (fun i hi j hj hij ↦ hs i (Finset.mem_insert_of_mem hi)
            j (Finset.mem_insert_of_mem hj) hij) fun i hi ↦ hds i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i, n i) ∣ x.val :=
      hprod_aux Finset.univ (fun _ _ _ _ hij ↦ hcop hij) hdvd
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact hprod
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, ?_⟩
    simp [ZMod.card]
  exact RingEquiv.ofBijective φ hbij

@[simp]
theorem chineseRemainderPi_apply {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hpos : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j)))
    (x : ZMod (∏ i, n i)) (i : ι) :
    chineseRemainderPi n hpos hcop x i = ZMod.cast x :=
  rfl

/-- For any two coprime moduli `p` and `q`, there exist unique primitive tones `x_p, x_q` in
`ZMod (p * q)` mapping to `(1, 0)` and `(0, 1)` under `ZMod.chineseRemainder`. -/
theorem existsUnique_crt_basis {p q : ℕ} (hcop : p.Coprime q) :
    (∃! x : ZMod (p * q), ZMod.chineseRemainder hcop x = (1, 0)) ∧
      (∃! y : ZMod (p * q), ZMod.chineseRemainder hcop y = (0, 1)) :=
  ⟨(ZMod.chineseRemainder hcop).bijective.existsUnique (1, 0),
    (ZMod.chineseRemainder hcop).bijective.existsUnique (0, 1)⟩

end GeneralCRT

section TwelveTET

/-- The 12-TET Chinese remainder isomorphism `ZMod 12 ≃+* ZMod 3 × ZMod 4`. -/
def crt12 : ZMod 12 ≃+* ZMod 3 × ZMod 4 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)

@[simp]
theorem crt12_apply (x : ZMod 12) : crt12 x = (ZMod.cast x, ZMod.cast x) :=
  rfl

/-- Root `0` maps to `(0, 0)` in `ZMod 3 × ZMod 4`. -/
theorem crt12_zero : crt12 0 = (0, 0) := by decide

/-- Semitone `1` maps to `(1, 1)` in `ZMod 3 × ZMod 4`. -/
theorem crt12_one : crt12 1 = (1, 1) := by decide

/-- Major third `4` maps to `(1, 0)` in `ZMod 3 × ZMod 4`. -/
theorem crt12_four : crt12 4 = (1, 0) := by decide

/-- Major sixth `9` maps to `(0, 1)` in `ZMod 3 × ZMod 4`. -/
theorem crt12_nine : crt12 9 = (0, 1) := by decide

/-- Full 12-TET coordinate table on `ZMod 3 × ZMod 4` (Figure 1). -/
theorem crt12_table :
    crt12 0 = (0, 0) ∧ crt12 4 = (1, 0) ∧ crt12 8 = (2, 0) ∧
    crt12 9 = (0, 1) ∧ crt12 1 = (1, 1) ∧ crt12 5 = (2, 1) ∧
    crt12 6 = (0, 2) ∧ crt12 10 = (1, 2) ∧ crt12 2 = (2, 2) ∧
    crt12 3 = (0, 3) ∧ crt12 7 = (1, 3) ∧ crt12 11 = (2, 3) := by
  decide

end TwelveTET

section TenTET

/-- The 10-TET Chinese remainder isomorphism `ZMod 10 ≃+* ZMod 2 × ZMod 5`. -/
def crt10 : ZMod 10 ≃+* ZMod 2 × ZMod 5 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 2 5)

@[simp]
theorem crt10_apply (x : ZMod 10) : crt10 x = (ZMod.cast x, ZMod.cast x) :=
  rfl

/-- Root `0` maps to `(0, 0)` in `ZMod 2 × ZMod 5`. -/
theorem crt10_zero : crt10 0 = (0, 0) := by decide

/-- Step `1` maps to `(1, 1)` in `ZMod 2 × ZMod 5`. -/
theorem crt10_one : crt10 1 = (1, 1) := by decide

/-- Primitive tone `5` maps to `(1, 0)` in `ZMod 2 × ZMod 5`. -/
theorem crt10_five : crt10 5 = (1, 0) := by decide

/-- Primitive tone `6` maps to `(0, 1)` in `ZMod 2 × ZMod 5`. -/
theorem crt10_six : crt10 6 = (0, 1) := by decide

/-- Full 10-TET coordinate table on `ZMod 2 × ZMod 5` (Figure 2). -/
theorem crt10_table :
    crt10 0 = (0, 0) ∧ crt10 5 = (1, 0) ∧
    crt10 6 = (0, 1) ∧ crt10 1 = (1, 1) ∧
    crt10 2 = (0, 2) ∧ crt10 7 = (1, 2) ∧
    crt10 8 = (0, 3) ∧ crt10 3 = (1, 3) ∧
    crt10 4 = (0, 4) ∧ crt10 9 = (1, 4) := by
  decide

end TenTET

end Papers.arxiv_2605_25649
