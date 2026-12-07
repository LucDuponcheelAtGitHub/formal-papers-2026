module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28741.BCHCode

/-!
# Counterexample Designed Distance $\delta$, Coset Leader Proof, and Digit Gap Rules

This module formalizes Section IV Step 1 (Equations (10)–(13)) and the coset-leader digit analysis
of Section IV Step 2 of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong,
*Counterexamples to Charpin's Conjecture on BCH codes* (`arXiv:2607.28741v3`):

1. **Parameters and $q$-adic expansion of $\delta$ (Section IV, Step 1)**:
   * `mainDelta q m s`: $\delta = q^m - q^{m-1} - q^{m-1-u} - q^s - 1$ ($u = \lfloor m/4 \rfloor$).
   * `mainDeltaVec q m s`:
     $\bigl(q-2, (q-1)^{(u-1)}, q-2, (q-1)^{(b)}, q-2, (q-1)^{(s)}\bigr)$ ($b = m - u - s - 2$).
   * `qAdicVec_mainDelta` (Eq. 11 `\label{deltaq}`): $[\delta]_q = \mathrm{mainDeltaVec}\ q\ m\ s$.
   * `mainDelta_shift_gt` (Eq. 10 `\label{suf}`): $[\delta]_q Q^k > [\delta]_q$ for
     $1 \le k \le m - 1$.
   * `cosetLeader_mainDelta`, `boseDistance_mainDelta` (Theorem 1 Part 1 `\label{mainth}`):
     $\mathrm{cl}(\delta) = \delta$ and $d_B(\mathcal{C}_{(q,m,\delta)}) = \delta$.
2. **Characterization of $\mathrm{cl}(a) \ge \delta$ (Section IV, Step 2)**:
   * `le_sub_two_of_mainDelta_le_cosetLeader`, `add_mod_eq_sub_one_of_mainDelta_le_cosetLeader`,
     `add_u_add_mod_eq_sub_one_of_mainDelta_le_cosetLeader`,
     `card_eq_sub_two_le_three_of_mainDelta_le_cosetLeader`, and
     `cosetLeader_lt_mainDelta_of_qWeight_lt`.

## Main declarations

* `Papers.arxiv_2607_28741.mainDelta`, `Papers.arxiv_2607_28741.mainDeltaVec`
* `Papers.arxiv_2607_28741.qAdicVec_mainDelta`, `Papers.arxiv_2607_28741.mainDelta_shift_gt`
* `Papers.arxiv_2607_28741.cosetLeader_mainDelta`,
  `Papers.arxiv_2607_28741.boseDistance_mainDelta`
* `Papers.arxiv_2607_28741.card_eq_sub_two_le_three_of_mainDelta_le_cosetLeader`,
  `Papers.arxiv_2607_28741.cosetLeader_lt_mainDelta_of_qWeight_lt`

## Source correspondence

* Section I (Equation (1) `\label{1:gapb}`, Bose distance part) and Section IV Steps 1–2
  (Equations (10) `\label{suf}`, (11) `\label{deltaq}`, (12) `\label{hao}`, (13) `\label{bgequ}`)
  of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset

/-! ### 1. Designed distance $\delta$, parameter inequalities, and Step 1 of Theorem 1 -/

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 ≤ q ^ 1 := by simp [hq]
  _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

/-- The designed distance $\delta = q^m - q^{m-1} - q^{m-1-u} - q^s - 1$ of Theorem 1, where $u
= \lfloor m / 4 \rfloor$. -/
@[expose]
def mainDelta (q m s : ℕ) : ℕ :=
  q ^ m - q ^ (m - 1) - q ^ (m - 1 - m / 4) - q ^ s - 1

/-- Definitional expansion of `mainDelta`. -/
theorem mainDelta_def (q m s : ℕ) :
    mainDelta q m s = q ^ m - q ^ (m - 1) - q ^ (m - 1 - m / 4) - q ^ s - 1 := by rfl

/-- The explicit $q$-adic vector of $\delta$ from Equation (11):
$$\bigl(q-2, (q-1)^{(u-1)}, q-2, (q-1)^{(b)}, q-2, (q-1)^{(s)}\bigr),$$
which takes the value $q - 2$ at indices $0$, $u = \lfloor m / 4 \rfloor$, and
$u + b + 1 = m - 1 - s$, and $q - 1$ at all other indices $i \in \mathrm{Fin}\ m$. -/
def mainDeltaVec (q m s : ℕ) (i : Fin m) : ℕ :=
  if (i : ℕ) = 0 ∨ (i : ℕ) = m / 4 ∨ (i : ℕ) = m - 1 - s then q - 2 else q - 1

/-- Coordinate formula for `mainDeltaVec`. -/
theorem mainDeltaVec_apply (q m s : ℕ) (i : Fin m) :
    mainDeltaVec q m s i =
      if (i : ℕ) = 0 ∨ (i : ℕ) = m / 4 ∨ (i : ℕ) = m - 1 - s then q - 2 else q - 1 := by rfl

/-- Parameter bounds from Section IV Step 1 (Equations (12) `\label{hao}` and (13) `\label{bgequ}`):
for $m \ge 13$, $u = m / 4$, $t = (m - 1) / 3$, $u \le s < t$, and $b = m - u - s - 2$,
we have $3 \le u$, $s \le t - 1 \le 2u - 2$, and $u \le m - 3u \le b \le m - 2u - 2$. -/
theorem mainParam_bounds {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) :
    3 ≤ m / 4 ∧
      s ≤ (m - 1) / 3 - 1 ∧
      (m - 1) / 3 - 1 ≤ 2 * (m / 4) - 2 ∧
      m - 3 * (m / 4) ≤ m - m / 4 - s - 2 ∧
      m / 4 ≤ m - 3 * (m / 4) ∧
      m - m / 4 - s - 2 ≤ m - 2 * (m / 4) - 2 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Every entry of `mainDeltaVec q m s` lies in $\{0, \dots, q - 1\}$ when $q \ge 2$. -/
theorem isQAdicVec_mainDeltaVec {q m s : ℕ} (hq : 2 ≤ q) :
    IsQAdicVec q m (mainDeltaVec q m s) :=
  isQAdicVec_iff.mpr fun i ↦ by dsimp [mainDeltaVec]; split_ifs <;> omega

/-- Direct evaluation of `vecToNat q m (mainDeltaVec q m s) = mainDelta q m s`
(Equation (11) `\label{deltaq}`). -/
theorem vecToNat_mainDeltaVec {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    vecToNat q m (mainDeltaVec q m s) = mainDelta q m s := by
  have hq1 : 1 ≤ q := by omega
  set u := m / 4
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨u, by omega⟩
  let i₂ : Fin m := ⟨m - 1 - s, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hsub1 : q - 1 - (q - 2) = 1 := by omega
  have hpoint : ∀ i : Fin m, (q - 1 - mainDeltaVec q m s i) * q ^ (m - 1 - (i : ℕ)) =
      (if i = i₀ then q ^ (m - 1) else 0) + (if i = i₁ then q ^ (m - 1 - u) else 0) +
      (if i = i₂ then q ^ s else 0) := fun i ↦ by
    by_cases h0 : (i : ℕ) = 0
    · rw [show mainDeltaVec q m s i = q - 2 from ite_eq_left (Or.inl h0), hsub1, one_mul, h0,
        Nat.sub_zero, (Fin.ext h0 : i = i₀), ite_eq_left rfl, ite_eq_right hi₀₁,
        ite_eq_right hi₀₂]; omega
    · by_cases h1 : (i : ℕ) = u
      · rw [show mainDeltaVec q m s i = q - 2 from ite_eq_left (Or.inr (Or.inl h1)), hsub1,
          one_mul, h1, (Fin.ext h1 : i = i₁), ite_eq_right (Ne.symm hi₀₁), ite_eq_left rfl,
          ite_eq_right hi₁₂]; omega
      · by_cases h2 : (i : ℕ) = m - 1 - s
        · rw [show mainDeltaVec q m s i = q - 2 from ite_eq_left (Or.inr (Or.inr h2)), hsub1,
            one_mul, h2, show m - 1 - (m - 1 - s) = s by omega, (Fin.ext h2 : i = i₂),
            ite_eq_right (Ne.symm hi₀₂), ite_eq_right (Ne.symm hi₁₂), ite_eq_left rfl]; omega
        · have hvec : mainDeltaVec q m s i = q - 1 :=
            ite_eq_right (by rintro (h | h | h) <;> [exact h0 h; exact h1 h; exact h2 h])
          rw [hvec, Nat.sub_self, zero_mul, ite_eq_right (fun h ↦ h0 (congrArg Fin.val h)),
            ite_eq_right (fun h ↦ h1 (congrArg Fin.val h)),
            ite_eq_right (fun h ↦ h2 (congrArg Fin.val h))]; rfl
  have hsum_diff : ∑ i : Fin m, (q - 1 - mainDeltaVec q m s i) * q ^ (m - 1 - (i : ℕ)) =
      q ^ (m - 1) + q ^ (m - 1 - u) + q ^ s := by
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hle_vec : ∀ i : Fin m, mainDeltaVec q m s i ≤ q - 1 := fun i ↦ by
    dsimp [mainDeltaVec]; split_ifs <;> omega
  have hsum_add : vecToNat q m (mainDeltaVec q m s) +
      ∑ i : Fin m, (q - 1 - mainDeltaVec q m s i) * q ^ (m - 1 - (i : ℕ)) = q ^ m - 1 := by
    rw [vecToNat_def, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin m, (mainDeltaVec q m s x * q ^ (m - 1 - (x : ℕ)) +
        (q - 1 - mainDeltaVec q m s x) * q ^ (m - 1 - (x : ℕ)))) =
        ∑ x : Fin m, (q - 1) * q ^ (m - 1 - (x : ℕ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← add_mul, Nat.add_sub_of_le (hle_vec i)]
    rw [hcongr]
    simpa [vecToNat_def] using vecToNat_const_sub_one q m hq1
  rw [hsum_diff] at hsum_add; dsimp [mainDelta]
  change vecToNat q m (mainDeltaVec q m s) = q ^ m - q ^ (m - 1) - q ^ (m - 1 - u) - q ^ s - 1
  omega

/-- Lower bound $2 \le \delta$ for `mainDelta q m s` under the hypotheses of Theorem 1. -/
theorem two_le_mainDelta {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    2 ≤ mainDelta q m s := by
  rw [← vecToNat_mainDeltaVec hq hm hus hst, vecToNat_def]
  let i₁ : Fin m := ⟨1, by omega⟩
  let f : Fin m → ℕ := fun i ↦ mainDeltaVec q m s i * q ^ (m - 1 - (i : ℕ))
  have hle : f i₁ ≤ ∑ i : Fin m, f i :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁)
  have hval : mainDeltaVec q m s i₁ = q - 1 := by
    dsimp [mainDeltaVec, i₁]; exact ite_eq_right (by omega)
  have hpow : 2 ≤ q ^ (m - 1 - 1) := two_le_pow hq (by omega)
  have hq1' : 1 ≤ q - 1 := by omega
  have h2 : 2 ≤ (q - 1) * q ^ (m - 1 - 1) := by nlinarith
  have hfi₁ : f i₁ = (q - 1) * q ^ (m - 1 - 1) := by dsimp [f, i₁]; rw [hval]
  exact (hfi₁ ▸ h2).trans hle

/-- Upper bound $\delta < q^m - 1$ for `mainDelta q m s` under the hypotheses of Theorem 1. -/
theorem mainDelta_lt_pow_sub_one {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    mainDelta q m s < q ^ m - 1 := by
  rw [← vecToNat_mainDeltaVec hq hm hus hst]
  have hlt := vecToNat_lt_pow (isQAdicVec_mainDeltaVec (m := m) (s := s) hq)
  have hne : vecToNat q m (mainDeltaVec q m s) ≠ q ^ m - 1 := fun heq ↦ by
    have hvec := congrArg (qAdicVec q m) heq
    rw [qAdicVec_vecToNat (isQAdicVec_mainDeltaVec hq), qAdicVec_pow_sub_one (by omega)] at hvec
    have h0 := congrFun hvec ⟨0, by omega⟩
    have h0_val : mainDeltaVec q m s ⟨0, by omega⟩ = q - 2 := ite_eq_left (Or.inl rfl)
    rw [h0_val] at h0; omega
  omega

/-- **Equation (11)**: The $q$-adic vector $[\delta]_q$ of
$\delta = \mathrm{mainDelta}\ q\ m\ s$ is $\mathrm{mainDeltaVec}\ q\ m\ s$. -/
theorem qAdicVec_mainDelta {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    qAdicVec q m (mainDelta q m s) = mainDeltaVec q m s := by
  rw [← vecToNat_mainDeltaVec hq hm hus hst, qAdicVec_vecToNat (isQAdicVec_mainDeltaVec hq)]

/-- **Equation (10)** in Section IV Step 1: for all $1 \le k \le m - 1$,
$[\delta]_q Q^k > [\delta]_q$. -/
theorem mainDelta_shift_gt {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
      toLex (qAdicVec q m (mainDelta q m s)) <
        toLex (Matrix.vecMul (qAdicVec q m (mainDelta q m s)) (shiftMatrix m ^ k)) := by
  have hm1 : 1 ≤ m := by omega
  set u := m / 4
  rw [qAdicVec_mainDelta hq hm hus hst]
  intro k hk1 hkm
  by_cases hku : k = u
  · subst hku
    refine toLex_lt_of_eq_of_lt ⟨u, by omega⟩ (fun i hi ↦ ?_) ?_
    · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · have hmod : ((i : ℕ) + u) % m = u := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (Or.inl hi0), ite_eq_left (Or.inr (Or.inl hmod))]
      · have hi_lt : (i : ℕ) < u := hi
        have hmod : ((i : ℕ) + u) % m = (i : ℕ) + u := Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
      have hmod : (u + u) % m = 2 * u := by
        rw [show u + u = 2 * u by ring, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_right (by omega)]; omega
  · by_cases hkb : k = m - 1 - s
    · subst hkb
      refine toLex_lt_of_eq_of_lt ⟨u, by omega⟩ (fun i hi ↦ ?_) ?_
      · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
        rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
        · have hmod : ((i : ℕ) + (m - 1 - s)) % m = m - 1 - s := by
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [ite_eq_left (Or.inl hi0), ite_eq_left (Or.inr (Or.inr hmod))]
        · have hi_lt : (i : ℕ) < u := hi
          have hmod : ((i : ℕ) + (m - 1 - s)) % m = (i : ℕ) + (m - 1 - s) :=
            Nat.mod_eq_of_lt (by omega)
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
        have hmod : (u + (m - 1 - s)) % m = u + (m - 1 - s) := Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_right (by omega)]; omega
    · refine toLex_lt_of_first_lt hm1 ?_
      rw [vecMul_shiftMatrix_pow hm1]
      change mainDeltaVec q m s ⟨0, hm1⟩ < mainDeltaVec q m s ⟨(0 + k) % m, Nat.mod_lt _ hm1⟩
      dsimp [mainDeltaVec]
      have hmod : (0 + k) % m = k := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega)]; omega

/-- **Section IV, Step 1**: $\delta = \mathrm{mainDelta}\ q\ m\ s$ is a coset leader:
$\mathrm{cl}(\delta) = \delta$. -/
theorem cosetLeader_mainDelta {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    cosetLeader q m (mainDelta q m s) = mainDelta q m s :=
  cosetLeader_eq_self_of_shift_gt hq (by omega) (mainDelta_lt_pow_sub_one hq hm hus hst)
    (mainDelta_shift_gt hq hm hus hst)

/-- **Theorem 1, Part 1 (`\label{mainth}`, Eq. 1 `\label{1:gapb}`)**:
$d_B(\mathcal{C}_{(q,m,\delta)}) = \delta$. -/
theorem boseDistance_mainDelta {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    boseDistance F m β (mainDelta (Fintype.card F) m s) = mainDelta (Fintype.card F) m s := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (boseDistance_eq_self_iff_cosetLeader (by omega) hβ
    (two_le_mainDelta hq hm hus hst) (mainDelta_lt_pow_sub_one hq hm hus hst)).mpr
    (cosetLeader_mainDelta hq hm hus hst)

/-! ### 2. Characterization of $\mathrm{cl}(a) \ge \delta$ (Section IV, Step 2) -/

/-- Any $a < q^m - 1$ with $\mathrm{cl}(a) \ge \delta$ has
`toLex (mainDeltaVec q m s) ≤ toLex ([a]_q Q^k)` for every shift $k \in \mathbb{N}$. -/
theorem mainDeltaVec_le_shift_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) (k : ℕ) :
    toLex (mainDeltaVec q m s) ≤
      toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ k)) := by
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  have hmem : (a * q ^ (k % m)) % (q ^ m - 1) ∈ cyclotomicCosetNat q m a :=
    mod_mul_pow_mem_cyclotomicCosetNat hq hm1 (self_mem_cyclotomicCosetNat hm1 ha) (k % m)
  have hle : mainDelta q m s ≤ (a * q ^ (k % m)) % (q ^ m - 1) :=
    hcl.trans (cosetLeader_le_of_mem hmem)
  have hδ_pow : mainDelta q m s < q ^ m :=
    lt_of_lt_of_le (mainDelta_lt_pow_sub_one hq hm hus hst) (Nat.sub_le _ _)
  have hx_pow : (a * q ^ (k % m)) % (q ^ m - 1) < q ^ m :=
    lt_of_lt_of_le (lt_of_mem_cyclotomicCosetNat hq hm1 hmem) (Nat.sub_le _ _)
  have hlex : toLex (qAdicVec q m (mainDelta q m s)) ≤
      toLex (qAdicVec q m ((a * q ^ (k % m)) % (q ^ m - 1))) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt ((prop1_part1 hq1 hδ_pow hx_pow).2.mp hlt)
  rw [qAdicVec_mainDelta hq hm hus hst, prop1_part2 hq hm1 ha (k % m)] at hlex
  have hshift_eq : Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ (k % m)) =
      Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ k) := by
    ext i; rw [vecMul_shiftMatrix_pow hm1, vecMul_shiftMatrix_pow hm1]
    exact congrArg (qAdicVec q m a) (Fin.ext (by dsimp; rw [Nat.add_mod_mod]))
  rwa [hshift_eq] at hlex

/-- For any $a < q^m - 1$ with $\mathrm{cl}(a) \ge \delta$, every digit of $[a]_q$ belongs to
$\{q - 2, q - 1\}$ (Section IV Step 2 & Section VI Appendix). -/
theorem le_sub_two_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) (i : Fin m) :
    q - 2 ≤ qAdicVec q m a i := by
  have hm1 : 1 ≤ m := by omega
  by_contra hlt
  have hlex := mainDeltaVec_le_shift_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl (i : ℕ)
  have hgt : toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ (i : ℕ))) <
      toLex (mainDeltaVec q m s) := by
    refine toLex_lt_of_first_lt hm1 ?_
    rw [vecMul_shiftMatrix_pow hm1]
    change qAdicVec q m a ⟨(0 + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ < mainDeltaVec q m s ⟨0, hm1⟩
    dsimp [mainDeltaVec]
    have hmod : (0 + (i : ℕ)) % m = (i : ℕ) := by rw [zero_add, Nat.mod_eq_of_lt i.2]
    have hi_eq : (⟨(0 + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := Fin.ext hmod
    rw [hi_eq]; omega
  exact not_lt_of_ge hlex hgt

/-- **Rule 1 (Minimum cyclic gap $\ge u - 1$)**: If $\mathrm{cl}(a) \ge \delta$ and
$([a]_q)_i = q - 2$, then for every $1 \le d < u = \lfloor m / 4 \rfloor$,
$([a]_q)_{(i + d) \bmod m} = q - 1$. -/
theorem add_mod_eq_sub_one_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) {i : Fin m}
    (hi : qAdicVec q m a i = q - 2) :
    ∀ d : ℕ, 1 ≤ d → d < m / 4 →
      qAdicVec q m a ⟨((i : ℕ) + d) % m, Nat.mod_lt _ (by omega)⟩ = q - 1 := by
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 hdu
    have hlt_q : qAdicVec q m a ⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ < q :=
      isQAdicVec_iff.mp (isQAdicVec_qAdicVec hq1 a) _
    by_contra hne
    have hle_q2 : qAdicVec q m a ⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ ≤ q - 2 := by omega
    have hlex := mainDeltaVec_le_shift_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl (i : ℕ)
    have hgt : toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ (i : ℕ))) <
        toLex (mainDeltaVec q m s) := by
      refine toLex_lt_of_eq_of_lt ⟨d, by omega⟩ (fun t ht ↦ ?_) ?_
      · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
        rcases eq_or_ne (t : ℕ) 0 with ht0 | ht0
        · rw [ite_eq_left (Or.inl ht0)]
          have hmod : ((t : ℕ) + (i : ℕ)) % m = (i : ℕ) := by
            rw [ht0, zero_add, Nat.mod_eq_of_lt i.2]
          have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := Fin.ext hmod
          rw [hfin, hi]
        · have ht_lt : (t : ℕ) < d := ht
          rw [ite_eq_right (by omega)]
          have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
              ⟨((i : ℕ) + (t : ℕ)) % m, Nat.mod_lt _ hm1⟩ := Fin.ext (by dsimp; rw [add_comm])
          rw [hfin]; exact ih (t : ℕ) ht_lt (by omega) (by omega)
      · rw [vecMul_shiftMatrix_pow hm1]
        change qAdicVec q m a ⟨(d + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ <
          mainDeltaVec q m s ⟨d, by omega⟩
        dsimp [mainDeltaVec]
        have hfin : (⟨(d + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
            ⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ := Fin.ext (by dsimp; rw [add_comm])
        rw [ite_eq_right (by omega), hfin]; omega
    exact not_lt_of_ge hlex hgt

/-- **Rule 2 (Next cyclic gap after a gap of $u - 1$ is $\ge b$)**: If
$\mathrm{cl}(a) \ge \delta$, $([a]_q)_i = q - 2$, and $([a]_q)_{(i + u) \bmod m} = q - 2$,
then for every $1 \le r \le b = m - u - s - 2$, $([a]_q)_{(i + u + r) \bmod m} = q - 1$. -/
theorem add_u_add_mod_eq_sub_one_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) {i : Fin m}
    (hi : qAdicVec q m a i = q - 2)
    (hiu : qAdicVec q m a ⟨((i : ℕ) + m / 4) % m, Nat.mod_lt _ (by omega)⟩ = q - 2) :
    ∀ r : ℕ, 1 ≤ r → r ≤ m - m / 4 - s - 2 →
      qAdicVec q m a ⟨((i : ℕ) + m / 4 + r) % m, Nat.mod_lt _ (by omega)⟩ = q - 1 := by
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  set u := m / 4
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hrb
    have hlt_q : qAdicVec q m a ⟨((i : ℕ) + u + r) % m, Nat.mod_lt _ hm1⟩ < q :=
      isQAdicVec_iff.mp (isQAdicVec_qAdicVec hq1 a) _
    by_contra hne
    have hle_q2 : qAdicVec q m a ⟨((i : ℕ) + u + r) % m, Nat.mod_lt _ hm1⟩ ≤ q - 2 := by omega
    have hlex := mainDeltaVec_le_shift_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl (i : ℕ)
    have hgt : toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ (i : ℕ))) <
        toLex (mainDeltaVec q m s) := by
      refine toLex_lt_of_eq_of_lt ⟨u + r, by omega⟩ (fun t ht ↦ ?_) ?_
      · rw [vecMul_shiftMatrix_pow hm1]; dsimp [mainDeltaVec]
        rcases eq_or_ne (t : ℕ) 0 with ht0 | ht0
        · rw [ite_eq_left (Or.inl ht0)]
          have hmod : ((t : ℕ) + (i : ℕ)) % m = (i : ℕ) := by
            rw [ht0, zero_add, Nat.mod_eq_of_lt i.2]
          have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := Fin.ext hmod
          rw [hfin, hi]
        · rcases lt_trichotomy (t : ℕ) u with htu | htu | htu
          · rw [ite_eq_right (by omega)]
            have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
                ⟨((i : ℕ) + (t : ℕ)) % m, Nat.mod_lt _ hm1⟩ := Fin.ext (by dsimp; rw [add_comm])
            rw [hfin]
            exact add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl hi
              (t : ℕ) (by omega) htu
          · rw [ite_eq_left (Or.inr (Or.inl htu))]
            have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
                ⟨((i : ℕ) + u) % m, Nat.mod_lt _ hm1⟩ :=
              Fin.ext (by dsimp; rw [htu, add_comm])
            rw [hfin, hiu]
          · have ht_lt : (t : ℕ) < u + r := ht
            rw [ite_eq_right (by omega)]
            have hfin : (⟨((t : ℕ) + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
                ⟨((i : ℕ) + u + ((t : ℕ) - u)) % m, Nat.mod_lt _ hm1⟩ :=
              Fin.ext (by dsimp; congr 1; omega)
            rw [hfin]; exact ih ((t : ℕ) - u) (by omega) (by omega) (by omega)
      · rw [vecMul_shiftMatrix_pow hm1]
        change qAdicVec q m a ⟨(u + r + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ <
          mainDeltaVec q m s ⟨u + r, by omega⟩
        dsimp [mainDeltaVec]
        have hfin : (⟨(u + r + (i : ℕ)) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
            ⟨((i : ℕ) + u + r) % m, Nat.mod_lt _ hm1⟩ := Fin.ext (by dsimp; congr 1; omega)
        rw [ite_eq_right (by omega), hfin]; omega
    exact not_lt_of_ge hlex hgt

private def cycInterval {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (L : ℕ) : Finset (Fin m) :=
  (Finset.range L).image fun d ↦ ⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm⟩

private lemma mod_eq_ite_of_lt_two_mul {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show a = (a - m) + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma card_cycInterval {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {L : ℕ} (hL : L ≤ m) :
    #(cycInterval hm i L) = L := by
  rw [cycInterval, Finset.card_image_of_injOn, Finset.card_range]
  intro d₁ hd₁ d₂ hd₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
  have hval := congrArg Fin.val h; dsimp at hval; have := i.2
  rw [mod_eq_ite_of_lt_two_mul (by omega), mod_eq_ite_of_lt_two_mul (by omega)] at hval
  split_ifs at hval <;> omega

private lemma disjoint_cycInterval_of_notMem {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin m)}
    {i j : Fin m} (hij : i ≠ j) {L₁ L₂ : ℕ} (hL₁ : L₁ ≤ m) (hL₂ : L₂ ≤ m)
    (hi : ∀ d : ℕ, 1 ≤ d → d < L₁ → (⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm⟩ : Fin m) ∉ S)
    (hj : ∀ d : ℕ, 1 ≤ d → d < L₂ → (⟨((j : ℕ) + d) % m, Nat.mod_lt _ hm⟩ : Fin m) ∉ S)
    (hiS : i ∈ S) (hjS : j ∈ S) :
    Disjoint (cycInterval hm i L₁) (cycInterval hm j L₂) := by
  rw [Finset.disjoint_left]; intro x hxi hxj
  rw [cycInterval, Finset.mem_image] at hxi hxj
  rcases hxi with ⟨d₁, hd₁, rfl⟩; rcases hxj with ⟨d₂, hd₂, hEq⟩
  rw [Finset.mem_range] at hd₁ hd₂
  have hval := congrArg Fin.val hEq; dsimp at hval
  have hcancel : ∀ a b d : ℕ, a < m → b < m → d ≤ m → (a + d) % m = (b + d) % m → a = b := by
    intro a b d ha hb hd hab
    have hsub : ∀ c : ℕ, c < m → ((c + d) % m + (m - d)) % m = c := fun c hc ↦ by
      rw [Nat.mod_add_mod, show c + d + (m - d) = c + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    have h4 := congrArg (fun z ↦ (z + (m - d)) % m) hab
    rwa [hsub a ha, hsub b hb] at h4
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hadd : (((j : ℕ) + (d₂ - d₁)) % m + d₁) % m = ((i : ℕ) + d₁) % m := by
      rw [Nat.mod_add_mod, show (j : ℕ) + (d₂ - d₁) + d₁ = (j : ℕ) + d₂ by omega, hval]
    have hmod := hcancel _ _ d₁ (Nat.mod_lt _ hm) i.2 (by omega) hadd
    have hfin : (⟨((j : ℕ) + (d₂ - d₁)) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hmod
    exact hj (d₂ - d₁) (by omega) (by omega) (hfin.symm ▸ hiS)
  · exact hij (Fin.ext (hcancel _ _ d₁ i.2 j.2 (by omega) hval.symm))
  · have hadd : (((i : ℕ) + (d₁ - d₂)) % m + d₂) % m = ((j : ℕ) + d₂) % m := by
      rw [Nat.mod_add_mod, show (i : ℕ) + (d₁ - d₂) + d₂ = (i : ℕ) + d₁ by omega, hval]
    have hmod := hcancel _ _ d₂ (Nat.mod_lt _ hm) j.2 (by omega) hadd
    have hfin : (⟨((i : ℕ) + (d₁ - d₂)) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
    exact hi (d₁ - d₂) (by omega) (by omega) (hfin.symm ▸ hjS)

/-- **Section IV Step 2 & Section VI Appendix**: For any $a < q^m - 1$ with
$\mathrm{cl}(a) \ge \delta$, the $q$-adic vector $[a]_q$ contains at most $3$ digits equal to
$q - 2$. -/
theorem card_eq_sub_two_le_three_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) :
    #(Finset.univ.filter fun i : Fin m ↦ qAdicVec q m a i = q - 2) ≤ 3 := by
  have hm1 : 1 ≤ m := by omega
  set u := m / 4; set b := m - u - s - 2
  have hb_ge : m - 3 * u ≤ b := (mainParam_bounds hm hus hst).2.2.2.1
  have hu_le_b : u ≤ b := (mainParam_bounds hm hus hst).2.2.2.2.1.trans hb_ge
  set S := Finset.univ.filter fun i : Fin m ↦ qAdicVec q m a i = q - 2
  by_contra hgt
  have hS4 : 4 ≤ #S := by omega
  by_cases hex : ∃ j ∈ S, (⟨((j : ℕ) + u) % m, Nat.mod_lt _ hm1⟩ : Fin m) ∈ S
  · rcases hex with ⟨j₀, hj₀S, hi₁S⟩
    set i₁ : Fin m := ⟨((j₀ : ℕ) + u) % m, Nat.mod_lt _ hm1⟩
    let L : Fin m → ℕ := fun i ↦ if i = i₁ then b + 1 else u
    have hL_le : ∀ i ∈ S, L i ≤ m := fun i _ ↦ by dsimp [L]; split_ifs <;> omega
    have hL_notMem : ∀ i ∈ S, ∀ d : ℕ, 1 ≤ d → d < L i →
        (⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ : Fin m) ∉ S := by
      intro i hiS d hd1 hdL
      have hi_val : qAdicVec q m a i = q - 2 := (Finset.mem_filter.mp hiS).2
      dsimp [L] at hdL; split_ifs at hdL with hii₁
      · subst hii₁
        have hj₀_val : qAdicVec q m a j₀ = q - 2 := (Finset.mem_filter.mp hj₀S).2
        have hi₁_val : qAdicVec q m a i₁ = q - 2 := (Finset.mem_filter.mp hi₁S).2
        have hq1 := add_u_add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl
          hj₀_val hi₁_val d hd1 (by omega)
        have hmod : ((i₁ : ℕ) + d) % m = ((j₀ : ℕ) + u + d) % m := by
          dsimp [i₁]; rw [Nat.mod_add_mod]
        have hfin : (⟨((i₁ : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ : Fin m) =
            ⟨((j₀ : ℕ) + u + d) % m, Nat.mod_lt _ hm1⟩ := Fin.ext hmod
        intro hmem; have hq2 := (Finset.mem_filter.mp hmem).2; rw [hfin, hq1] at hq2; omega
      · have hq1 := add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl hi_val
          d hd1 hdL
        intro hmem; have hq2 := (Finset.mem_filter.mp hmem).2; rw [hq1] at hq2; omega
    have hdisj : (S : Set (Fin m)).PairwiseDisjoint (fun i ↦ cycInterval hm1 i (L i)) :=
      fun i hiS j hjS hij ↦ disjoint_cycInterval_of_notMem hm1 hij (hL_le i hiS) (hL_le j hjS)
        (hL_notMem i hiS) (hL_notMem j hjS) hiS hjS
    have hsum_le : ∑ i ∈ S, L i ≤ m := by
      have hle_m : #(S.biUnion fun i ↦ cycInterval hm1 i (L i)) ≤ m := by
        simpa using Finset.card_le_univ (S.biUnion fun i ↦ cycInterval hm1 i (L i))
      rw [Finset.card_biUnion hdisj] at hle_m; convert hle_m using 1
      exact Finset.sum_congr rfl fun i hiS ↦ (card_cycInterval hm1 i (hL_le i hiS)).symm
    have hsum_eq : ∑ i ∈ S, L i = (b + 1) + (#S - 1) * u := by
      rw [← Finset.add_sum_erase _ _ hi₁S, show L i₁ = b + 1 from ite_eq_left rfl]
      have hcongr : ∑ i ∈ S.erase i₁, L i = ∑ _i ∈ S.erase i₁, u :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi₁S, smul_eq_mul]
    have h3u : 3 * u ≤ (#S - 1) * u := Nat.mul_le_mul_right u (by omega)
    omega
  · have hex' : ∀ j ∈ S, (⟨((j : ℕ) + u) % m, Nat.mod_lt _ hm1⟩ : Fin m) ∉ S :=
      fun j hj hmem ↦ hex ⟨j, hj, hmem⟩
    have hL_le : u + 1 ≤ m := by omega
    have hL_notMem : ∀ i ∈ S, ∀ d : ℕ, 1 ≤ d → d < u + 1 →
        (⟨((i : ℕ) + d) % m, Nat.mod_lt _ hm1⟩ : Fin m) ∉ S := fun i hiS d hd1 hdu1 ↦ by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hdu1) with rfl | hd_lt
      · exact hex' i hiS
      · have hi_val : qAdicVec q m a i = q - 2 := (Finset.mem_filter.mp hiS).2
        have hq1 := add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl hi_val
          d hd1 hd_lt
        intro hmem; have hq2 := (Finset.mem_filter.mp hmem).2; rw [hq1] at hq2; omega
    have hdisj : (S : Set (Fin m)).PairwiseDisjoint (fun i ↦ cycInterval hm1 i (u + 1)) :=
      fun i hiS j hjS hij ↦ disjoint_cycInterval_of_notMem hm1 hij hL_le hL_le
        (hL_notMem i hiS) (hL_notMem j hjS) hiS hjS
    have hsum_le : #S * (u + 1) ≤ m := by
      have hle_m : #(S.biUnion fun i ↦ cycInterval hm1 i (u + 1)) ≤ m := by
        simpa using Finset.card_le_univ (S.biUnion fun i ↦ cycInterval hm1 i (u + 1))
      rw [Finset.card_biUnion hdisj] at hle_m
      have hcongr : (∑ i ∈ S, #(cycInterval hm1 i (u + 1))) = #S * (u + 1) := by
        simp_rw [card_cycInterval hm1 _ hL_le, Finset.sum_const, smul_eq_mul]
      omega
    have h4 : 4 * (u + 1) ≤ #S * (u + 1) := Nat.mul_le_mul_right (u + 1) hS4
    omega

/-- For any $a < q^m - 1$ with $\mathrm{cl}(a) \ge \delta$, every digit of $[a]_q$ is either
$q - 2$ or $q - 1$, and $\mathrm{wt}_q(a) = m(q - 1) - |\{i : ([a]_q)_i = q - 2\}|$. -/
theorem qWeight_eq_sub_card_of_mainDelta_le_cosetLeader {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hcl : mainDelta q m s ≤ cosetLeader q m a) :
    qWeight q m a + #(Finset.univ.filter fun i : Fin m ↦ qAdicVec q m a i = q - 2) =
      m * (q - 1) := by
  have hq1 : 1 ≤ q := by omega
  rw [qWeight_def]
  have hpoint : ∀ i : Fin m,
      qAdicVec q m a i + (if qAdicVec q m a i = q - 2 then 1 else 0) = q - 1 := fun i ↦ by
    have hlt : qAdicVec q m a i < q := isQAdicVec_iff.mp (isQAdicVec_qAdicVec hq1 a) i
    have hge := le_sub_two_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl i
    split_ifs <;> omega
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  simp_rw [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Section IV, Step 2**: For any $a < q^m - 1$, if $\mathrm{wt}_q(a) < m(q - 1) - 3$, then
$\mathrm{cl}(a) < \delta$. -/
theorem cosetLeader_lt_mainDelta_of_qWeight_lt {q m s a : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a < q ^ m - 1)
    (hwt : qWeight q m a < m * (q - 1) - 3) :
    cosetLeader q m a < mainDelta q m s := by
  by_contra hge
  have hcl : mainDelta q m s ≤ cosetLeader q m a := Nat.le_of_not_lt hge
  have hcard := card_eq_sub_two_le_three_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl
  have hsum := qWeight_eq_sub_card_of_mainDelta_le_cosetLeader hq hm hus hst ha hcl
  omega

end Papers.arxiv_2607_28741
