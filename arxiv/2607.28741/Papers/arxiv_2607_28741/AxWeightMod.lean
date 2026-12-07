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

public import PaperLib.NumberTheory.ArithmeticGeometry.AxKatz.Congruence
public import Papers.arxiv_2607_28741.PuncturedGRM

/-!
# Ax's Zero-Divisibility Theorem (Lemma 1) and PGRM Weight Congruence (Corollary 1)

This module formalizes Section III (Lemma 1 `\label{thmax}` and Corollary 1 `\label{lemma2}`,
Equation (8) `\label{contra}`) of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng
Xiong, *Counterexamples to Charpin's Conjecture on BCH codes* (`arXiv:2607.28741v3`):

1. **Lemma 1 (Ax's theorem)**:
   * `zeroCount`, `ax_zero_count_dvd`, and `ax_zero_count_dvd_of_lt` (Ax 1964): for any
     multivariate polynomial $f \in F[x_1, \dots, x_m]$ with $\deg(f) > 0$,
     $q^{\lceil m / \deg(f) \rceil - 1}$ (equivalently $q^{\lfloor (m - 1) / \deg(f) \rfloor}$)
     divides the number of zeros $N_f$.
2. **Corollary 1 (`\label{lemma2}`, Equation (8) `\label{contra}`)**:
   * `hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode` and
     `hammingNorm_mod_eq_zero_or_sub_one_of_mem_pgrmCyclicCode`: for $1 \le \ell < m(q - 1)$, every
     codeword $\mathbf{c} \in \mathrm{PGRM}_q(\ell, m)$ has Hamming weight congruent to $0$ or $-1$
     modulo $q^{\lfloor (m - 1) / \ell \rfloor}$, transferred to the cyclic code via the two-way
     identification `mem_pgrmCyclicCode_iff_mem_puncturedGRMCode`.

## Main declarations

* `Papers.arxiv_2607_28741.zeroCount`
* `Papers.arxiv_2607_28741.ax_zero_count_dvd`,
  `Papers.arxiv_2607_28741.ax_zero_count_dvd_of_lt`
* `Papers.arxiv_2607_28741.hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode`,
  `Papers.arxiv_2607_28741.hammingNorm_mod_eq_zero_or_sub_one_of_mem_pgrmCyclicCode`

## Source correspondence

* Section III (Lemma 1 `\label{thmax}`, Corollary 1 `\label{lemma2}`, Equation (8) `\label{contra}`)
  of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 ≤ q ^ 1 := by simp [hq]
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

/-- The total number of zeros $N_f = |\{\mathbf{x} \in F^m : f(\mathbf{x}) = 0\}|$ of a
multivariate polynomial $f \in F[x_1, \dots, x_m]$ (Section III, Lemma 1). -/
def zeroCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) : ℕ :=
  #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0)

/-- Definitional expansion of `zeroCount`. -/
theorem zeroCount_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) :
    zeroCount f = #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f = 0) := by rfl

/-- Identification of `zeroCount f` with `Nat.card {x : Fin m → F // MvPolynomial.eval x f = 0}`. -/
theorem zeroCount_eq_natCard {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) :
    zeroCount f = Nat.card {x : Fin m → F // MvPolynomial.eval x f = 0} := by
  rw [zeroCount, Nat.card_eq_fintype_card, Fintype.card_of_subtype]; intro x; simp

private lemma ceil_div_sub_one_eq_pred_div {m d : ℕ} (hd : 0 < d) :
    (m + d - 1) / d - 1 = (m - 1) / d := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [zero_add, Nat.div_eq_of_lt (by omega)]; simp
  · rw [show m + d - 1 = (m - 1) + d by omega, Nat.add_div_right _ hd, Nat.add_sub_cancel]

private lemma axKatz_div_eq_pred_div {m d : ℕ} (hd : 0 < d) :
    (m - d + d - 1) / d = (m - 1) / d := by
  by_cases h : d ≤ m
  · rw [show m - d + d - 1 = m - 1 by omega]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), zero_add,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- **Lemma 1 (`\label{thmax}`, Ax 1964)**: For any polynomial $f \in F[x_1, \dots, x_m]$ over a
finite field $F$ ($q = |F|$) with $\deg(f) > 0$, $q^{\lceil m / \deg(f) \rceil - 1}$
(equivalently $q^{\lfloor (m - 1) / \deg(f) \rfloor}$) divides the number of zeros $N_f$. -/
theorem ax_zero_count_dvd {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : 0 < f.totalDegree) :
    Fintype.card F ^ ((m + f.totalDegree - 1) / f.totalDegree - 1) ∣ zeroCount f ∧
      Fintype.card F ^ ((m - 1) / f.totalDegree) ∣ zeroCount f := by
  have hdvd := MvPolynomial.card_pow_div_dvd_solutions (σ := Fin m) hf
  rw [Fintype.card_fin, ← zeroCount_eq_natCard, axKatz_div_eq_pred_div hf] at hdvd
  rw [ceil_div_sub_one_eq_pred_div hf]; exact ⟨hdvd, hdvd⟩

/-- Equivalent formulation of **Lemma 1**: if $b \cdot \deg(f) < m$
(i.e. $b < m / \deg(f)$), then $q^b \mid N_f$. -/
theorem ax_zero_count_dvd_of_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m b : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : 0 < f.totalDegree) (hb : b * f.totalDegree < m) :
    Fintype.card F ^ b ∣ zeroCount f :=
  dvd_trans (Nat.pow_dvd_pow (Fintype.card F) ((Nat.le_div_iff_mul_le hf).mpr (by omega)))
    (ax_zero_count_dvd hf).2

private lemma pow_pred_div_dvd_hammingNorm_eval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ₁ : 1 ≤ ℓ) {f : MvPolynomial (Fin m) F}
    (hf : f.totalDegree ≤ ℓ) :
    Fintype.card F ^ ((m - 1) / ℓ) ∣
      hammingNorm (fun x : Fin m → F ↦ MvPolynomial.eval x f) := by
  set q := Fintype.card F
  set cFull : (Fin m → F) → F := fun x ↦ MvPolynomial.eval x f
  have hsum : hammingNorm cFull + zeroCount f = q ^ m := by
    dsimp [hammingNorm]
    rw [zeroCount_def]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F))) (fun x ↦ MvPolynomial.eval x f ≠ 0)
    simp only [ne_eq, Decidable.not_not, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin] at hcard
    exact hcard
  have hdvd_qm : q ^ ((m - 1) / ℓ) ∣ q ^ m :=
    Nat.pow_dvd_pow q ((Nat.div_le_self (m - 1) ℓ).trans (by omega))
  have hdvd_N : q ^ ((m - 1) / ℓ) ∣ zeroCount f := by
    rcases eq_or_lt_of_le (Nat.zero_le f.totalDegree) with hdeg0 | hdeg_pos
    · have hfC : f = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0.symm
      have hev : ∀ x : Fin m → F, MvPolynomial.eval x f = MvPolynomial.constantCoeff f :=
        fun x ↦ by conv_lhs => rw [hfC]; rw [MvPolynomial.eval_C]
      by_cases hc0 : MvPolynomial.constantCoeff f = 0
      · rw [show zeroCount f = q ^ m by simp [zeroCount, hev, hc0]; rfl]; exact hdvd_qm
      · rw [show zeroCount f = 0 by simp [zeroCount, hev, hc0]]; exact dvd_zero _
    · have hceil_le : (m + ℓ - 1) / ℓ - 1 ≤ (m + f.totalDegree - 1) / f.totalDegree - 1 := by
        rw [ceil_div_sub_one_eq_pred_div hℓ₁, ceil_div_sub_one_eq_pred_div hdeg_pos]
        exact Nat.div_le_div_left hf hdeg_pos
      rw [← ceil_div_sub_one_eq_pred_div hℓ₁]
      exact dvd_trans (Nat.pow_dvd_pow q hceil_le) (ax_zero_count_dvd hdeg_pos).1
  rw [show hammingNorm cFull = q ^ m - zeroCount f by omega]
  exact Nat.dvd_sub hdvd_qm hdvd_N

private lemma mod_eq_zero_or_sub_one_of_dvd_or_dvd_add_one {w M : ℕ} (hM : 2 ≤ M)
    (h : M ∣ w ∨ M ∣ w + 1) :
    w % M = 0 ∨ w % M = M - 1 := by
  rcases h with hdvd | ⟨k, hk⟩
  · exact Or.inl (Nat.mod_eq_zero_of_dvd hdvd)
  · right
    have hk_pos : 1 ≤ k := by rcases eq_or_ne k 0 with rfl | hk0 <;> omega
    have h1 : w = M * (k - 1) + (M - 1) := by
      have : M * k = M * (k - 1) + M := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
        ring
      omega
    rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Corollary 1 (`\label{lemma2}`, Eq. 8 `\label{contra}`)** for `puncturedGRMCode`:
Let $1 \le \ell < m(q - 1)$. Then every codeword $\mathbf{c} \in \mathrm{PGRM}_q(\ell, m)$
satisfies
$$\mathrm{wt}(\mathbf{c}) \equiv 0 \pmod{q^{\lfloor (m - 1) / \ell \rfloor}}
\quad\text{or}\quad
\mathrm{wt}(\mathbf{c}) \equiv -1 \pmod{q^{\lfloor (m - 1) / \ell \rfloor}}.$$ -/
theorem hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {ℓ m : ℕ} (hℓ₁ : 1 ≤ ℓ)
    (hℓ₂ : ℓ < m * (Fintype.card F - 1)) {c : {x : Fin m → F // x ≠ 0} → F}
    (hc : c ∈ puncturedGRMCode F ℓ m) :
    hammingNorm c % (Fintype.card F ^ ((m - 1) / ℓ)) = 0 ∨
      hammingNorm c % (Fintype.card F ^ ((m - 1) / ℓ)) =
        Fintype.card F ^ ((m - 1) / ℓ) - 1 := by
  have hm : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | hm0 <;> omega
  obtain ⟨f, hf_deg, hcf⟩ := (mem_puncturedGRMCode_iff_exists_mvPolynomial ℓ m c).mp hc
  rw [hcf]
  set cFull : (Fin m → F) → F := fun x ↦ MvPolynomial.eval x f
  have hdvd_cFull : Fintype.card F ^ ((m - 1) / ℓ) ∣ hammingNorm cFull :=
    pow_pred_div_dvd_hammingNorm_eval hm hℓ₁ hf_deg
  have hwt_rel : hammingNorm cFull = hammingNorm (fun x : {x : Fin m → F // x ≠ 0} ↦ cFull x.1) ∨
      hammingNorm cFull = hammingNorm (fun x : {x : Fin m → F // x ≠ 0} ↦ cFull x.1) + 1 := by
    dsimp [hammingNorm]
    have hsplit : #(Finset.univ.filter fun x : Fin m → F ↦ cFull x ≠ 0) =
        #((Finset.univ.erase (0 : Fin m → F)).filter fun x : Fin m → F ↦ cFull x ≠ 0) +
          if cFull 0 ≠ 0 then 1 else 0 := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin m → F))]
      rw [Finset.filter_insert]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rw [add_zero]
    have hbij : #((Finset.univ.erase (0 : Fin m → F)).filter fun x : Fin m → F ↦ cFull x ≠ 0) =
        #(Finset.univ.filter fun x : {x : Fin m → F // x ≠ 0} ↦ cFull x.1 ≠ 0) := by
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [hbij] at hsplit; split_ifs at hsplit
    · exact Or.inr hsplit
    · exact Or.inl (by omega)
  rcases eq_or_ne ((m - 1) / ℓ) 0 with hdiv0 | hdiv_pos
  · rw [hdiv0, pow_zero, Nat.mod_one]; exact Or.inl rfl
  · refine mod_eq_zero_or_sub_one_of_dvd_or_dvd_add_one
      (two_le_pow Fintype.one_lt_card (Nat.pos_of_ne_zero hdiv_pos)) ?_
    rcases hwt_rel with h1 | h2
    · exact Or.inl (h1 ▸ hdvd_cFull)
    · exact Or.inr (h2 ▸ hdvd_cFull)

/-- **Corollary 1 (`\label{lemma2}`, Eq. 8 `\label{contra}`)** for the cyclic code
`pgrmCyclicCode F m β ℓ`, derived directly from
`hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode` via the two-way code equivalence
`mem_pgrmCyclicCode_iff_mem_puncturedGRMCode`:
Let $1 \le \ell < m(q - 1)$. Then every codeword
$\mathbf{c} \in \mathrm{pgrmCyclicCode}\ F\ m\ \beta\ \ell$ satisfies
$$\mathrm{wt}(\mathbf{c}) \equiv 0 \pmod{q^{\lfloor (m - 1) / \ell \rfloor}}
\quad\text{or}\quad
\mathrm{wt}(\mathbf{c}) \equiv -1 \pmod{q^{\lfloor (m - 1) / \ell \rfloor}}.$$ -/
theorem hammingNorm_mod_eq_zero_or_sub_one_of_mem_pgrmCyclicCode {F E : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field E] [Algebra F E] {ℓ m : ℕ} (hℓ₁ : 1 ≤ ℓ)
    (hℓ₂ : ℓ < m * (Fintype.card F - 1)) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {c : Fin (Fintype.card F ^ m - 1) → F} (hc : c ∈ pgrmCyclicCode F m β ℓ) :
    hammingNorm c % (Fintype.card F ^ ((m - 1) / ℓ)) = 0 ∨
      hammingNorm c % (Fintype.card F ^ ((m - 1) / ℓ)) =
        Fintype.card F ^ ((m - 1) / ℓ) - 1 := by
  have hm : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | hm0 <;> omega
  let ι := pgrmCoordEquiv F hm hβ
  let c' : {x : Fin m → F // x ≠ 0} → F := fun x ↦ c (ι.symm x)
  have hc'_mem : c' ∈ puncturedGRMCode F ℓ m :=
    (mem_pgrmCyclicCode_iff_mem_puncturedGRMCode hm hβ ℓ c).mp hc
  have hwt_eq : hammingNorm c = hammingNorm c' := by
    dsimp [hammingNorm, c']
    refine Finset.card_bij (fun j _ ↦ ι j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ι.symm_apply_apply]; exact (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ ι.injective h)
      (fun y hy ↦ ⟨ι.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hy).2⟩, ι.apply_symm_apply y⟩)
  rw [hwt_eq]
  exact hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode hℓ₁ hℓ₂ hc'_mem

end Papers.arxiv_2607_28741
