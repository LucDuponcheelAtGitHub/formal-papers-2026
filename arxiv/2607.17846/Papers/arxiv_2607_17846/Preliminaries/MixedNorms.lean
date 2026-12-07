module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_17846.Preliminaries.Operators

/-!
# Köthe Duality, Dyadic Mixed-Norms $\ell(2,1)$, and Matrix Spaces

This module defines $\mathcal{M}_1$, the Köthe dual $X^K$ (with solidity), the dyadic blocks
$I_n$, the sequence mixed norm $\ell(2,1)$ (including the harmonic $\ell(2,1)$ bound and
$\ell_1 \hookrightarrow \ell(2,1)$), the mixed-norm upper-triangular matrix spaces
$\mathcal{M}_{S_1}(2,1)$, $\mathcal{M}_\infty(2,1)$, $\mathcal{R}(2,1)$, and $\mathcal{C}(2,1)$,
and Minkowski's inequalities $\mathcal{R}(2,1), \mathcal{C}(2,1) \hookrightarrow
\mathcal{M}_{S_1}(2,1)$.

## Main declarations

* `Papers.«arxiv-2607.17846».mOneENorm`, `MOne`, `mOneNorm`, `kotheDual`,
  `mem_kotheDual_of_norm_le`: $\mathcal{M}_1$, its diagonal decomposition, and Köthe duality.
* `dyadicBlock`, `mem_dyadicBlock_iff`, `ell21ENorm`, `ell21SeqENorm`, `ell21Norm`,
  `ell21ENorm_le_tsum`, `harmonic_ell21ENorm_lt_top`: dyadic partition $I_n$ and $\ell(2,1)$.
* `ms1ENorm`, `mInfENorm`, `r21ENorm`, `c21ENorm`, `MS1`, `MInf`, `R21`, `C21`,
  `ms1ENorm_le_r21ENorm`, `ms1ENorm_le_c21ENorm`: mixed-norm matrix spaces and Minkowski bounds.

## Source correspondence

* `main-v3__2_.tex` (Section 2, Preliminaries):
  * Köthe dual (Eq. (2)): `MOne`, `kotheDual`, `mem_kotheDual_of_norm_le`.
  * Dyadic blocks and mixed norms (Definitions 2.1–2.2): `dyadicBlock`,
    `ell21ENorm`, `harmonic_ell21ENorm_lt_top` (Eq. (4)), `MS1`, `MInf`, `R21`,
    `C21`, `ms1ENorm_le_r21ENorm` and `ms1ENorm_le_c21ENorm` (Eq. (5)).
-/

public section

namespace Papers.arxiv_2607_17846

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### $\mathcal{M}_1$ and the Köthe dual $X^K$ -/

section MOneAndKotheDual

/-- Extended $\mathcal{M}_1$ norm $\|A\|_{\mathcal{M}_1} = \sum_{j,m} |a_{j,m}|$. -/
@[expose] noncomputable def mOneENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖ₑ

lemma mOneENorm_def (A : UpperTriMatrix) :
    mOneENorm A = ∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖ₑ := rfl

/-- Diagonal decomposition $\|A\|_{\mathcal{M}_1} = \sum_{k \ge 0} \|A_k\|_{S_1}$. -/
theorem mOneENorm_eq_tsum_diagTraceENorm (A : UpperTriMatrix) :
    mOneENorm A = ∑' k : ℕ, diagTraceENorm A k := by
  rw [mOneENorm_def]
  have hbij : (∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖ₑ) =
      ∑' q : ℕ+ × ℕ, ‖diagEntry A q.2 q.1‖ₑ := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun (q : ↑(Function.support fun q : ℕ+ × ℕ ↦ ‖diagEntry A q.2 q.1‖ₑ)) ↦
        (q.1.1, shiftIndex q.1.1 q.1.2))
      ?_ ?_ ?_
    · rintro ⟨⟨l₁, k₁⟩, _⟩ ⟨⟨l₂, k₂⟩, _⟩ h
      have h1 : l₁ = l₂ := congrArg Prod.fst h
      subst h1
      exact Subtype.ext (Prod.ext rfl (shiftIndex_injective_right l₁ (congrArg Prod.snd h)))
    · rintro ⟨j, m⟩ hjm
      simp only [Function.mem_support, ne_eq, eNorm_eq_zero] at hjm
      have hle : j ≤ m := by
        by_contra hlt; exact hjm (A.upper_tri (not_le.mp hlt))
      refine ⟨⟨(j, (m : ℕ) - (j : ℕ)), ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq, eNorm_eq_zero]
        rwa [← apply_eq_diagEntry_of_le A hle]
      · refine Prod.ext rfl (PNat.coe_inj.mp ?_)
        change (j : ℕ) + ((m : ℕ) - (j : ℕ)) = (m : ℕ)
        exact Nat.add_sub_of_le hle
    · intro q; rfl
  rw [hbij, tsum_prod', tsum_comm]
  congr 1; ext k; exact (diagTraceENorm_eq_tsum_enorm A k).symm

@[simp] lemma mOneENorm_zero : mOneENorm 0 = 0 := by simp [mOneENorm_def]

lemma mOneENorm_add_le (A B : UpperTriMatrix) :
    mOneENorm (A + B) ≤ mOneENorm A + mOneENorm B := by
  simp only [mOneENorm_def, UpperTriMatrix.add_apply,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum (fun p ↦ eNorm_add_le _ _) CompleteLattice.summable

@[simp] lemma mOneENorm_neg (A : UpperTriMatrix) : mOneENorm (-A) = mOneENorm A := by
  simp [mOneENorm_def]

@[simp] lemma mOneENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    mOneENorm (c • A) = ‖c‖ₑ * mOneENorm A := by
  simp [mOneENorm_def, eNorm_mul, ENNReal.tsum_mul_left]

/-- The submodule $\mathcal{M}_1$ of upper-triangular matrices with absolutely summable entries. -/
def MOne : Submodule ℂ UpperTriMatrix where
  carrier := {A | mOneENorm A < ⊤}
  add_mem' {A B} hA hB := (mOneENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

@[simp, grind =]
lemma mem_MOne_iff {A : UpperTriMatrix} : A ∈ MOne ↔ mOneENorm A < ⊤ := Iff.rfl

lemma mem_MOne_iff_summable {A : UpperTriMatrix} :
    A ∈ MOne ↔ Summable fun p : ℕ+ × ℕ+ ↦ ‖A p.1 p.2‖ := by
  have heq : (fun p : ℕ+ × ℕ+ ↦ ‖A p.1 p.2‖ₑ) = fun p ↦ (‖A p.1 p.2‖₊ : ℝ≥0∞) :=
    funext fun _ ↦ eNorm_eq_nnNorm _
  rw [mem_MOne_iff, mOneENorm_def, lt_top_iff_ne_top, heq, ENNReal.tsum_coe_ne_top_iff_summable,
    ← NNReal.summable_coe]
  rfl

/-- Real-valued $\mathcal{M}_1$ norm $\|A\|_{\mathcal{M}_1}$. -/
noncomputable def mOneNorm (A : UpperTriMatrix) : ℝ := (mOneENorm A).toReal

lemma mOneNorm_eq_tsum {A : UpperTriMatrix} (hA : A ∈ MOne) :
    mOneNorm A = ∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖ := by
  rw [mOneNorm, mOneENorm_def]
  have hs : Summable fun p : ℕ+ × ℕ+ ↦ ‖A p.1 p.2‖ := mem_MOne_iff_summable.mp hA
  have hs_nn : Summable fun p : ℕ+ × ℕ+ ↦ ‖A p.1 p.2‖₊ := NNReal.summable_coe.mp hs
  have heq : (∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖ₑ) =
      ((∑' p : ℕ+ × ℕ+, ‖A p.1 p.2‖₊ : ℝ≥0) : ℝ≥0∞) := by
    simp_rw [eNorm_eq_nnNorm]; exact (ENNReal.coe_tsum hs_nn).symm
  rw [heq, ENNReal.coe_toReal, NNReal.coe_tsum]
  rfl

/-- The Köthe dual $X^K$ of a set `X` of upper-triangular matrices: all upper-triangular matrices
`A` such that `schurMul A B ∈ MOne` for every `B ∈ X`. -/
def kotheDual (X : Set UpperTriMatrix) : Submodule ℂ UpperTriMatrix where
  carrier := {A | ∀ B ∈ X, schurMul A B ∈ MOne}
  add_mem' {A₁ A₂} h₁ h₂ B hB := by rw [add_schurMul]; exact MOne.add_mem (h₁ B hB) (h₂ B hB)
  zero_mem' B _ := by rw [zero_schurMul]; exact MOne.zero_mem
  smul_mem' c A hA B hB := by rw [smul_schurMul]; exact MOne.smul_mem c (hA B hB)

@[simp, grind =]
lemma mem_kotheDual_iff {X : Set UpperTriMatrix} {A : UpperTriMatrix} :
    A ∈ kotheDual X ↔ ∀ B ∈ X, schurMul A B ∈ MOne := Iff.rfl

lemma mem_kotheDual_iff_summable {X : Set UpperTriMatrix} {A : UpperTriMatrix} :
    A ∈ kotheDual X ↔
      ∀ B ∈ X, Summable fun p : ℕ+ × ℕ+ ↦ ‖A p.1 p.2 * B p.1 p.2‖ := by
  simp only [mem_kotheDual_iff, mem_MOne_iff_summable, schurMul_apply]

/-- Solidity of the Köthe dual: if `A ∈ X^K` and `‖C j m‖ ≤ ‖A j m‖` everywhere, then
`C ∈ X^K`. -/
theorem mem_kotheDual_of_norm_le {X : Set UpperTriMatrix} {A C : UpperTriMatrix}
    (hA : A ∈ kotheDual X) (hCA : ∀ j m : ℕ+, ‖C j m‖ ≤ ‖A j m‖) :
    C ∈ kotheDual X := by
  intro B hB; rw [mem_MOne_iff]; refine lt_of_le_of_lt ?_ (mem_MOne_iff.mp (hA B hB))
  simp only [mOneENorm_def, schurMul_apply, eNorm_mul]
  exact CompleteLattice.summable.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_right
    (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCA p.1 p.2))
    zero_le) CompleteLattice.summable

end MOneAndKotheDual

/-! ### Dyadic blocks $I_n$, $\ell(2,1)$, and mixed-norm matrix spaces -/

section DyadicMixedNorms

/-- The dyadic block $I_n$: $I_0 = \{0, 1\}$ and $I_n = [2^n, 2^{n+1})$ for $n \ge 1$. -/
@[expose] def dyadicBlock (n : ℕ) : Finset ℕ :=
  if n = 0 then {0, 1} else Finset.Ico (2 ^ n) (2 ^ (n + 1))

lemma dyadicBlock_zero : dyadicBlock 0 = {0, 1} := rfl

lemma dyadicBlock_of_pos {n : ℕ} (hn : 0 < n) :
    dyadicBlock n = Finset.Ico (2 ^ n) (2 ^ (n + 1)) :=
  ite_eq_right hn.ne'

lemma dyadicBlock_succ (n : ℕ) :
    dyadicBlock (n + 1) = Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)) :=
  dyadicBlock_of_pos (Nat.succ_pos n)

/-- Every `k : ℕ` lies in `dyadicBlock n` iff `Nat.log 2 k = n`. -/
theorem mem_dyadicBlock_iff {k n : ℕ} : k ∈ dyadicBlock n ↔ Nat.log 2 k = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [dyadicBlock_zero, Finset.mem_insert, Finset.mem_singleton, Nat.log_eq_zero_iff]; omega
  · rw [dyadicBlock_of_pos (Nat.pos_of_ne_zero hn), Finset.mem_Ico, Nat.log_eq_iff (Or.inl hn)]

lemma pairwise_disjoint_dyadicBlock :
    Pairwise fun m n ↦ Disjoint (dyadicBlock m) (dyadicBlock n) := by
  intro m n hmn; rw [Finset.disjoint_left]; intro k hkm hkn
  exact hmn ((mem_dyadicBlock_iff.mp hkm).symm.trans (mem_dyadicBlock_iff.mp hkn))

lemma existsUnique_mem_dyadicBlock (k : ℕ) : ∃! n : ℕ, k ∈ dyadicBlock n :=
  ⟨Nat.log 2 k, mem_dyadicBlock_iff.mpr rfl, fun _ hm ↦ (mem_dyadicBlock_iff.mp hm).symm⟩

lemma card_dyadicBlock_of_pos {n : ℕ} (hn : 0 < n) : (dyadicBlock n).card = 2 ^ n := by
  rw [dyadicBlock_of_pos hn, Nat.card_Ico, pow_succ]; omega

/-- Partition of a countable `ℝ≥0∞` sum over `ℕ` along the dyadic blocks `dyadicBlock n`. -/
theorem ennreal_tsum_eq_tsum_dyadicBlock (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, f k = ∑' n : ℕ, ∑ k ∈ dyadicBlock n, f k := by
  have hbij : (∑' k : ℕ, f k) =
      ∑' p : (n : ℕ) × {k : ℕ // k ∈ dyadicBlock n}, f p.2.1 := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun p ↦ p.1.2.1) ?_ ?_ ?_
    · rintro ⟨⟨n₁, ⟨k₁, hk₁⟩⟩, _⟩ ⟨⟨n₂, ⟨k₂, hk₂⟩⟩, _⟩ h
      dsimp at h; subst h
      have hn : n₁ = n₂ := (mem_dyadicBlock_iff.mp hk₁).symm.trans (mem_dyadicBlock_iff.mp hk₂)
      subst hn; rfl
    · intro k hk
      exact ⟨⟨⟨Nat.log 2 k, ⟨k, mem_dyadicBlock_iff.mpr rfl⟩⟩, hk⟩, rfl⟩
    · intro p; rfl
  rw [hbij, tsum_sigma']; congr 1; ext n
  exact (tsum_fintype (fun k : {k : ℕ // k ∈ dyadicBlock n} ↦ f k.1)).trans
    (Finset.sum_coe_sort (dyadicBlock n) f)

private lemma real_sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsum : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  rw [hsum, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  linarith

private lemma ennreal_rpow_half_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    (∑ i ∈ s, (a i + b i) ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) + (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases ha : ∃ i ∈ s, a i = ⊤
  · obtain ⟨i, hi, hai⟩ := ha
    have htop : (∑ j ∈ s, a j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
      have : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ by simp) hi
      rw [hai, ENNReal.top_pow two_ne_zero, top_le_iff] at this
      rw [this, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, top_add]; exact le_top
  by_cases hb : ∃ i ∈ s, b i = ⊤
  · obtain ⟨i, hi, hbi⟩ := hb
    have htop : (∑ j ∈ s, b j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
      have : b i ^ 2 ≤ ∑ j ∈ s, b j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun _ _ ↦ by simp) hi
      rw [hbi, ENNReal.top_pow two_ne_zero, top_le_iff] at this
      rw [this, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, add_top]; exact le_top
  push Not at ha hb
  have ha' : ∀ i ∈ s, ENNReal.ofReal (a i).toReal = a i :=
    fun i hi ↦ ENNReal.ofReal_toReal (ha i hi)
  have hb' : ∀ i ∈ s, ENNReal.ofReal (b i).toReal = b i :=
    fun i hi ↦ ENNReal.ofReal_toReal (hb i hi)
  have hreal := real_sqrt_sum_add_sq_le s (fun i ↦ (a i).toReal) (fun i ↦ (b i).toReal)
  have h1 : (∑ i ∈ s, (a i + b i) ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, ((a i).toReal + (b i).toReal) ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ha' i hi, hb' i hi]
  have h2 : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ha' i hi]
  have h3 : (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (b i).toReal ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hb' i hi]
  rw [h1, h2, h3, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma ennreal_rpow_half_sum_tsum_sq_le {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑ i ∈ s, (∑' a : α, f a i) ^ 2) ^ (1 / 2 : ℝ) ≤
      ∑' a : α, (∑ i ∈ s, f a i ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  have hfin (u : Finset α) :
      (∑ i ∈ s, (∑ a ∈ u, f a i) ^ 2) ^ (1 / 2 : ℝ) ≤
        ∑ a ∈ u, (∑ i ∈ s, f a i ^ 2) ^ (1 / 2 : ℝ) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      exact (ennreal_rpow_half_sum_add_sq_le s (f a) (fun i ↦ ∑ b ∈ u, f b i)).trans
        (add_le_add le_rfl ih)
  have hsum_tendsto : Tendsto
      (fun u : Finset α ↦ ∑ i ∈ s, (∑ a ∈ u, f a i) ^ 2)
      atTop (𝓝 (∑ i ∈ s, (∑' a : α, f a i) ^ 2)) := by
    clear hfin
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((ENNReal.continuous_pow 2).tendsto _).comp
        (CompleteLattice.summable (f := fun a ↦ f a i)).hasSum).add ih
  have htend : Tendsto
      (fun u : Finset α ↦ (∑ i ∈ s, (∑ a ∈ u, f a i) ^ 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 ((∑ i ∈ s, (∑' a : α, f a i) ^ 2) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp hsum_tendsto
  refine le_of_tendsto htend (Eventually.of_forall fun u ↦ ?_)
  exact (hfin u).trans (CompleteLattice.summable.sum_le_tsum u (fun _ _ ↦ by simp))

/-- Extended $\ell(2, 1)$ mixed norm of a sequence `x : ℕ → ℝ≥0∞`. -/
@[expose] noncomputable def ell21ENorm (x : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ)

lemma ell21ENorm_def (x : ℕ → ℝ≥0∞) :
    ell21ENorm x = ∑' n : ℕ, (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ) := rfl

/-- Extended $\ell(2, 1)$ mixed norm of a complex sequence `x : ℕ → ℂ`. -/
@[expose] noncomputable def ell21SeqENorm (x : ℕ → ℂ) : ℝ≥0∞ :=
  ell21ENorm fun k ↦ ‖x k‖ₑ

lemma ell21SeqENorm_def (x : ℕ → ℂ) :
    ell21SeqENorm x = ell21ENorm fun k ↦ ‖x k‖ₑ := rfl

/-- Real-valued $\ell(2, 1)$ norm of a complex sequence `x : ℕ → ℂ`. -/
noncomputable def ell21Norm (x : ℕ → ℂ) : ℝ := (ell21SeqENorm x).toReal

@[simp] lemma ell21ENorm_zero : ell21ENorm 0 = 0 := by rw [ell21ENorm_def]; simp
@[simp] lemma ell21SeqENorm_zero : ell21SeqENorm 0 = 0 := by
  rw [ell21SeqENorm_def, ell21ENorm_def]; simp

lemma ell21ENorm_mono {x y : ℕ → ℝ≥0∞} (h : ∀ k, x k ≤ y k) :
    ell21ENorm x ≤ ell21ENorm y :=
  CompleteLattice.summable.tsum_le_tsum (fun _ ↦ ENNReal.rpow_le_rpow
    (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left' (h k) 2) (by norm_num)) CompleteLattice.summable

lemma ell21ENorm_add_le (x y : ℕ → ℝ≥0∞) :
    ell21ENorm (fun k ↦ x k + y k) ≤ ell21ENorm x + ell21ENorm y := by
  rw [ell21ENorm_def, ell21ENorm_def, ell21ENorm_def,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun n ↦ ennreal_rpow_half_sum_add_sq_le (dyadicBlock n) x y) CompleteLattice.summable

lemma ell21ENorm_smul (c : ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    ell21ENorm (fun k ↦ c * x k) = c * ell21ENorm x := by
  rw [ell21ENorm_def, ell21ENorm_def, ← ENNReal.tsum_mul_left]
  congr 1; ext n
  simp_rw [mul_pow, ← Finset.mul_sum,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma ell21SeqENorm_add_le (x y : ℕ → ℂ) :
    ell21SeqENorm (x + y) ≤ ell21SeqENorm x + ell21SeqENorm y :=
  (ell21ENorm_mono fun k ↦ eNorm_add_le (x k) (y k)).trans (ell21ENorm_add_le _ _)

lemma ell21SeqENorm_neg (x : ℕ → ℂ) : ell21SeqENorm (-x) = ell21SeqENorm x := by
  simp [ell21SeqENorm_def]

lemma ell21SeqENorm_smul (c : ℂ) (x : ℕ → ℂ) :
    ell21SeqENorm (c • x) = ‖c‖ₑ * ell21SeqENorm x := by
  simp [ell21SeqENorm_def, eNorm_mul, ell21ENorm_smul]

/-- The $\ell(2, 1)$ norm is dominated by the $\ell_1$ norm. -/
theorem ell21ENorm_le_tsum (x : ℕ → ℝ≥0∞) : ell21ENorm x ≤ ∑' k : ℕ, x k := by
  rw [ell21ENorm_def, ennreal_tsum_eq_tsum_dyadicBlock x]
  refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
  have hsq : ∑ k ∈ dyadicBlock n, x k ^ 2 ≤ (∑ k ∈ dyadicBlock n, x k) ^ 2 := by
    induction (dyadicBlock n) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      calc x a ^ 2 + ∑ k ∈ s, x k ^ 2
          ≤ x a ^ 2 + (∑ k ∈ s, x k) ^ 2 := add_le_add_right ih _
        _ ≤ x a ^ 2 + 2 * x a * ∑ k ∈ s, x k + (∑ k ∈ s, x k) ^ 2 := by
            rw [add_assoc]; exact add_le_add_right le_add_self _
  calc (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ)
      ≤ ((∑ k ∈ dyadicBlock n, x k) ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ∑ k ∈ dyadicBlock n, x k := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Quantitative harmonic $\ell(2, 1)$ estimate: `∑_{n ≥ 0} (∑_{k ∈ I_n, k ≥ 1} k^{-2})^{1/2} < ∞`.
-/
theorem harmonic_ell21ENorm_lt_top :
    ell21ENorm (fun k ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹) < ⊤ := by
  classical
  let x : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹
  change ell21ENorm x < ⊤
  have hzero : (∑ k ∈ dyadicBlock 0, x k ^ 2) ^ (1 / 2 : ℝ) = 1 := by
    rw [dyadicBlock_zero, Finset.sum_pair (by norm_num)]; simp [x]
  have hpos (n : ℕ) (hn : 0 < n) :
      (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ) ≤
        ((2 : ℝ≥0∞) ^ (-(1 / 2 : ℝ))) ^ n := by
    have hsum_le : ∑ k ∈ dyadicBlock n, x k ^ 2 ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
      have hterm : ∀ k ∈ dyadicBlock n, x k ^ 2 ≤ (((2 : ℝ≥0∞) ^ n)⁻¹) ^ 2 := by
        intro k hk
        have hk_ge : 2 ^ n ≤ k := ((dyadicBlock_of_pos hn ▸ Finset.mem_Ico).mp hk).1
        have hk_ne : k ≠ 0 := by linarith [Nat.one_le_two_pow (n := n)]
        dsimp [x]; rw [ite_eq_right hk_ne]; gcongr; exact_mod_cast hk_ge
      calc ∑ k ∈ dyadicBlock n, x k ^ 2
          ≤ ∑ _ ∈ dyadicBlock n, (((2 : ℝ≥0∞) ^ n)⁻¹) ^ 2 := Finset.sum_le_sum hterm
        _ = (2 : ℝ≥0∞) ^ n * (((2 : ℝ≥0∞) ^ n)⁻¹) ^ 2 := by
            rw [Finset.sum_const, card_dyadicBlock_of_pos hn, nsmul_eq_mul]; push_cast; rfl
        _ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
            rw [sq, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
        _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by rw [ENNReal.inv_pow]
    calc (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ)
        ≤ (((2 : ℝ≥0∞)⁻¹) ^ n) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsum_le (by norm_num)
      _ = ((2 : ℝ≥0∞) ^ (-(1 / 2 : ℝ))) ^ n := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
          congr 1; ring
  rw [ell21ENorm_def, tsum_eq_add_tsum_ite 0]
  refine ENNReal.add_lt_top.mpr ⟨by rw [hzero]; exact ENNReal.one_lt_top, ?_⟩
  refine (CompleteLattice.summable.tsum_le_tsum
    (g := fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (-(1 / 2 : ℝ))) ^ n)
    (fun n ↦ ?_) CompleteLattice.summable).trans_lt ?_
  · split_ifs with hn
    · exact zero_le
    · exact hpos n (Nat.pos_of_ne_zero hn)
  · rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt,
      ← ENNReal.rpow_zero (x := (2 : ℝ≥0∞))]
    exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num)

/-- Extended $\mathcal{M}_{S_1}(2,1)$ norm $\|A\|_{\mathcal{M}_{S_1}(2,1)}$. -/
@[expose] noncomputable def ms1ENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ell21ENorm (diagTraceENorm A)

/-- Extended $\mathcal{M}_\infty(2,1)$ norm $\|A\|_{\mathcal{M}_\infty(2,1)}$. -/
@[expose] noncomputable def mInfENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ell21ENorm (diagOpENorm A)

/-- Extended row-wise $\mathcal{R}(2,1)$ norm $\|A\|_{\mathcal{R}(2,1)}$. -/
@[expose] noncomputable def r21ENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ∑' j : ℕ+, ell21SeqENorm (rowSeq A j)

/-- Extended column-wise $\mathcal{C}(2,1)$ norm $\|A\|_{\mathcal{C}(2,1)}$. -/
@[expose] noncomputable def c21ENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ∑' m : ℕ+, ell21SeqENorm (colSeq A m)

lemma ms1ENorm_def (A : UpperTriMatrix) : ms1ENorm A = ell21ENorm (diagTraceENorm A) := rfl
lemma mInfENorm_def (A : UpperTriMatrix) : mInfENorm A = ell21ENorm (diagOpENorm A) := rfl
lemma r21ENorm_def (A : UpperTriMatrix) : r21ENorm A = ∑' j : ℕ+, ell21SeqENorm (rowSeq A j) := rfl
lemma c21ENorm_def (A : UpperTriMatrix) : c21ENorm A = ∑' m : ℕ+, ell21SeqENorm (colSeq A m) := rfl

lemma mInfENorm_le_ms1ENorm (A : UpperTriMatrix) : mInfENorm A ≤ ms1ENorm A :=
  ell21ENorm_mono fun k ↦ diagOpENorm_le_diagTraceENorm A k

@[simp] lemma ms1ENorm_zero : ms1ENorm 0 = 0 := by
  rw [ms1ENorm_def]; convert ell21ENorm_zero; ext k; simp
@[simp] lemma mInfENorm_zero : mInfENorm 0 = 0 := by
  rw [mInfENorm_def]; convert ell21ENorm_zero; ext k; simp
@[simp] lemma r21ENorm_zero : r21ENorm 0 = 0 := by
  rw [r21ENorm_def]; simp [show ∀ j : ℕ+, rowSeq 0 j = 0 from fun _ ↦ rfl]
@[simp] lemma c21ENorm_zero : c21ENorm 0 = 0 := by
  rw [c21ENorm_def]; simp [show ∀ m : ℕ+, colSeq 0 m = 0 from fun _ ↦ funext (colSeq_zero _)]

lemma ms1ENorm_add_le (A B : UpperTriMatrix) : ms1ENorm (A + B) ≤ ms1ENorm A + ms1ENorm B :=
  (ell21ENorm_mono fun k ↦ diagTraceENorm_add_le A B k).trans (ell21ENorm_add_le _ _)
lemma mInfENorm_add_le (A B : UpperTriMatrix) : mInfENorm (A + B) ≤ mInfENorm A + mInfENorm B :=
  (ell21ENorm_mono fun k ↦ diagOpENorm_add_le A B k).trans (ell21ENorm_add_le _ _)
lemma r21ENorm_add_le (A B : UpperTriMatrix) : r21ENorm (A + B) ≤ r21ENorm A + r21ENorm B := by
  simp only [r21ENorm_def, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun j ↦ ell21SeqENorm_add_le (rowSeq A j) (rowSeq B j)) CompleteLattice.summable
lemma c21ENorm_add_le (A B : UpperTriMatrix) : c21ENorm (A + B) ≤ c21ENorm A + c21ENorm B := by
  simp only [c21ENorm_def, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine CompleteLattice.summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable
  have hcol : colSeq (A + B) m = colSeq A m + colSeq B m := funext (colSeq_add A B m)
  rw [hcol]
  exact ell21SeqENorm_add_le (colSeq A m) (colSeq B m)

@[simp] lemma ms1ENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    ms1ENorm (c • A) = ‖c‖ₑ * ms1ENorm A := by
  rw [ms1ENorm_def, ms1ENorm_def]
  convert ell21ENorm_smul ‖c‖ₑ (diagTraceENorm A) using 2
  ext k; exact diagTraceENorm_smul c A k

@[simp] lemma mInfENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    mInfENorm (c • A) = ‖c‖ₑ * mInfENorm A := by
  rw [mInfENorm_def, mInfENorm_def]
  convert ell21ENorm_smul ‖c‖ₑ (diagOpENorm A) using 2
  ext k; exact diagOpENorm_smul c A k

@[simp] lemma r21ENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    r21ENorm (c • A) = ‖c‖ₑ * r21ENorm A := by
  rw [r21ENorm_def, r21ENorm_def, ← ENNReal.tsum_mul_left]
  congr 1; ext j
  have hrow : rowSeq (c • A) j = c • rowSeq A j := funext (rowSeq_smul c A j)
  rw [hrow, ell21SeqENorm_smul]

@[simp] lemma c21ENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    c21ENorm (c • A) = ‖c‖ₑ * c21ENorm A := by
  rw [c21ENorm_def, c21ENorm_def, ← ENNReal.tsum_mul_left]
  congr 1; ext m
  have hcol : colSeq (c • A) m = c • colSeq A m := funext (colSeq_smul c A m)
  rw [hcol, ell21SeqENorm_smul]

/-- The mixed-norm trace-class space $\mathcal{M}_{S_1}(2,1)$. -/
def MS1 : Submodule ℂ UpperTriMatrix where
  carrier := {A | ms1ENorm A < ⊤}
  add_mem' {A B} hA hB := (ms1ENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

/-- The mixed-norm operator-norm space $\mathcal{M}_\infty(2,1)$. -/
def MInf : Submodule ℂ UpperTriMatrix where
  carrier := {A | mInfENorm A < ⊤}
  add_mem' {A B} hA hB := (mInfENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

/-- The row-wise $\ell(2,1)$ space $\mathcal{R}(2,1)$. -/
def R21 : Submodule ℂ UpperTriMatrix where
  carrier := {A | r21ENorm A < ⊤}
  add_mem' {A B} hA hB := (r21ENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

/-- The column-wise $\ell(2,1)$ space $\mathcal{C}(2,1)$. -/
def C21 : Submodule ℂ UpperTriMatrix where
  carrier := {A | c21ENorm A < ⊤}
  add_mem' {A B} hA hB := (c21ENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

@[simp, grind =] lemma mem_MS1_iff {A : UpperTriMatrix} : A ∈ MS1 ↔ ms1ENorm A < ⊤ := Iff.rfl
@[simp, grind =] lemma mem_MInf_iff {A : UpperTriMatrix} : A ∈ MInf ↔ mInfENorm A < ⊤ := Iff.rfl
@[simp, grind =] lemma mem_R21_iff {A : UpperTriMatrix} : A ∈ R21 ↔ r21ENorm A < ⊤ := Iff.rfl
@[simp, grind =] lemma mem_C21_iff {A : UpperTriMatrix} : A ∈ C21 ↔ c21ENorm A < ⊤ := Iff.rfl

/-- Real-valued $\mathcal{M}_{S_1}(2,1)$ norm $\|A\|_{\mathcal{M}_{S_1}(2,1)}$. -/
noncomputable def ms1Norm (A : UpperTriMatrix) : ℝ := (ms1ENorm A).toReal
/-- Real-valued $\mathcal{M}_\infty(2,1)$ norm $\|A\|_{\mathcal{M}_\infty(2,1)}$. -/
noncomputable def mInfNorm (A : UpperTriMatrix) : ℝ := (mInfENorm A).toReal
/-- Real-valued row-wise $\mathcal{R}(2,1)$ norm $\|A\|_{\mathcal{R}(2,1)}$. -/
noncomputable def r21Norm (A : UpperTriMatrix) : ℝ := (r21ENorm A).toReal
/-- Real-valued column-wise $\mathcal{C}(2,1)$ norm $\|A\|_{\mathcal{C}(2,1)}$. -/
noncomputable def c21Norm (A : UpperTriMatrix) : ℝ := (c21ENorm A).toReal

lemma ms1Norm_nonneg (A : UpperTriMatrix) : 0 ≤ ms1Norm A := ENNReal.toReal_nonneg

lemma ms1ENorm_ofReal_ms1Norm {A : UpperTriMatrix} (hA : A ∈ MS1) :
    ENNReal.ofReal (ms1Norm A) = ms1ENorm A :=
  ENNReal.ofReal_toReal (mem_MS1_iff.mp hA).ne

lemma MS1_le_MInf : MS1 ≤ MInf := fun A hA ↦ (mInfENorm_le_ms1ENorm A).trans_lt hA

/-- Minkowski inequality $\|A\|_{\mathcal{M}_{S_1}(2,1)} \le \|A\|_{\mathcal{R}(2,1)}$. -/
theorem ms1ENorm_le_r21ENorm (A : UpperTriMatrix) : ms1ENorm A ≤ r21ENorm A := by
  rw [ms1ENorm_def, ell21ENorm_def, r21ENorm_def]
  calc ∑' n : ℕ, (∑ k ∈ dyadicBlock n, diagTraceENorm A k ^ 2) ^ (1 / 2 : ℝ)
      = ∑' n : ℕ, (∑ k ∈ dyadicBlock n, (∑' j : ℕ+, ‖rowSeq A j k‖ₑ) ^ 2) ^ (1 / 2 : ℝ) := by
          simp_rw [diagTraceENorm_eq_tsum_enorm]; rfl
    _ ≤ ∑' n : ℕ, ∑' j : ℕ+, (∑ k ∈ dyadicBlock n, ‖rowSeq A j k‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          CompleteLattice.summable.tsum_le_tsum (fun n ↦
            ennreal_rpow_half_sum_tsum_sq_le (dyadicBlock n) fun j k ↦ ‖rowSeq A j k‖ₑ)
            CompleteLattice.summable
    _ = ∑' j : ℕ+, ∑' n : ℕ, (∑ k ∈ dyadicBlock n, ‖rowSeq A j k‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          tsum_comm

/-- Minkowski inequality $\|A\|_{\mathcal{M}_{S_1}(2,1)} \le \|A\|_{\mathcal{C}(2,1)}$. -/
theorem ms1ENorm_le_c21ENorm (A : UpperTriMatrix) : ms1ENorm A ≤ c21ENorm A := by
  rw [ms1ENorm_def, ell21ENorm_def, c21ENorm_def]
  calc ∑' n : ℕ, (∑ k ∈ dyadicBlock n, diagTraceENorm A k ^ 2) ^ (1 / 2 : ℝ)
      = ∑' n : ℕ, (∑ k ∈ dyadicBlock n, (∑' m : ℕ+, ‖colSeq A m k‖ₑ) ^ 2) ^ (1 / 2 : ℝ) := by
          simp_rw [diagTraceENorm_eq_tsum_colSeq]
    _ ≤ ∑' n : ℕ, ∑' m : ℕ+, (∑ k ∈ dyadicBlock n, ‖colSeq A m k‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          CompleteLattice.summable.tsum_le_tsum (fun n ↦
            ennreal_rpow_half_sum_tsum_sq_le (dyadicBlock n) fun m k ↦ ‖colSeq A m k‖ₑ)
            CompleteLattice.summable
    _ = ∑' m : ℕ+, ∑' n : ℕ, (∑ k ∈ dyadicBlock n, ‖colSeq A m k‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          tsum_comm

theorem R21_le_MS1 : R21 ≤ MS1 := fun A hA ↦ (ms1ENorm_le_r21ENorm A).trans_lt hA
theorem C21_le_MS1 : C21 ≤ MS1 := fun A hA ↦ (ms1ENorm_le_c21ENorm A).trans_lt hA

end DyadicMixedNorms

end Papers.arxiv_2607_17846
