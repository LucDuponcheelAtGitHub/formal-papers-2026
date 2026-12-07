module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kazakova, "On uniqueness sets and
   coefficients of multiple Walsh series converging over cubes", arXiv:2603.00747,
   https://arxiv.org/abs/2603.00747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00747.Defs

import PaperLib.Data.Nat.Popcount

/-!
# Quasimeasure Linearity, Dirichlet Kernel Expansions, and Dyadic Subdivision

Algebraic and structural properties of `Quasimeasure` and `dirichletKernel` for Section 2
(`S:Prelim-1`) of Anna Kazakova's `arXiv:2603.00747`, proved under standard Lean axioms on top of
`Papers.arxiv_2603_00747.Defs`:

* Cube-constancy helpers (`walshVec_const_on_dyadicCube`,
  `generatedQuasimeasure_onCube_eq_cubicPartialSum`) and `dyadicCosetIdx`.
* `ℂ`-vector space structure on `Quasimeasure d` and linearity of `generatedQuasimeasure`.
* Dirichlet kernel block decompositions `(2.7)` (`Eq:WFS-5`,
  `dirichletKernel_eq_sum_rademacher_mul_two_pow`) and `dirichletKernel_add_two_pow_sub`.
* Dyadic box/cube inclusion characterizations and finite subdivision `(2.9)` (`Eq:QM-Char-Prop`,
  `Quasimeasure.onCube_eq_sum_succ`).

## Source correspondence

* `Kazakova.tex`, Section 2.1 (`Eq:WFS-5`) and Section 2.2
  (`kvazi-mese`, `Eq:QM-Char-Prop`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

/-! ### Cube-constancy and dyadic coset indices -/

theorem dyadicEnumRep_mem_dyadicEnumCoset (k : ℕ) (j : Fin (2 ^ k)) :
    CantorDyadicGroup.dyadicEnumRep k j ∈ CantorDyadicGroup.dyadicEnumCoset k j := by
  rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]; intro i hi
  simp [CantorDyadicGroup.dyadicEnumRep_def, CantorDyadicGroup.ofSeq_apply, hi]

theorem dyadicCubeAround_eq_dyadicCube_of_mem {d k : ℕ} {m : Fin d → Fin (2 ^ k)}
    {g : DyadicVec d} (hg : g ∈ dyadicCube k m) : dyadicCubeAround k g = dyadicCube k m := by
  ext x; simp only [mem_dyadicCubeAround, mem_dyadicCube]
  refine forall_congr' fun l ↦ ?_
  have hl := (mem_dyadicCube.mp hg) l
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hl ⊢
  rw [CantorDyadicGroup.dyadicCoset_eq_iff.mpr hl]

theorem walshVec_const_on_dyadicCube {d k : ℕ} {n : Fin d → ℕ}
    (hn : ∀ l : Fin d, n l < 2 ^ k) (m : Fin d → Fin (2 ^ k)) {g : DyadicVec d}
    (hg : g ∈ dyadicCube k m) :
    walshVec n g = walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) := by
  refine walshVec_const_on_coset hn (mem_dyadicCubeAround.mpr fun l ↦ ?_)
  have hl := (mem_dyadicCube.mp hg) l
  rwa [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hl

theorem generatedQuasimeasure_onCube_eq_cubicPartialSum {d : ℕ} (c : WalshSeries d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) {g : DyadicVec d} (hg : g ∈ dyadicCube k m) :
    (generatedQuasimeasure c).onCube k m =
      (2 : ℂ)⁻¹ ^ (k * d) * cubicPartialSum c (2 ^ k) g := by
  rw [generatedQuasimeasure_onCube, cubicPartialSum_def, partialSum_def]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [walshVec_const_on_dyadicCube (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l))
    m hg]

/-- Rank-`k` dyadic coset index `j : Fin (2 ^ k)` containing `x : CantorDyadicGroup`. -/
noncomputable def dyadicCosetIdx (k : ℕ) (x : CantorDyadicGroup) : Fin (2 ^ k) :=
  Classical.choose (Set.mem_iUnion.mp
    (by rw [CantorDyadicGroup.iUnion_dyadicEnumCoset]; exact Set.mem_univ x))

theorem mem_dyadicEnumCoset_dyadicCosetIdx (k : ℕ) (x : CantorDyadicGroup) :
    x ∈ CantorDyadicGroup.dyadicEnumCoset k (dyadicCosetIdx k x) :=
  Classical.choose_spec (Set.mem_iUnion.mp
    (by rw [CantorDyadicGroup.iUnion_dyadicEnumCoset]; exact Set.mem_univ x))

theorem dyadicCosetIdx_eq_iff (k : ℕ) (x : CantorDyadicGroup) (j : Fin (2 ^ k)) :
    dyadicCosetIdx k x = j ↔ x ∈ CantorDyadicGroup.dyadicEnumCoset k j := by
  refine ⟨fun h ↦ h ▸ mem_dyadicEnumCoset_dyadicCosetIdx k x, fun hx ↦ ?_⟩
  by_contra hne
  exact (CantorDyadicGroup.pairwise_disjoint_dyadicEnumCoset k hne).le_bot
    ⟨mem_dyadicEnumCoset_dyadicCosetIdx k x, hx⟩

theorem dyadicEnumCoset_dyadicCosetIdx (k : ℕ) (x : CantorDyadicGroup) :
    CantorDyadicGroup.dyadicEnumCoset k (dyadicCosetIdx k x) =
      CantorDyadicGroup.dyadicCoset k x := by
  have hx : x ∈ CantorDyadicGroup.dyadicCoset k
      (CantorDyadicGroup.dyadicEnumRep k (dyadicCosetIdx k x)) := by
    rw [← CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
    exact mem_dyadicEnumCoset_dyadicCosetIdx k x
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
  exact CantorDyadicGroup.dyadicCoset_eq_iff.mpr hx

theorem dyadicCubeAround_eq_dyadicCube {d : ℕ} (k : ℕ) (g : DyadicVec d) :
    dyadicCubeAround k g = dyadicCube k (fun l ↦ dyadicCosetIdx k (g l)) := by
  ext x; simp only [mem_dyadicCubeAround, mem_dyadicCube, dyadicEnumCoset_dyadicCosetIdx]

/-! ### Vector space structure on `Quasimeasure d` -/

instance instAddCommGroupQuasimeasure (d : ℕ) : AddCommGroup (Quasimeasure d) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ _ ↦ by simp⟩
  add τ₁ τ₂ := ⟨fun k m ↦ τ₁.toBox k m + τ₂.toBox k m,
    fun k m l₀ ↦ by rw [τ₁.subdiv k m l₀, τ₂.subdiv k m l₀]; ring⟩
  neg τ := ⟨fun k m ↦ -τ.toBox k m, fun k m l₀ ↦ by rw [τ.subdiv k m l₀]; ring⟩
  sub τ₁ τ₂ := ⟨fun k m ↦ τ₁.toBox k m - τ₂.toBox k m,
    fun k m l₀ ↦ by rw [τ₁.subdiv k m l₀, τ₂.subdiv k m l₀]; ring⟩
  nsmul n τ := ⟨fun k m ↦ (n : ℂ) * τ.toBox k m, fun k m l₀ ↦ by rw [τ.subdiv k m l₀]; ring⟩
  zsmul z τ := ⟨fun k m ↦ (z : ℂ) * τ.toBox k m, fun k m l₀ ↦ by rw [τ.subdiv k m l₀]; ring⟩
  add_assoc _ _ _ := by ext k m; exact add_assoc _ _ _
  zero_add _ := by ext k m; exact zero_add _
  add_zero _ := by ext k m; exact add_zero _
  nsmul_zero _ := by ext k m; change ((0 : ℕ) : ℂ) * _ = 0; simp
  nsmul_succ n τ := by
    ext k m; change ((n + 1 : ℕ) : ℂ) * τ.toBox k m = (n : ℂ) * τ.toBox k m + τ.toBox k m
    push_cast; ring
  zsmul_zero' _ := by ext k m; change ((0 : ℤ) : ℂ) * _ = 0; simp
  zsmul_succ' n τ := by
    ext k m; change ((n.succ : ℤ) : ℂ) * τ.toBox k m = (n : ℤ) * τ.toBox k m + τ.toBox k m
    push_cast; ring
  zsmul_neg' n τ := by
    ext k m
    change ((Int.negSucc n : ℤ) : ℂ) * τ.toBox k m = -(((n + 1 : ℕ) : ℂ) * τ.toBox k m)
    push_cast; ring
  sub_eq_add_neg _ _ := by ext k m; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext k m; exact neg_add_cancel _
  add_comm _ _ := by ext k m; exact add_comm _ _

instance instModuleComplexQuasimeasure (d : ℕ) : Module ℂ (Quasimeasure d) where
  smul a τ := ⟨fun k m ↦ a * τ.toBox k m, fun k m l₀ ↦ by rw [τ.subdiv k m l₀]; ring⟩
  one_smul τ := by ext k m; change (1 : ℂ) * τ.toBox k m = τ.toBox k m; exact one_mul _
  mul_smul a b τ := by
    ext k m; change (a * b) * τ.toBox k m = a * (b * τ.toBox k m); exact mul_assoc _ _ _
  smul_zero a := by ext k m; change a * 0 = 0; exact mul_zero a
  smul_add a τ₁ τ₂ := by
    ext k m; change a * (τ₁.toBox k m + τ₂.toBox k m) = a * τ₁.toBox k m + a * τ₂.toBox k m
    exact mul_add _ _ _
  add_smul a b τ := by
    ext k m; change (a + b) * τ.toBox k m = a * τ.toBox k m + b * τ.toBox k m; exact add_mul _ _ _
  zero_smul τ := by ext k m; change (0 : ℂ) * τ.toBox k m = 0; exact zero_mul _

@[simp] theorem Quasimeasure.zero_toBox {d : ℕ} (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) : (0 : Quasimeasure d).toBox k m = 0 := rfl

@[simp] theorem Quasimeasure.add_toBox {d : ℕ} (τ₁ τ₂ : Quasimeasure d) (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    (τ₁ + τ₂).toBox k m = τ₁.toBox k m + τ₂.toBox k m := rfl

@[simp] theorem Quasimeasure.neg_toBox {d : ℕ} (τ : Quasimeasure d) (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) : (-τ).toBox k m = -τ.toBox k m := rfl

@[simp] theorem Quasimeasure.sub_toBox {d : ℕ} (τ₁ τ₂ : Quasimeasure d) (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    (τ₁ - τ₂).toBox k m = τ₁.toBox k m - τ₂.toBox k m := rfl

@[simp] theorem Quasimeasure.smul_toBox {d : ℕ} (a : ℂ) (τ : Quasimeasure d) (k : Fin d → ℕ)
    (m : ∀ l : Fin d, Fin (2 ^ (k l))) : (a • τ).toBox k m = a * τ.toBox k m := rfl

@[simp] theorem Quasimeasure.onCube_zero {d : ℕ} (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    (0 : Quasimeasure d).onCube k m = 0 := by
  rw [Quasimeasure.onCube_def, Quasimeasure.zero_toBox]

@[simp] theorem Quasimeasure.onCube_add {d : ℕ} (τ₁ τ₂ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) :
    (τ₁ + τ₂).onCube k m = τ₁.onCube k m + τ₂.onCube k m := by simp [Quasimeasure.onCube_def]

@[simp] theorem Quasimeasure.onCube_neg {d : ℕ} (τ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) : (-τ).onCube k m = -τ.onCube k m := by
  simp [Quasimeasure.onCube_def]

@[simp] theorem Quasimeasure.onCube_sub {d : ℕ} (τ₁ τ₂ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) :
    (τ₁ - τ₂).onCube k m = τ₁.onCube k m - τ₂.onCube k m := by simp [Quasimeasure.onCube_def]

@[simp] theorem Quasimeasure.onCube_smul {d : ℕ} (a : ℂ) (τ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) : (a • τ).onCube k m = a * τ.onCube k m := by
  simp [Quasimeasure.onCube_def]

theorem Quasimeasure.toBox_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (τ : ι → Quasimeasure d) (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    (∑ i ∈ s, τ i).toBox k m = ∑ i ∈ s, (τ i).toBox k m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

theorem Quasimeasure.onCube_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (τ : ι → Quasimeasure d) (k : ℕ) (m : Fin d → Fin (2 ^ k)) :
    (∑ i ∈ s, τ i).onCube k m = ∑ i ∈ s, (τ i).onCube k m := by
  simp [Quasimeasure.onCube_def, Quasimeasure.toBox_finset_sum]

@[simp] theorem generatedQuasimeasure_zero {d : ℕ} :
    generatedQuasimeasure (0 : WalshSeries d) = 0 := by ext k m; simp [generatedQuasimeasure_toBox]

@[simp] theorem generatedQuasimeasure_add {d : ℕ} (c₁ c₂ : WalshSeries d) :
    generatedQuasimeasure (c₁ + c₂) = generatedQuasimeasure c₁ + generatedQuasimeasure c₂ := by
  ext k m; simp [generatedQuasimeasure_toBox, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem generatedQuasimeasure_neg {d : ℕ} (c : WalshSeries d) :
    generatedQuasimeasure (-c) = -generatedQuasimeasure c := by
  ext k m; simp [generatedQuasimeasure_toBox, Finset.sum_neg_distrib]

@[simp] theorem generatedQuasimeasure_sub {d : ℕ} (c₁ c₂ : WalshSeries d) :
    generatedQuasimeasure (c₁ - c₂) = generatedQuasimeasure c₁ - generatedQuasimeasure c₂ := by
  rw [sub_eq_add_neg, generatedQuasimeasure_add, generatedQuasimeasure_neg, ← sub_eq_add_neg]

@[simp] theorem generatedQuasimeasure_smul {d : ℕ} (a : ℂ) (c : WalshSeries d) :
    generatedQuasimeasure (a • c) = a • generatedQuasimeasure c := by
  ext k m
  simp only [generatedQuasimeasure_toBox, Quasimeasure.smul_toBox, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-! ### Dirichlet kernel block decompositions `(2.7)` (`Eq:WFS-5`) -/

private theorem sum_two_pow_strictAnti_lt {s : ℕ} (k : Fin (s + 1) → ℕ) (hk : StrictAnti k) :
    ∑ i : Fin s, 2 ^ k i.succ < 2 ^ k 0 := by
  induction s with
  | zero => simp
  | succ s' ih =>
    have hlt : k 1 < k 0 := hk Fin.zero_lt_one
    have hle : 2 ^ (k 1 + 1) ≤ 2 ^ k 0 := Nat.pow_le_pow_right (by decide) hlt
    have hk' : StrictAnti (fun i : Fin (s' + 1) ↦ k i.succ) := fun a b hab ↦
      hk (Fin.succ_lt_succ_iff.mpr hab)
    have hsum := ih (fun i ↦ k i.succ) hk'
    have h01 : (0 : Fin (s' + 1)).succ = 1 := rfl
    rw [Fin.sum_univ_succ]
    rw [h01] at hsum ⊢
    have hpow : 2 ^ (k 1 + 1) = 2 ^ k 1 + 2 ^ k 1 := by ring
    omega

/-- `(2.7)` (`Eq:WFS-5`): expansion of `D_N` for `N = ∑ j, 2^{k_j}` with `k_0 > ⋯ > k_{s-1}`. -/
theorem dirichletKernel_eq_sum_rademacher_mul_two_pow {s : ℕ} (k : Fin s → ℕ)
    (hk : StrictAnti k) (g : CantorDyadicGroup) :
    dirichletKernel (∑ j : Fin s, 2 ^ k j) g =
      ∑ j : Fin s,
        (∏ i ∈ Finset.univ.filter (· < j), (CantorDyadicGroup.rademacher (k i) g : ℂ)) *
          dirichletKernel (2 ^ k j) g := by
  induction s with
  | zero => simp
  | succ s' ih =>
    have hk' : StrictAnti (fun i : Fin s' ↦ k i.succ) := fun a b hab ↦
      hk (Fin.succ_lt_succ_iff.mpr hab)
    have hlt : ∑ i : Fin s', 2 ^ k i.succ < 2 ^ k 0 := sum_two_pow_strictAnti_lt k hk
    rw [Fin.sum_univ_succ, dirichletKernel_two_pow_add hlt.le g, ih _ hk', Finset.mul_sum,
      Fin.sum_univ_succ]
    congr 1
    · have h0 : Finset.univ.filter (· < (0 : Fin (s' + 1))) = ∅ := by ext i; simp
      rw [h0]; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]; congr 1
      have hfilt : Finset.univ.filter (· < j.succ) =
          insert 0 ((Finset.univ.filter (· < j)).map (Fin.succEmb s')) := by
        ext i; cases i using Fin.cases with
        | zero => simp
        | succ i' =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff,
            Finset.mem_insert, Fin.succ_ne_zero, Finset.mem_map, Fin.coe_succEmb, false_or]
          exact ⟨fun h ↦ ⟨i', h, rfl⟩, fun ⟨_, ha, hae⟩ ↦ Fin.succ_injective _ hae ▸ ha⟩
      rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
      simp [Fin.coe_succEmb]

/-- Block difference for `D_{N + 2^s} - D_N` when `2^s ∣ N`. -/
theorem dirichletKernel_add_two_pow_sub {N s : ℕ} (hN : 2 ^ s ∣ N) (g : CantorDyadicGroup) :
    dirichletKernel (N + 2 ^ s) g - dirichletKernel N g =
      (CantorDyadicGroup.walsh N g : ℂ) * dirichletKernel (2 ^ s) g := by
  rw [dirichletKernel_eq_sum, dirichletKernel_eq_sum, dirichletKernel_eq_sum, Finset.mul_sum,
    ← Finset.sum_sdiff (Finset.range_mono (Nat.le_add_right N (2 ^ s))), add_sub_cancel_right]
  have hsdiff : Finset.range (N + 2 ^ s) \ Finset.range N = Finset.Ico N (N + 2 ^ s) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsdiff]
  refine Finset.sum_bij (fun x _ ↦ x - N)
    (fun x hx ↦ by rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega)
    (fun x hx y hy hxy ↦ by rw [Finset.mem_Ico] at hx hy; omega)
    (fun j hj ↦ ⟨N + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
      by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
    (fun x hx ↦ ?_)
  rw [Finset.mem_Ico] at hx
  set j := x - N
  have hj_lt : j < 2 ^ s := by omega
  have hdisj : N &&& j = 0 := by
    rcases hN with ⟨q, rfl⟩
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hi : i < s
    · left; rw [mul_comm (2 ^ s) q, Nat.testBit_mul_two_pow]; simp [show ¬ (s ≤ i) by omega]
    · right; exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hj_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show x = N + j by omega, Nat.add_eq_xor_iff.mpr hdisj, CantorDyadicGroup.walsh_xor,
    Complex.ofReal_mul]

/-! ### Dyadic subdivision `(2.9)` (`Eq:QM-Char-Prop`) -/

theorem dyadicEnumCoset_subset_iff {k K : ℕ} {j : Fin (2 ^ k)} {j' : Fin (2 ^ K)} :
    CantorDyadicGroup.dyadicEnumCoset K j' ⊆ CantorDyadicGroup.dyadicEnumCoset k j ↔
      k ≤ K ∧ j'.val / 2 ^ (K - k) = j.val := by
  constructor
  · intro hsub
    have hk : k ≤ K := by
      by_contra hlt
      have hKk : K < k := by omega
      let bad : ZMod 2 := if j.val.testBit (k - 1 - K) then 0 else 1
      let x : CantorDyadicGroup := CantorDyadicGroup.ofSeq fun i ↦
        if i < K then (CantorDyadicGroup.dyadicEnumRep K j') i else if i = K then bad else 0
      have hxK : x ∈ CantorDyadicGroup.dyadicEnumCoset K j' := by
        rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]; intro i hi
        have hrep := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp
          (dyadicEnumRep_mem_dyadicEnumCoset K j') i hi
        simpa [x, CantorDyadicGroup.ofSeq_apply, hi] using hrep
      have hxk := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp (hsub hxK) K hKk
      simp only [x, CantorDyadicGroup.ofSeq_apply, lt_self_iff_false, ↓reduceIte, bad] at hxk
      split_ifs at hxk <;> exact absurd hxk (by decide)
    refine ⟨hk, Nat.eq_of_testBit_eq fun t ↦ ?_⟩
    have hrep := hsub (dyadicEnumRep_mem_dyadicEnumCoset K j')
    by_cases ht : t < k
    · have hi : k - 1 - t < k := by omega
      have heq := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp hrep (k - 1 - t) hi
      have hrep_i := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp
        (dyadicEnumRep_mem_dyadicEnumCoset K j') (k - 1 - t) (hi.trans_le hk)
      rw [hrep_i] at heq
      have h1 : k - 1 - (k - 1 - t) = t := by omega
      have h2 : K - 1 - (k - 1 - t) = t + (K - k) := by omega
      rw [h1, h2, Nat.testBit_add] at heq
      cases hb1 : (j'.val / 2 ^ (K - k)).testBit t <;> cases hb2 : j.val.testBit t <;>
        simp_all [show (1 : ZMod 2) ≠ 0 by decide]
    · have hj_lt : j.val < 2 ^ t :=
        lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have hdiv_lt : j'.val / 2 ^ (K - k) < 2 ^ t := by
        have hK_eq : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
        have hq_lt : j'.val / 2 ^ (K - k) < 2 ^ k := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith [j'.isLt]
        exact lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hdiv_lt, Nat.testBit_lt_two_pow hj_lt]
  · rintro ⟨hk, hdiv⟩ x hx
    rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff] at hx ⊢
    intro i hi
    rw [hx i (hi.trans_le hk), show K - 1 - i = (k - 1 - i) + (K - k) by omega,
      Nat.testBit_add, hdiv]

theorem dyadicCube_subset_dyadicBox_iff {d K : ℕ} {m' : Fin d → Fin (2 ^ K)}
    {k : Fin d → ℕ} {m : ∀ l : Fin d, Fin (2 ^ (k l))} :
    dyadicCube K m' ⊆ dyadicBox k m ↔
      ∀ l : Fin d, k l ≤ K ∧ (m' l).val / 2 ^ (K - k l) = (m l).val := by
  simp only [← dyadicEnumCoset_subset_iff]
  refine ⟨fun hsub l x hx ↦ ?_,
    fun hsub g hg ↦ mem_dyadicBox.mpr fun l ↦ hsub l ((mem_dyadicCube.mp hg) l)⟩
  let y : DyadicVec d := fun l' ↦
    if l' = l then x else CantorDyadicGroup.dyadicEnumRep K (m' l')
  have hy : y ∈ dyadicCube K m' := mem_dyadicCube.mpr fun l' ↦ by
    by_cases h : l' = l
    · subst h; simp [y, hx]
    · simp only [y, h, ↓reduceIte]; exact dyadicEnumRep_mem_dyadicEnumCoset K (m' l')
  simpa [y] using (mem_dyadicBox.mp (hsub hy)) l

theorem mem_dyadicBox_rep_iff_subset {d K : ℕ} {m' : Fin d → Fin (2 ^ K)}
    {k : Fin d → ℕ} (hk : ∀ l, k l ≤ K) {m : ∀ l : Fin d, Fin (2 ^ (k l))} :
    (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) ∈ dyadicBox k m ↔
      dyadicCube K m' ⊆ dyadicBox k m := by
  refine ⟨fun hmem ↦ dyadicCube_subset_dyadicBox_iff.mpr fun l ↦ ⟨hk l, ?_⟩,
    fun hsub ↦ hsub (mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset K (m' l))⟩
  have hl := (mem_dyadicBox.mp hmem) l
  rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hl
  have hcoset : CantorDyadicGroup.dyadicEnumCoset K (m' l) ⊆
      CantorDyadicGroup.dyadicEnumCoset (k l) (m l) := fun x hx ↦ by
    rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset] at hx ⊢
    have hx' := CantorDyadicGroup.dyadicCoset_antitone (CantorDyadicGroup.dyadicEnumRep K (m' l))
      (hk l) hx
    dsimp only at hx'
    rwa [← CantorDyadicGroup.dyadicCoset_eq_iff.mpr hl] at hx'
  exact (dyadicEnumCoset_subset_iff.mp hcoset).2

private theorem dyadicBox_subdiv_subset {d : ℕ} (k : Fin d → ℕ) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    (l₀ : Fin d) (b : Fin 2) :
    dyadicBox (Function.update k l₀ (k l₀ + 1)) (subdivIdx k m l₀ b) ⊆ dyadicBox k m := by
  intro g hg
  rw [mem_dyadicBox] at hg ⊢
  intro l
  have hl := CantorDyadicGroup.mem_dyadicEnumCoset_iff.mp (hg l)
  rw [CantorDyadicGroup.mem_dyadicEnumCoset_iff]
  intro i hi
  by_cases h : l = l₀
  · subst h
    have hi' : i < Function.update k l (k l + 1) l := by rw [Function.update_self]; omega
    have hgi := hl i hi'
    rw [subdivIdx_self] at hgi
    have hidx : Function.update k l (k l + 1) l - 1 - i = (k l - 1 - i) + 1 := by
      rw [Function.update_self]; omega
    rw [hgi, hidx, Nat.testBit_succ, show (2 * (m l).val + b.val) / 2 = (m l).val by
      have := b.isLt; omega]
  · have hi' : i < Function.update k l₀ (k l₀ + 1) l := by rw [Function.update_of_ne h]; exact hi
    have hgi := hl i hi'
    rw [subdivIdx_of_ne k m b h] at hgi
    rwa [show Function.update k l₀ (k l₀ + 1) l - 1 - i = k l - 1 - i by
      rw [Function.update_of_ne h]] at hgi

theorem toBox_eq_onCube_of_rank_eq {d : ℕ} (τ : Quasimeasure d) {k : Fin d → ℕ} {K : ℕ}
    (hk : k = fun _ ↦ K) (m : ∀ l : Fin d, Fin (2 ^ (k l))) (m0 : Fin d → Fin (2 ^ K))
    (hm : ∀ l, (m l).val = (m0 l).val) : τ.toBox k m = τ.onCube K m0 := by
  subst hk; rw [Quasimeasure.onCube_def]; congr 1; ext l; exact hm l

private theorem toBox_eq_sum_ite_aux {d : ℕ} (τ : Quasimeasure d) {K : ℕ} :
    ∀ (N : ℕ) (k : Fin d → ℕ), (∀ l, k l ≤ K) →
      ∀ (m : ∀ l : Fin d, Fin (2 ^ (k l)))
        [DecidablePred fun m' : Fin d → Fin (2 ^ K) ↦ dyadicCube K m' ⊆ dyadicBox k m],
        (∑ l : Fin d, (K - k l)) = N →
        τ.toBox k m = ∑ m' : Fin d → Fin (2 ^ K),
          if dyadicCube K m' ⊆ dyadicBox k m then τ.onCube K m' else 0 := by
  intro N
  induction N with
  | zero =>
    intro k hk m _ hN
    have hkl : ∀ l, k l = K := fun l ↦ by
      have := Finset.sum_eq_zero_iff.mp hN l (Finset.mem_univ l); have := hk l; omega
    let m0 : Fin d → Fin (2 ^ K) := fun l ↦ ⟨(m l).val, by rw [← hkl l]; exact (m l).isLt⟩
    rw [toBox_eq_onCube_of_rank_eq τ (funext hkl) m m0 fun _ ↦ rfl]
    symm
    have hsub0 : dyadicCube K m0 ⊆ dyadicBox k m :=
      dyadicCube_subset_dyadicBox_iff.mpr fun l ↦
        ⟨hk l, by rw [show K - k l = 0 by have := hkl l; omega, pow_zero, Nat.div_one]⟩
    rw [Finset.sum_eq_single m0]
    · simp [hsub0]
    · intro m' _ hm'
      rw [ite_eq_right_iff]; intro hsub; exfalso; apply hm'
      ext l; have := (dyadicCube_subset_dyadicBox_iff.mp hsub l).2
      rw [show K - k l = 0 by have := hkl l; omega, pow_zero, Nat.div_one] at this; exact this
    · intro h; exact absurd (Finset.mem_univ m0) h
  | succ N' ih =>
    intro k hk m _ hN
    classical
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin d, k l₀ < K := by
      by_contra hno; push Not at hno
      have : ∑ l : Fin d, (K - k l) = 0 := Finset.sum_eq_zero fun l _ ↦ by have := hno l; omega
      omega
    let k' := Function.update k l₀ (k l₀ + 1)
    let m₀ := subdivIdx k m l₀ 0
    let m₁ := subdivIdx k m l₀ 1
    have hk' : ∀ l, k' l ≤ K := fun l ↦ by
      by_cases h : l = l₀
      · subst h; simp only [k', Function.update_self]; omega
      · simp only [k', Function.update_of_ne h]; exact hk l
    have hN' : ∑ l : Fin d, (K - k' l) = N' := by
      have h1 := Finset.add_sum_erase Finset.univ (fun l ↦ K - k l) (Finset.mem_univ l₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun l ↦ K - k' l) (Finset.mem_univ l₀)
      have hrest :
          ∑ l ∈ Finset.univ.erase l₀, (K - k' l) = ∑ l ∈ Finset.univ.erase l₀, (K - k l) :=
        Finset.sum_congr rfl fun l hl ↦ by
          simp only [k', Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have hl₀_eq : K - k' l₀ + 1 = K - k l₀ := by simp only [k', Function.update_self]; omega
      omega
    rw [τ.subdiv k m l₀, ih k' hk' m₀ hN', ih k' hk' m₁ hN', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    by_cases hm' : dyadicCube K m' ⊆ dyadicBox k m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h)]
      have hdiv := dyadicCube_subset_dyadicBox_iff.mp hm'
      let q := (m' l₀).val / 2 ^ (K - (k l₀ + 1))
      have hq_div : q / 2 = (m l₀).val := by
        have hpow : 2 ^ (K - k l₀) = 2 ^ (K - (k l₀ + 1)) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [Nat.div_div_eq_div_mul, ← hpow]; exact (hdiv l₀).2
      have hsub_b : ∀ (b : Fin 2),
          dyadicCube K m' ⊆ dyadicBox k' (subdivIdx k m l₀ b) ↔
            q = 2 * (m l₀).val + b.val := fun b ↦ by
        rw [dyadicCube_subset_dyadicBox_iff]
        refine ⟨fun h ↦ ?_, fun hq l ↦ ⟨hk' l, ?_⟩⟩
        · have h0 := (h l₀).2; rw [subdivIdx_self] at h0
          simpa [k', Function.update_self] using h0
        · by_cases hl : l = l₀
          · subst hl; rw [subdivIdx_self]; simpa [k', Function.update_self] using hq
          · rw [subdivIdx_of_ne k m b hl]; simpa [k', Function.update_of_ne hl] using (hdiv l).2
      rcases (by omega : q = 2 * (m l₀).val + (0 : Fin 2).val ∨
          q = 2 * (m l₀).val + (1 : Fin 2).val) with hq0 | hq1
      · have hs0 := (hsub_b 0).mpr hq0
        have hs1 : ¬ dyadicCube K m' ⊆ dyadicBox k' m₁ := by rw [hsub_b 1]; simp at hq0; omega
        simp only [m₀, m₁, hs0, hs1, ↓reduceIte, add_zero]
      · have hs0 : ¬ dyadicCube K m' ⊆ dyadicBox k' m₀ := by rw [hsub_b 0]; simp at hq1; omega
        have hs1 := (hsub_b 1).mpr hq1
        simp only [m₀, m₁, hs0, hs1, ↓reduceIte, zero_add]
    · have hs0 : ¬ dyadicCube K m' ⊆ dyadicBox k' m₀ := fun h ↦
        hm' (h.trans (dyadicBox_subdiv_subset k m l₀ 0))
      have hs1 : ¬ dyadicCube K m' ⊆ dyadicBox k' m₁ := fun h ↦
        hm' (h.trans (dyadicBox_subdiv_subset k m l₀ 1))
      simp only [hm', hs0, hs1, ↓reduceIte, add_zero]

/-- Subdividing a box `τ.toBox k m` into all rank-`K` dyadic subcubes contained in it. -/
theorem Quasimeasure.toBox_eq_sum_subcubes {d : ℕ} (τ : Quasimeasure d)
    {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    [DecidablePred (fun m' : Fin d → Fin (2 ^ K) ↦ dyadicCube K m' ⊆ dyadicBox k m)] :
    τ.toBox k m =
      ∑ m' : {m' : Fin d → Fin (2 ^ K) // dyadicCube K m' ⊆ dyadicBox k m}, τ.onCube K m'.1 := by
  rw [toBox_eq_sum_ite_aux τ (∑ l : Fin d, (K - k l)) k hk m rfl]
  symm
  rw [← Finset.sum_subtype (Finset.univ.filter (fun m' ↦ dyadicCube K m' ⊆ dyadicBox k m))
    (fun _ ↦ by simp), Finset.sum_filter]

theorem Quasimeasure.toBox_eq_sum_ite_subcubes {d : ℕ} (τ : Quasimeasure d)
    {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K) (m : ∀ l : Fin d, Fin (2 ^ (k l)))
    [DecidablePred (fun m' : Fin d → Fin (2 ^ K) ↦ dyadicCube K m' ⊆ dyadicBox k m)] :
    τ.toBox k m =
      ∑ m' : Fin d → Fin (2 ^ K), if dyadicCube K m' ⊆ dyadicBox k m then τ.onCube K m' else 0 := by
  rw [Quasimeasure.toBox_eq_sum_subcubes τ hk m,
    ← Finset.sum_subtype (Finset.univ.filter (fun m' ↦ dyadicCube K m' ⊆ dyadicBox k m))
      (fun _ ↦ by simp), Finset.sum_filter]

/-- `(2.9)` (`Eq:QM-Char-Prop`): subdividing `τ.onCube k m` over `Fin d → Fin 2`. -/
theorem Quasimeasure.onCube_eq_sum_succ {d : ℕ} (τ : Quasimeasure d) (k : ℕ)
    (m : Fin d → Fin (2 ^ k)) :
    τ.onCube k m =
      ∑ b : Fin d → Fin 2,
        τ.onCube (k + 1) (fun l ↦ ⟨2 * (m l).val + (b l).val, by
          rw [pow_succ']; have hm := (m l).isLt; have hb := (b l).isLt; omega⟩) := by
  classical
  rw [Quasimeasure.onCube_def, Quasimeasure.toBox_eq_sum_subcubes τ (fun _ ↦ Nat.le_succ k) m]
  let e : (Fin d → Fin 2) ≃ {m' : Fin d → Fin (2 ^ (k + 1)) //
      dyadicCube (k + 1) m' ⊆ dyadicBox (fun _ ↦ k) m} :=
    { toFun := fun b ↦
        ⟨fun l ↦ ⟨2 * (m l).val + (b l).val, by
          rw [pow_succ']; have hm := (m l).isLt; have hb := (b l).isLt; omega⟩,
         dyadicCube_subset_dyadicBox_iff.mpr fun l ↦ ⟨Nat.le_succ k, by
           rw [Nat.add_sub_cancel_left, pow_one]
           change (2 * (m l).val + (b l).val) / 2 = (m l).val
           have hb := (b l).isLt; omega⟩⟩
      invFun := fun m' l ↦ ⟨(m'.1 l).val % 2, Nat.mod_lt _ (by decide)⟩
      left_inv := fun b ↦ by ext l; have hb := (b l).isLt; dsimp; omega
      right_inv := fun m' ↦ by
        ext l
        have hdiv := (dyadicCube_subset_dyadicBox_iff.mp m'.2 l).2
        rw [Nat.add_sub_cancel_left, pow_one] at hdiv; dsimp; omega }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

end Papers.arxiv_2603_00747
