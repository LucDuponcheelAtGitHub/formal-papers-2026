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

public import Papers.arxiv_2603_00747.QuasimeasureProps

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Step-Function Integrals and the Canonical Quasimeasure Isomorphism

Linearity, rank-refinement invariance, indicator formulas, Dirichlet-kernel difference identities,
and the canonical linear isomorphism `(2.10)` (`Eq:Canon-Iso`:
`generatedQuasimeasureEquiv : WalshSeries d ≃ₗ[ℂ] Quasimeasure d`) for Anna Kazakova's
`arXiv:2603.00747`, proved under standard Lean axioms.

## Source correspondence

* `Kazakova.tex`, Section 2.2 (`Eq:Canon-Iso`), Section 3.2
  (`Eq:U-02`, `T_k`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2603_00747

@[simp] theorem quasimeasureStepIntegral_zero {d : ℕ} (τ : Quasimeasure d) (k : ℕ) :
    quasimeasureStepIntegral τ k 0 = 0 := by simp [quasimeasureStepIntegral_def]

@[simp] theorem quasimeasureStepIntegral_zero_measure {d : ℕ} (k : ℕ) (f : DyadicVec d → ℂ) :
    quasimeasureStepIntegral (0 : Quasimeasure d) k f = 0 := by
  simp [quasimeasureStepIntegral_def, Quasimeasure.onCube_def, Quasimeasure.zero_toBox]

theorem quasimeasureStepIntegral_add {d : ℕ} (τ : Quasimeasure d) (k : ℕ) (f g : DyadicVec d → ℂ) :
    quasimeasureStepIntegral τ k (fun x ↦ f x + g x) =
      quasimeasureStepIntegral τ k f + quasimeasureStepIntegral τ k g := by
  simp [quasimeasureStepIntegral_def, add_mul, Finset.sum_add_distrib]

theorem quasimeasureStepIntegral_smul {d : ℕ} (τ : Quasimeasure d) (k : ℕ) (a : ℂ)
    (f : DyadicVec d → ℂ) :
    quasimeasureStepIntegral τ k (fun x ↦ a * f x) = a * quasimeasureStepIntegral τ k f := by
  simp [quasimeasureStepIntegral_def, mul_assoc, Finset.mul_sum]

theorem quasimeasureStepIntegral_finset_sum {d : ℕ} {ι : Type*} (τ : Quasimeasure d) (k : ℕ)
    (s : Finset ι) (f : ι → DyadicVec d → ℂ) :
    quasimeasureStepIntegral τ k (fun x ↦ ∑ i ∈ s, f i x) =
      ∑ i ∈ s, quasimeasureStepIntegral τ k (f i) := by
  simp only [quasimeasureStepIntegral_def, Finset.sum_mul]; exact Finset.sum_comm

/-- Rank-refinement invariance of `quasimeasureStepIntegral` on functions constant on rank-`k`
dyadic cubes. -/
theorem quasimeasureStepIntegral_eq_of_le {d : ℕ} (τ : Quasimeasure d) {k K : ℕ} (hk : k ≤ K)
    {f : DyadicVec d → ℂ}
    (hf : ∀ (m : Fin d → Fin (2 ^ k)) {g : DyadicVec d}, g ∈ dyadicCube k m →
      f g = f (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l))) :
    quasimeasureStepIntegral τ K f = quasimeasureStepIntegral τ k f := by
  classical
  simp only [quasimeasureStepIntegral_def]
  let π : (Fin d → Fin (2 ^ K)) → (Fin d → Fin (2 ^ k)) := fun m' l ↦
    ⟨(m' l).val / 2 ^ (K - k), by
      have hK : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith [(m' l).isLt]⟩
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin d → Fin (2 ^ K))) π]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsub_iff : ∀ m', π m' = m ↔ dyadicCube K m' ⊆ dyadicBox (fun _ ↦ k) m := fun m' ↦ by
    rw [dyadicCube_subset_dyadicBox_iff]
    exact ⟨fun hm' l ↦ ⟨hk, by simpa [π] using congrArg (fun φ ↦ (φ l).val) hm'⟩,
      fun hm' ↦ funext fun l ↦ Fin.ext (hm' l).2⟩
  have hterm :
      ∑ m' ∈ Finset.univ.filter (fun m' ↦ π m' = m),
        f (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) * τ.onCube K m' =
      ∑ m' ∈ Finset.univ.filter (fun m' ↦ π m' = m),
        f (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) * τ.onCube K m' := by
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hsub : dyadicCube K m' ⊆ dyadicCube k m := by
      rw [dyadicCube_def k m]; exact (hsub_iff m').mp (Finset.mem_filter.mp hm').2
    rw [hf m (hsub (mem_dyadicCube.mpr fun l ↦ dyadicEnumRep_mem_dyadicEnumCoset K (m' l)))]
  rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Quasimeasure.onCube_def, Quasimeasure.toBox_eq_sum_ite_subcubes τ (fun _ ↦ hk) m,
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext m'; simp [hsub_iff]) fun _ _ ↦ rfl

theorem quasimeasureStepIntegral_indicator_dyadicBox_const {d : ℕ} (τ : Quasimeasure d)
    {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K) (m : ∀ l : Fin d, Fin (2 ^ (k l))) (c : ℂ) :
    quasimeasureStepIntegral τ K ((dyadicBox k m).indicator (fun _ ↦ c)) = c * τ.toBox k m := by
  classical
  rw [quasimeasureStepIntegral_def, Quasimeasure.toBox_eq_sum_ite_subcubes τ hk m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [Set.indicator_apply, mem_dyadicBox_rep_iff_subset hk]
  split_ifs <;> ring

theorem quasimeasureStepIntegral_indicator_dyadicBox_one {d : ℕ} (τ : Quasimeasure d)
    {k : Fin d → ℕ} {K : ℕ} (hk : ∀ l, k l ≤ K) (m : ∀ l : Fin d, Fin (2 ^ (k l))) :
    quasimeasureStepIntegral τ K ((dyadicBox k m).indicator (fun _ ↦ 1)) = τ.toBox k m := by
  simpa using quasimeasureStepIntegral_indicator_dyadicBox_const τ hk m 1

theorem quasimeasureStepIntegral_indicator_dyadicCube_one {d : ℕ} (τ : Quasimeasure d)
    {k K : ℕ} (hk : k ≤ K) (m : Fin d → Fin (2 ^ k)) :
    quasimeasureStepIntegral τ K ((dyadicCube k m).indicator (fun _ ↦ 1)) = τ.onCube k m := by
  rw [dyadicCube_def, Quasimeasure.onCube_def]
  exact quasimeasureStepIntegral_indicator_dyadicBox_one τ (fun _ ↦ hk) m

private theorem sum_walsh_dyadicEnumRep_mul {k p q : ℕ} (hp : p < 2 ^ k) (hq : q < 2 ^ k) :
    ∑ a : Fin (2 ^ k),
      (CantorDyadicGroup.walsh p (CantorDyadicGroup.dyadicEnumRep k a) : ℂ) *
      (CantorDyadicGroup.walsh q (CantorDyadicGroup.dyadicEnumRep k a) : ℂ) =
      if p = q then (2 : ℂ) ^ k else 0 := by
  have hint :
      ∫ x, CantorDyadicGroup.walsh p x * CantorDyadicGroup.walsh q x ∂CantorDyadicGroup.haar =
        ∑ a : Fin (2 ^ k),
          ∫ x in CantorDyadicGroup.dyadicEnumCoset k a,
            CantorDyadicGroup.walsh p x * CantorDyadicGroup.walsh q x ∂CantorDyadicGroup.haar := by
    rw [← MeasureTheory.integral_iUnion_fintype]
    · rw [CantorDyadicGroup.iUnion_dyadicEnumCoset, MeasureTheory.setIntegral_univ]
    · intro a; rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
      exact CantorDyadicGroup.measurableSet_dyadicCoset _ _
    · exact CantorDyadicGroup.pairwise_disjoint_dyadicEnumCoset k
    · intro a; exact ((CantorDyadicGroup.isCosetConst_walsh hp).mul
        (CantorDyadicGroup.isCosetConst_walsh hq)).integrable.integrableOn
  have hterm : ∀ a : Fin (2 ^ k),
      ∫ x in CantorDyadicGroup.dyadicEnumCoset k a,
        CantorDyadicGroup.walsh p x * CantorDyadicGroup.walsh q x ∂CantorDyadicGroup.haar =
      (2 : ℝ)⁻¹ ^ k * (CantorDyadicGroup.walsh p (CantorDyadicGroup.dyadicEnumRep k a) *
        CantorDyadicGroup.walsh q (CantorDyadicGroup.dyadicEnumRep k a)) := fun a ↦ by
    have hconst := (CantorDyadicGroup.isCosetConst_walsh hp).mul
      (CantorDyadicGroup.isCosetConst_walsh hq)
    rw [CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset,
      MeasureTheory.setIntegral_congr_fun (CantorDyadicGroup.measurableSet_dyadicCoset _ _)
        (fun x hx ↦ hconst hx),
      MeasureTheory.setIntegral_const, CantorDyadicGroup.haarReal_dyadicCoset, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum] at hint
  rw [CantorDyadicGroup.integral_walsh_mul_walsh] at hint
  have hreal :
      ∑ a : Fin (2 ^ k),
        CantorDyadicGroup.walsh p (CantorDyadicGroup.dyadicEnumRep k a) *
          CantorDyadicGroup.walsh q (CantorDyadicGroup.dyadicEnumRep k a) =
        if p = q then (2 : ℝ) ^ k else 0 := by
    have hmul := congrArg ((2 : ℝ) ^ k * ·) hint.symm
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul] at hmul
    simpa [mul_ite] using hmul
  have hC := congrArg Complex.ofReal hreal
  push_cast at hC
  simpa [apply_ite Complex.ofReal] using hC

/-- `(2.10)` (`Eq:Canon-Iso`): integrating `walshVec n` against `generatedQuasimeasure c`
recovers `c n` when `∀ l, n l < 2 ^ k`. -/
theorem quasimeasureStepIntegral_generatedQuasimeasure_walshVec {d : ℕ} (c : WalshSeries d)
    {k : ℕ} {n : Fin d → ℕ} (hn : ∀ l : Fin d, n l < 2 ^ k) :
    quasimeasureStepIntegral (generatedQuasimeasure c) k (walshVec n) = c n := by
  classical
  rw [quasimeasureStepIntegral_def]
  simp_rw [generatedQuasimeasure_onCube]
  simp_rw [← mul_assoc, mul_comm (walshVec n _) ((2 : ℂ)⁻¹ ^ (k * d)), mul_assoc]
  rw [← Finset.mul_sum]
  let S := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
  trans (2 : ℂ)⁻¹ ^ (k * d) * ∑ j ∈ S, ∑ m : Fin d → Fin (2 ^ k),
      walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) *
        (c j * walshVec j (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)))
  · congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hinner : ∀ j ∈ S,
      ∑ m : Fin d → Fin (2 ^ k),
        walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) *
          (c j * walshVec j (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l))) =
        if j = n then (2 : ℂ) ^ (k * d) * c n else 0 := fun j hj ↦ by
    have hj_lt : ∀ l : Fin d, j l < 2 ^ k := fun l ↦
      Finset.mem_range.mp (Fintype.mem_piFinset.mp hj l)
    have hfactor : ∀ m : Fin d → Fin (2 ^ k),
        walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l)) *
          (c j * walshVec j (fun l ↦ CantorDyadicGroup.dyadicEnumRep k (m l))) =
        c j * ∏ l : Fin d,
          ((CantorDyadicGroup.walsh (n l) (CantorDyadicGroup.dyadicEnumRep k (m l)) : ℂ) *
            (CantorDyadicGroup.walsh (j l) (CantorDyadicGroup.dyadicEnumRep k (m l)) : ℂ)) :=
      fun m ↦ by simp only [walshVec_def, Finset.prod_mul_distrib]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hprod := (Finset.prod_univ_sum (t := fun _ : Fin d ↦ (Finset.univ : Finset (Fin (2 ^ k))))
      (f := fun l a ↦
        (CantorDyadicGroup.walsh (n l) (CantorDyadicGroup.dyadicEnumRep k a) : ℂ) *
          (CantorDyadicGroup.walsh (j l) (CantorDyadicGroup.dyadicEnumRep k a) : ℂ))).symm
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    simp_rw [fun l ↦ sum_walsh_dyadicEnumRep_mul (hn l) (hj_lt l)]
    by_cases hjn : j = n
    · subst hjn
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    · obtain ⟨l₀, hl₀⟩ : ∃ l : Fin d, n l ≠ j l := by
        by_contra h; push Not at h; exact hjn (funext fun l ↦ (h l).symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn),
        Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hl₀),
        mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hnS : n ∈ S := Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (hn l)
  simp only [Finset.sum_ite_eq', hnS, ↓reduceIte]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

theorem generatedQuasimeasure_injective {d : ℕ} :
    Function.Injective (generatedQuasimeasure (d := d)) := by
  intro c₁ c₂ hc; ext n
  have hn : ∀ l : Fin d, n l < 2 ^ (Finset.univ.sup n + 1) := fun l ↦
    lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ l))
      (lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le)
  rw [← quasimeasureStepIntegral_generatedQuasimeasure_walshVec c₁ hn,
    ← quasimeasureStepIntegral_generatedQuasimeasure_walshVec c₂ hn, hc]

private theorem sum_range_two_pow_walshVec_enumRep {d : ℕ} (K : ℕ)
    (m'' m' : Fin d → Fin (2 ^ K)) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ K)),
      walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m'' l)) *
        walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) =
      if m'' = m' then (2 : ℂ) ^ (K * d) else 0 := by
  have hfactor : ∀ n : Fin d → ℕ,
      walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m'' l)) *
        walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K (m' l)) =
      ∏ l : Fin d,
        ((CantorDyadicGroup.walsh (n l) (CantorDyadicGroup.dyadicEnumRep K (m'' l)) : ℂ) *
          (CantorDyadicGroup.walsh (n l) (CantorDyadicGroup.dyadicEnumRep K (m' l)) : ℂ)) :=
    fun n ↦ by simp only [walshVec_def, Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin d ↦ Finset.range (2 ^ K))
    (f := fun l j ↦
      (CantorDyadicGroup.walsh j (CantorDyadicGroup.dyadicEnumRep K (m'' l)) : ℂ) *
        (CantorDyadicGroup.walsh j (CantorDyadicGroup.dyadicEnumRep K (m' l)) : ℂ))]
  have hterm : ∀ l : Fin d,
      ∑ j ∈ Finset.range (2 ^ K),
        (CantorDyadicGroup.walsh j (CantorDyadicGroup.dyadicEnumRep K (m'' l)) : ℂ) *
          (CantorDyadicGroup.walsh j (CantorDyadicGroup.dyadicEnumRep K (m' l)) : ℂ) =
        if m'' l = m' l then (2 : ℂ) ^ K else 0 := fun l ↦ by
    have hC := congrArg Complex.ofReal (CantorDyadicGroup.sum_range_two_pow_walsh_mul K
      (CantorDyadicGroup.dyadicEnumRep K (m'' l)) (CantorDyadicGroup.dyadicEnumRep K (m' l)))
    push_cast at hC
    have hiff : CantorDyadicGroup.dyadicEnumRep K (m' l) ∈
        CantorDyadicGroup.dyadicCoset K (CantorDyadicGroup.dyadicEnumRep K (m'' l)) ↔
        m'' l = m' l := by
      rw [← CantorDyadicGroup.dyadicEnumCoset_eq_dyadicCoset]
      refine ⟨fun hm' ↦ ?_, fun h ↦ h ▸ dyadicEnumRep_mem_dyadicEnumCoset K (m' l)⟩
      by_contra hne
      exact (CantorDyadicGroup.pairwise_disjoint_dyadicEnumCoset K hne).le_bot
        ⟨hm', dyadicEnumRep_mem_dyadicEnumCoset K (m' l)⟩
    by_cases heq : m'' l = m' l
    · simpa [heq, hiff.mpr heq] using hC
    · simpa [heq, mt hiff.mp heq] using hC
  simp_rw [hterm]
  by_cases hmeq : m'' = m'
  · subst hmeq; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  · obtain ⟨l₀, hl₀⟩ : ∃ l : Fin d, m'' l ≠ m' l := by
      by_contra h; push Not at h; exact hmeq (funext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmeq,
      Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hl₀)]

private noncomputable def quasimeasureWalshCoeff {d : ℕ} (τ : Quasimeasure d)
    (n : Fin d → ℕ) : ℂ :=
  quasimeasureStepIntegral τ (Finset.univ.sup n + 1) (walshVec n)

/-- `(2.10)` (`Eq:Canon-Iso`): the canonical `ℂ`-linear isomorphism between Walsh series and
quasimeasures on `DyadicVec d`. -/
noncomputable def generatedQuasimeasureEquiv (d : ℕ) : WalshSeries d ≃ₗ[ℂ] Quasimeasure d where
  toFun := generatedQuasimeasure
  map_add' := generatedQuasimeasure_add
  map_smul' := generatedQuasimeasure_smul
  invFun := quasimeasureWalshCoeff
  left_inv c := by
    ext n; exact quasimeasureStepIntegral_generatedQuasimeasure_walshVec c fun l ↦
      lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ l))
        (lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le)
  right_inv τ := by
    classical
    ext k m
    set K₀ := Finset.univ.sup k
    rw [Quasimeasure.toBox_eq_sum_subcubes (generatedQuasimeasure (quasimeasureWalshCoeff τ))
        (K := K₀) (fun l ↦ Finset.le_sup (Finset.mem_univ l)) m,
      Quasimeasure.toBox_eq_sum_subcubes τ (K := K₀) (fun l ↦ Finset.le_sup (Finset.mem_univ l)) m]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [generatedQuasimeasure_onCube]
    have hcoeff : ∀ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ K₀)),
        quasimeasureWalshCoeff τ n = quasimeasureStepIntegral τ K₀ (walshVec n) := fun n hn ↦ by
      have hn_K₀ : ∀ l, n l < 2 ^ K₀ := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l)
      have hn_sup : ∀ l, n l < 2 ^ (Finset.univ.sup n + 1) := fun l ↦
        lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ l))
          (lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le)
      dsimp only [quasimeasureWalshCoeff]
      rw [← quasimeasureStepIntegral_eq_of_le τ (le_max_right K₀ _)
          (fun m₁ _ hg ↦ walshVec_const_on_dyadicCube hn_sup m₁ hg),
        quasimeasureStepIntegral_eq_of_le τ (le_max_left K₀ _)
          (fun m₁ _ hg ↦ walshVec_const_on_dyadicCube hn_K₀ m₁ hg)]
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff n hn]]
    simp_rw [quasimeasureStepIntegral_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ m'' : Fin d → Fin (2 ^ K₀),
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ K₀)),
          walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K₀ (m'' l)) * τ.onCube K₀ m'' *
            walshVec n (fun l ↦ CantorDyadicGroup.dyadicEnumRep K₀ (m'.1 l)) =
        τ.onCube K₀ m'' * (if m'' = m'.1 then (2 : ℂ) ^ (K₀ * d) else 0) := fun m'' ↦ by
      rw [← sum_range_two_pow_walshVec_enumRep K₀ m'' m'.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hswap, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm (τ.onCube K₀ m'.1), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num),
      one_pow, one_mul]

@[simp] theorem generatedQuasimeasureEquiv_apply {d : ℕ} (c : WalshSeries d) :
    generatedQuasimeasureEquiv d c = generatedQuasimeasure c := by
  unfold generatedQuasimeasureEquiv; rfl

/-- Step-integral representation of rectangular difference sums via Dirichlet kernels (`Eq:U-02`
and `T_k`). -/
theorem quasimeasureStepIntegral_generatedQuasimeasure_dirichletKernelVec_diff {d : ℕ}
    (c : WalshSeries d) {N₁ N₂ : Fin d → ℕ} {K : ℕ}
    (hN : ∀ l : Fin d, N₁ l ≤ N₂ l ∧ N₂ l ≤ 2 ^ K) (g : DyadicVec d) :
    quasimeasureStepIntegral (generatedQuasimeasure c) K
        (fun x ↦ ∏ l : Fin d, (dirichletKernel (N₂ l) (x l + g l) -
          dirichletKernel (N₁ l) (x l + g l))) =
      ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.Ico (N₁ l) (N₂ l)), c n * walshVec n g := by
  have hprod_eq : ∀ x : DyadicVec d,
      (∏ l : Fin d, (dirichletKernel (N₂ l) (x l + g l) -
          dirichletKernel (N₁ l) (x l + g l))) =
        ∑ n ∈ Fintype.piFinset (fun l ↦ Finset.Ico (N₁ l) (N₂ l)),
          walshVec n g * walshVec n x := fun x ↦ by
    have hdiff : ∀ l : Fin d,
        dirichletKernel (N₂ l) (x l + g l) - dirichletKernel (N₁ l) (x l + g l) =
          ∑ j ∈ Finset.Ico (N₁ l) (N₂ l), (CantorDyadicGroup.walsh j (x l + g l) : ℂ) :=
      fun l ↦ by
        rw [dirichletKernel_eq_sum, dirichletKernel_eq_sum,
          ← Finset.sum_sdiff (Finset.range_mono (hN l).1), add_sub_cancel_right]
        congr 1; ext j; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
    simp_rw [hdiff]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [CantorDyadicGroup.walsh_add, Complex.ofReal_mul, Finset.prod_mul_distrib,
      ← walshVec_def, mul_comm]
  simp_rw [hprod_eq]
  rw [quasimeasureStepIntegral_finset_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : ∀ l, n l < 2 ^ K := fun l ↦
    (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hn l)).2.trans_le (hN l).2
  rw [quasimeasureStepIntegral_smul,
    quasimeasureStepIntegral_generatedQuasimeasure_walshVec c hn_lt, mul_comm]

end Papers.arxiv_2603_00747
