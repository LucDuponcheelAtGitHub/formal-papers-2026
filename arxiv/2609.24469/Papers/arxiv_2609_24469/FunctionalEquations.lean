module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.ActionInvariance
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Rat.NumDenDvd

/-!
# Functional Equations, Coset Summation, and Remainder Asymptotics

Formalizes Section 3.1 (`subsec:functional-equations`), equation `(eq:eq_property_3)` (extension
of Property `(3)` / `(3')` to `ℚ`), and Lemma 1 (`lem:lem_1`, with its aggregated-setting remark)
from Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`).

## Main declarations

- `cosetProdEquiv`: bijection `RightCoset hP × stabSubgroup hP ≃ PGL2Z`.
- `finite_cosetNormTransform_pos_rat`: Property `(3)` / `(3')` extended to all `q ∈ ℚ`.
- `Tsum`, `Rsum`, `cosetTsum`, `cosetRsum`: non-aggregated and aggregated sums `T(x)` and
  `R_λ(x)`.
- `summable_Tsum_rat`, `Tsum_add_one_of_summable`, `Tsum_neg_of_summable`,
  `Tsum_inv_sub_of_summable`, `Tsum_add_one_rat`, `Tsum_neg_rat`, `Tsum_inv_sub_rat`.
- `summable_cosetTsum_rat`, `cosetTsum_add_one_of_summable`, `cosetTsum_neg_of_summable`,
  `cosetTsum_inv_sub_of_summable`, `cosetTsum_add_one_rat`, `cosetTsum_neg_rat`,
  `cosetTsum_inv_sub_rat`.
- `continuous_Rsum`, `Rsum_zero_eq_Tsum_zero`, `tendsto_Rsum_div_pow_atTop`,
  `tendsto_Rsum_div_pow_atBot` (`lem:lem_1`), and aggregated counterparts.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex` (`eq:eq_property_3`,
`subsec:functional-equations`, `lem:lem_1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Topology

/-! ### Stabilizer-Coset Product Equivalence -/

private noncomputable def cosetRep {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) : PGL2Z :=
  Function.surjInv (toCoset_surjective hP) c

private lemma toCoset_cosetRep {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) : toCoset hP (cosetRep hP c) = c :=
  Function.surjInv_eq (toCoset_surjective hP) c

private lemma toCoset_stab_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (δ : stabSubgroup hP) (γ : PGL2Z) : toCoset hP ((δ : PGL2Z) * γ) = toCoset hP γ := by
  rw [toCoset_eq_iff]
  have heq : γ * ((δ : PGL2Z) * γ)⁻¹ = (δ : PGL2Z)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [heq]
  exact (stabSubgroup hP).inv_mem δ.2

private lemma mul_cosetRep_inv_mem {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ : PGL2Z) : γ * (cosetRep hP (toCoset hP γ))⁻¹ ∈ stabSubgroup hP :=
  (toCoset_eq_iff hP (cosetRep hP (toCoset hP γ)) γ).mp (toCoset_cosetRep hP (toCoset hP γ))

/-- Bijection `RightCoset hP × stabSubgroup hP ≃ PGL2Z` induced by coset representatives. -/
noncomputable def cosetProdEquiv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    RightCoset hP × stabSubgroup hP ≃ PGL2Z where
  toFun p := (p.2 : PGL2Z) * cosetRep hP p.1
  invFun γ := (toCoset hP γ, ⟨γ * (cosetRep hP (toCoset hP γ))⁻¹, mul_cosetRep_inv_mem hP γ⟩)
  left_inv p := by
    have hc : toCoset hP ((p.2 : PGL2Z) * cosetRep hP p.1) = p.1 := by
      rw [toCoset_stab_mul, toCoset_cosetRep]
    ext
    · exact hc
    · simp [hc]
  right_inv γ := by simp

private lemma cosetProdEquiv_apply {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (δ : stabSubgroup hP) :
    cosetProdEquiv hP (c, δ) = (δ : PGL2Z) * cosetRep hP c :=
  rfl

private lemma normTransform_cosetRep_mul {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (δ : stabSubgroup hP) (x : ℝ) :
    normTransform r P hP.asympLimit ((δ : PGL2Z) * cosetRep hP c) x =
      cosetNormTransform hP c x := by
  rw [normTransform_stab_mul hP δ.2, ← cosetNormTransform_toCoset hP, toCoset_cosetRep]

private noncomputable def cosetPosProdEquiv {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) :
    {c : RightCoset hP // 0 < cosetNormTransform hP c 0} × stabSubgroup hP ≃
      {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0} where
  toFun p :=
    ⟨(p.2 : PGL2Z) * cosetRep hP p.1.1, by
      rw [normTransform_cosetRep_mul]; exact p.1.2⟩
  invFun γ :=
    (⟨toCoset hP γ.1, by rw [cosetNormTransform_toCoset]; exact γ.2⟩,
      ⟨γ.1 * (cosetRep hP (toCoset hP γ.1))⁻¹, mul_cosetRep_inv_mem hP γ.1⟩)
  left_inv p := by
    have hc : toCoset hP ((p.2 : PGL2Z) * cosetRep hP p.1.1) = p.1.1 := by
      rw [toCoset_stab_mul, toCoset_cosetRep]
    ext <;> simp [hc]
  right_inv γ := by ext; simp

/-! ### Property (3) / (3') Extension to `ℚ` -/

private lemma cosetNormTransform_add_nat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) (n : ℕ) :
    cosetNormTransform hP c (x + (n : ℝ)) =
      cosetNormTransform hP (cosetMul hP c (genT ^ (n : ℤ))) x := by
  induction n generalizing x with
  | zero => simp [cosetMul_one]
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℝ) = (x + 1) + (k : ℝ) := by push_cast; ring
    have hz : genT ^ ((k + 1 : ℕ) : ℤ) = genT ^ (k : ℤ) * genT := by
      rw [Nat.cast_succ, zpow_add, zpow_one]
    rw [h1, ih (x + 1), hz, ← cosetMul_mul, cosetNormTransform_mul_genT]

private lemma cosetNormTransform_sub_nat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) (n : ℕ) :
    cosetNormTransform hP c (x + ((-(n : ℤ) : ℤ) : ℝ)) =
      cosetNormTransform hP (cosetMul hP c (genT ^ (-(n : ℤ)))) x := by
  induction n generalizing x with
  | zero => simp [cosetMul_one]
  | succ k ih =>
    have h1 : x + ((-(k + 1 : ℕ) : ℤ) : ℝ) = (x - 1) + ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have hz : genT ^ (-((k + 1 : ℕ) : ℤ)) = genT ^ (-(k : ℤ)) * genT⁻¹ := by
      have he : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by omega
      rw [he, zpow_add, zpow_neg_one]
    rw [h1, ih (x - 1), hz, ← cosetMul_mul, cosetNormTransform_mul_genT_inv]

private lemma cosetNormTransform_add_int {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) (n : ℤ) :
    cosetNormTransform hP c (x + (n : ℝ)) =
      cosetNormTransform hP (cosetMul hP c (genT ^ n)) x := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact cosetNormTransform_add_nat hP c x m
  · exact cosetNormTransform_sub_nat hP c x m

private lemma finite_cosetNormTransform_pos_add_int {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (x : ℝ)
    (hx : {c : RightCoset hP | 0 < cosetNormTransform hP c x}.Finite) (n : ℤ) :
    {c : RightCoset hP | 0 < cosetNormTransform hP c (x + (n : ℝ))}.Finite := by
  have hsub : {c : RightCoset hP | 0 < cosetNormTransform hP c (x + (n : ℝ))} =
      (fun c ↦ cosetMul hP c (genT ^ n)) ⁻¹'
        {c : RightCoset hP | 0 < cosetNormTransform hP c x} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, cosetNormTransform_add_int]
  rw [hsub]
  exact hx.preimage (cosetMul_bijective hP (genT ^ n)).1.injOn

private lemma finite_cosetNormTransform_pos_unit_rat {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (h3 : HasProp3 hP) :
    ∀ d : ℕ, ∀ q : ℚ, q.den = d → 0 ≤ q → q < 1 →
      {c : RightCoset hP | 0 < cosetNormTransform hP c (q : ℝ)}.Finite := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hden hq0 hq1
    by_cases hqz : q = 0
    · simpa [hqz] using (hasProp3_def hP).mp h3
    · have hqpos_q : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
      have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqpos_q
      have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos_q
      have hqnum_lt : q.num.toNat < d := by
        have hlt : q.num < (q.den : ℤ) := by
          have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := by exact_mod_cast Rat.num_div_den q
          have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast Rat.pos q
          have hdiv : (q.num : ℚ) / (q.den : ℚ) < 1 := by rwa [hqeq]
          exact_mod_cast (div_lt_one hden_pos).mp hdiv
        omega
      let q' : ℚ := Int.fract (1 / q)
      have hq'0 : 0 ≤ q' := Int.fract_nonneg _
      have hq'1 : q' < 1 := Int.fract_lt_one _
      have hq'den_lt : q'.den < d := by
        have hnum_ne : q.num.toNat ≠ 0 := by omega
        have hnum_cast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hqnum_pos.le
        have h1q : 1 / q = (q.den : ℚ) / (q.num : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den q, one_div, inv_div]
        have hq'eq :
            q' = ((q.den : ℤ) - ⌊1 / q⌋ * q.num : ℤ) / ((q.num.toNat : ℕ) : ℚ) := by
          change 1 / q - (⌊1 / q⌋ : ℚ) = _
          rw [h1q, hnum_cast]
          have hnz : (q.num : ℚ) ≠ 0 := by exact_mod_cast hqnum_pos.ne'
          field_simp [hnz]
          push_cast; ring
        have hdvd : q'.den ∣ q.num.toNat :=
          (Rat.den_dvd_iff_exists_eq_intCast_div hnum_ne).mpr ⟨_, hq'eq⟩
        exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum_ne) hdvd) hqnum_lt
      have hfin_q' : {c : RightCoset hP | 0 < cosetNormTransform hP c (q' : ℝ)}.Finite :=
        ih q'.den hq'den_lt q' rfl hq'0 hq'1
      have hinv_eq : (q' : ℝ) + (⌊1 / q⌋ : ℝ) = 1 / (q : ℝ) := by
        have hfract : (q' : ℝ) = (1 / q : ℚ) - (⌊1 / q⌋ : ℝ) := by
          change ((1 / q - (⌊1 / q⌋ : ℚ) : ℚ) : ℝ) = _
          push_cast; rfl
        push_cast [hfract]; ring
      have hfin_inv :
          {c : RightCoset hP | 0 < cosetNormTransform hP c (1 / (q : ℝ))}.Finite := by
        rw [← hinv_eq]
        exact finite_cosetNormTransform_pos_add_int hP q' hfin_q' ⌊1 / q⌋
      have hsub : {c : RightCoset hP | 0 < cosetNormTransform hP c (q : ℝ)} ⊆
          {c : RightCoset hP | 0 < cosetNormTransform hP c 0} ∪
            (fun c ↦ cosetMul hP c genU) ⁻¹'
              {c : RightCoset hP | 0 < cosetNormTransform hP c (1 / (q : ℝ))} := by
        intro c hc
        by_cases hc0 : 0 < cosetNormTransform hP c 0
        · exact Or.inl hc0
        · right
          have hneg : cosetNormTransform hP c 0 < 0 :=
            lt_of_le_of_ne (not_lt.mp hc0) (cosetNormTransform_zero_ne_zero hP c)
          change 0 < cosetNormTransform hP (cosetMul hP c genU) (1 / (q : ℝ))
          rw [cosetNormTransform_mul_genU_of_neg hP hneg (one_div_ne_zero hqpos.ne'),
            one_div_one_div]
          exact mul_pos (pow_pos (one_div_pos.mpr hqpos) _) hc
      have h3set : {c : RightCoset hP | 0 < cosetNormTransform hP c 0}.Finite :=
        (hasProp3_def hP).mp h3
      exact (h3set.union (hfin_inv.preimage (cosetMul_bijective hP genU).1.injOn)).subset hsub

/-- Extended Property `(3)` / `(3')` (`\eqref{eq:eq_property_3}`): for every `q ∈ ℚ`, only
finitely many cosets `c ∈ Γ_P \ Γ` satisfy `P_c(q) > 0`. -/
theorem finite_cosetNormTransform_pos_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (h3 : HasProp3 hP) (q : ℚ) :
    {c : RightCoset hP | 0 < cosetNormTransform hP c (q : ℝ)}.Finite := by
  let q0 : ℚ := Int.fract q
  have hfin0 := finite_cosetNormTransform_pos_unit_rat hP h3 q0.den q0 rfl
    (Int.fract_nonneg q) (Int.fract_lt_one q)
  have hq : (q : ℝ) = (q0 : ℝ) + (⌊q⌋ : ℝ) := by
    have : (q0 : ℝ) = ((q - (⌊q⌋ : ℚ) : ℚ) : ℝ) := rfl
    push_cast at this
    linarith
  rw [hq]
  exact finite_cosetNormTransform_pos_add_int hP q0 hfin0 ⌊q⌋

/-! ### Local Uniform Convergence Within a Coset -/

private lemma coset_summable_norm_of_prop2 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (h2 : HasProp2 hP lam) (γ : PGL2Z) (x : ℝ) :
    Summable (fun δ : stabSubgroup hP ↦
      lam ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|) := by
  obtain ⟨s, hs⟩ := (hasProp2_def hP lam).mp h2 γ
  exact ⟨s x, (hs.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ x)⟩

private lemma coset_summable_of_prop2 {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (h2 : HasProp2 hP lam)
    (γ : PGL2Z) (g : PGL2Z → ℝ → ℝ)
    (hg : ∀ δ : stabSubgroup hP, ∀ x,
      |g ((δ : PGL2Z) * γ) x| ≤ |pglAction r P hP.asympLimit γ x|) (x : ℝ) :
    Summable (fun δ : stabSubgroup hP ↦ lam ((δ : PGL2Z) * γ) x * g ((δ : PGL2Z) * γ) x) := by
  refine Summable.of_norm_bounded (coset_summable_norm_of_prop2 hP h2 γ x) ?_
  intro δ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam ((δ : PGL2Z) * γ) x)]
  exact mul_le_mul_of_nonneg_left (hg δ x) (hlam ((δ : PGL2Z) * γ) x)

private lemma coset_tendstoLocallyUniformly_of_prop2 {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x)
    (h2 : HasProp2 hP lam) (γ : PGL2Z) (g : PGL2Z → ℝ → ℝ)
    (hg : ∀ δ : stabSubgroup hP, ∀ x,
      |g ((δ : PGL2Z) * γ) x| ≤ |pglAction r P hP.asympLimit γ x|) :
    TendstoLocallyUniformly
      (fun (F : Finset (stabSubgroup hP)) x ↦
        ∑ δ ∈ F, lam ((δ : PGL2Z) * γ) x * g ((δ : PGL2Z) * γ) x)
      (fun x ↦ ∑' δ : stabSubgroup hP, lam ((δ : PGL2Z) * γ) x * g ((δ : PGL2Z) * γ) x)
      atTop := by
  obtain ⟨s, hs⟩ := (hasProp2_def hP lam).mp h2 γ
  have hsum_a : ∀ x, HasSum
      (fun δ : stabSubgroup hP ↦
        lam ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|) (s x) :=
    fun x ↦ (hs.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ x)
  rw [Metric.tendstoLocallyUniformly_iff] at hs ⊢
  intro ε hε x₀
  obtain ⟨U, hU, hF⟩ := hs ε hε x₀
  obtain ⟨F₀, hF0⟩ := eventually_atTop.mp hF
  refine ⟨U, hU, eventually_atTop.mpr ⟨F₀, fun F hF_le x hxU ↦ ?_⟩⟩
  let a : stabSubgroup hP → ℝ :=
    fun δ ↦ lam ((δ : PGL2Z) * γ) x * |pglAction r P hP.asympLimit γ x|
  let b : stabSubgroup hP → ℝ :=
    fun δ ↦ lam ((δ : PGL2Z) * γ) x * g ((δ : PGL2Z) * γ) x
  have hba : ∀ δ, ‖b δ‖ ≤ a δ := fun δ ↦ by
    dsimp [b, a]
    rw [abs_mul, abs_of_nonneg (hlam ((δ : PGL2Z) * γ) x)]
    exact mul_le_mul_of_nonneg_left (hg δ x) (hlam ((δ : PGL2Z) * γ) x)
  have hasum_a : Summable a := ⟨s x, hsum_a x⟩
  have hasum_b : Summable b := Summable.of_norm_bounded hasum_a hba
  have hcompl_a : Summable (fun δ : ↥(F : Set (stabSubgroup hP))ᶜ ↦ a δ.1) :=
    hasum_a.subtype _
  have hcompl_norm : Summable (fun δ : ↥(F : Set (stabSubgroup hP))ᶜ ↦ ‖b δ.1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun δ ↦ hba δ.1) hcompl_a
  have hdist_b : dist (∑' δ, b δ) (∑ δ ∈ F, b δ) =
      ‖∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, b δ.1‖ := by
    rw [dist_eq_norm, ← hasum_b.sum_add_tsum_compl (s := F), add_sub_cancel_left]
  have hle_a : ‖∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, b δ.1‖ ≤
      ∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, a δ.1 :=
    (norm_tsum_le_tsum_norm hcompl_norm).trans (hcompl_norm.tsum_le_tsum (fun δ ↦ hba δ.1) hcompl_a)
  have heq_a : ∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, a δ.1 = dist (s x) (∑ δ ∈ F, a δ) := by
    have hsum_eq : ∑' δ, a δ = s x := (hsum_a x).tsum_eq
    have hsplit := hasum_a.sum_add_tsum_compl (s := F)
    rw [hsum_eq] at hsplit
    have hnn : 0 ≤ ∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, a δ.1 :=
      tsum_nonneg (fun δ ↦ mul_nonneg (hlam _ _) (abs_nonneg _))
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hlt : dist (∑ δ ∈ F, a δ) (s x) < ε := by
    rw [dist_comm]
    exact hF0 F hF_le x hxU
  calc dist (∑' δ, b δ) (∑ δ ∈ F, b δ)
      = ‖∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, b δ.1‖ := hdist_b
    _ ≤ ∑' δ : ↥(F : Set (stabSubgroup hP))ᶜ, a δ.1 := hle_a
    _ = dist (s x) (∑ δ ∈ F, a δ) := heq_a
    _ = dist (∑ δ ∈ F, a δ) (s x) := dist_comm _ _
    _ < ε := hlt

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma coset_continuous_normTransform {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (c : RightCoset hP) :
    Continuous (fun x ↦ ∑' δ : stabSubgroup hP,
      lam ((δ : PGL2Z) * cosetRep hP c) x *
        normTransform r P hP.asympLimit ((δ : PGL2Z) * cosetRep hP c) x) := by
  have hg : ∀ δ : stabSubgroup hP, ∀ x,
      |normTransform r P hP.asympLimit ((δ : PGL2Z) * cosetRep hP c) x| ≤
        |pglAction r P hP.asympLimit (cosetRep hP c) x| := by
    intro δ x
    rw [normTransform_stab_mul hP δ.2, abs_normTransform]
  have hloc := coset_tendstoLocallyUniformly_of_prop2 hP hlam h2 (cosetRep hP c)
    (normTransform r P hP.asympLimit) hg
  refine hloc.continuous (Frequently.of_forall fun F ↦ ?_)
  refine continuous_finset_sum' F fun δ _ ↦ ?_
  exact (hasProp1_def hP lam).mp h1 ((δ : PGL2Z) * cosetRep hP c)

private lemma hasSum_prod_of_finite {α β : Type*} [Finite α] {f : α × β → ℝ}
    (hf : ∀ a : α, Summable (fun b : β ↦ f (a, b))) :
    Summable f ∧ ∑' p : α × β, f p = ∑' a : α, ∑' b : β, f (a, b) := by
  classical
  cases nonempty_fintype α
  let g : α → α × β → ℝ := fun a p ↦ if p.1 = a then f p else 0
  have hg_hasSum : ∀ a : α, HasSum (g a) (∑' b : β, f (a, b)) := by
    intro a
    have hinj : Function.Injective (fun b : β ↦ (a, b)) := fun b₁ b₂ h ↦ (Prod.mk.inj h).2
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      have hne : p.1 ≠ a := fun h ↦ hp p.2 (Prod.ext h.symm rfl)
      simp [g, hne]
    · have hcomp : (g a ∘ fun b : β ↦ (a, b)) = fun b ↦ f (a, b) := by
        funext b; simp [g]
      rw [hcomp]
      exact (hf a).hasSum
  have hsum : HasSum (fun p ↦ ∑ a : α, g a p) (∑ a : α, ∑' b : β, f (a, b)) :=
    hasSum_sum fun a _ ↦ hg_hasSum a
  have hfeq : (fun p ↦ ∑ a : α, g a p) = f := by
    funext p
    simp [g]
  rw [hfeq] at hsum
  refine ⟨⟨_, hsum⟩, ?_⟩
  rw [hsum.tsum_eq, tsum_fintype]

private lemma normTransform_inv_of_pos {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hpos : 0 < normTransform r P hP.asympLimit γ 0) {x : ℝ} (hx : x ≠ 0) :
    normTransform r P hP.asympLimit γ (1 / x) =
      -(1 / x) ^ (2 * r) * normTransform r P hP.asympLimit (γ * genU) x := by
  have hposU : 0 < normTransform r P hP.asympLimit (γ * genU) 0 :=
    (normTransform_mul_genU_zero_pos_iff hP γ).mpr hpos
  have h1 := normTransform_mul_genU_of_pos hP hposU (one_div_ne_zero hx)
  simpa [mul_assoc, genU_mul_self, one_div_one_div] using h1

private lemma normTransform_inv_of_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {γ : PGL2Z} (hneg : normTransform r P hP.asympLimit γ 0 < 0) {x : ℝ} (hx : x ≠ 0) :
    normTransform r P hP.asympLimit γ (1 / x) =
      (1 / x) ^ (2 * r) * normTransform r P hP.asympLimit (γ * genU) x := by
  have hnegU : normTransform r P hP.asympLimit (γ * genU) 0 < 0 := by
    have hne := normTransform_zero_ne_zero hP (γ * genU)
    have hnot : ¬ 0 < normTransform r P hP.asympLimit (γ * genU) 0 := by
      rw [normTransform_mul_genU_zero_pos_iff hP γ]
      exact not_lt.mpr hneg.le
    exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have h1 := normTransform_mul_genU_of_neg hP hnegU (one_div_ne_zero hx)
  simpa [mul_assoc, genU_mul_self, one_div_one_div] using h1

/-! ### Non-Aggregated Sums `T(x)` and `R_λ(x)` -/

/-- The non-aggregated series `T(x) = ∑_{γ ∈ Γ} λ(γ, x) (ε_γ P^γ)_+(x)`
(`\eqref{eq:eq_def_sum}`). -/
noncomputable def Tsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' γ : PGL2Z, lam γ x * max (normTransform r P hP.asympLimit γ x) 0

theorem Tsum_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) (x : ℝ) :
    Tsum hP lam x = ∑' γ : PGL2Z, lam γ x * max (normTransform r P hP.asympLimit γ x) 0 := by
  rfl

/-- The non-aggregated remainder sum
`R_λ(x) = ∑_{(ε_γ P^γ)_+(0) > 0} λ(γ, x) ε_γ P^γ(x)` (`\eqref{eq:eq_R_definition}`). -/
noncomputable def Rsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' γ : {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0},
    lam γ.1 x * normTransform r P hP.asympLimit γ.1 x

theorem Rsum_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : PGL2Z → ℝ → ℝ) (x : ℝ) :
    Rsum hP lam x =
      ∑' γ : {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0},
        lam γ.1 x * normTransform r P hP.asympLimit γ.1 x := by
  rfl

theorem Tsum_nonneg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (x : ℝ) :
    0 ≤ Tsum hP lam x :=
  tsum_nonneg fun γ ↦ mul_nonneg (hlam γ x) (le_max_right _ _)

theorem summable_Tsum_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (h2 : HasProp2 hP lam)
    (h3 : HasProp3 hP) (q : ℚ) :
    Summable (fun γ : PGL2Z ↦ lam γ q * max (normTransform r P hP.asympLimit γ q) 0) := by
  rw [← (cosetProdEquiv hP).summable_iff]
  refine (summable_prod_of_nonneg fun p ↦
    mul_nonneg (hlam _ _) (le_max_right _ _)).mpr ⟨?_, ?_⟩
  · intro c
    refine coset_summable_of_prop2 hP hlam h2 (cosetRep hP c)
      (fun γ x ↦ max (normTransform r P hP.asympLimit γ x) 0) (fun δ x ↦ ?_) q
    rw [normTransform_stab_mul hP δ.2, abs_of_nonneg (le_max_right _ _)]
    rw [← abs_normTransform r P hP.asympLimit (cosetRep hP c) x]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · have hfin := finite_cosetNormTransform_pos_rat hP h3 q
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun c hc ↦ ?_
    have hc_not : ¬ 0 < cosetNormTransform hP c (q : ℝ) := by
      simpa using hc
    have hmax : max (cosetNormTransform hP c (q : ℝ)) 0 = 0 := max_eq_right (not_lt.mp hc_not)
    simp only [cosetProdEquiv_apply, normTransform_cosetRep_mul, hmax, mul_zero, tsum_zero]

private lemma Tsum_mul_bij {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} {x y : ℝ} (σ : PGL2Z)
    (hterm : ∀ γ : PGL2Z,
      lam γ x * max (normTransform r P hP.asympLimit γ x) 0 =
        lam (γ * σ) y * max (normTransform r P hP.asympLimit (γ * σ) y) 0)
    (hs : Summable (fun γ : PGL2Z ↦ lam γ y * max (normTransform r P hP.asympLimit γ y) 0)) :
    Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0) ∧
      Tsum hP lam x = Tsum hP lam y := by
  have heq : (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0) =
      fun γ ↦ lam (γ * σ) y * max (normTransform r P hP.asympLimit (γ * σ) y) 0 :=
    funext hterm
  have hs' : Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0) := by
    rw [heq]
    exact (Equiv.mulRight σ).summable_iff.mpr hs
  refine ⟨hs', ?_⟩
  unfold Tsum
  rw [heq]
  exact (Equiv.mulRight σ).tsum_eq (fun γ ↦ lam γ y * max (normTransform r P hP.asympLimit γ y) 0)

theorem Tsum_add_one_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hcomp : IsCompatibleWeight lam) {x : ℝ}
    (hs : Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0)) :
    Summable (fun γ : PGL2Z ↦
        lam γ (x + 1) * max (normTransform r P hP.asympLimit γ (x + 1)) 0) ∧
      Tsum hP lam (x + 1) = Tsum hP lam x := by
  refine Tsum_mul_bij hP genT (fun γ ↦ ?_) hs
  rw [← hcomp.mul_genT γ x, normTransform_mul_genT]

theorem Tsum_neg_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hcomp : IsCompatibleWeight lam) {x : ℝ}
    (hs : Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0)) :
    Summable (fun γ : PGL2Z ↦
        lam γ (-x) * max (normTransform r P hP.asympLimit γ (-x)) 0) ∧
      Tsum hP lam (-x) = Tsum hP lam x := by
  refine Tsum_mul_bij hP genV (fun γ ↦ ?_) hs
  rw [← hcomp.mul_genV γ x, normTransform_mul_genV]

theorem summable_Rsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (h2 : HasProp2 hP lam)
    (h3 : HasProp3 hP) (x : ℝ) :
    Summable (fun γ : {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0} ↦
      lam γ.1 x * normTransform r P hP.asympLimit γ.1 x) := by
  rw [← (cosetPosProdEquiv hP).summable_iff]
  have : Finite {c : RightCoset hP // 0 < cosetNormTransform hP c 0} :=
    ((hasProp3_def hP).mp h3).to_subtype
  refine (hasSum_prod_of_finite fun c ↦ ?_).1
  refine coset_summable_of_prop2 hP hlam h2 (cosetRep hP c.1)
    (normTransform r P hP.asympLimit) (fun δ t ↦ ?_) x
  rw [normTransform_stab_mul hP δ.2, abs_normTransform]

private lemma max_neg_eq_neg_add_max (y : ℝ) : max (-y) 0 = -y + max y 0 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy, add_zero]
  · rw [max_eq_right (neg_nonpos.mpr hy), max_eq_left hy, neg_add_cancel]

private noncomputable def posZeroEquiv {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) :
    {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0} ≃
      {γ : PGL2Z // 0 < normTransform r P hP.asympLimit γ 0} where
  toFun γ := ⟨γ.1 * genU, (normTransform_mul_genU_zero_pos_iff hP γ.1).mpr γ.2⟩
  invFun γ := ⟨γ.1 * genU, (normTransform_mul_genU_zero_pos_iff hP γ.1).mpr γ.2⟩
  left_inv γ := by ext; simp [mul_assoc, genU_mul_self]
  right_inv γ := by ext; simp [mul_assoc, genU_mul_self]

theorem Tsum_inv_sub_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) {x : ℝ} (hx : x ≠ 0)
    (hs : Summable (fun γ : PGL2Z ↦ lam γ x * max (normTransform r P hP.asympLimit γ x) 0)) :
    Summable (fun γ : PGL2Z ↦
        lam γ (1 / x) * max (normTransform r P hP.asympLimit γ (1 / x)) 0) ∧
      x ^ (2 * r) * Tsum hP lam (1 / x) - Tsum hP lam x = -Rsum hP lam x := by
  let S : Set PGL2Z := {γ : PGL2Z | 0 < normTransform r P hP.asympLimit γ 0}
  let f : ℝ → PGL2Z → ℝ := fun t γ ↦ lam γ t * max (normTransform r P hP.asympLimit γ t) 0
  have hxinv_sq : 0 ≤ (1 / x) ^ (2 * r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
  have hm (u : ℝ) : max ((1 / x) ^ (2 * r) * u) 0 = (1 / x) ^ (2 * r) * max u 0 := by
    simpa [mul_zero] using (mul_max_of_nonneg u 0 hxinv_sq).symm
  have hs0 : Summable (fun γ : S ↦ f x γ.1) := hs.subtype (· ∈ S)
  have hs1 : Summable (fun γ : ↥Sᶜ ↦ f x γ.1) := hs.subtype (· ∈ Sᶜ)
  have hr : Summable (fun γ : S ↦ lam γ.1 x * normTransform r P hP.asympLimit γ.1 x) :=
    summable_Rsum hP hlam h2 h3 x
  let e0 : S ≃ S :=
    { toFun := fun γ ↦ ⟨γ.1 * genU, (normTransform_mul_genU_zero_pos_iff hP γ.1).mpr γ.2⟩
      invFun := fun γ ↦ ⟨γ.1 * genU, (normTransform_mul_genU_zero_pos_iff hP γ.1).mpr γ.2⟩
      left_inv := fun γ ↦ by ext; simp [mul_assoc, genU_mul_self]
      right_inv := fun γ ↦ by ext; simp [mul_assoc, genU_mul_self] }
  let e1 : ↥Sᶜ ≃ ↥Sᶜ :=
    { toFun := fun γ ↦ ⟨γ.1 * genU,
        fun h ↦ γ.2 ((normTransform_mul_genU_zero_pos_iff hP γ.1).mp h)⟩
      invFun := fun γ ↦ ⟨γ.1 * genU,
        fun h ↦ γ.2 ((normTransform_mul_genU_zero_pos_iff hP γ.1).mp h)⟩
      left_inv := fun γ ↦ by ext; simp [mul_assoc, genU_mul_self]
      right_inv := fun γ ↦ by ext; simp [mul_assoc, genU_mul_self] }
  have h1_term : (fun γ : ↥Sᶜ ↦ f (1 / x) γ.1) =
      fun γ : ↥Sᶜ ↦ (1 / x) ^ (2 * r) * f x (e1 γ).1 := by
    funext γ
    have hneg : normTransform r P hP.asympLimit γ.1 0 < 0 :=
      lt_of_le_of_ne (not_lt.mp γ.2) (normTransform_zero_ne_zero hP γ.1)
    dsimp [f, e1]
    rw [← hcomp.mul_genU γ.1 hx, normTransform_inv_of_neg hP hneg hx, hm]
    ring
  have h1_inv : Summable (fun γ : ↥Sᶜ ↦ f (1 / x) γ.1) := by
    rw [h1_term]
    exact (e1.summable_iff.mpr hs1).mul_left ((1 / x) ^ (2 * r))
  have h1_eq : x ^ (2 * r) * (∑' γ : ↥Sᶜ, f (1 / x) γ.1) = ∑' γ : ↥Sᶜ, f x γ.1 := by
    rw [h1_term, tsum_mul_left, ← mul_assoc, ← mul_pow, mul_one_div_cancel hx, one_pow, one_mul]
    exact e1.tsum_eq (fun γ ↦ f x γ.1)
  have h0_term : (fun γ : S ↦ f (1 / x) γ.1) = fun γ : S ↦ (1 / x) ^ (2 * r) *
      (-(lam (e0 γ).1 x * normTransform r P hP.asympLimit (e0 γ).1 x) + f x (e0 γ).1) := by
    funext γ
    dsimp [f, e0]
    rw [← hcomp.mul_genU γ.1 hx, normTransform_inv_of_pos hP γ.2 hx, neg_mul, ← mul_neg,
      hm, max_neg_eq_neg_add_max]
    ring
  have h0_sub : Summable (fun γ : S ↦
      -(lam γ.1 x * normTransform r P hP.asympLimit γ.1 x) + f x γ.1) :=
    hr.neg.add hs0
  have h0_inv : Summable (fun γ : S ↦ f (1 / x) γ.1) := by
    rw [h0_term]
    exact (e0.summable_iff.mpr h0_sub).mul_left ((1 / x) ^ (2 * r))
  have h0_eq : x ^ (2 * r) * (∑' γ : S, f (1 / x) γ.1) = -Rsum hP lam x + ∑' γ : S, f x γ.1 := by
    rw [h0_term, tsum_mul_left, ← mul_assoc, ← mul_pow, mul_one_div_cancel hx, one_pow, one_mul]
    rw [e0.tsum_eq (fun γ ↦ -(lam γ.1 x * normTransform r P hP.asympLimit γ.1 x) + f x γ.1)]
    rw [hr.neg.tsum_add hs0, tsum_neg]
    rfl
  have hsum_inv : Summable (f (1 / x)) :=
    (summable_subtype_and_compl (s := S)).mp ⟨h0_inv, h1_inv⟩
  refine ⟨hsum_inv, ?_⟩
  have hsplit_inv := hsum_inv.tsum_subtype_add_tsum_subtype_compl S
  have hsplit_x := hs.tsum_subtype_add_tsum_subtype_compl S
  change x ^ (2 * r) * (∑' γ, f (1 / x) γ) - (∑' γ, f x γ) = -Rsum hP lam x
  rw [← hsplit_inv, ← hsplit_x, mul_add, h0_eq, h1_eq]
  ring

theorem Tsum_add_one_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) (q : ℚ) :
    Tsum hP lam ((q : ℝ) + 1) = Tsum hP lam (q : ℝ) :=
  (Tsum_add_one_of_summable hP hcomp (summable_Tsum_rat hP hlam h2 h3 q)).2

theorem Tsum_neg_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) (q : ℚ) :
    Tsum hP lam (-(q : ℝ)) = Tsum hP lam (q : ℝ) :=
  (Tsum_neg_of_summable hP hcomp (summable_Tsum_rat hP hlam h2 h3 q)).2

theorem Tsum_inv_sub_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) {q : ℚ} (hq : q ≠ 0) :
    (q : ℝ) ^ (2 * r) * Tsum hP lam (1 / (q : ℝ)) - Tsum hP lam (q : ℝ) = -Rsum hP lam (q : ℝ) :=
  (Tsum_inv_sub_of_summable hP hlam hcomp h2 h3 (by exact_mod_cast hq)
    (summable_Tsum_rat hP hlam h2 h3 q)).2

/-! ### Lemma 1 (`lem:lem_1`): Continuity and Asymptotic of `R_λ(x)` -/

theorem continuous_Rsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (h1 : HasProp1 hP lam)
    (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    Continuous (Rsum hP lam) := by
  have : Finite {c : RightCoset hP // 0 < cosetNormTransform hP c 0} :=
    ((hasProp3_def hP).mp h3).to_subtype
  cases nonempty_fintype {c : RightCoset hP // 0 < cosetNormTransform hP c 0}
  have hfun : Rsum hP lam = fun x ↦ ∑' c : {c : RightCoset hP // 0 < cosetNormTransform hP c 0},
      ∑' δ : stabSubgroup hP, lam ((δ : PGL2Z) * cosetRep hP c.1) x *
        normTransform r P hP.asympLimit ((δ : PGL2Z) * cosetRep hP c.1) x := by
    funext x
    unfold Rsum
    rw [← (cosetPosProdEquiv hP).tsum_eq]
    refine (hasSum_prod_of_finite fun c ↦ ?_).2
    refine coset_summable_of_prop2 hP hlam h2 (cosetRep hP c.1)
      (normTransform r P hP.asympLimit) (fun δ t ↦ ?_) x
    rw [normTransform_stab_mul hP δ.2, abs_normTransform]
  rw [hfun]
  simp_rw [tsum_fintype]
  exact continuous_finset_sum' Finset.univ fun c _ ↦
    coset_continuous_normTransform hP hlam h1 h2 c.1

theorem Rsum_zero_eq_Tsum_zero {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (h2 : HasProp2 hP lam)
    (h3 : HasProp3 hP) :
    Rsum hP lam 0 = Tsum hP lam 0 := by
  let S : Set PGL2Z := {γ : PGL2Z | 0 < normTransform r P hP.asympLimit γ 0}
  have hs : Summable (fun γ : PGL2Z ↦ lam γ 0 * max (normTransform r P hP.asympLimit γ 0) 0) := by
    simpa using summable_Tsum_rat hP hlam h2 h3 0
  have hsplit := hs.tsum_subtype_add_tsum_subtype_compl S
  have h0 : (∑' γ : S, lam γ.1 0 * max (normTransform r P hP.asympLimit γ.1 0) 0) =
      Rsum hP lam 0 := by
    refine tsum_congr fun γ ↦ ?_
    rw [max_eq_left γ.2.le]
  have h1 : (∑' γ : ↥Sᶜ, lam γ.1 0 * max (normTransform r P hP.asympLimit γ.1 0) 0) = 0 := by
    have hzero : ∀ γ : ↥Sᶜ, lam γ.1 0 * max (normTransform r P hP.asympLimit γ.1 0) 0 = 0 := by
      intro γ
      have hle : normTransform r P hP.asympLimit γ.1 0 ≤ 0 := not_lt.mp γ.2
      rw [max_eq_right hle, mul_zero]
    rw [tsum_congr hzero, tsum_zero]
  rw [h0, h1, add_zero] at hsplit
  rw [Tsum_def]
  exact hsplit

theorem Rsum_div_pow_eq_neg_Rsum_inv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hcomp : IsCompatibleWeight lam) {y : ℝ} (hy : y ≠ 0) :
    Rsum hP lam y / y ^ (2 * r) = -Rsum hP lam (1 / y) := by
  unfold Rsum
  rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_neg, ← (posZeroEquiv hP).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  dsimp [posZeroEquiv]
  have hnt := normTransform_mul_genU_of_pos hP γ.2 hy
  have hlam : lam (γ.1 * genU) y = lam γ.1 (1 / y) := hcomp.mul_genU γ.1 hy
  rw [hnt, hlam]
  have hypow : y ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) hy
  field_simp [hypow]

/-- Lemma 1 (`lem:lem_1`): `R_λ(x) / x^{2r} → -T(0)` as `x → +∞`. -/
theorem tendsto_Rsum_div_pow_atTop {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    Tendsto (fun y ↦ Rsum hP lam y / y ^ (2 * r)) atTop (𝓝 (-Tsum hP lam 0)) := by
  have hev : (fun y ↦ Rsum hP lam y / y ^ (2 * r)) =ᶠ[atTop] fun y ↦ -Rsum hP lam (1 / y) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with y hy
    exact Rsum_div_pow_eq_neg_Rsum_inv hP hcomp hy
  refine Tendsto.congr' hev.symm ?_
  rw [← Rsum_zero_eq_Tsum_zero hP hlam h2 h3]
  have hcont : Continuous (fun z ↦ -Rsum hP lam z) := (continuous_Rsum hP hlam h1 h2 h3).neg
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  exact hcont.continuousAt.tendsto.comp hinv

/-- Lemma 1 (`lem:lem_1`): `R_λ(x) / x^{2r} → -T(0)` as `x → -∞`. -/
theorem tendsto_Rsum_div_pow_atBot {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : PGL2Z → ℝ → ℝ} (hlam : ∀ γ x, 0 ≤ lam γ x) (hcomp : IsCompatibleWeight lam)
    (h1 : HasProp1 hP lam) (h2 : HasProp2 hP lam) (h3 : HasProp3 hP) :
    Tendsto (fun y ↦ Rsum hP lam y / y ^ (2 * r)) atBot (𝓝 (-Tsum hP lam 0)) := by
  have hev : (fun y ↦ Rsum hP lam y / y ^ (2 * r)) =ᶠ[atBot] fun y ↦ -Rsum hP lam (1 / y) := by
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with y hy
    exact Rsum_div_pow_eq_neg_Rsum_inv hP hcomp hy
  refine Tendsto.congr' hev.symm ?_
  rw [← Rsum_zero_eq_Tsum_zero hP hlam h2 h3]
  have hcont : Continuous (fun z ↦ -Rsum hP lam z) := (continuous_Rsum hP hlam h1 h2 h3).neg
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atBot (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atBot_zero
  exact hcont.continuousAt.tendsto.comp hinv

/-! ### Aggregated Sums `T(x)` and `R_λ(x)` -/

/-- The aggregated series `T(x) = ∑_{c ∈ Γ_P \ Γ} λ(c, x) (P_c)_+(x)`
(`\eqref{eq:eq_aggr_def_sum}`). -/
noncomputable def cosetTsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' c : RightCoset hP, lam c x * max (cosetNormTransform hP c x) 0

theorem cosetTsum_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) (x : ℝ) :
    cosetTsum hP lam x = ∑' c : RightCoset hP, lam c x * max (cosetNormTransform hP c x) 0 := by
  rfl

/-- The aggregated remainder sum
`R_λ(x) = ∑_{P_c(0) > 0} λ(c, x) P_c(x)` (`thm:main_coset_thm`). -/
noncomputable def cosetRsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' c : {c : RightCoset hP // 0 < cosetNormTransform hP c 0},
    lam c.1 x * cosetNormTransform hP c.1 x

theorem cosetRsum_def {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (lam : RightCoset hP → ℝ → ℝ) (x : ℝ) :
    cosetRsum hP lam x =
      ∑' c : {c : RightCoset hP // 0 < cosetNormTransform hP c 0},
        lam c.1 x * cosetNormTransform hP c.1 x := by
  rfl

theorem cosetTsum_nonneg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hlam : ∀ c x, 0 ≤ lam c x) (x : ℝ) :
    0 ≤ cosetTsum hP lam x :=
  tsum_nonneg fun c ↦ mul_nonneg (hlam c x) (le_max_right _ _)

theorem summable_cosetTsum_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (h3 : HasCosetProp3 hP) (lam : RightCoset hP → ℝ → ℝ) (q : ℚ) :
    Summable (fun c : RightCoset hP ↦ lam c q * max (cosetNormTransform hP c q) 0) := by
  have hfin := finite_cosetNormTransform_pos_rat hP h3 q
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun c hc ↦ ?_
  have hc_not : ¬ 0 < cosetNormTransform hP c (q : ℝ) := by simpa using hc
  rw [max_eq_right (not_lt.mp hc_not), mul_zero]

private lemma cosetTsum_mul_bij {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} {x y : ℝ} (σ : PGL2Z)
    (hterm : ∀ c : RightCoset hP,
      lam c x * max (cosetNormTransform hP c x) 0 =
        lam (cosetMul hP c σ) y * max (cosetNormTransform hP (cosetMul hP c σ) y) 0)
    (hs : Summable (fun c : RightCoset hP ↦ lam c y * max (cosetNormTransform hP c y) 0)) :
    Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0) ∧
      cosetTsum hP lam x = cosetTsum hP lam y := by
  have heq : (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0) =
      fun c ↦ lam (cosetMul hP c σ) y * max (cosetNormTransform hP (cosetMul hP c σ) y) 0 :=
    funext hterm
  let e : RightCoset hP ≃ RightCoset hP := Equiv.ofBijective _ (cosetMul_bijective hP σ)
  have hs' : Summable (fun c : RightCoset hP ↦
      lam c x * max (cosetNormTransform hP c x) 0) := by
    rw [heq]
    exact e.summable_iff.mpr hs
  refine ⟨hs', ?_⟩
  unfold cosetTsum
  rw [heq]
  exact e.tsum_eq (fun c ↦ lam c y * max (cosetNormTransform hP c y) 0)

theorem cosetTsum_add_one_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam) {x : ℝ}
    (hs : Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0)) :
    Summable (fun c : RightCoset hP ↦
        lam c (x + 1) * max (cosetNormTransform hP c (x + 1)) 0) ∧
      cosetTsum hP lam (x + 1) = cosetTsum hP lam x := by
  refine cosetTsum_mul_bij hP genT (fun c ↦ ?_) hs
  rw [← hcomp.mul_genT c x, cosetNormTransform_mul_genT]

theorem cosetTsum_neg_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam) {x : ℝ}
    (hs : Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0)) :
    Summable (fun c : RightCoset hP ↦
        lam c (-x) * max (cosetNormTransform hP c (-x)) 0) ∧
      cosetTsum hP lam (-x) = cosetTsum hP lam x := by
  refine cosetTsum_mul_bij hP genV (fun c ↦ ?_) hs
  rw [← hcomp.mul_genV c x, cosetNormTransform_mul_genV]

private noncomputable def cosetPosZeroEquiv {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) :
    {c : RightCoset hP // 0 < cosetNormTransform hP c 0} ≃
      {c : RightCoset hP // 0 < cosetNormTransform hP c 0} where
  toFun c := ⟨cosetMul hP c.1 genU, (cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mpr c.2⟩
  invFun c := ⟨cosetMul hP c.1 genU, (cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mpr c.2⟩
  left_inv c := by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]
  right_inv c := by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]

private noncomputable def cosetNegZeroEquiv {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) :
    {c : RightCoset hP // ¬ 0 < cosetNormTransform hP c 0} ≃
      {c : RightCoset hP // ¬ 0 < cosetNormTransform hP c 0} where
  toFun c :=
    ⟨cosetMul hP c.1 genU, fun h ↦ c.2 ((cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mp h)⟩
  invFun c :=
    ⟨cosetMul hP c.1 genU, fun h ↦ c.2 ((cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mp h)⟩
  left_inv c := by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]
  right_inv c := by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]

private lemma cosetNormTransform_inv_of_pos {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {c : RightCoset hP}
    (hpos : 0 < cosetNormTransform hP c 0) {x : ℝ} (hx : x ≠ 0) :
    cosetNormTransform hP c (1 / x) =
      -(1 / x) ^ (2 * r) * cosetNormTransform hP (cosetMul hP c genU) x := by
  have hposU : 0 < cosetNormTransform hP (cosetMul hP c genU) 0 :=
    (cosetNormTransform_mul_genU_zero_pos_iff hP c).mpr hpos
  have h1 := cosetNormTransform_mul_genU_of_pos hP hposU (one_div_ne_zero hx)
  simpa [cosetMul_mul, genU_mul_self, cosetMul_one, one_div_one_div] using h1

private lemma cosetNormTransform_inv_of_neg {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {c : RightCoset hP}
    (hneg : cosetNormTransform hP c 0 < 0) {x : ℝ} (hx : x ≠ 0) :
    cosetNormTransform hP c (1 / x) =
      (1 / x) ^ (2 * r) * cosetNormTransform hP (cosetMul hP c genU) x := by
  have hnegU : cosetNormTransform hP (cosetMul hP c genU) 0 < 0 := by
    have hne := cosetNormTransform_zero_ne_zero hP (cosetMul hP c genU)
    have hnot : ¬ 0 < cosetNormTransform hP (cosetMul hP c genU) 0 := by
      rw [cosetNormTransform_mul_genU_zero_pos_iff hP c]
      exact not_lt.mpr hneg.le
    exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have h1 := cosetNormTransform_mul_genU_of_neg hP hnegU (one_div_ne_zero hx)
  simpa [cosetMul_mul, genU_mul_self, cosetMul_one, one_div_one_div] using h1

theorem cosetTsum_inv_sub_of_summable {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h3 : HasCosetProp3 hP) {x : ℝ} (hx : x ≠ 0)
    (hs : Summable (fun c : RightCoset hP ↦ lam c x * max (cosetNormTransform hP c x) 0)) :
    Summable (fun c : RightCoset hP ↦
        lam c (1 / x) * max (cosetNormTransform hP c (1 / x)) 0) ∧
      x ^ (2 * r) * cosetTsum hP lam (1 / x) - cosetTsum hP lam x = -cosetRsum hP lam x := by
  let S : Set (RightCoset hP) := {c : RightCoset hP | 0 < cosetNormTransform hP c 0}
  let f : ℝ → RightCoset hP → ℝ := fun t c ↦ lam c t * max (cosetNormTransform hP c t) 0
  have hxinv_sq : 0 ≤ (1 / x) ^ (2 * r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
  have hm (u : ℝ) : max ((1 / x) ^ (2 * r) * u) 0 = (1 / x) ^ (2 * r) * max u 0 := by
    simpa [mul_zero] using (mul_max_of_nonneg u 0 hxinv_sq).symm
  have hs0 : Summable (fun c : S ↦ f x c.1) := hs.subtype (· ∈ S)
  have hs1 : Summable (fun c : ↥Sᶜ ↦ f x c.1) := hs.subtype (· ∈ Sᶜ)
  have : Finite S := ((hasProp3_def hP).mp h3).to_subtype
  have hr : Summable (fun c : S ↦ lam c.1 x * cosetNormTransform hP c.1 x) :=
    Summable.of_finite
  let e0 : S ≃ S :=
    { toFun := fun c ↦ ⟨cosetMul hP c.1 genU,
        (cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mpr c.2⟩
      invFun := fun c ↦ ⟨cosetMul hP c.1 genU,
        (cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mpr c.2⟩
      left_inv := fun c ↦ by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]
      right_inv := fun c ↦ by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one] }
  let e1 : ↥Sᶜ ≃ ↥Sᶜ :=
    { toFun := fun c ↦ ⟨cosetMul hP c.1 genU,
        fun h ↦ c.2 ((cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mp h)⟩
      invFun := fun c ↦ ⟨cosetMul hP c.1 genU,
        fun h ↦ c.2 ((cosetNormTransform_mul_genU_zero_pos_iff hP c.1).mp h)⟩
      left_inv := fun c ↦ by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one]
      right_inv := fun c ↦ by ext; simp [cosetMul_mul, genU_mul_self, cosetMul_one] }
  have h1_term : (fun c : ↥Sᶜ ↦ f (1 / x) c.1) =
      fun c : ↥Sᶜ ↦ (1 / x) ^ (2 * r) * f x (e1 c).1 := by
    funext c
    have hneg : cosetNormTransform hP c.1 0 < 0 :=
      lt_of_le_of_ne (not_lt.mp c.2) (cosetNormTransform_zero_ne_zero hP c.1)
    dsimp [f, e1]
    rw [← hcomp.mul_genU c.1 hx, cosetNormTransform_inv_of_neg hP hneg hx, hm]
    ring
  have h1_inv : Summable (fun c : ↥Sᶜ ↦ f (1 / x) c.1) := by
    rw [h1_term]
    exact (e1.summable_iff.mpr hs1).mul_left ((1 / x) ^ (2 * r))
  have h1_eq : x ^ (2 * r) * (∑' c : ↥Sᶜ, f (1 / x) c.1) = ∑' c : ↥Sᶜ, f x c.1 := by
    rw [h1_term, tsum_mul_left, ← mul_assoc, ← mul_pow, mul_one_div_cancel hx, one_pow, one_mul]
    exact e1.tsum_eq (fun c ↦ f x c.1)
  have h0_term : (fun c : S ↦ f (1 / x) c.1) = fun c : S ↦ (1 / x) ^ (2 * r) *
      (-(lam (e0 c).1 x * cosetNormTransform hP (e0 c).1 x) + f x (e0 c).1) := by
    funext c
    dsimp [f, e0]
    rw [← hcomp.mul_genU c.1 hx, cosetNormTransform_inv_of_pos hP c.2 hx, neg_mul, ← mul_neg,
      hm, max_neg_eq_neg_add_max]
    ring
  have h0_sub : Summable (fun c : S ↦
      -(lam c.1 x * cosetNormTransform hP c.1 x) + f x c.1) :=
    hr.neg.add hs0
  have h0_inv : Summable (fun c : S ↦ f (1 / x) c.1) := by
    rw [h0_term]
    exact (e0.summable_iff.mpr h0_sub).mul_left ((1 / x) ^ (2 * r))
  have h0_eq : x ^ (2 * r) * (∑' c : S, f (1 / x) c.1) =
      -cosetRsum hP lam x + ∑' c : S, f x c.1 := by
    rw [h0_term, tsum_mul_left, ← mul_assoc, ← mul_pow, mul_one_div_cancel hx, one_pow, one_mul]
    rw [e0.tsum_eq (fun c ↦ -(lam c.1 x * cosetNormTransform hP c.1 x) + f x c.1)]
    rw [hr.neg.tsum_add hs0, tsum_neg]
    rfl
  have hsum_inv : Summable (f (1 / x)) :=
    (summable_subtype_and_compl (s := S)).mp ⟨h0_inv, h1_inv⟩
  refine ⟨hsum_inv, ?_⟩
  have hsplit_inv := hsum_inv.tsum_subtype_add_tsum_subtype_compl S
  have hsplit_x := hs.tsum_subtype_add_tsum_subtype_compl S
  change x ^ (2 * r) * (∑' c, f (1 / x) c) - (∑' c, f x c) = -cosetRsum hP lam x
  rw [← hsplit_inv, ← hsplit_x, mul_add, h0_eq, h1_eq]
  ring

theorem cosetTsum_add_one_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h3 : HasCosetProp3 hP) (q : ℚ) :
    cosetTsum hP lam ((q : ℝ) + 1) = cosetTsum hP lam (q : ℝ) :=
  (cosetTsum_add_one_of_summable hP hcomp (summable_cosetTsum_rat hP h3 lam q)).2

theorem cosetTsum_neg_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h3 : HasCosetProp3 hP) (q : ℚ) :
    cosetTsum hP lam (-(q : ℝ)) = cosetTsum hP lam (q : ℝ) :=
  (cosetTsum_neg_of_summable hP hcomp (summable_cosetTsum_rat hP h3 lam q)).2

theorem cosetTsum_inv_sub_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h3 : HasCosetProp3 hP) {q : ℚ} (hq : q ≠ 0) :
    (q : ℝ) ^ (2 * r) * cosetTsum hP lam (1 / (q : ℝ)) - cosetTsum hP lam (q : ℝ) =
      -cosetRsum hP lam (q : ℝ) :=
  (cosetTsum_inv_sub_of_summable hP hcomp h3 (by exact_mod_cast hq)
    (summable_cosetTsum_rat hP h3 lam q)).2

theorem continuous_cosetRsum {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    Continuous (cosetRsum hP lam) := by
  have : Finite {c : RightCoset hP // 0 < cosetNormTransform hP c 0} :=
    ((hasProp3_def hP).mp h3).to_subtype
  cases nonempty_fintype {c : RightCoset hP // 0 < cosetNormTransform hP c 0}
  unfold cosetRsum
  simp_rw [tsum_fintype]
  exact continuous_finset_sum' Finset.univ fun c _ ↦ (hasCosetProp1_def hP lam).mp h1 c.1

theorem cosetRsum_zero_eq_cosetTsum_zero {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (h3 : HasCosetProp3 hP) (lam : RightCoset hP → ℝ → ℝ) :
    cosetRsum hP lam 0 = cosetTsum hP lam 0 := by
  let S : Set (RightCoset hP) := {c : RightCoset hP | 0 < cosetNormTransform hP c 0}
  have hs : Summable (fun c : RightCoset hP ↦ lam c 0 * max (cosetNormTransform hP c 0) 0) := by
    simpa using summable_cosetTsum_rat hP h3 lam 0
  have hsplit := hs.tsum_subtype_add_tsum_subtype_compl S
  have h0 : (∑' c : S, lam c.1 0 * max (cosetNormTransform hP c.1 0) 0) =
      cosetRsum hP lam 0 := by
    refine tsum_congr fun c ↦ ?_
    rw [max_eq_left c.2.le]
  have h1 : (∑' c : ↥Sᶜ, lam c.1 0 * max (cosetNormTransform hP c.1 0) 0) = 0 := by
    have hzero : ∀ c : ↥Sᶜ, lam c.1 0 * max (cosetNormTransform hP c.1 0) 0 = 0 := by
      intro c
      have hle : cosetNormTransform hP c.1 0 ≤ 0 := not_lt.mp c.2
      rw [max_eq_right hle, mul_zero]
    rw [tsum_congr hzero, tsum_zero]
  rw [h0, h1, add_zero] at hsplit
  rw [cosetTsum_def]
  exact hsplit

theorem cosetRsum_div_pow_eq_neg_cosetRsum_inv {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) {lam : RightCoset hP → ℝ → ℝ}
    (hcomp : IsCompatibleCosetWeight hP lam) {y : ℝ} (hy : y ≠ 0) :
    cosetRsum hP lam y / y ^ (2 * r) = -cosetRsum hP lam (1 / y) := by
  unfold cosetRsum
  rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_neg, ← (cosetPosZeroEquiv hP).tsum_eq]
  refine tsum_congr fun c ↦ ?_
  dsimp [cosetPosZeroEquiv]
  have hnt := cosetNormTransform_mul_genU_of_pos hP c.2 hy
  have hlam : lam (cosetMul hP c.1 genU) y = lam c.1 (1 / y) := hcomp.mul_genU c.1 hy
  rw [hnt, hlam]
  have hypow : y ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) hy
  field_simp [hypow]

/-- Aggregated Lemma 1 (`lem:lem_1`, Remark): `R_λ(x) / x^{2r} → -T(0)` as `x → +∞`. -/
theorem tendsto_cosetRsum_div_pow_atTop {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    Tendsto (fun y ↦ cosetRsum hP lam y / y ^ (2 * r)) atTop (𝓝 (-cosetTsum hP lam 0)) := by
  have hev : (fun y ↦ cosetRsum hP lam y / y ^ (2 * r)) =ᶠ[atTop]
      fun y ↦ -cosetRsum hP lam (1 / y) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with y hy
    exact cosetRsum_div_pow_eq_neg_cosetRsum_inv hP hcomp hy
  refine Tendsto.congr' hev.symm ?_
  rw [← cosetRsum_zero_eq_cosetTsum_zero hP h3 lam]
  have hcont : Continuous (fun z ↦ -cosetRsum hP lam z) :=
    (continuous_cosetRsum hP h1 h3).neg
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  exact hcont.continuousAt.tendsto.comp hinv

/-- Aggregated Lemma 1 (`lem:lem_1`, Remark): `R_λ(x) / x^{2r} → -T(0)` as `x → -∞`. -/
theorem tendsto_cosetRsum_div_pow_atBot {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {lam : RightCoset hP → ℝ → ℝ} (hcomp : IsCompatibleCosetWeight hP lam)
    (h1 : HasCosetProp1 hP lam) (h3 : HasCosetProp3 hP) :
    Tendsto (fun y ↦ cosetRsum hP lam y / y ^ (2 * r)) atBot (𝓝 (-cosetTsum hP lam 0)) := by
  have hev : (fun y ↦ cosetRsum hP lam y / y ^ (2 * r)) =ᶠ[atBot]
      fun y ↦ -cosetRsum hP lam (1 / y) := by
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with y hy
    exact cosetRsum_div_pow_eq_neg_cosetRsum_inv hP hcomp hy
  refine Tendsto.congr' hev.symm ?_
  rw [← cosetRsum_zero_eq_cosetTsum_zero hP h3 lam]
  have hcont : Continuous (fun z ↦ -cosetRsum hP lam z) :=
    (continuous_cosetRsum hP h1 h3).neg
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atBot (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atBot_zero
  exact hcont.continuousAt.tendsto.comp hinv

end Papers.arxiv_2609_24469
