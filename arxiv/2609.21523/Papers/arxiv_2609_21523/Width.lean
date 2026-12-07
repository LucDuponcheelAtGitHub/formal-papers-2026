module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs

import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Euclidean Continuous Width (Lemma 2.1)

Formalizes Lemma 2.1 (`lem:width`) of Katende (arXiv:2609.21523v2): for any linear map
$L : \mathbb{R}^n \to \mathbb{R}^q$ (and more generally into any finite-dimensional real inner
product space $F$), the continuous recovery error through a $p$-dimensional bottleneck equals
$\sigma_{p+1}(L)$ (`L.singularValues p`), and exact continuous recovery holds iff
$p \ge \mathrm{rank}(L)$.

## Main declarations

- `continuousRecovery_upper`: explicit truncated-SVD continuous encoder/decoder achieving error
  at most `L.singularValues p` (and `0` when `taskRank L ≤ p`).
- `singularValues_le_of_continuousRecovery`: Borsuk--Ulam lower bound showing any continuous
  $p$-dimensional bottleneck recovery with uniform error `e` satisfies `L.singularValues p ≤ e`.
- `continuousWidth_eq_singularValues`: Lemma 2.1, `continuousWidth L p = L.singularValues p`.
- `exists_exactRecovery_continuous_iff_rank_le` and `exists_exactRecovery_single_iff_rank_le`:
  exact continuous recovery characterization `taskRank L ≤ p`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Lemma 2.1 (`lem:width`,
  L98–110).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module InnerProductSpace

section GeneralWidth

private lemma norm_sub_truncRightSingular_le {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    let v := L.rightSingularBasis
    let x_trunc : EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin p, if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then
        ⟪v ⟨i.1, hi⟩, x⟫_ℝ • v ⟨i.1, hi⟩ else 0
    ‖x - x_trunc‖ ≤ ‖x‖ ∧ x - x_trunc ∈ v.spanIndices {j | p ≤ (j : ℕ)} := by
  classical
  intro v x_trunc
  have hcoord : ∀ j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
      v.repr (x - x_trunc) j = if p ≤ (j : ℕ) then ⟪v j, x⟫_ℝ else 0 := by
    intro j
    simp only [map_sub, PiLp.sub_apply, v.repr_apply_apply]
    have hsum : ⟪v j, x_trunc⟫_ℝ =
        ∑ i : Fin p, if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then
          ⟪v ⟨i.1, hi⟩, x⟫_ℝ * ⟪v j, v ⟨i.1, hi⟩⟫_ℝ else 0 := by
      simp only [x_trunc, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [inner_smul_right, mul_comm]
      · simp
    rw [hsum]
    have hj_inner : ∀ i : Fin p, ∀ hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)),
        ⟪v j, v ⟨i.1, hi⟩⟫_ℝ = if j.1 = i.1 then 1 else 0 := fun i hi ↦ by
      rw [orthonormal_iff_ite.mp v.orthonormal]
      simp [Fin.ext_iff]
    by_cases hjp : p ≤ (j : ℕ)
    · simp only [hjp, ↓reduceIte]
      have hzero : ∀ i : Fin p, (if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then
          ⟪v ⟨i.1, hi⟩, x⟫_ℝ * ⟪v j, v ⟨i.1, hi⟩⟫_ℝ else 0) = 0 := fun i ↦ by
        split_ifs with hi
        · simp [hj_inner i hi, show j.1 ≠ i.1 by omega]
        · rfl
      rw [Finset.sum_congr rfl fun i _ ↦ hzero i, Finset.sum_const_zero, sub_zero]
    · simp only [hjp, ↓reduceIte]
      have hlt : (j : ℕ) < p := Nat.lt_of_not_ge hjp
      have hjn : (j : ℕ) < n := by simpa only [finrank_euclideanSpace_fin] using j.isLt
      have hsingle : (∑ i : Fin p, if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then
          ⟪v ⟨i.1, hi⟩, x⟫_ℝ * ⟪v j, v ⟨i.1, hi⟩⟫_ℝ else 0) = ⟪v j, x⟫_ℝ := by
        rw [Finset.sum_eq_single ⟨j.1, hlt⟩]
        · simp [hjn]
        · intro i _ hne
          split_ifs with hi
          · simp [hj_inner i hi, show j.1 ≠ i.1 from fun heq ↦ hne (Fin.ext heq.symm)]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle, sub_self]
  have hnorm_sq : ‖x - x_trunc‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← v.repr.norm_map (x - x_trunc), ← v.repr.norm_map x,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoord j]
    split_ifs <;> simp [v.repr_apply_apply, sq_nonneg]
  have hnorm : ‖x - x_trunc‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  have hmem : x - x_trunc ∈ v.spanIndices {j | p ≤ (j : ℕ)} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro j hj
    rw [Set.mem_ofPred_eq, not_le] at hj
    simp only [hcoord j, not_le.mpr hj, ↓reduceIte]
  exact ⟨hnorm, hmem⟩

/-- Explicit truncated-SVD continuous recovery pair achieving uniform error at most
`L.singularValues p` on the unit ball (and exact recovery when `taskRank L ≤ p`). -/
theorem continuousRecovery_upper {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (p : ℕ) :
    ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : EuclideanSpace ℝ (Fin p) → F),
      Continuous φ ∧ Continuous ψ ∧
        ∀ x, ‖L x.1 - ψ (φ x)‖ ≤ L.singularValues p := by
  classical
  let v := L.rightSingularBasis
  let φ₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin p ↦
        if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then ⟪v ⟨i.1, hi⟩, x⟫_ℝ else 0)
      map_add' := fun x y ↦ by
        ext i; simp only [PiLp.add_apply]
        split_ifs <;> simp [inner_add_right]
      map_smul' := fun c x ↦ by
        ext i; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> simp [inner_smul_right] }
  let ψ₀ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] F :=
    { toFun := fun z ↦ ∑ i : Fin p,
        if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then z i • L (v ⟨i.1, hi⟩) else 0
      map_add' := fun z w ↦ by
        simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [add_smul]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [smul_smul] }
  refine ⟨fun x ↦ φ₀ x.1, ψ₀,
    φ₀.continuous_of_finiteDimensional.comp continuous_subtype_val,
    ψ₀.continuous_of_finiteDimensional, fun x ↦ ?_⟩
  let x_trunc : EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin p, if hi : i.1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) then
      ⟪v ⟨i.1, hi⟩, x.1⟫_ℝ • v ⟨i.1, hi⟩ else 0
  have hψ : ψ₀ (φ₀ x.1) = L x_trunc := by
    simp only [ψ₀, φ₀, LinearMap.coe_mk, AddHom.coe_mk, x_trunc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp [map_smul]
    · simp
  rw [hψ, ← map_sub]
  obtain ⟨hnorm, hmem⟩ := norm_sub_truncRightSingular_le L p x.1
  have hball : ‖x.1‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  calc ‖L (x.1 - x_trunc)‖
      ≤ L.singularValues p * ‖x.1 - x_trunc‖ :=
        L.norm_apply_le_singularValues_mul_norm hmem
    _ ≤ L.singularValues p * 1 :=
        mul_le_mul_of_nonneg_left (hnorm.trans hball) (L.singularValues_nonneg p)
    _ = L.singularValues p := mul_one _

/-- Borsuk--Ulam lower bound: any continuous $p$-dimensional bottleneck encoder/decoder achieving
uniform error at most `e` satisfies `L.singularValues p ≤ e`. -/
theorem singularValues_le_of_continuousRecovery {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (p : ℕ) {e : ℝ} (he : 0 ≤ e)
    (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p) → F)
    (hφ : Continuous φ) (_hψ : Continuous ψ)
    (hbound : ∀ x, ‖L x.1 - ψ (φ x)‖ ≤ e) :
    L.singularValues p ≤ e := by
  classical
  by_cases hσ : L.singularValues p = 0
  · rw [hσ]; exact he
  have hσ_pos : 0 < L.singularValues p := lt_of_le_of_ne (L.singularValues_nonneg p) (Ne.symm hσ)
  have hp_lt_rank : p < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    by_contra! hle
    exact hσ (L.singularValues_of_finrank_le hle)
  let v := L.rightSingularBasis
  let ι₀ : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ ∑ j : Fin (p + 1),
        y j • v ⟨j.1, Nat.lt_of_lt_of_le j.isLt hp_lt_rank⟩
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hι₀_cont : Continuous ι₀ := ι₀.continuous_of_finiteDimensional
  have hι₀_norm : ∀ y : EuclideanSpace ℝ (Fin (p + 1)), ‖ι₀ y‖ = ‖y‖ := fun y ↦ by
    have hsq : ‖ι₀ y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
      simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp v.orthonormal, Fin.ext_iff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [Real.norm_eq_abs, sq]
      · intro k _ hkj
        simp [show k.1 ≠ j.1 from fun h ↦ hkj (Fin.ext h)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hι₀_span : ∀ y : EuclideanSpace ℝ (Fin (p + 1)),
      ι₀ y ∈ v.spanIndices {k | (k : ℕ) ≤ p} := fun y ↦ by
    change (∑ j : Fin (p + 1), y j • v ⟨j.1, Nat.lt_of_lt_of_le j.isLt hp_lt_rank⟩) ∈ _
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact v.mem_spanIndices_of_mem (Nat.lt_succ_iff.mp j.isLt)
  let toBall : AntipodalSphere (p + 1) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x ↦ ⟨ι₀ x.1, by simp [Metric.mem_closedBall, dist_zero_right, hι₀_norm]⟩
  have htoBall_cont : Continuous toBall :=
    Continuous.subtype_mk (hι₀_cont.comp AntipodalSphere.continuous_val) _
  let negToBall : AntipodalSphere (p + 1) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x ↦ ⟨-ι₀ x.1, by simp [Metric.mem_closedBall, dist_zero_right, hι₀_norm]⟩
  have hnegToBall_cont : Continuous negToBall :=
    Continuous.subtype_mk (hι₀_cont.comp AntipodalSphere.continuous_val).neg _
  let diff : AntipodalSphere (p + 1) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ φ (toBall x) - φ (negToBall x)
  have hdiff_cont : Continuous diff :=
    (hφ.comp htoBall_cont).sub (hφ.comp hnegToBall_cont)
  have htoBall_gen : ∀ x : AntipodalSphere (p + 1),
      toBall (Multiplicative.ofAdd (1 : ZMod 2) • x) = negToBall x := fun x ↦ by
    ext1
    change ι₀ ((Multiplicative.ofAdd (1 : ZMod 2) • x).1) = -ι₀ x.1
    rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide),
      neg_one_smul, map_neg]
  have hnegToBall_gen : ∀ x : AntipodalSphere (p + 1),
      negToBall (Multiplicative.ofAdd (1 : ZMod 2) • x) = toBall x := fun x ↦ by
    ext1
    change -ι₀ ((Multiplicative.ofAdd (1 : ZMod 2) • x).1) = ι₀ x.1
    rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide),
      neg_one_smul, map_neg, neg_neg]
  have hex : ∃ x : AntipodalSphere (p + 1), diff x = 0 := by
    by_contra! hne
    let mapSph : AntipodalSphere (p + 1) → AntipodalSphere p := fun x ↦
      ⟨(‖diff x‖)⁻¹ • diff x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]⟩
    have hmap_cont : Continuous mapSph := by
      refine Continuous.subtype_mk ?_ _
      exact (hdiff_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hne x)).smul hdiff_cont
    have hmap_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere (p + 1),
        mapSph (g • x) = g • mapSph x := fun g x ↦ by
      rcases eq_or_ne g 1 with rfl | hg
      · simp
      · have hg1 : g = Multiplicative.ofAdd (1 : ZMod 2) := by
          revert g hg; decide
        subst hg1
        have hdiff_anti : diff (Multiplicative.ofAdd (1 : ZMod 2) • x) = -diff x := by
          simp only [diff, htoBall_gen, hnegToBall_gen, neg_sub]
        apply Subtype.ext
        rw [AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_of_ne_one (by decide)]
        change (‖diff (Multiplicative.ofAdd (1 : ZMod 2) • x)‖)⁻¹ •
            diff (Multiplicative.ofAdd (1 : ZMod 2) • x) =
          (-1 : ℝ) • ((‖diff x‖)⁻¹ • diff x)
        rw [hdiff_anti, norm_neg, neg_one_smul, smul_neg]
    exact no_antipodal_map_sphere_succ p mapSph hmap_cont hmap_anti
  obtain ⟨x, hx0⟩ := hex
  have hφ_eq : φ (toBall x) = φ (negToBall x) := sub_eq_zero.mp hx0
  have hL_lower : L.singularValues p ≤ ‖L (ι₀ x.1)‖ := by
    have h1 := L.singularValues_mul_norm_le_norm_apply (hι₀_span x.1)
    rwa [hι₀_norm x.1, x.norm_val, mul_one] at h1
  have hb1 : ‖L (ι₀ x.1) - ψ (φ (toBall x))‖ ≤ e := hbound (toBall x)
  have hb2 : ‖-L (ι₀ x.1) - ψ (φ (toBall x))‖ ≤ e := by
    have h2 := hbound (negToBall x)
    rwa [← hφ_eq, show (negToBall x).1 = -ι₀ x.1 from rfl, map_neg] at h2
  have h2L : 2 * L.singularValues p ≤ 2 * e := by
    calc 2 * L.singularValues p
        ≤ 2 * ‖L (ι₀ x.1)‖ := by linarith
      _ = ‖(2 : ℝ) • L (ι₀ x.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖(L (ι₀ x.1) - ψ (φ (toBall x))) - (-L (ι₀ x.1) - ψ (φ (toBall x)))‖ := by
          rw [two_smul]; congr 1; abel
      _ ≤ ‖L (ι₀ x.1) - ψ (φ (toBall x))‖ + ‖-L (ι₀ x.1) - ψ (φ (toBall x))‖ :=
          norm_sub_le _ _
      _ ≤ e + e := add_le_add hb1 hb2
      _ = 2 * e := by ring
  linarith

/-- General rank characterization of exact continuous $p$-dimensional recovery into any
finite-dimensional real inner product space $F$. -/
theorem exists_exactRecovery_continuous_iff_rank_le {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) (p : ℕ) :
    (∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : EuclideanSpace ℝ (Fin p) → F),
      Continuous φ ∧ Continuous ψ ∧ ∀ x, ψ (φ x) = L x.1) ↔
    taskRank L ≤ p := by
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, hex⟩
    have h0 : L.singularValues p ≤ 0 :=
      singularValues_le_of_continuousRecovery L p le_rfl φ ψ hφ hψ fun x ↦ by
        rw [hex x, sub_self, norm_zero]
    have hzero : L.singularValues p = 0 := le_antisymm h0 (L.singularValues_nonneg p)
    rw [taskRank_def]
    exact L.singularValues_eq_zero_iff_le_finrank_range.mp hzero
  · intro hrank
    rw [taskRank_def] at hrank
    obtain ⟨φ, ψ, hφ, hψ, hbound⟩ := continuousRecovery_upper L p
    have hzero : L.singularValues p = 0 :=
      L.singularValues_eq_zero_iff_le_finrank_range.mpr hrank
    refine ⟨φ, ψ, hφ, hψ, fun x ↦ ?_⟩
    have hle := hbound x
    rw [hzero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm

end GeneralWidth

section LemmaWidth

/-- **Lemma 2.1 (Euclidean continuous width, `lem:width`).**
For any linear operator $L : \mathbb{R}^n \to \mathbb{R}^q$, the infimal worst-case error over
continuous encoders $\phi : \mathbb{B}_2^n \to \mathbb{R}^p$ and continuous decoders
$\psi : \mathbb{R}^p \to \mathbb{R}^q$ equals $\sigma_{p+1}(L)$ (`L.singularValues p`). -/
theorem continuousWidth_eq_singularValues {n q : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (p : ℕ) :
    continuousWidth L p = L.singularValues p := by
  rw [continuousWidth_def]
  let S : Set ℝ := { e : ℝ | 0 ≤ e ∧
    ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      Continuous φ ∧ Continuous ψ ∧ ∀ x, ‖L x.1 - ψ (φ x)‖ ≤ e }
  have hmem : L.singularValues p ∈ S :=
    ⟨L.singularValues_nonneg p, continuousRecovery_upper L p⟩
  refine le_antisymm (csInf_le ⟨0, fun _ he ↦ he.1⟩ hmem) ?_
  refine le_csInf ⟨L.singularValues p, hmem⟩ ?_
  rintro e ⟨he, φ, ψ, hφ, hψ, hbound⟩
  exact singularValues_le_of_continuousRecovery L p he φ ψ hφ hψ hbound

/-- **Lemma 2.1 (Exact recovery equivalence, `lem:width`).**
Exact continuous recovery of $L : \mathbb{R}^n \to \mathbb{R}^q$ through a $p$-dimensional
bottleneck is possible if and only if $p \ge \mathrm{rank}(L)$. -/
theorem exists_exactRecovery_single_iff_rank_le {n q : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (p : ℕ) :
    (∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      Continuous φ ∧ Continuous ψ ∧ ∀ x, ψ (φ x) = L x.1) ↔
    taskRank L ≤ p :=
  exists_exactRecovery_continuous_iff_rank_le L p

end LemmaWidth

end Papers.arxiv_2609_21523
