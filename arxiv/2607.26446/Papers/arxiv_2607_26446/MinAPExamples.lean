module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2607_26446.Examples
public import Papers.arxiv_2607_26446.HallGroup
public import Papers.arxiv_2607_26446.RelatedResults

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Section 6: Proper Inclusion, Extension Non-Closure, and MinAP Examples

This module completes Section 6 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of
distal points* (`arXiv:2607.26446v1`):

- **Section 6.1 (Closure failures)**: the class of countable discrete MAP groups is a proper
  subclass of the class of countable groups with dense distal points in $(2^G, G)$
  (`exists_not_isMAP_and_dense_isDistalPoint`), and the latter class is not closed under group
  extensions (`dense_isDistalPoint_normalQ`, `dense_isDistalPoint_ratUnits`,
  `exists_group_extension_not_dense_isDistalPoint`).
- **Section 6.2 (Examples of countable discrete MinAP groups)**:
  1. every Tarski monster group of prime exponent (`isMinAP_of_isTarskiMonsterOfPrime`,
     `isDistalPoint_bernoulliShift_of_isTarskiMonsterOfPrime`);
  2. Hall's universal countable locally finite group $\mathbb{H}$ (`isMinAP_hallGroup`,
     `isDistalPoint_bernoulliShift_hallGroup`);
  3. special linear and projective special linear groups $\mathrm{SL}(n, K)$ and
     $\mathrm{PSL}(n, K)$ for $n \ge 2$ and infinite (countable) fields $K$
     (`isMinAP_specialLinearGroup`, `isMinAP_projectiveSpecialLinearGroup`,
     `isDistalPoint_bernoulliShift_specialLinearGroup`,
     `isDistalPoint_bernoulliShift_projectiveSpecialLinearGroup`).
-/

public section

open Filter Function Topology
open scoped Pointwise commutatorElement

namespace Papers.arxiv_2607_26446

universe u v

/-! ### 1. Proper Inclusion of MAP and Failure of Group-Extension Closure -/

/-- **Proper inclusion**: every countable discrete MAP group has dense distal points in its
Bernoulli shift, whereas $G_1 = \mathbb{Q} \rtimes \mathbb{Z}_{(2)}^\times$ has dense distal
points in $(2^{G_1}, G_1)$ while failing to be MAP. -/
theorem exists_not_isMAP_and_dense_isDistalPoint :
    (∀ (G : Type u) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G],
      IsMAP G → Dense {x : BernoulliShift G | IsDistalPoint G x}) ∧
    ∃ (G : Type) (_ : Group G) (_ : Countable G) (_ : TopologicalSpace G)
      (_ : DiscreteTopology G),
      ¬ IsMAP G ∧ Dense {x : BernoulliShift G | IsDistalPoint G x} := by
  refine ⟨fun G _ _ _ _ h ↦ h.dense_isDistalPoint, ?_⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨ExampleG1 2, inferInstance, countable_exampleG1 2, inferInstance, inferInstance,
    not_isMAP_exampleG1 2, dense_isDistalPoint_exampleG1 2⟩

/-- The normal abelian subgroup `normalQ` ($\cong \mathbb{Q}$) of `ExampleG2` has a dense set of
distal points in its Bernoulli shift. -/
theorem dense_isDistalPoint_normalQ :
    Dense {x : BernoulliShift normalQ | IsDistalPoint normalQ x} := by
  let _ : Countable normalQ := Subtype.countable
  let topN : TopologicalSpace normalQ := ⊥
  let _ := topN
  have _ : DiscreteTopology normalQ := ⟨rfl⟩
  let _ : CommGroup normalQ :=
    { (inferInstance : Group normalQ) with
      mul_comm a b := Subtype.ext <| by
        have ha : a.1 = SemidirectProduct.inl a.1.left :=
          SemidirectProduct.ext rfl (mem_normalQ_iff.mp a.2)
        have hb : b.1 = SemidirectProduct.inl b.1.left :=
          SemidirectProduct.ext rfl (mem_normalQ_iff.mp b.2)
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ha, hb, ← map_mul, ← map_mul,
          mul_comm a.1.left b.1.left] }
  exact (isMAP_of_commGroup_discrete normalQ).dense_isDistalPoint

/-- The multiplicative group $\mathbb{Q}^\times$ has a dense set of distal points in its
Bernoulli shift. -/
theorem dense_isDistalPoint_ratUnits :
    Dense {x : BernoulliShift ℚˣ | IsDistalPoint ℚˣ x} := by
  let _ : Countable ℚˣ := Units.val_injective.countable
  let topQ : TopologicalSpace ℚˣ := ⊥
  let _ := topQ
  have _ : DiscreteTopology ℚˣ := ⟨rfl⟩
  exact (isMAP_of_commGroup_discrete ℚˣ).dense_isDistalPoint

/-- **Failure of extension closure**: there exist countable groups $N, G, Q$ fitting into a short
exact sequence $1 \to N \xrightarrow{\iota} G \xrightarrow{\pi} Q \to 1$ such that distal points are
dense in $(2^N, N)$ and $(2^Q, Q)$, whereas distal points are not dense in $(2^G, G)$. -/
theorem exists_group_extension_not_dense_isDistalPoint :
    ∃ (N G Q : Type) (_ : Group N) (_ : Countable N) (_ : Group G) (_ : Countable G)
      (_ : Group Q) (_ : Countable Q) (ι : N →* G) (π : G →* Q),
      Injective ι ∧ Surjective π ∧ π.ker = ι.range ∧
      Dense {x : BernoulliShift N | IsDistalPoint N x} ∧
      Dense {y : BernoulliShift Q | IsDistalPoint Q y} ∧
      ¬ Dense {z : BernoulliShift G | IsDistalPoint G z} := by
  have _ : Countable normalQ := Subtype.countable
  have _ : Countable ℚˣ := Units.val_injective.countable
  refine ⟨normalQ, ExampleG2, ℚˣ, inferInstance, inferInstance, inferInstance,
    countable_exampleG2, inferInstance, inferInstance,
    normalQ.subtype, SemidirectProduct.rightHom, Subtype.val_injective,
    fun q ↦ ⟨SemidirectProduct.inr q, rfl⟩, ?_,
    dense_isDistalPoint_normalQ, dense_isDistalPoint_ratUnits, not_dense_isDistalPoint_exampleG2⟩
  rw [Subgroup.range_subtype]
  exact SetLike.ext fun g ↦ (mem_normalQ_iff (g := g)).symm

/-! ### 2. Compactness Pigeonhole, Unitary Conjugation, and Finite-Exponent Helpers -/

private theorem norm_mul_left_unitary {n : ℕ} {K : Type*} [Group K]
    {π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n))}
    (hu : ContRepresentation.IsUnitary π) (k : K)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖π k * T‖ = ‖T‖ := by
  have hle : ∀ (k' : K) (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ‖π k' * S‖ ≤ ‖S‖ := fun k' S ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    fun v ↦ by
      change ‖π k' (S v)‖ ≤ ‖S‖ * ‖v‖
      rw [(ContRepresentation.isUnitary_iff_norm_map π).mp hu k' (S v)]
      exact S.le_opNorm v
  refine le_antisymm (hle k T) ?_
  have hinv : π k⁻¹ * (π k * T) = T := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simpa [hinv] using hle k⁻¹ (π k * T)

private theorem norm_mul_right_unitary {n : ℕ} {K : Type*} [Group K]
    {π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n))}
    (hu : ContRepresentation.IsUnitary π) (k : K)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖T * π k‖ = ‖T‖ := by
  have hle : ∀ (k' : K) (S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ‖S * π k'‖ ≤ ‖S‖ := fun k' S ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    fun v ↦ by
      change ‖S (π k' v)‖ ≤ ‖S‖ * ‖v‖
      exact (S.le_opNorm (π k' v)).trans
        (by rw [(ContRepresentation.isUnitary_iff_norm_map π).mp hu k' v])
  refine le_antisymm (hle k T) ?_
  have hinv : (T * π k) * π k⁻¹ = T := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  simpa [hinv] using hle k⁻¹ (T * π k)

private theorem exists_distinct_norm_sub_lt_of_infinite {ι : Type u} [Infinite ι]
    {E : Type v} [NormedAddCommGroup E] {S : Set E} (hS : IsCompact S)
    (f : ι → E) (hf : ∀ i, f i ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ι, i ≠ j ∧ ‖f i - f j‖ < ε := by
  classical
  obtain ⟨t, ht_fin, ht⟩ :=
    Metric.totallyBounded_iff.mp hS.totallyBounded (ε / 2) (half_pos hε)
  have _ : Finite t := ht_fin.to_subtype
  have hmem : ∀ i : ι, ∃ y ∈ t, f i ∈ Metric.ball y (ε / 2) := fun i ↦ by
    have := ht (hf i)
    simpa only [Set.mem_iUnion, exists_prop] using this
  let g : ι → t := fun i ↦ ⟨(hmem i).choose, (hmem i).choose_spec.1⟩
  obtain ⟨i, j, hij, hgi⟩ := Finite.exists_ne_map_eq_of_infinite g
  refine ⟨i, j, hij, ?_⟩
  let y : E := (g i).1
  have hyi : dist (f i) y < ε / 2 := (hmem i).choose_spec.2
  have hyj : dist (f j) y < ε / 2 := by
    have heq : (g j).1 = y := congrArg Subtype.val hgi.symm
    rw [← heq]
    exact (hmem j).choose_spec.2
  calc ‖f i - f j‖ = dist (f i) (f j) := (dist_eq_norm (f i) (f j)).symm
    _ ≤ dist (f i) y + dist y (f j) := dist_triangle _ _ _
    _ = dist (f i) y + dist (f j) y := by rw [dist_comm y (f j)]
    _ < ε / 2 + ε / 2 := add_lt_add hyi hyj
    _ = ε := add_halves ε

private theorem eq_one_of_pow_eq_one_of_norm_sub_lt {d n : ℕ} (hn : 2 ≤ n)
    (U : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hpow : U ^ n = 1) (hlt : ‖U - 1‖ < 1 / (2 : ℝ) ^ n) : U = 1 := by
  let X := U - 1
  by_cases hX0 : X = 0
  · exact sub_eq_zero.mp hX0
  · exfalso
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have hU : X + 1 = U := sub_add_cancel U 1
    have hbin : (X + 1) ^ n = ∑ m ∈ Finset.range (n + 1), (n.choose m) • (X ^ m) := by
      rw [(Commute.one_right X).add_pow n]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, nsmul_eq_mul, (Nat.cast_commute (n.choose m) (X ^ m)).symm.eq]
    have hsplit : ∑ m ∈ Finset.range (n + 1), (n.choose m) • (X ^ m) =
        (∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2))) + n • X + 1 := by
      have hn1 : n + 1 = (n - 1 + 1) + 1 := by omega
      rw [hn1, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, add_assoc, Nat.reduceAdd, Nat.choose_zero_right,
        Nat.choose_one_right, pow_zero, pow_one, one_smul]
    have hneg : n • X = - ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2)) := by
      have h1 : (∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2))) + n • X + 1 =
          0 + 1 := by
        rw [← hsplit, ← hbin, hU, hpow, zero_add]
      have h2 := add_right_cancel h1
      exact eq_neg_of_add_eq_zero_right h2
    have hX_le1 : ‖X‖ ≤ 1 := by
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      exact hlt.le.trans (div_le_one_of_le₀ h2pow (by positivity))
    have hnorm_lhs : ‖n • X‖ = (n : ℝ) * ‖X‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n X, norm_smul, Real.norm_natCast]
    have hnorm_rhs : ‖- ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2))‖ <
        (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ‖X‖) := by
      rw [norm_neg]
      have hsum_le : ‖∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2))‖ ≤
          ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2) : ℝ) * ‖X ^ (m + 2)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      have hterm_lt : ∀ m ∈ Finset.range (n - 1),
          (n.choose (m + 2) : ℝ) * ‖X ^ (m + 2)‖ <
            (n.choose (m + 2) : ℝ) * (1 / (2 : ℝ) ^ n * ‖X‖) := fun m hm ↦ by
        have hm_pos : 0 < (n.choose (m + 2) : ℝ) := by
          have : m < n - 1 := Finset.mem_range.mp hm
          exact_mod_cast Nat.choose_pos (by omega)
        have hpow_le : ‖X ^ (m + 2)‖ ≤ ‖X‖ ^ (m + 2) := norm_pow_le' X (by omega)
        have hm_le : ‖X‖ ^ (m + 2) < 1 / (2 : ℝ) ^ n * ‖X‖ := by
          calc ‖X‖ ^ (m + 2) = ‖X‖ ^ m * ‖X‖ * ‖X‖ := by ring
            _ ≤ 1 * ‖X‖ * ‖X‖ := by
              refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
              exact mul_le_mul_of_nonneg_right (pow_le_one₀ hX_pos.le hX_le1) hX_pos.le
            _ = ‖X‖ * ‖X‖ := by ring
            _ < (1 / (2 : ℝ) ^ n) * ‖X‖ := mul_lt_mul_of_pos_right hlt hX_pos
        exact mul_lt_mul_of_pos_left (hpow_le.trans_lt hm_le) hm_pos
      have hne_range : (Finset.range (n - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hstrict := Finset.sum_lt_sum_of_nonempty hne_range hterm_lt
      have hchoose_le : ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2) : ℝ) ≤ (2 : ℝ) ^ n := by
        have hn1 : n + 1 = (n - 1 + 1) + 1 := by omega
        have hsum_all : (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [← hsum_all, hn1, Finset.sum_range_succ', Finset.sum_range_succ']
        have h01 : (0 : ℝ) ≤ (n.choose 1 : ℝ) + (n.choose 0 : ℝ) := by positivity
        linarith
      calc ‖∑ m ∈ Finset.range (n - 1), (n.choose (m + 2)) • (X ^ (m + 2))‖
          ≤ ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2) : ℝ) * ‖X ^ (m + 2)‖ := hsum_le
        _ < ∑ m ∈ Finset.range (n - 1), (n.choose (m + 2) : ℝ) * (1 / (2 : ℝ) ^ n * ‖X‖) :=
            hstrict
        _ = (∑ m ∈ Finset.range (n - 1), (n.choose (m + 2) : ℝ)) * (1 / (2 : ℝ) ^ n * ‖X‖) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ‖X‖) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    have hbound : (n : ℝ) * ‖X‖ < ‖X‖ := by
      have h : ‖n • X‖ < ‖X‖ := (congrArg norm hneg).le.trans_lt <| hnorm_rhs.trans_eq <| by
        have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2pow_ne]
      rwa [hnorm_lhs] at h
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

/-! ### 3. Tarski Monster Groups are MinAP -/

/-- Every Tarski monster group of prime exponent $p$ (`Group.IsTarskiMonsterOfPrime G p`),
equipped with any topology, is minimally almost periodic (`IsMinAP G`). -/
theorem isMinAP_of_isTarskiMonsterOfPrime {G : Type u} [Group G] [TopologicalSpace G]
    {p : ℕ} (hG : Group.IsTarskiMonsterOfPrime G p) : IsMinAP G := by
  rw [isMinAP_iff]
  intro K _ _ _ _ _ φ _ g₀
  by_contra hg₀
  obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) (φ g₀) 1 hg₀
  obtain ⟨d, π, hπ, hu, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  let E := EuclideanSpace ℂ (Fin d)
  let ψ : G →* (E →L[ℂ] E) := π.toMonoidHom.comp φ
  have hψ_ne : ψ g₀ ≠ 1 := fun h1 ↦ hne (by
    change π (φ g₀) = 1 at h1
    rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, h1, map_one])
  have _ : IsSimpleGroup G := hG.isSimpleGroup
  have hker_ne_top : ψ.ker ≠ ⊤ := fun htop ↦ by
    have hm : g₀ ∈ ψ.ker := htop ▸ Subgroup.mem_top g₀
    exact hψ_ne (MonoidHom.mem_ker.mp hm)
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right hker_ne_top
  have hψ_inj : Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have _ : Infinite G := hG.infinite
  have hε : (0 : ℝ) < 1 / (2 : ℝ) ^ p := by positivity
  obtain ⟨g₁, g₂, hne12, hlt⟩ := exists_distinct_norm_sub_lt_of_infinite
    (isCompact_range hπ) ψ (fun g ↦ ⟨φ g, rfl⟩) hε
  let g := g₁ * g₂⁻¹
  have hg_ne : g ≠ 1 := fun h1 ↦ hne12 (mul_inv_eq_one.mp h1)
  have hnorm_g : ‖ψ g - 1‖ < 1 / (2 : ℝ) ^ p := by
    have hdiff : ψ g - 1 = (ψ g₁ - ψ g₂) * π (φ g₂)⁻¹ := by
      have h1 : π (φ g₂) * π (φ g₂)⁻¹ = 1 := by
        rw [← map_mul π, mul_inv_cancel, map_one]
      change π (φ (g₁ * g₂⁻¹)) - 1 = (π (φ g₁) - π (φ g₂)) * π (φ g₂)⁻¹
      rw [map_mul φ, map_inv φ, map_mul π, sub_mul, h1]
    rw [hdiff, norm_mul_right_unitary hu (φ g₂)⁻¹]
    exact hlt
  have hpow : ψ g ^ p = 1 := by
    rw [← map_pow, hG.hasExponentDividing.2 g, map_one]
  have hψg1 : ψ g = 1 := eq_one_of_pow_eq_one_of_norm_sub_lt hG.prime.two_le (ψ g) hpow hnorm_g
  exact hg_ne (hψ_inj (hψg1.trans (map_one ψ).symm))

/-- For any Tarski monster group $G$ of prime exponent $p$, $\overline{0}$ and $\overline{1}$ are
the only distal points in $(2^G, G)$. -/
theorem isDistalPoint_bernoulliShift_of_isTarskiMonsterOfPrime {G : Type u} [Group G] {p : ℕ}
    (hG : Group.IsTarskiMonsterOfPrime G p) :
    {x : BernoulliShift G | IsDistalPoint G x} = {constZero G, constOne G} := by
  obtain ⟨gen, hgen⟩ := hG.isGeneratedByAtMost_two
  let lift : FreeGroup (Fin 2) →* G := FreeGroup.lift gen
  have hsurj_lift : Surjective lift := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp [lift]⟩
  have hsurj_mk : Surjective (FreeGroup.mk (α := Fin 2)) := Quot.ind fun L ↦ ⟨L, rfl⟩
  have _ : Countable (FreeGroup (Fin 2)) := hsurj_mk.countable
  have _ : Countable G := hsurj_lift.countable
  let topG : TopologicalSpace G := ⊥
  let _ := topG
  have _ : DiscreteTopology G := ⟨rfl⟩
  exact ((thm_sec6_minAP_tfae G).out 1 2).mp (isMinAP_of_isTarskiMonsterOfPrime hG)

/-! ### 4. Hall's Universal Group $\mathbb{H}$ is MinAP -/

private theorem card_le_two_pow_finrank_of_commuting_involutions :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (A : Finset (V →ₗ[ℂ] V)),
        (∀ a ∈ A, a * a = 1) →
        (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
        A.card ≤ 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim A hinv hcomm
    classical
    by_cases hscalar : ∀ a ∈ A, a = 1 ∨ a = -1
    · cases n with
      | zero =>
        have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
        have hsub : A ⊆ {1} := fun a _ ↦
          Finset.mem_singleton.mpr (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        exact (Finset.card_le_card hsub).trans (by simp)
      | succ k =>
        have hsub : A ⊆ {1, -1} := fun a ha ↦ by
          rcases hscalar a ha with rfl | rfl <;> simp
        have hle2 : A.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h2pow : 2 ≤ 2 ^ (k + 1) := by
          rw [pow_succ']
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          omega
        exact hle2.trans h2pow
    · push Not at hscalar
      obtain ⟨a₀, ha₀A, ha₀_ne1, ha₀_nem1⟩ := hscalar
      let Wp : Submodule ℂ V := LinearMap.ker (a₀ - 1)
      let Wm : Submodule ℂ V := LinearMap.ker (a₀ + 1)
      have ha₀_sq (v : V) : a₀ (a₀ v) = v := by
        simpa using LinearMap.congr_fun (hinv a₀ ha₀A) v
      have hsup : Wp ⊔ Wm = ⊤ := by
        rw [eq_top_iff]
        intro v _
        let vp : V := (2⁻¹ : ℂ) • (v + a₀ v)
        let vm : V := (2⁻¹ : ℂ) • (v - a₀ v)
        have hvp : vp ∈ Wp := by
          change (a₀ - 1) vp = 0
          rw [LinearMap.sub_apply, one_apply_eq_self]
          simp [vp, map_smul, map_add, ha₀_sq, add_comm]
        have hvm : vm ∈ Wm := by
          change (a₀ + 1) vm = 0
          rw [LinearMap.add_apply, one_apply_eq_self]
          dsimp only [vm]
          rw [map_smul, map_sub, ha₀_sq, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
        have hsum : vp + vm = v := by
          dsimp [vp, vm]
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]
          norm_num
        exact hsum ▸ Submodule.add_mem_sup hvp hvm
      have hinf : Wp ⊓ Wm = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvp, hvm⟩
        change v ∈ LinearMap.ker (a₀ - 1) at hvp
        change v ∈ LinearMap.ker (a₀ + 1) at hvm
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hvp
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, hvp, ← two_smul ℂ v] at hvm
        exact (smul_eq_zero.mp hvm).resolve_left two_ne_zero
      have hdim_sum : Module.finrank ℂ Wp + Module.finrank ℂ Wm = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdim] at h
        exact h.symm
      have hWp_ne : Wp ≠ ⊤ := fun htop ↦ ha₀_ne1 <| LinearMap.ext fun v ↦ by
        have hv : v ∈ Wp := htop ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (a₀ - 1) at hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hv
        exact sub_eq_zero.mp hv
      have hWm_ne : Wm ≠ ⊤ := fun htop ↦ ha₀_nem1 <| LinearMap.ext fun v ↦ by
        have hv : v ∈ Wm := htop ▸ Submodule.mem_top
        change v ∈ LinearMap.ker (a₀ + 1) at hv
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self] at hv
        exact eq_neg_of_add_eq_zero_left hv
      have hpres_p {b : V →ₗ[ℂ] V} (hb : b ∈ A) : ∀ v ∈ Wp, b v ∈ Wp := fun v hv ↦ by
        change b v ∈ LinearMap.ker (a₀ - 1)
        change v ∈ LinearMap.ker (a₀ - 1) at hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hv ⊢
        have hc := LinearMap.congr_fun (hcomm a₀ ha₀A b hb) v
        change a₀ (b v) = b (a₀ v) at hc
        rw [hc, sub_eq_zero.mp hv, sub_self]
      have hpres_m {b : V →ₗ[ℂ] V} (hb : b ∈ A) : ∀ v ∈ Wm, b v ∈ Wm := fun v hv ↦ by
        change b v ∈ LinearMap.ker (a₀ + 1)
        change v ∈ LinearMap.ker (a₀ + 1) at hv
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self] at hv ⊢
        have hc := LinearMap.congr_fun (hcomm a₀ ha₀A b hb) v
        change a₀ (b v) = b (a₀ v) at hc
        rw [hc, eq_neg_of_add_eq_zero_left hv, map_neg, neg_add_cancel]
      let resP (b : A) : Wp →ₗ[ℂ] Wp := LinearMap.restrict b.1 (hpres_p b.2)
      let resM (b : A) : Wm →ₗ[ℂ] Wm := LinearMap.restrict b.1 (hpres_m b.2)
      let Ap : Finset (Wp →ₗ[ℂ] Wp) := Finset.univ.image resP
      let Am : Finset (Wm →ₗ[ℂ] Wm) := Finset.univ.image resM
      have hAp_le : Ap.card ≤ 2 ^ Module.finrank ℂ Wp :=
        ih _ (hdim ▸ Submodule.finrank_lt hWp_ne) rfl Ap
          (fun _ ha ↦ by
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
            ext ⟨v, _⟩; exact LinearMap.congr_fun (hinv b.1 b.2) v)
          (fun _ ha₁ _ ha₂ ↦ by
            obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
            obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
            ext ⟨v, _⟩; exact LinearMap.congr_fun (hcomm b₁.1 b₁.2 b₂.1 b₂.2) v)
      have hAm_le : Am.card ≤ 2 ^ Module.finrank ℂ Wm :=
        ih _ (hdim ▸ Submodule.finrank_lt hWm_ne) rfl Am
          (fun _ ha ↦ by
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
            ext ⟨v, _⟩; exact LinearMap.congr_fun (hinv b.1 b.2) v)
          (fun _ ha₁ _ ha₂ ↦ by
            obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
            obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
            ext ⟨v, _⟩; exact LinearMap.congr_fun (hcomm b₁.1 b₁.2 b₂.1 b₂.2) v)
      let pairMap : A → Ap × Am := fun b ↦
        (⟨resP b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩,
         ⟨resM b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
      have hpair_inj : Injective pairMap := fun b₁ b₂ heq ↦ by
        have hp_eq : resP b₁ = resP b₂ := congrArg (fun q ↦ q.1.1) heq
        have hm_eq : resM b₁ = resM b₂ := congrArg (fun q ↦ q.2.1) heq
        ext v
        have hv_top : v ∈ Wp ⊔ Wm := hsup ▸ Submodule.mem_top
        obtain ⟨vp, hvp, vm, hvm, rfl⟩ := Submodule.mem_sup.mp hv_top
        have h1 : b₁.1 vp = b₂.1 vp := congrArg Subtype.val (LinearMap.congr_fun hp_eq ⟨vp, hvp⟩)
        have h2 : b₁.1 vm = b₂.1 vm := congrArg Subtype.val (LinearMap.congr_fun hm_eq ⟨vm, hvm⟩)
        rw [map_add, map_add, h1, h2]
      calc A.card = Fintype.card A := (Fintype.card_coe A).symm
        _ ≤ Fintype.card (Ap × Am) := Fintype.card_le_of_injective pairMap hpair_inj
        _ = Ap.card * Am.card := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
        _ ≤ 2 ^ Module.finrank ℂ Wp * 2 ^ Module.finrank ℂ Wm := Nat.mul_le_mul hAp_le hAm_le
        _ = 2 ^ (Module.finrank ℂ Wp + Module.finrank ℂ Wm) := (pow_add 2 _ _).symm
        _ = 2 ^ n := by rw [hdim_sum]

/-- Hall's universal countable locally finite group $\mathbb{H}$ (`HallGroup`), equipped with
any topology, is minimally almost periodic (`IsMinAP`). -/
theorem isMinAP_hallGroup (t : TopologicalSpace HallGroup) :
    let _ := t; IsMinAP HallGroup := by
  classical
  let _ := t
  rw [isMinAP_iff]
  intro K _ _ _ _ _ φ _ g₀
  by_contra hg₀
  obtain ⟨d, π, _, hπ_ne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) (φ g₀) 1 hg₀
  rw [map_one] at hπ_ne
  let E := EuclideanSpace ℂ (Fin d)
  let ψ : HallGroup →* (E →ₗ[ℂ] E) :=
    { toFun g := (π (φ g)).toLinearMap
      map_one' := by ext v; simp
      map_mul' g₁ g₂ := by ext v; simp }
  have hker_ne : (π.toMonoidHom.comp φ).ker ≠ ⊤ := fun htop ↦ by
    have hmem : g₀ ∈ (π.toMonoidHom.comp φ).ker := htop ▸ Subgroup.mem_top g₀
    exact hπ_ne (MonoidHom.mem_ker.mp hmem)
  have hker_bot : (π.toMonoidHom.comp φ).ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right hker_ne
  have hπφ_inj : Injective (π.toMonoidHom.comp φ) :=
    (MonoidHom.ker_eq_bot_iff _).mp hker_bot
  have hψ_inj : Injective ψ := fun _ _ heq ↦
    hπφ_inj (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun heq v)
  let F := Fin (d + 1) → Multiplicative (ZMod 2)
  obtain ⟨ι, hι_inj⟩ := exists_monoidHom_injective_hallGroup F
  let A := Finset.univ.image (ψ ∘ ι)
  have hcard_A : A.card = 2 ^ (d + 1) := by
    rw [Finset.card_image_of_injective _ (hψ_inj.comp hι_inj), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
    have hZ2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
    rw [hZ2]
  have hdim_E : Module.finrank ℂ E = d := by simp [E]
  have hle_d : A.card ≤ 2 ^ d := by
    refine card_le_two_pow_finrank_of_commuting_involutions d hdim_E A ?_ ?_
    · intro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      change ψ (ι x) * ψ (ι x) = 1
      rw [← map_mul, ← map_mul]
      have hx2 : x * x = 1 := funext fun i ↦ by
        apply Multiplicative.toAdd.injective
        rw [Pi.mul_apply, toAdd_mul, Pi.one_apply, toAdd_one]
        exact CharTwo.add_self_eq_zero _
      rw [hx2, map_one, map_one]
    · intro a₁ ha₁ a₂ ha₂
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp ha₂
      change ψ (ι x₁) * ψ (ι x₂) = ψ (ι x₂) * ψ (ι x₁)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm x₁ x₂]
  rw [hcard_A] at hle_d
  have hlt : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  omega

/-- For Hall's universal group $\mathbb{H}$, $\overline{0}$ and $\overline{1}$ are the only
distal points in $(2^{\mathbb{H}}, \mathbb{H})$. -/
theorem isDistalPoint_bernoulliShift_hallGroup :
    {x : BernoulliShift HallGroup | IsDistalPoint HallGroup x} =
      {constZero HallGroup, constOne HallGroup} := by
  let topH : TopologicalSpace HallGroup := ⊥
  let _ := topH
  have _ : DiscreteTopology HallGroup := ⟨rfl⟩
  exact ((thm_sec6_minAP_tfae HallGroup).out 1 2).mp (isMinAP_hallGroup topH)

/-! ### 5. $\mathrm{SL}(n, K)$ and $\mathrm{PSL}(n, K)$ are MinAP for Infinite Fields -/

private theorem eq_top_of_normal_sup_center_eq_top {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hsup : N ⊔ Subgroup.center G = ⊤)
    (hperf : commutator G = ⊤) : N = ⊤ := by
  rw [eq_top_iff, ← hperf, commutator_def, Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have hg₁' : g₁ ∈ (N ⊔ Subgroup.center G : Subgroup G) := hsup ▸ hg₁
  have hg₂' : g₂ ∈ (N ⊔ Subgroup.center G : Subgroup G) := hsup ▸ hg₂
  have hmul : (↑(N ⊔ Subgroup.center G) : Set G) = (N : Set G) * (Subgroup.center G : Set G) :=
    Subgroup.normal_mul N (Subgroup.center G)
  have hm₁ : g₁ ∈ (N : Set G) * (Subgroup.center G : Set G) := hmul ▸ hg₁'
  have hm₂ : g₂ ∈ (N : Set G) * (Subgroup.center G : Set G) := hmul ▸ hg₂'
  rcases hm₁ with ⟨n₁, hn₁, z₁, hz₁, rfl⟩
  rcases hm₂ with ⟨n₂, hn₂, z₂, hz₂, rfl⟩
  have hz₁c : ∀ x : G, x * z₁ = z₁ * x := Subgroup.mem_center_iff.mp hz₁
  have hz₂c : ∀ x : G, x * z₂ = z₂ * x := Subgroup.mem_center_iff.mp hz₂
  have hcomm_eq : ⁅n₁ * z₁, n₂ * z₂⁆ = ⁅n₁, n₂⁆ := by
    rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
    calc n₁ * z₁ * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹)
        = n₁ * (z₁ * n₂) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp only [mul_assoc]
      _ = n₁ * (n₂ * z₁) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [← hz₁c n₂]
      _ = n₁ * n₂ * (z₁ * (z₂ * z₁⁻¹)) * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp only [mul_assoc]
      _ = n₁ * n₂ * (z₁ * (z₁⁻¹ * z₂)) * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [← hz₂c z₁⁻¹]
      _ = n₁ * n₂ * (z₂ * n₁⁻¹) * z₂⁻¹ * n₂⁻¹ := by
          simp only [← mul_assoc z₁ z₁⁻¹ z₂, mul_inv_cancel, one_mul, mul_assoc]
      _ = n₁ * n₂ * (n₁⁻¹ * z₂) * z₂⁻¹ * n₂⁻¹ := by rw [← hz₂c n₁⁻¹]
      _ = n₁ * n₂ * n₁⁻¹ * (z₂ * z₂⁻¹) * n₂⁻¹ := by simp only [mul_assoc]
      _ = n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by simp only [mul_inv_cancel, mul_one]
  rw [hcomm_eq, commutatorElement_def]
  exact N.mul_mem (N.mul_mem (N.mul_mem hn₁ hn₂) (N.inv_mem hn₁)) (N.inv_mem hn₂)

/-- For $n \ge 2$ and any infinite field $K$, the special linear group $\mathrm{SL}(n, K)$
equipped with any topology is minimally almost periodic (`IsMinAP`). -/
theorem isMinAP_specialLinearGroup (n : ℕ) (hn : 2 ≤ n) (K : Type u) [Field K] [Infinite K]
    [TopologicalSpace (Matrix.SpecialLinearGroup (Fin n) K)] :
    IsMinAP (Matrix.SpecialLinearGroup (Fin n) K) := by
  classical
  rw [isMinAP_iff]
  intro Γ _ _ _ _ _ φ _ g₀
  by_contra hg₀
  obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) (φ g₀) 1 hg₀
  obtain ⟨d, π, hπ, hu, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  let E := EuclideanSpace ℂ (Fin d)
  let SLnK := Matrix.SpecialLinearGroup (Fin n) K
  let ψ : SLnK →* (E →L[ℂ] E) := π.toMonoidHom.comp φ
  have hψ_ne : ψ g₀ ≠ 1 := fun h1 ↦ hne (by
    change π (φ g₀) = 1 at h1
    rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, h1, map_one])
  by_cases hker : ψ.ker ≤ Subgroup.center SLnK
  · let i0 : Fin n := ⟨0, by omega⟩
    let j0 : Fin n := ⟨1, by omega⟩
    have hij : i0 ≠ j0 := fun h ↦ by
      have := congrArg Fin.val h
      simp [i0, j0] at this
    let transv : K → Matrix.SpecialLinearGroup (Fin n) K :=
      Matrix.SpecialLinearGroup.transvection hij
    let gMap : K → (E →L[ℂ] E) := fun b ↦ ψ (transv b)
    have hgMap_mem : ∀ b : K, gMap b ∈ Set.range π := fun b ↦ ⟨φ (transv b), rfl⟩
    have hgMap_zero : gMap 0 = 1 := by
      dsimp [gMap, transv]
      rw [Matrix.SpecialLinearGroup.transvection_coeff_zero hij, map_one]
    have hgMap_add : ∀ b₁ b₂ : K, gMap (b₁ + b₂) = gMap b₁ * gMap b₂ := fun b₁ b₂ ↦ by
      dsimp [gMap, transv]
      rw [Matrix.SpecialLinearGroup.transvection_add hij b₁ b₂, map_mul]
    have hmul_sub_eq : ∀ a b : K,
        gMap (a - b) - 1 = (gMap a - gMap b) * π (φ (transv b))⁻¹ := fun a b ↦ by
      have hpi : π (φ (transv b)) * π (φ (transv b))⁻¹ = 1 := by
        rw [← map_mul π, mul_inv_cancel, map_one]
      have htr : transv (a - b) = transv a * (transv b)⁻¹ := by
        dsimp only [transv]
        rw [sub_eq_add_neg, Matrix.SpecialLinearGroup.transvection_add hij,
          Matrix.SpecialLinearGroup.transvection_inv hij]
      change π (φ (transv (a - b))) - 1 =
        (π (φ (transv a)) - π (φ (transv b))) * π (φ (transv b))⁻¹
      rw [htr, map_mul φ, map_inv φ, map_mul π, sub_mul, hpi]
    have hgMap_inj : Injective gMap := fun b₁ b₂ heq ↦ by
      have hdiff1 : transv (b₁ - b₂) ∈ ψ.ker := by
        rw [MonoidHom.mem_ker]
        have heq' : gMap b₁ = gMap b₂ := heq
        have hs := hmul_sub_eq b₁ b₂
        rw [heq', sub_self, zero_mul, sub_eq_zero] at hs
        exact hs
      have hcent := hker hdiff1
      have h0 : b₁ - b₂ = 0 :=
        (Matrix.SpecialLinearGroup.transvection_mem_center_iff hij _).mp hcent
      exact sub_eq_zero.mp h0
    have hconj_norm : ∀ u r : K, ‖gMap (u ^ 2 * r) - 1‖ ≤ ‖gMap r - 1‖ := fun u r ↦ by
      by_cases hu0 : u = 0
      · rw [hu0, zero_pow (by decide), zero_mul, hgMap_zero, sub_self, norm_zero]
        exact norm_nonneg _
      · let D := Matrix.SpecialLinearGroup.diag2n hij u hu0
        have hcomm_rel := Matrix.SpecialLinearGroup.commutatorElement_diag2n_transvection
          hij u hu0 r
        have hconj : D * transv r * D⁻¹ = transv (u ^ 2 * r) := by
          have hmul := congrArg (· * transv r) hcomm_rel
          rw [commutatorElement_def, mul_assoc (D * transv r * D⁻¹), inv_mul_cancel, mul_one,
            ← Matrix.SpecialLinearGroup.transvection_add hij] at hmul
          have hring : r * (u ^ 2 - 1) + r = u ^ 2 * r := by ring
          rw [hring] at hmul
          exact hmul
        have hsub : gMap (u ^ 2 * r) - 1 =
            π (φ D) * (gMap r - 1) * π (φ D)⁻¹ := by
          have hpi : π (φ D) * π (φ D)⁻¹ = 1 := by
            rw [← map_mul π, mul_inv_cancel, map_one]
          change ψ (transv (u ^ 2 * r)) - 1 =
            π (φ D) * (ψ (transv r) - 1) * π (φ D)⁻¹
          rw [← hconj, map_mul ψ, map_mul ψ]
          simp only [ψ, MonoidHom.comp_apply, map_inv φ]
          rw [mul_sub, sub_mul, mul_one, hpi]
          rfl
        rw [hsub, norm_mul_right_unitary hu (φ D)⁻¹, norm_mul_left_unitary hu (φ D)]
    by_cases h2 : (2 : K) = 0
    · obtain ⟨q₁, q₂, hq_ne, hlt⟩ := exists_distinct_norm_sub_lt_of_infinite
        (isCompact_range hπ) gMap hgMap_mem (ε := 1 / (2 : ℝ) ^ 2) (by positivity)
      let r := q₁ - q₂
      have hr_ne : r ≠ 0 := sub_ne_zero.mpr hq_ne
      have hdiff_norm : ‖gMap r - 1‖ < 1 / (2 : ℝ) ^ 2 := by
        rw [show r = q₁ - q₂ from rfl, hmul_sub_eq q₁ q₂,
          norm_mul_right_unitary hu (φ (transv q₂))⁻¹]
        exact hlt
      have hsq : gMap r ^ 2 = 1 := by
        rw [pow_two, ← hgMap_add, ← two_mul r, h2, zero_mul, hgMap_zero]
      have h1 := eq_one_of_pow_eq_one_of_norm_sub_lt (by decide : 2 ≤ 2) (gMap r) hsq hdiff_norm
      exact hr_ne (hgMap_inj (h1.trans hgMap_zero.symm))
    · let δ := ‖gMap 1 - 1‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦
        one_ne_zero (hgMap_inj (h1.trans hgMap_zero.symm)))
      obtain ⟨q₁, q₂, hq_ne, hlt⟩ := exists_distinct_norm_sub_lt_of_infinite
        (isCompact_range hπ) gMap hgMap_mem (ε := δ / 2) (half_pos hδ_pos)
      let r := q₁ - q₂
      have hr_ne : r ≠ 0 := sub_ne_zero.mpr hq_ne
      have hdiff_norm : ‖gMap r - 1‖ < δ / 2 := by
        rw [show r = q₁ - q₂ from rfl, hmul_sub_eq q₁ q₂,
          norm_mul_right_unitary hu (φ (transv q₂))⁻¹]
        exact hlt
      let u := (r⁻¹ + 1) / 2
      let v0 := (r⁻¹ - 1) / 2
      have huv : u ^ 2 * r - v0 ^ 2 * r = 1 := by
        dsimp [u, v0]
        field_simp [hr_ne, h2]
        ring
      have hg1_split : gMap 1 - 1 =
          (gMap (u ^ 2 * r) - gMap (v0 ^ 2 * r)) * π (φ (transv (v0 ^ 2 * r)))⁻¹ := by
        rw [← huv, hmul_sub_eq]
      have hδ_lt : δ < δ := by
        calc δ = ‖gMap 1 - 1‖ := rfl
          _ = ‖gMap (u ^ 2 * r) - gMap (v0 ^ 2 * r)‖ := by
              rw [hg1_split, norm_mul_right_unitary hu (φ (transv (v0 ^ 2 * r)))⁻¹]
          _ = ‖(gMap (u ^ 2 * r) - 1) - (gMap (v0 ^ 2 * r) - 1)‖ := by
              congr 1; abel
          _ ≤ ‖gMap (u ^ 2 * r) - 1‖ + ‖gMap (v0 ^ 2 * r) - 1‖ := norm_sub_le _ _
          _ ≤ ‖gMap r - 1‖ + ‖gMap r - 1‖ := add_le_add (hconj_norm u r) (hconj_norm v0 r)
          _ < δ / 2 + δ / 2 := add_lt_add hdiff_norm hdiff_norm
          _ = δ := add_halves δ
      exact (lt_irrefl δ) hδ_lt
  · obtain ⟨a, ha_not⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
    have ha0 : a ≠ 0 := ha_not.1
    have hasq : a ^ 2 ≠ 1 := fun hsq ↦ by
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · exact ha_not.2.1 rfl
      · exact ha_not.2.2 rfl
    have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hperf : commutator SLnK = ⊤ := Matrix.SpecialLinearGroup.commutator_eq_top ha0 hasq
    have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) :=
      Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one ha0 hasq
    let q := QuotientGroup.mk' (Subgroup.center SLnK)
    have hmap_ne : ψ.ker.map q ≠ ⊥ := fun hbot ↦ hker fun x hx ↦ by
      have hqx : q x = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem q hx)
      exact (QuotientGroup.eq_one_iff x).mp hqx
    have _ : (ψ.ker.map q).Normal :=
      Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
    have hmap_top : ψ.ker.map q = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hmap_ne
    have hsup : ψ.ker ⊔ Subgroup.center SLnK = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hg_map : q g ∈ ψ.ker.map q := hmap_top ▸ Subgroup.mem_top (q g)
      obtain ⟨y, hy_ker, hyq⟩ := Subgroup.mem_map.mp hg_map
      have hz : y⁻¹ * g ∈ Subgroup.center SLnK := (QuotientGroup.eq_one_iff (y⁻¹ * g)).mp <| by
        change q (y⁻¹ * g) = 1
        rw [map_mul, map_inv, hyq, inv_mul_cancel]
      have hprod : g = y * (y⁻¹ * g) := (mul_inv_cancel_left y g).symm
      rw [hprod]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hy_ker) (Subgroup.mem_sup_right hz)
    have hker_top : ψ.ker = ⊤ := eq_top_of_normal_sup_center_eq_top ψ.ker hsup hperf
    have hm : g₀ ∈ ψ.ker := hker_top ▸ Subgroup.mem_top g₀
    exact hψ_ne (MonoidHom.mem_ker.mp hm)

/-- For $n \ge 2$ and any infinite field $K$, the projective special linear group
$\mathrm{PSL}(n, K)$ equipped with any topology is minimally almost periodic (`IsMinAP`). -/
theorem isMinAP_projectiveSpecialLinearGroup (n : ℕ) (hn : 2 ≤ n) (K : Type u) [Field K]
    [Infinite K] [TopologicalSpace (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)] :
    IsMinAP (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) := by
  rw [isMinAP_iff]
  intro Γ _ _ _ _ _ φ _ x
  let SLnK := Matrix.SpecialLinearGroup (Fin n) K
  let topSL : TopologicalSpace SLnK := ⊥
  let _ := topSL
  have _ : DiscreteTopology SLnK := ⟨rfl⟩
  let q : SLnK →* Matrix.ProjectiveSpecialLinearGroup (Fin n) K :=
    QuotientGroup.mk' (Subgroup.center SLnK)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N := Subgroup.center SLnK) x
  exact isMinAP_iff.mp (isMinAP_specialLinearGroup n hn K) Γ (φ.comp q)
    continuous_of_discreteTopology g

/-- For $n \ge 2$ and a countably infinite field $K$, $\overline{0}$ and $\overline{1}$ are the
only distal points in $(2^{\mathrm{SL}(n, K)}, \mathrm{SL}(n, K))$. -/
theorem isDistalPoint_bernoulliShift_specialLinearGroup (n : ℕ) (hn : 2 ≤ n) (K : Type u)
    [Field K] [Infinite K] [Countable K] :
    {x : BernoulliShift (Matrix.SpecialLinearGroup (Fin n) K) |
      IsDistalPoint (Matrix.SpecialLinearGroup (Fin n) K) x} =
    {constZero (Matrix.SpecialLinearGroup (Fin n) K),
     constOne (Matrix.SpecialLinearGroup (Fin n) K)} := by
  let SLnK := Matrix.SpecialLinearGroup (Fin n) K
  have _ : Countable (Matrix (Fin n) (Fin n) K) :=
    (show Injective (fun (M : Matrix (Fin n) (Fin n) K) i j ↦ M i j) from
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j).countable
  have _ : Countable SLnK := Subtype.val_injective.countable
  let topSL : TopologicalSpace SLnK := ⊥
  let _ := topSL
  have _ : DiscreteTopology SLnK := ⟨rfl⟩
  exact ((thm_sec6_minAP_tfae SLnK).out 1 2).mp (isMinAP_specialLinearGroup n hn K)

/-- For $n \ge 2$ and a countably infinite field $K$, $\overline{0}$ and $\overline{1}$ are the
only distal points in $(2^{\mathrm{PSL}(n, K)}, \mathrm{PSL}(n, K))$. -/
theorem isDistalPoint_bernoulliShift_projectiveSpecialLinearGroup (n : ℕ) (hn : 2 ≤ n)
    (K : Type u) [Field K] [Infinite K] [Countable K] :
    {x : BernoulliShift (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) |
      IsDistalPoint (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) x} =
    {constZero (Matrix.ProjectiveSpecialLinearGroup (Fin n) K),
     constOne (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)} := by
  let SLnK := Matrix.SpecialLinearGroup (Fin n) K
  let PSLnK := Matrix.ProjectiveSpecialLinearGroup (Fin n) K
  have _ : Countable (Matrix (Fin n) (Fin n) K) :=
    (show Injective (fun (M : Matrix (Fin n) (Fin n) K) i j ↦ M i j) from
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j).countable
  have _ : Countable SLnK := Subtype.val_injective.countable
  have _ : Countable PSLnK := (QuotientGroup.mk'_surjective (N := Subgroup.center SLnK)).countable
  let topPSL : TopologicalSpace PSLnK := ⊥
  let _ := topPSL
  have _ : DiscreteTopology PSLnK := ⟨rfl⟩
  exact ((thm_sec6_minAP_tfae PSLnK).out 1 2).mp (isMinAP_projectiveSpecialLinearGroup n hn K)

end Papers.arxiv_2607_26446
