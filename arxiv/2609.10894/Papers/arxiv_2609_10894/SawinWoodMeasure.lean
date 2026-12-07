module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel
public import Papers.arxiv_2609_10894.SawinWoodFormula

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Sawin–Wood Limit, Corank Tail Bound, and Local Cohen–Lenstra Convergence

Asymptotic convergence of the uniform matrix cokernel law to the local Cohen–Lenstra measure
$\mu_u$ in total variation for all $u \ge 0$, uniform corank tail bounds, and the realizable
cokernel subtype `RealizableCoker`.

## Main declarations

* Sawin–Wood asymptotic limit, uniform corank tail bound, and total-variation convergence:
  `Papers.arxiv_2609_10894.minGenCountClass`,
  `Papers.arxiv_2609_10894.minGenCountClass_modClass`,
  `Papers.arxiv_2609_10894.finite_finModIsoClass_minGenCountClass_lt`,
  `Papers.arxiv_2609_10894.multipliable_one_sub_inv_residueCard_pow`,
  `Papers.arxiv_2609_10894.tendsto_prod_Icc_one_sub_inv_residueCard_pow`,
  `Papers.arxiv_2609_10894.quarter_le_prod_range_one_sub`,
  `Papers.arxiv_2609_10894.quarter_le_tprod_one_sub`,
  `Papers.arxiv_2609_10894.tendsto_uniform_coker_apply_singleton`,
  `Papers.arxiv_2609_10894.uniformFinMeasure_matrixCoker_minGenCount_ge_le`,
  `Papers.arxiv_2609_10894.uniformFinMeasure_matrixCoker_minGenCount_ge_le_four_mul`,
  `Papers.arxiv_2609_10894.isProbabilityMeasure_cohenLenstraLocalMeasure`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_uniform_coker`,
  `Papers.arxiv_2609_10894.tendsto_probTvDist_cokerCornerProcess`.
* Realizable cokernel subtype:
  `Papers.arxiv_2609_10894.RealizableCoker`, `Papers.arxiv_2609_10894.cokerZero`,
  `Papers.arxiv_2609_10894.cokerDimDiff_add_nonneg_of_matrixCoker`,
  `Papers.arxiv_2609_10894.exists_matrixCoker_eq_of_realizableCoker`,
  `Papers.arxiv_2609_10894.cohenLenstraRealizableMeasure`,
  `Papers.arxiv_2609_10894.cohenLenstraRealizableMeasure_real_singleton_pos`,
  `Papers.arxiv_2609_10894.instIsProbabilityMeasureCohenLenstraRealizableMeasure`,
  `Papers.arxiv_2609_10894.cohenLenstraRealizableMeasure_map_val`.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`), Section 1:

* Equation (1.3) (lines 149–158, and Sawin–Wood Lemmas 6.6–6.7): asymptotic limit
  `tendsto_uniform_coker_apply_singleton`, probability-measure normalization
  `isProbabilityMeasure_cohenLenstraLocalMeasure`, and total-variation convergence
  `tendsto_probTvDist_uniform_coker`, proved under standard Lean axioms for all $u \ge 0$
  (including $u = 0$).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix TensorProduct Topology

namespace Papers.arxiv_2609_10894

private noncomputable def surjFinFunEquivSpan (R₀ B₀ : Type*) [CommRing R₀]
    [AddCommGroup B₀] [Module R₀ B₀] (m : ℕ) :
    {f : (Fin m → R₀) →ₗ[R₀] B₀ // Function.Surjective f} ≃
      {w : Fin m → B₀ // Submodule.span R₀ (Set.range w) = ⊤} where
  toFun := fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f (Pi.single i 1), by
    rw [← Fintype.range_linearCombination]
    have heq : Fintype.linearCombination R₀ (fun i ↦ f (Pi.single i 1)) = f :=
      (Pi.basisFun R₀ (Fin m)).ext fun i ↦ by simp [Pi.basisFun_apply]
    rwa [heq, LinearMap.range_eq_top]⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨Fintype.linearCombination R₀ w, by
    rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| (Pi.basisFun R₀ (Fin m)).ext fun i ↦ by
    simp [Pi.basisFun_apply]
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp

private def funLeftCastLE (R₀ : Type*) [CommRing R₀] {m k : ℕ} (h : k ≤ m) :
    (Fin m → R₀) →ₗ[R₀] (Fin k → R₀) := LinearMap.funLeft R₀ R₀ (Fin.castLE h)

private lemma funLeftCastLE_surjective (R₀ : Type*) [CommRing R₀] {m k : ℕ} (h : k ≤ m) :
    Function.Surjective (funLeftCastLE R₀ h) := fun y ↦
  ⟨fun i ↦ if hi : i.1 < k then y ⟨i.1, hi⟩ else 0, by ext j; simp [funLeftCastLE, j.2]⟩

private noncomputable def finFunTensorEquiv (R : Type*) [CommRing R] [IsLocalRing R] (k : ℕ) :
    (IsLocalRing.ResidueField R ⊗[R] (Fin k → R))
      ≃ₗ[IsLocalRing.ResidueField R] (Fin k → IsLocalRing.ResidueField R) :=
  TensorProduct.piScalarRight R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R) (Fin k)

private lemma uniformFinMeasure_real_setOf {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (E : Set α) :
    (uniformFinMeasure α).real E = (Nat.card {x : α // x ∈ E} : ℝ) / (Nat.card α : ℝ) := by
  have hE_fin : E.Finite := Set.toFinite E
  let _ : Fintype E := hE_fin.fintype
  rw [measureReal_def, uniformFinMeasure_apply hE_fin.measurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card,
    Set.encard_eq_coe_toFinset_card E, ENat.toENNReal_coe, ENNReal.toReal_natCast, inv_mul_eq_div,
    Set.toFinset_card E, ← Nat.card_eq_fintype_card]

private lemma prod_sub_pow_eq (q : ℝ) (hq : 0 < q) (m k : ℕ) (hkm : k ≤ m) :
    (q ^ k)⁻¹ ^ m * ∏ j ∈ Finset.range k, (q ^ m - q ^ j) =
      ∏ j ∈ Finset.range k, (1 - q⁻¹ ^ (m - j)) := by
  have hq0 : q ≠ 0 := hq.ne'
  rw [show (q ^ k)⁻¹ ^ m = ∏ _j ∈ Finset.range k, (q ^ m)⁻¹ by
    rw [Finset.prod_const, Finset.card_range, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul,
      mul_comm k m], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hsplit : m = (m - j) + j :=
    (Nat.sub_add_cancel ((Finset.mem_range.mp hj).trans_le hkm).le).symm
  rw [mul_sub, inv_mul_cancel₀ (pow_ne_zero m hq0)]
  congr 1; nth_rw 1 [hsplit]
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hq0), mul_one, inv_pow]

private lemma prod_nat_cast_sub_eq (q m k : ℕ) (hq : 0 < q) (hkm : k ≤ m) :
    ∏ j ∈ Finset.range k, ((q ^ m - q ^ j : ℕ) : ℝ) =
      (q : ℝ) ^ (k * m) * ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (m - j)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcast : ∏ j ∈ Finset.range k, ((q ^ m - q ^ j : ℕ) : ℝ) =
      ∏ j ∈ Finset.range k, ((q : ℝ) ^ m - (q : ℝ) ^ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((Finset.mem_range.mp hj).trans_le hkm).le)]
      push_cast; rfl
  rw [hcast, ← prod_sub_pow_eq (q : ℝ) hq_pos m k hkm, inv_pow, ← pow_mul]
  field_simp [hq_pos.ne']

private lemma prod_range_sub_eq_prod_Icc {α : Type*} [CommMonoid α] (f : ℕ → α)
    (a N : ℕ) (haN : a ≤ N) :
    ∏ j ∈ Finset.range (N - a), f (N - j) = ∏ i ∈ Finset.Icc (a + 1) N, f i :=
  Finset.prod_bij (fun j _ ↦ N - j)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N j⟩)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      exact ⟨N - i, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_range_sub_self_eq {α : Type*} [CommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∏ j ∈ Finset.range m, f (m - j) = ∏ j ∈ Finset.range m, f (j + 1) := by
  rw [show ∏ j ∈ Finset.range m, f (m - j) = ∏ j ∈ Finset.range (m - 0), f (m - j) by simp,
    prod_range_sub_eq_prod_Icc f 0 m (Nat.zero_le m)]
  refine (Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, hj⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel h1⟩)
    (fun _ _ ↦ rfl)).symm

/-! ### 1. Sawin–Wood limit, uniform corank tail bound, and total-variation convergence -/

section SawinWoodLimit

/-- Descend `minGenCount` to `FinModIsoClass R`. -/
noncomputable def minGenCountClass (R : Type*) [CommRing R] [IsLocalRing R]
    (c : FinModIsoClass R) : ℕ :=
  Quotient.liftOn c (fun p ↦ minGenCount R ((Fin p.1 → R) ⧸ p.2))
    (fun _ _ ⟨e⟩ ↦ minGenCount_congr R e)

/-- Evaluating `minGenCountClass` on `modClass R A` recovers `minGenCount R A`. -/
@[simp, grind =]
theorem minGenCountClass_modClass (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    minGenCountClass R (modClass R A) = minGenCount R A := by
  obtain ⟨f, hf⟩ := exists_surjective_fin_fun_of_finite R A
  let e := f.quotKerEquivOfSurjective hf
  have hmod : modClass R A = Quotient.mk (finModSetoid R) ⟨minGenCount R A, LinearMap.ker f⟩ := by
    rw [← modClass_quotient_mk R (LinearMap.ker f), modClass_eq_iff]; exact ⟨e.symm⟩
  rw [hmod]
  dsimp only [minGenCountClass]
  rw [Quotient.liftOn_mk]
  exact minGenCount_congr R e

/-- For every `m : ℕ`, there are only finitely many isomorphism classes of finite `R`-modules
with `minGenCountClass R c < m`. -/
theorem finite_finModIsoClass_minGenCountClass_lt (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (m : ℕ) :
    Finite {c : FinModIsoClass R // minGenCountClass R c < m} := by
  let Φ : Submodule R (Fin m → R) → FinModIsoClass R :=
    fun K ↦ Quotient.mk (finModSetoid R) ⟨m, K⟩
  have : Finite (Submodule R (Fin m → R)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let hsub : {c : FinModIsoClass R // minGenCountClass R c < m} → Set.range Φ := fun ⟨c, hc⟩ ↦
    ⟨c, by
      revert hc; refine Quotient.inductionOn c fun p hp ↦ ?_
      let A := (Fin p.1 → R) ⧸ p.2
      have hfinA : Finite A := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
      obtain ⟨f₀, hf₀⟩ := exists_surjective_fin_fun_of_finite R A
      let f := f₀ ∘ₗ funLeftCastLE R (Nat.le_of_lt hp)
      refine ⟨LinearMap.ker f, ?_⟩
      change Quotient.mk (finModSetoid R) ⟨m, LinearMap.ker f⟩ = Quotient.mk (finModSetoid R) p
      rw [Quotient.eq (r := finModSetoid R)]
      exact ⟨f.quotKerEquivOfSurjective (hf₀.comp (funLeftCastLE_surjective R (Nat.le_of_lt hp)))⟩⟩
  have : Finite (Set.range Φ) := (Set.finite_range Φ).to_subtype
  exact Finite.of_injective hsub fun _ _ hab ↦
    Subtype.ext (congrArg (Subtype.val : Set.range Φ → FinModIsoClass R) hab)

private noncomputable def truncClassFinset (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (m : ℕ) : Finset (FinModIsoClass R) :=
  let _ : Fintype {c : FinModIsoClass R // minGenCountClass R c < m} :=
    @Fintype.ofFinite _ (finite_finModIsoClass_minGenCountClass_lt R m)
  @Finset.image _ _ (Classical.decEq _) Subtype.val
    (Finset.univ : Finset {c : FinModIsoClass R // minGenCountClass R c < m})

private lemma mem_truncClassFinset (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] (m : ℕ)
    (c : FinModIsoClass R) : c ∈ truncClassFinset R m ↔ minGenCountClass R c < m := by
  dsimp only [truncClassFinset]
  simp

/-- The infinite product `∏' i, (1 - q⁻¹ ^ (a + i))` converges for every `a : ℕ`. -/
theorem multipliable_one_sub_inv_residueCard_pow (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (a : ℕ) :
    Multipliable (fun i : ℕ ↦ 1 - (residueCard R : ℝ)⁻¹ ^ (a + i)) := by
  have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
  refine multipliable_one_sub_of_summable <|
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left _).congr
      fun i ↦ by rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _), pow_add]

/-- Convergence of the finite product `∏ i ∈ Icc (a + u + 1).toNat (n + u), (1 - q⁻¹ ^ i)` to its
infinite product limit as `n → ∞`. -/
theorem tendsto_prod_Icc_one_sub_inv_residueCard_pow (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (a : ℤ) (u : ℕ) (ha : 0 ≤ a + (u : ℤ)) :
    Tendsto
        (fun n ↦ ∏ i ∈ Finset.Icc (a + (u : ℤ) + 1).toNat (n + u),
          (1 - (residueCard R : ℝ)⁻¹ ^ i))
        atTop
        (𝓝 (∏' i : ℕ, (1 - (residueCard R : ℝ)⁻¹ ^ ((a + (u : ℤ) + 1).toNat + i)))) := by
  set b := (a + (u : ℤ) + 1).toNat
  have hb_eq : (b : ℤ) = a + (u : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
  have hprod : ∀ n : ℕ, b ≤ n →
      (∏ i ∈ Finset.range (n + u + 1 - b),
        (1 - (residueCard R : ℝ)⁻¹ ^ (b + i))) =
      ∏ i ∈ Finset.Icc b (n + u), (1 - (residueCard R : ℝ)⁻¹ ^ i) := fun n hn ↦
    Finset.prod_bij (fun i _ ↦ b + i)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right b i, by omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact ⟨j - b, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  refine ((multipliable_one_sub_inv_residueCard_pow R b).tendsto_prod_tprod_nat.comp
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + b, fun n hn ↦ by omega⟩ :
      Tendsto (fun n : ℕ ↦ n + u + 1 - b) atTop atTop)).congr'
    (eventually_atTop.mpr ⟨b, fun n hn ↦ hprod n hn⟩)

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)))
      (sub_nonneg.mpr (ha1 x (Finset.mem_insert_self x s)))
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    nlinarith [ha0 x (Finset.mem_insert_self x s),
      Finset.sum_nonneg (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))]

/-- Uniform positive lower bound `1 / 4 ≤ ∏ j ∈ Finset.range m, (1 - q⁻¹ ^ (j + 1))`. -/
theorem quarter_le_prod_range_one_sub (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (m : ℕ) : (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - (residueCard R : ℝ)⁻¹ ^ (j + 1)) := by
  have hq : (2 : ℝ) ≤ (residueCard R : ℝ) := by
    have : 2 ≤ residueCard R := one_lt_residueCard R; exact_mod_cast this
  have hr_nonneg : 0 ≤ (residueCard R : ℝ)⁻¹ := by positivity
  have hr_le_half : (residueCard R : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hq
  cases m with
  | zero => simp; norm_num
  | succ m =>
    rw [Finset.prod_range_succ']
    have hfirst : (1 / 2 : ℝ) ≤ 1 - (residueCard R : ℝ)⁻¹ ^ (0 + 1) := by
      simp only [zero_add, pow_one]; linarith
    have hweier := prod_one_sub_ge_one_sub_sum (Finset.range m)
      (fun j ↦ (residueCard R : ℝ)⁻¹ ^ (j + 1 + 1)) (fun _ _ ↦ pow_nonneg hr_nonneg _)
      (fun _ _ ↦ pow_le_one₀ hr_nonneg (hr_le_half.trans (by norm_num)))
    have hsum_le : ∑ j ∈ Finset.range m, (residueCard R : ℝ)⁻¹ ^ (j + 1 + 1) ≤ 1 / 2 := calc
      _ ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1 + 1) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nonneg hr_le_half _
      _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (1 / 4 : ℝ) * 2 := by
          gcongr
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m]
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
      _ = 1 / 2 := by norm_num
    nlinarith

/-- Uniform positive lower bound `1 / 4 ≤ ∏' i, (1 - q⁻¹ ^ (a + i))` for `1 ≤ a`. -/
theorem quarter_le_tprod_one_sub (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    {a : ℕ} (ha : 1 ≤ a) :
    (1 / 4 : ℝ) ≤ ∏' i : ℕ, (1 - (residueCard R : ℝ)⁻¹ ^ (a + i)) := by
  refine ge_of_tendsto (multipliable_one_sub_inv_residueCard_pow R a).tendsto_prod_tprod_nat
    (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
  have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
  have hr_nonneg : 0 ≤ (residueCard R : ℝ)⁻¹ := by positivity
  have hr_le : (residueCard R : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hq.le
  have hsplit : Finset.range (a - 1 + N) =
      Finset.range (a - 1) ∪ (Finset.range N).image (fun i ↦ a - 1 + i) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hj
      by_cases hjlt : j < a - 1
      · exact Or.inl hjlt
      · exact Or.inr ⟨j - (a - 1), by omega, by omega⟩
    · rintro (hj | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (a - 1)) ((Finset.range N).image (fun i ↦ a - 1 + i)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_range] at hj1
    rcases Finset.mem_image.mp hj2 with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi; omega
  have hhead_le := Finset.prod_le_one₀ (f := fun j ↦ 1 - (residueCard R : ℝ)⁻¹ ^ (j + 1))
    (s := Finset.range (a - 1))
    (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr_le))
    (fun _ _ ↦ sub_le_self _ (pow_nonneg hr_nonneg _))
  have htail_nonneg : 0 ≤ ∏ i ∈ Finset.range N, (1 - (residueCard R : ℝ)⁻¹ ^ (a - 1 + i + 1)) :=
    Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hr_nonneg hr_le)
  calc (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range (a - 1 + N), (1 - (residueCard R : ℝ)⁻¹ ^ (j + 1)) :=
        quarter_le_prod_range_one_sub R (a - 1 + N)
    _ = (∏ j ∈ Finset.range (a - 1), (1 - (residueCard R : ℝ)⁻¹ ^ (j + 1))) *
          ∏ i ∈ Finset.range N, (1 - (residueCard R : ℝ)⁻¹ ^ (a - 1 + i + 1)) := by
        rw [hsplit, Finset.prod_union hdisj,
          Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    _ ≤ 1 * ∏ i ∈ Finset.range N, (1 - (residueCard R : ℝ)⁻¹ ^ (a - 1 + i + 1)) :=
        mul_le_mul_of_nonneg_right hhead_le htail_nonneg
    _ = ∏ i ∈ Finset.range N, (1 - (residueCard R : ℝ)⁻¹ ^ (a + i)) := by
        rw [one_mul]; exact Finset.prod_congr rfl fun i _ ↦ by
          rw [show a - 1 + i + 1 = a + i by omega]

/-- Real singleton mass of `cohenLenstraLocalMeasure R u`. -/
@[simp]
theorem cohenLenstraLocalMeasure_real_singleton (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (c : FinModIsoClass R) :
    (cohenLenstraLocalMeasure R u).real {c} = cohenLenstraLocalWeightClass R u c := by
  rw [measureReal_def, cohenLenstraLocalMeasure_apply_singleton,
    ENNReal.toReal_ofReal (cohenLenstraLocalWeightClass_nonneg R u c)]

/-- Positivity criterion for `cohenLenstraLocalWeight R u A`. -/
theorem cohenLenstraLocalWeight_pos_iff (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    0 < cohenLenstraLocalWeight R u A ↔ 0 ≤ cokerDimDiff R A + (u : ℤ) := by
  rw [cohenLenstraLocalWeight_def]
  split_ifs with h
  · have hA : (0 : ℝ) < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos (α := A)
    have hAut : (0 : ℝ) < (Nat.card (A ≃ₗ[R] A) : ℝ) := by
      have : Finite (A ≃ₗ[R] A) := Finite.of_injective (fun e ↦ (e : A → A)) DFunLike.coe_injective
      have : Nonempty (A ≃ₗ[R] A) := ⟨LinearEquiv.refl R A⟩
      exact_mod_cast Nat.card_pos (α := A ≃ₗ[R] A)
    have hprod : 0 < ∏' i : ℕ,
        (1 - (residueCard R : ℝ)⁻¹ ^ ((cokerDimDiff R A + (u : ℤ) + 1).toNat + i)) :=
      lt_of_lt_of_le (by norm_num) (quarter_le_tprod_one_sub R (by omega))
    exact ⟨fun _ ↦ by omega, fun _ ↦ mul_pos (inv_pos.mpr (mul_pos (pow_pos hA u) hAut)) hprod⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hdu ↦ absurd (by omega) h⟩

/-- **Sawin–Wood asymptotic formula (Equation (1.3))** on `modClass R A`, valid for all
`u : ℕ` (including `u = 0`). -/
theorem tendsto_uniform_coker_apply_modClass (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] [Finite A] :
    Tendsto
      (fun n ↦ ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
          (fun M ↦ modClass R (matrixCoker M))).real {modClass R A})
      atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  have hmeas : ∀ n : ℕ,
      Measurable (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) :=
    fun n _ _ ↦ (Set.toFinite _).measurableSet
  have hrewrite : ∀ n : ℕ,
      ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
          (fun M ↦ modClass R (matrixCoker M))).real {modClass R A} =
        (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real
          {M | modClass R (matrixCoker M) = modClass R A} := fun n ↦ by
    rw [map_measureReal_apply (hmeas n) (measurableSet_singleton _)]; rfl
  simp_rw [hrewrite, uniformFinMeasure_matrixCoker_eq]
  by_cases hdu : 0 ≤ cokerDimDiff R A + (u : ℤ)
  · have htend1 : Tendsto
        (fun n ↦ ∏ j ∈ Finset.range (minGenCount R A), (1 - (residueCard R : ℝ)⁻¹ ^ (n - j)))
        atTop (𝓝 1) := by
      rw [show (1 : ℝ) = ∏ _j ∈ Finset.range (minGenCount R A), (1 : ℝ) by simp]
      refine tendsto_finsetProd _ fun j _ ↦ ?_
      have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
      simpa using (tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq)).comp (tendsto_sub_atTop_nat j)))
    have htend_rhs : Tendsto
        (fun n ↦ ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
          (∏ j ∈ Finset.range (minGenCount R A), (1 - (residueCard R : ℝ)⁻¹ ^ (n - j))) *
          (∏ i ∈ Finset.Icc (cokerDimDiff R A + (u : ℤ) + 1).toNat (n + u),
            (1 - (residueCard R : ℝ)⁻¹ ^ i)))
        atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
      rw [cohenLenstraLocalWeight_def, ite_eq_left (by omega)]
      simpa using ((tendsto_const_nhds.mul htend1).mul
        (tendsto_prod_Icc_one_sub_inv_residueCard_pow R (cokerDimDiff R A) u hdu))
    exact htend_rhs.congr' (eventually_atTop.mpr ⟨minGenCount R A, fun n hn ↦ by
      dsimp only; rw [ite_eq_left ⟨hn, hdu⟩]⟩)
  · rw [cohenLenstraLocalWeight_def, ite_eq_right (by omega)]
    exact tendsto_const_nhds.congr fun n ↦ (ite_eq_right (fun h ↦ hdu h.2)).symm

/-- **Sawin–Wood asymptotic formula (Equation (1.3))** on any singleton `{c}` of
`FinModIsoClass R`, valid for all `u : ℕ` (including `u = 0`). -/
theorem tendsto_uniform_coker_apply_singleton (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ)
    (c : FinModIsoClass R) :
    Tendsto
      (fun n ↦ ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
          (fun M ↦ modClass R (matrixCoker M))).real {c})
      atTop (𝓝 ((cohenLenstraLocalMeasure R u).real {c})) := by
  refine Quotient.inductionOn c fun p ↦ ?_
  let A := (Fin p.1 → R) ⧸ p.2
  have : Finite A := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
  have hmod : modClass R A = Quotient.mk (finModSetoid R) p := modClass_quotient_mk R p.2
  rw [← hmod, cohenLenstraLocalMeasure_real_singleton, cohenLenstraLocalWeightClass_modClass]
  exact tendsto_uniform_coker_apply_modClass R u A

private lemma exists_submodule_residue_le_of_le_minGenCount (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] {n u m : ℕ} (M : Matrix (Fin n) (Fin (n + u)) R)
    (hm : m ≤ minGenCount R (matrixCoker M)) :
    ∃ W : {W : Submodule (IsLocalRing.ResidueField R) (Fin n → IsLocalRing.ResidueField R) //
        Nonempty (((Fin n → IsLocalRing.ResidueField R) ⧸ W) ≃ₗ[IsLocalRing.ResidueField R]
          (Fin m → IsLocalRing.ResidueField R))},
      LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1 := by
  let k := IsLocalRing.ResidueField R; let B := matrixCoker M; have : Finite B := inferInstance
  let bB := Module.finBasisOfFinrankEq k (k ⊗[R] B) rfl
  let proj := (funLeftCastLE k hm) ∘ₗ bB.equivFun.toLinearMap
  have hproj := (funLeftCastLE_surjective k hm).comp bB.equivFun.surjective
  let Q : (Fin n → R) →ₗ[R] B := (LinearMap.range M.mulVecLin).mkQ
  let φk := proj ∘ₗ (Q.baseChange k) ∘ₗ (finFunTensorEquiv R n).symm.toLinearMap
  have hφk_surj := hproj.comp ((Q.lTensor_surjective k (Submodule.mkQ_surjective _)).comp
    (finFunTensorEquiv R n).symm.surjective)
  have hvanish : φk ∘ₗ (M.map (IsLocalRing.residue R)).mulVecLin = 0 := by
    apply (Pi.basisFun k (Fin (n + u))).ext; intro j
    have hcol : (M.map (IsLocalRing.residue R)).mulVecLin (Pi.single j 1) =
        (finFunTensorEquiv R n) (1 ⊗ₜ[R] (M.mulVecLin (Pi.single j 1))) := by
      ext i; rw [finFunTensorEquiv, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul]
      simp [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
    have hQ0 : Q (M.mulVecLin (Pi.single j 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
    simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, LinearMap.zero_apply]
    dsimp only [φk]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hcol,
      LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, hQ0, TensorProduct.tmul_zero,
      map_zero]
  exact ⟨⟨LinearMap.ker φk, ⟨φk.quotKerEquivOfSurjective hφk_surj⟩⟩, fun _ ⟨v, hv⟩ ↦
    hv ▸ LinearMap.congr_fun hvanish v⟩

private lemma card_submodules_fin_fun_field_le (k : Type*) [Field k] [Finite k] (n m : ℕ) :
    (Nat.card {W : Submodule k (Fin n → k) // Nonempty (((Fin n → k) ⧸ W) ≃ₗ[k] (Fin m → k))} :
        ℝ) ≤
      (Nat.card k : ℝ) ^ (m * n) /
        ((Nat.card k : ℝ) ^ (m * m) *
          ∏ j ∈ Finset.range m, (1 - (Nat.card k : ℝ)⁻¹ ^ (j + 1))) := by
  let _ : Fintype k := Fintype.ofFinite k
  let q := Nat.card k
  have hq_nat : q = Fintype.card k := Nat.card_eq_fintype_card
  have hmul := card_submodule_quot_equiv_mul_card_aut k n (Fin m → k)
  have hsurj_n : Nat.card {f : (Fin n → k) →ₗ[k] (Fin m → k) // Function.Surjective f} =
      ∏ j ∈ Finset.range m, (q ^ n - q ^ j) := by
    rw [Nat.card_congr (surjFinFunEquivSpan k (Fin m → k) n),
      card_surjective_fin_fun_vectorSpace k (Fin m → k) n, Module.finrank_fin_fun, hq_nat]
  have haut_m :
      Nat.card ((Fin m → k) ≃ₗ[k] (Fin m → k)) = ∏ j ∈ Finset.range m, (q ^ m - q ^ j) := by
    let e_m : ((Fin m → k) ≃ₗ[k] (Fin m → k)) ≃
        {f : (Fin m → k) →ₗ[k] (Fin m → k) // Function.Surjective f} :=
      { toFun := fun α ↦ ⟨α.toLinearMap, α.surjective⟩,
        invFun := fun ⟨f, hf⟩ ↦ LinearEquiv.ofBijective f
          ⟨Finite.injective_iff_surjective.mpr hf, hf⟩,
        left_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ rfl,
        right_inv := fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
    rw [Nat.card_congr (e_m.trans (surjFinFunEquivSpan k (Fin m → k) m)),
      card_surjective_fin_fun_vectorSpace k (Fin m → k) m, Module.finrank_fin_fun, hq_nat]
  rw [hsurj_n, haut_m] at hmul
  have hmul_r := congrArg (Nat.cast (R := ℝ)) hmul; push_cast at hmul_r
  have hnum_le : ∏ j ∈ Finset.range m, ((q ^ n - q ^ j : ℕ) : ℝ) ≤ (q : ℝ) ^ (m * n) := by
    have hnat : ∏ j ∈ Finset.range m, (q ^ n - q ^ j) ≤ ∏ _j ∈ Finset.range m, q ^ n :=
      Finset.prod_le_prod (fun _ _ ↦ Nat.sub_le _ _)
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm n m] at hnat
    have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this; exact this
  have hden_eq : ∏ j ∈ Finset.range m, ((q ^ m - q ^ j : ℕ) : ℝ) =
      (q : ℝ) ^ (m * m) * ∏ j ∈ Finset.range m, (1 - (q : ℝ)⁻¹ ^ (j + 1)) := by
    rw [prod_nat_cast_sub_eq q m m Nat.card_pos (le_refl m),
      prod_range_sub_self_eq (fun i ↦ 1 - (q : ℝ)⁻¹ ^ i) m]
  rw [← hmul_r, hden_eq] at hnum_le
  have hden_pos : 0 < (q : ℝ) ^ (m * m) * ∏ j ∈ Finset.range m, (1 - (q : ℝ)⁻¹ ^ (j + 1)) := by
    rw [← hden_eq]
    have h1q : 1 < q := by rw [hq_nat]; exact Fintype.one_lt_card
    exact Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right h1q (Finset.mem_range.mp hj)))
  exact (le_div_iff₀ hden_pos).mpr hnum_le

/-- **Uniform corank tail bound**: for all `n, u, m : ℕ`, the probability that `coker(U_{n, n+u})`
needs at least `m` generators is bounded uniformly in `n` by
`q ^ (-m * (m + u)) / ∏_{j=1}^m (1 - q ^ (-j))`. -/
theorem uniformFinMeasure_matrixCoker_minGenCount_ge_le (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (n u m : ℕ) :
    (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real
        {M | m ≤ minGenCount R (matrixCoker M)} ≤
      ((residueCard R : ℝ)⁻¹) ^ (m * (m + u)) /
        ∏ j ∈ Finset.range m, (1 - (residueCard R : ℝ)⁻¹ ^ (j + 1)) := by
  classical
  let q := residueCard R
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast residueCard_pos R
  have hden_pos : 0 < ∏ j ∈ Finset.range m, (1 - (q : ℝ)⁻¹ ^ (j + 1)) :=
    lt_of_lt_of_le (by norm_num) (quarter_le_prod_range_one_sub R m)
  by_cases hnm : n < m
  · have hempty :
        {M : Matrix (Fin n) (Fin (n + u)) R | m ≤ minGenCount R (matrixCoker M)} = ∅ := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (minGenCount_le_of_surjective R (Submodule.mkQ_surjective _)).trans_lt hnm
    rw [hempty, measureReal_empty]; exact div_nonneg (pow_nonneg (by positivity) _) hden_pos.le
  · let k := IsLocalRing.ResidueField R
    have : Finite k := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
    let _ : Fintype k := Fintype.ofFinite k
    let SubW := {W : Submodule k (Fin n → k) // Nonempty (((Fin n → k) ⧸ W) ≃ₗ[k] (Fin m → k))}
    let Φ : Matrix (Fin n) (Fin (n + u)) R →+ (Fin (n + u) → (Fin n → k)) :=
      { toFun := fun M j i ↦ IsLocalRing.residue R (M i j)
        map_zero' := by ext j i; simp, map_add' := fun _ _ ↦ by ext j i; simp }
    have hΦ_surj : Function.Surjective Φ := fun C ↦ by
      choose M hM using fun i j ↦ IsLocalRing.residue_surjective (C j i)
      exact ⟨Matrix.of M, by ext j i; exact hM i j⟩
    choose s hs using fun C : (Fin (n + u) → (Fin n → k)) ↦ hΦ_surj C
    let KΦ := {M : Matrix (Fin n) (Fin (n + u)) R // Φ M = 0}
    have hmat_total : Nat.card (Matrix (Fin n) (Fin (n + u)) R) =
        Nat.card KΦ * (q ^ n) ^ (n + u) := by
      let eMat : Matrix (Fin n) (Fin (n + u)) R ≃ (Fin (n + u) → (Fin n → k)) × KΦ :=
        { toFun := fun M ↦
            (Φ M, ⟨M - s (Φ M), by rw [map_sub, hs, sub_self]⟩)
          invFun := fun ⟨C, K⟩ ↦ s C + K.1
          left_inv := fun _ ↦ by simp [add_sub_cancel]
          right_inv := fun ⟨C, K⟩ ↦ Prod.ext (by dsimp only; rw [map_add, hs, K.2, add_zero])
            (Subtype.ext <| by dsimp only; rw [map_add, hs, K.2, add_zero, add_sub_cancel_left]) }
      rw [Nat.card_congr eMat, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin,
        Nat.card_fin, mul_comm, show Nat.card k = q from residueCard_def R]
    have hfiber : ∀ W : SubW,
        Nat.card {M : Matrix (Fin n) (Fin (n + u)) R //
            LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1} =
          Nat.card KΦ * (Nat.card W.1) ^ (n + u) := fun W ↦ by
      have hcond_iff : ∀ M : Matrix (Fin n) (Fin (n + u)) R,
          LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1 ↔
            ∀ j : Fin (n + u), Φ M j ∈ W.1 := fun M ↦ by
        rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]; rfl
      let eF : {M : Matrix (Fin n) (Fin (n + u)) R //
            LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1} ≃
          (Fin (n + u) → W.1) × KΦ :=
        { toFun := fun ⟨M, hM⟩ ↦ (fun j ↦ ⟨Φ M j, (hcond_iff M).mp hM j⟩,
            ⟨M - s (Φ M), by rw [map_sub, hs, sub_self]⟩)
          invFun := fun ⟨C, K⟩ ↦ ⟨s (fun j ↦ (C j).1) + K.1, (hcond_iff _).mpr fun j ↦ by
            rw [map_add, hs, K.2, add_zero]; exact (C j).2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [add_sub_cancel])
          right_inv := fun ⟨C, K⟩ ↦ Prod.ext
            (funext fun j ↦ Subtype.ext <| by
              change Φ (s _ + K.1) j = (C j).1; rw [map_add, hs, K.2, add_zero])
            (Subtype.ext <| by dsimp only; rw [map_add, hs, K.2, add_zero, add_sub_cancel_left]) }
      rw [Nat.card_congr eF, Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm]
    have hker_pos : (0 : ℝ) < (Nat.card KΦ : ℝ) := by
      have : Finite KΦ := Subtype.finite; have : Nonempty KΦ := ⟨⟨0, map_zero Φ⟩⟩
      exact_mod_cast Nat.card_pos (α := KΦ)
    have hfiber_prob : ∀ W : SubW,
        (Nat.card {M : Matrix (Fin n) (Fin (n + u)) R //
            LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1} : ℝ) /
          (Nat.card (Matrix (Fin n) (Fin (n + u)) R) : ℝ) = ((q : ℝ)⁻¹) ^ (m * (n + u)) :=
      fun W ↦ by
        have hW_card : Nat.card W.1 * q ^ m = q ^ n := by
          rw [show q ^ n = Nat.card (Fin n → k) by
                rw [Nat.card_fun, Nat.card_fin, ← residueCard_def],
            Submodule.card_eq_card_quotient_mul_card W.1,
            Nat.card_congr (Classical.choice W.2).toEquiv, Nat.card_fun, Nat.card_fin,
            ← residueCard_def, mul_comm]
        have hW_r : (Nat.card W.1 : ℝ) = (q : ℝ) ^ n / (q : ℝ) ^ m :=
          eq_div_of_mul_eq (pow_ne_zero m hq_pos.ne') (by exact_mod_cast hW_card)
        rw [hfiber W, hmat_total]; push_cast
        simp only [hW_r, div_pow, ← pow_mul]
        rw [mul_div_mul_left _ _ hker_pos.ne', inv_pow]
        field_simp [hq_pos.ne']
    have hSubW_card : (Nat.card SubW : ℝ) ≤ (q : ℝ) ^ (m * n) /
        ((q : ℝ) ^ (m * m) * ∏ j ∈ Finset.range m, (1 - (q : ℝ)⁻¹ ^ (j + 1))) := by
      simpa [q, residueCard_def] using card_submodules_fin_fun_field_le k n m
    let _ : Fintype SubW := @Fintype.ofFinite _
      (@Subtype.finite _ (Finite.of_injective SetLike.coe SetLike.coe_injective) _)
    let E : Set (Matrix (Fin n) (Fin (n + u)) R) := {M | m ≤ minGenCount R (matrixCoker M)}
    let F_W (W : SubW) : Finset (Matrix (Fin n) (Fin (n + u)) R) :=
      Finset.univ.filter fun M ↦ LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1
    have hE_sub : E.toFinset ⊆ Finset.univ.biUnion F_W := fun M hM ↦ by
      rw [Set.mem_toFinset] at hM
      obtain ⟨W, hW⟩ := exists_submodule_residue_le_of_le_minGenCount R M hM
      exact Finset.mem_biUnion.mpr
        ⟨W, Finset.mem_univ W, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hW⟩⟩
    have hFW_card : ∀ W : SubW, (F_W W).card =
        Nat.card {M : Matrix (Fin n) (Fin (n + u)) R //
          LinearMap.range ((M.map (IsLocalRing.residue R)).mulVecLin) ≤ W.1} := fun W ↦ by
      rw [← Fintype.card_coe (F_W W), ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun ⟨M, hM⟩ ↦ ⟨M, (Finset.mem_filter.mp hM).2⟩,
          invFun := fun ⟨M, hM⟩ ↦ ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩⟩,
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hprob_E : (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real E =
        (E.toFinset.card : ℝ) / (Nat.card (Matrix (Fin n) (Fin (n + u)) R) : ℝ) := by
      rw [uniformFinMeasure_real_setOf, Set.toFinset_card E, ← Nat.card_eq_fintype_card]
    have hsum_prob : ((∑ W : SubW, (F_W W).card : ℕ) : ℝ) /
          (Nat.card (Matrix (Fin n) (Fin (n + u)) R) : ℝ) =
        (Nat.card SubW : ℝ) * ((q : ℝ)⁻¹) ^ (m * (n + u)) := by
      rw [Nat.cast_sum, Finset.sum_div]
      simp_rw [hFW_card, hfiber_prob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
    have hcard_r : (E.toFinset.card : ℝ) ≤ ((∑ W : SubW, (F_W W).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hE_sub).trans Finset.card_biUnion_le)
    rw [hprob_E]
    refine (div_le_div_of_nonneg_right hcard_r (by positivity)).trans ?_
    rw [hsum_prob]
    refine (mul_le_mul_of_nonneg_right hSubW_card (pow_nonneg (by positivity) _)).trans_eq ?_
    dsimp only [q]
    have hq_ne : (residueCard R : ℝ) ≠ 0 := hq_pos.ne'
    have hden_ne : ∏ x ∈ Finset.range m, (1 - (1 / (residueCard R : ℝ)) ^ (x + 1)) ≠ 0 := by
      simpa [one_div] using hden_pos.ne'
    rw [inv_pow, inv_pow]
    field_simp [hq_ne, hden_ne]
    rw [← pow_add, ← pow_add, show m * n + m * (m + u) = m * m + m * (n + u) by ring]

/-- Simplified uniform corank tail bound:
`ℙ(m ≤ minGenCount R (matrixCoker U_{n,n+u})) ≤ 4 * q⁻¹ ^ m`. -/
theorem uniformFinMeasure_matrixCoker_minGenCount_ge_le_four_mul (R : Type*) [CommRing R]
    [IsLocalRing R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (n u m : ℕ) :
    (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real
        {M | m ≤ minGenCount R (matrixCoker M)} ≤ 4 * ((residueCard R : ℝ)⁻¹) ^ m := by
  refine (uniformFinMeasure_matrixCoker_minGenCount_ge_le R n u m).trans ?_
  have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
  have hr_nonneg : 0 ≤ (residueCard R : ℝ)⁻¹ := by positivity
  have hm_le : m ≤ m * (m + u) := by
    cases m with | zero => simp | succ m => exact Nat.le_mul_of_pos_right _ (by omega)
  have hpow := pow_le_pow_of_le_one hr_nonneg ((inv_le_one₀ (by positivity)).mpr hq.le) hm_le
  calc ((residueCard R : ℝ)⁻¹) ^ (m * (m + u)) /
          ∏ j ∈ Finset.range m, (1 - (residueCard R : ℝ)⁻¹ ^ (j + 1))
      ≤ ((residueCard R : ℝ)⁻¹) ^ m / (1 / 4 : ℝ) :=
        div_le_div₀ (pow_nonneg hr_nonneg _) hpow (by norm_num) (quarter_le_prod_range_one_sub R m)
    _ = 4 * ((residueCard R : ℝ)⁻¹) ^ m := by ring

private lemma uniform_coker_tail_compl_le (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (u m n : ℕ) :
    ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
        (fun M ↦ modClass R (matrixCoker M))).real
        (truncClassFinset R m : Set (FinModIsoClass R))ᶜ ≤ 4 * ((residueCard R : ℝ)⁻¹) ^ m := by
  have hmeas : Measurable (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hcompl : (truncClassFinset R m : Set (FinModIsoClass R))ᶜ =
      {c : FinModIsoClass R | m ≤ minGenCountClass R c} := by ext c; simp [mem_truncClassFinset]
  have hpre : (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) ⁻¹'
        {c | m ≤ minGenCountClass R c} = {M | m ≤ minGenCount R (matrixCoker M)} := by ext M; simp
  rw [hcompl, map_measureReal_apply hmeas (by trivial), hpre]
  exact uniformFinMeasure_matrixCoker_minGenCount_ge_le_four_mul R n u m

/-- For ALL `u : ℕ` (including `u = 0`), `cohenLenstraLocalMeasure R u` is a probability measure
on `FinModIsoClass R`. -/
theorem isProbabilityMeasure_cohenLenstraLocalMeasure (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) :
    IsProbabilityMeasure (cohenLenstraLocalMeasure R u) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace R := ⊤; let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let ν : ℕ → Measure (FinModIsoClass R) := fun n ↦
    (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map (fun M ↦ modClass R (matrixCoker M))
  let w : FinModIsoClass R → ℝ := fun c ↦ cohenLenstraLocalWeightClass R u c
  have hw_nonneg : ∀ c, 0 ≤ w c := cohenLenstraLocalWeightClass_nonneg R u
  have hfin_sum : ∀ S : Finset (FinModIsoClass R), ∑ c ∈ S, w c ≤ 1 := fun S ↦ by
    have hν_le : ∀ n : ℕ, ∑ c ∈ S, (ν n).real {c} ≤ 1 := fun n ↦ by
      have : IsProbabilityMeasure (ν n) := by dsimp only [ν]; infer_instance
      rw [sum_measureReal_singleton]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact le_of_tendsto (tendsto_finsetSum S fun c _ ↦ by
      simpa [w, ν] using tendsto_uniform_coker_apply_singleton R u c)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ hν_le n⟩)
  have hsumm : Summable w := summable_of_sum_le hw_nonneg hfin_sum
  have htsum_ge : 1 ≤ ∑' c, w c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
    have htend_tail : Tendsto (fun m : ℕ ↦ 4 * ((residueCard R : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq)).const_mul 4
    obtain ⟨m, hm_lt⟩ := (htend_tail.eventually (Iio_mem_nhds hε)).exists
    let S_m := truncClassFinset R m
    have hν_ge : ∀ n : ℕ, 1 - 4 * ((residueCard R : ℝ)⁻¹) ^ m ≤ ∑ c ∈ S_m, (ν n).real {c} :=
      fun n ↦ by
        have : IsProbabilityMeasure (ν n) := by dsimp only [ν]; infer_instance
        rw [sum_measureReal_singleton]
        have h1 : (ν n).real (S_m : Set _) + (ν n).real (S_m : Set _)ᶜ = 1 := by
          rw [measureReal_add_measureReal_compl (by trivial), probReal_univ]
        linarith [uniform_coker_tail_compl_le R u m n]
    have hSm_ge := ge_of_tendsto (tendsto_finsetSum S_m fun c _ ↦ by
      simpa [w, ν] using tendsto_uniform_coker_apply_singleton R u c)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ hν_ge n⟩)
    linarith [hsumm.sum_le_tsum S_m (fun c _ ↦ hw_nonneg c), hm_lt]
  refine ⟨?_⟩
  rw [← show (⋃ c : FinModIsoClass R, ({c} : Set (FinModIsoClass R))) = Set.univ by ext c; simp,
    measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)]
  simp_rw [cohenLenstraLocalMeasure_apply_singleton]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hsumm,
    le_antisymm (Real.tsum_le_of_sum_le hw_nonneg hfin_sum) htsum_ge, ENNReal.ofReal_one]

private lemma tsum_compl_singleton_real {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ρ : Measure α) [IsProbabilityMeasure ρ] (S : Finset α) :
    Summable (fun c ↦ ρ.real {c}) ∧
      ∑' c : ↥(S : Set α)ᶜ, ρ.real {c.1} = ρ.real (S : Set α)ᶜ := by
  have htsum_enn : ∑' c : α, ρ {c} = 1 := by
    rw [← measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ ↦ measurableSet_singleton _),
      show (⋃ c : α, ({c} : Set α)) = Set.univ by ext c; simp, measure_univ]
  have hcompl_enn : ∑' c : ↥(S : Set α)ᶜ, ρ {c.1} = ρ (S : Set α)ᶜ := by
    rw [← measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr (fun heq ↦ h (Subtype.ext heq)))
      (fun _ ↦ measurableSet_singleton _),
      show (⋃ c : ↥(S : Set α)ᶜ, ({c.1} : Set α)) = (S : Set α)ᶜ by ext c; simp]
  refine ⟨ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top), ?_⟩
  simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq (f := fun c : ↥(S : Set α)ᶜ ↦ ρ {c.1})
    (fun c ↦ measure_ne_top ρ {c.1}), hcompl_enn]

/-- **Total-variation Sawin–Wood convergence**: for ALL `u : ℕ` (including `u = 0`),
`probTvDist ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map (modClass ∘ matrixCoker))`
converges to `0` against `cohenLenstraLocalMeasure R u`. -/
theorem tendsto_probTvDist_uniform_coker (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) :
    Tendsto
      (fun n ↦ probTvDist
        ((uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
          (fun M ↦ modClass R (matrixCoker M)))
        (cohenLenstraLocalMeasure R u))
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure (cohenLenstraLocalMeasure R u) :=
    isProbabilityMeasure_cohenLenstraLocalMeasure R u
  let ν : ℕ → Measure (FinModIsoClass R) := fun n ↦
    (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map (fun M ↦ modClass R (matrixCoker M))
  let μ := cohenLenstraLocalMeasure R u
  rw [Metric.tendsto_atTop]; intro ε hε
  have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
  have htend_tail : Tendsto (fun m : ℕ ↦ 4 * ((residueCard R : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hq)).const_mul 4
  obtain ⟨m, hm_lt⟩ := (htend_tail.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists
  let S_m := truncClassFinset R m
  have hcompl_le_ν : ∀ n : ℕ, (ν n).real (S_m : Set (FinModIsoClass R))ᶜ ≤ ε / 4 := fun n ↦
    (uniform_coker_tail_compl_le R u m n).trans (le_of_lt hm_lt)
  have hcompl_le_μ : μ.real (S_m : Set (FinModIsoClass R))ᶜ ≤ ε / 4 := by
    have hμ_ge : 1 - ε / 4 ≤ μ.real (S_m : Set (FinModIsoClass R)) := by
      rw [← sum_measureReal_singleton]
      refine ge_of_tendsto
        (tendsto_finsetSum S_m fun c _ ↦ tendsto_uniform_coker_apply_singleton R u c)
        (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
      have : IsProbabilityMeasure (ν n) := by dsimp only [ν]; infer_instance
      rw [sum_measureReal_singleton]
      have h1 : (ν n).real (S_m : Set _) + (ν n).real (S_m : Set _)ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl (by trivial), probReal_univ]
      linarith [hcompl_le_ν n]
    have h1 : μ.real (S_m : Set _) + μ.real (S_m : Set _)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl (by trivial), probReal_univ]
    linarith
  have htend_fin : Tendsto (fun n ↦ ∑ c ∈ S_m, |(ν n).real {c} - μ.real {c}|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _c ∈ S_m, (0 : ℝ) by simp]
    exact tendsto_finsetSum S_m fun c _ ↦ by
      simpa [ν, μ] using ((tendsto_uniform_coker_apply_singleton R u c).sub_const (μ.real {c})).abs
  rw [Metric.tendsto_atTop] at htend_fin
  obtain ⟨N, hN⟩ := htend_fin (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probTvDist_nonneg (μ := ν n) (ν := μ))]
  have hfin_lt : ∑ c ∈ S_m, |(ν n).real {c} - μ.real {c}| < ε / 2 := by
    have hNn := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hNn
  have hsumm_diff : Summable (fun c : FinModIsoClass R ↦ |(ν n).real {c} - μ.real {c}|) :=
    summable_abs_measureReal_singleton_sub
  have hsplit : ∑' c : FinModIsoClass R, |(ν n).real {c} - μ.real {c}| =
      (∑ c ∈ S_m, |(ν n).real {c} - μ.real {c}|) +
        ∑' c : ↥(S_m : Set (FinModIsoClass R))ᶜ, |(ν n).real {c.1} - μ.real {c.1}| := by
    simpa [Function.comp_def] using
      ((S_m.hasSum _).add_compl (hsumm_diff.subtype _).hasSum).tsum_eq
  have hcompl_bound :
      ∑' c : ↥(S_m : Set (FinModIsoClass R))ᶜ, |(ν n).real {c.1} - μ.real {c.1}| ≤
        (ν n).real (S_m : Set (FinModIsoClass R))ᶜ + μ.real (S_m : Set (FinModIsoClass R))ᶜ := by
    have h1 : Summable (fun c : ↥(S_m : Set (FinModIsoClass R))ᶜ ↦ (ν n).real {c.1}) :=
      (tsum_compl_singleton_real (ν n) S_m).1.subtype _
    have h2 : Summable (fun c : ↥(S_m : Set (FinModIsoClass R))ᶜ ↦ μ.real {c.1}) :=
      (tsum_compl_singleton_real μ S_m).1.subtype _
    have hle := (hsumm_diff.subtype _).tsum_le_tsum
      (fun c ↦ (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
      (h1.add h2)
    rwa [Summable.tsum_add h1 h2, (tsum_compl_singleton_real (ν n) S_m).2,
      (tsum_compl_singleton_real μ S_m).2] at hle
  rw [probTvDist_def, tvDist_eq_tsum_abs_singleton, hsplit]
  linarith [hcompl_le_ν n, hcompl_le_μ]

/-- Total-variation convergence of the `n`-th coordinate of `cokerCornerProcess` under
`infMatrixMeasure (uniformFinMeasure R)` to `cohenLenstraLocalMeasure R u`. -/
theorem tendsto_probTvDist_cokerCornerProcess (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) :
    Tendsto
      (fun n ↦ probTvDist
        ((infMatrixMeasure (uniformFinMeasure R)).map (fun M ↦ cokerCornerProcess R u M n))
        (cohenLenstraLocalMeasure R u))
      atTop (𝓝 0) :=
  (tendsto_probTvDist_uniform_coker R u).congr fun n ↦ by
    rw [infMatrixMeasure_uniform_map_cokerCornerProcess]

end SawinWoodLimit

/-! ### 2. Realizable cokernel subtype `RealizableCoker` -/

section RealizableCoker

/-- The subtype of isomorphism classes `c : FinModIsoClass R` satisfying the realizability
condition `0 ≤ cokerDimDiffClass R c + (u : ℤ)`. -/
abbrev RealizableCoker (R : Type*) [CommRing R] [IsLocalRing R] (u : ℕ) : Type _ :=
  {c : FinModIsoClass R // 0 ≤ cokerDimDiffClass R c + (u : ℤ)}

/-- The trivial cokernel class `modClass R (Fin 0 → R)` in `RealizableCoker R u`. -/
@[expose]
noncomputable def cokerZero (R : Type*) [CommRing R] [IsLocalRing R] (u : ℕ) :
    RealizableCoker R u := ⟨modClass R (Fin 0 → R), by simp⟩

/-- The underlying `FinModIsoClass R` element of `cokerZero R u`. -/
@[simp]
theorem cokerZero_val (R : Type*) [CommRing R] [IsLocalRing R] (u : ℕ) :
    (cokerZero R u).1 = modClass R (Fin 0 → R) := rfl

noncomputable instance instInhabitedRealizableCoker (R : Type*) [CommRing R] [IsLocalRing R]
    (u : ℕ) : Inhabited (RealizableCoker R u) := ⟨cokerZero R u⟩

/-- Every `n × (n + u)` matrix cokernel satisfies `0 ≤ cokerDimDiff R (matrixCoker M) + (u : ℤ)`. -/
theorem cokerDimDiff_add_nonneg_of_matrixCoker {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n u : ℕ} (M : Matrix (Fin n) (Fin (n + u)) R) :
    0 ≤ cokerDimDiff R (matrixCoker M) + (u : ℤ) := by
  let K : Submodule R (Fin n → R) := LinearMap.range M.mulVecLin
  have hidx := minGenCount_submodule_of_quotEquiv R K (matrixCokerEquiv M).symm
  have hK_le : minGenCount R K ≤ n + u :=
    minGenCount_le_of_surjective R
      (f := M.mulVecLin.codRestrict K (LinearMap.mem_range_self M.mulVecLin))
      (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
  omega

/-- Every `c : RealizableCoker R u` is realized as `modClass R (matrixCoker M)` for an explicit
`(minGenCountClass R c.1) × (minGenCountClass R c.1 + u)` matrix `M`. -/
theorem exists_matrixCoker_eq_of_realizableCoker (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    {u : ℕ} (c : RealizableCoker R u) :
    ∃ M : Matrix (Fin (minGenCountClass R c.1)) (Fin (minGenCountClass R c.1 + u)) R,
      modClass R (matrixCoker M) = c.1 := by
  rcases c with ⟨c0, hc0⟩; dsimp only; revert hc0
  refine Quotient.inductionOn c0 fun p hp ↦ ?_
  let q₀ : FinModIsoClass R := Quotient.mk (finModSetoid R) p
  change 0 ≤ cokerDimDiffClass R q₀ + (u : ℤ) at hp
  change ∃ M : Matrix (Fin (minGenCountClass R q₀)) (Fin (minGenCountClass R q₀ + u)) R,
    modClass R (matrixCoker M) = q₀
  let A := (Fin p.1 → R) ⧸ p.2
  have : Finite A := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
  have hmod : q₀ = modClass R A := (modClass_quotient_mk R p.2).symm
  have hg : minGenCountClass R q₀ = minGenCount R A := by
    rw [hmod, minGenCountClass_modClass]
  rw [hmod, cokerDimDiffClass_modClass] at hp
  let g := minGenCount R A
  let ψ := Classical.choose (exists_surjective_fin_fun_of_finite R A)
  have hψ := Classical.choose_spec (exists_surjective_fin_fun_of_finite R A)
  have hrel : minRelCount R A ≤ g + u := by rw [cokerDimDiff_def] at hp; omega
  have hr_eq : minGenCount R (LinearMap.ker ψ) = minRelCount R A :=
    (minRelCount_eq_minGenCount_ker R hψ).symm
  obtain ⟨ρ₀, hρ₀⟩ := exists_surjective_fin_fun_of_finite R (LinearMap.ker ψ)
  let e_dom := LinearEquiv.funCongrLeft R R (finCongr hg)
  let e_col :=
    LinearEquiv.funCongrLeft R R (finCongr (by omega : minGenCountClass R q₀ + u = g + u))
  let f : (Fin (minGenCountClass R q₀ + u) → R) →ₗ[R] (Fin (minGenCountClass R q₀) → R) :=
    e_dom.toLinearMap ∘ₗ (LinearMap.ker ψ).subtype ∘ₗ ρ₀ ∘ₗ
      funLeftCastLE R (hr_eq ▸ hrel) ∘ₗ e_col.symm.toLinearMap
  let M := LinearMap.toMatrix' f
  have hrange : LinearMap.range M.mulVecLin =
      (LinearMap.ker ψ).map e_dom.toLinearMap := by
    change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' f)) = _
    rw [Matrix.toLin'_toMatrix']
    dsimp only [f]
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e_col.symm.surjective, Submodule.map_top,
      LinearMap.range_eq_top.mpr (funLeftCastLE_surjective R (hr_eq ▸ hrel)), Submodule.map_top,
      LinearMap.range_eq_top.mpr hρ₀, Submodule.map_top, Submodule.range_subtype]
  refine ⟨M, ?_⟩
  trans modClass R A
  · rw [modClass_eq_iff]
    exact ⟨(matrixCokerEquiv M).trans ((Submodule.quotEquivOfEq _ _ hrange).trans
      ((Submodule.Quotient.equiv (LinearMap.ker ψ)
        (Submodule.map e_dom.toLinearMap (LinearMap.ker ψ)) e_dom rfl).symm.trans
        (ψ.quotKerEquivOfSurjective hψ)))⟩
  · exact hmod.symm

/-- The local Cohen–Lenstra measure restricted/pulled back to `RealizableCoker R u`. -/
@[expose]
noncomputable def cohenLenstraRealizableMeasure (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) : Measure (RealizableCoker R u) :=
  (cohenLenstraLocalMeasure R u).comap Subtype.val

/-- Definitional unfolding of `cohenLenstraRealizableMeasure`. -/
theorem cohenLenstraRealizableMeasure_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) :
    cohenLenstraRealizableMeasure R u = (cohenLenstraLocalMeasure R u).comap Subtype.val := rfl

private lemma measurableEmbedding_realizableVal (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) :
    MeasurableEmbedding (Subtype.val : RealizableCoker R u → FinModIsoClass R) :=
  ⟨Subtype.coe_injective, measurable_subtype_coe, fun _ _ ↦ (Set.to_countable _).measurableSet⟩

/-- Setwise evaluation of `cohenLenstraRealizableMeasure`. -/
theorem cohenLenstraRealizableMeasure_apply (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) (s : Set (RealizableCoker R u)) :
    cohenLenstraRealizableMeasure R u s = cohenLenstraLocalMeasure R u (Subtype.val '' s) := by
  rw [cohenLenstraRealizableMeasure_def, (measurableEmbedding_realizableVal R u).comap_apply]

/-- Singleton evaluation of `cohenLenstraRealizableMeasure`. -/
@[simp]
theorem cohenLenstraRealizableMeasure_singleton (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (c : RealizableCoker R u) :
    cohenLenstraRealizableMeasure R u {c} = cohenLenstraLocalMeasure R u {c.1} := by
  rw [cohenLenstraRealizableMeasure_apply, Set.image_singleton]

/-- Real singleton mass of `cohenLenstraRealizableMeasure`. -/
@[simp]
theorem cohenLenstraRealizableMeasure_real_singleton (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (c : RealizableCoker R u) :
    (cohenLenstraRealizableMeasure R u).real {c} = (cohenLenstraLocalMeasure R u).real {c.1} := by
  rw [measureReal_def, measureReal_def, cohenLenstraRealizableMeasure_singleton]

/-- Every singleton in `RealizableCoker R u` has strictly positive Cohen–Lenstra mass. -/
theorem cohenLenstraRealizableMeasure_real_singleton_pos (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (c : RealizableCoker R u) :
    0 < (cohenLenstraRealizableMeasure R u).real {c} := by
  rcases c with ⟨c0, hc0⟩
  rw [cohenLenstraRealizableMeasure_real_singleton, cohenLenstraLocalMeasure_real_singleton]
  revert hc0; refine Quotient.inductionOn c0 fun p hp ↦ ?_
  let A := (Fin p.1 → R) ⧸ p.2
  have : Finite A := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
  have hmod : Quotient.mk (finModSetoid R) p = modClass R A := (modClass_quotient_mk R p.2).symm
  rw [hmod, cokerDimDiffClass_modClass] at hp
  change 0 < cohenLenstraLocalWeightClass R u (Quotient.mk (finModSetoid R) p)
  rw [hmod, cohenLenstraLocalWeightClass_modClass]
  exact (cohenLenstraLocalWeight_pos_iff R u A).mpr hp

private lemma cohenLenstraLocalWeightClass_eq_zero_of_not (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] {u : ℕ} {c : FinModIsoClass R} (hc : ¬ (0 ≤ cokerDimDiffClass R c + (u : ℤ))) :
    cohenLenstraLocalWeightClass R u c = 0 := by
  refine Quotient.inductionOn c (fun p hp ↦ ?_) hc
  let A := (Fin p.1 → R) ⧸ p.2
  have : Finite A := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
  have hmod : modClass R A = Quotient.mk (finModSetoid R) p := modClass_quotient_mk R p.2
  rw [← hmod, cokerDimDiffClass_modClass] at hp
  rw [← hmod, cohenLenstraLocalWeightClass_modClass, cohenLenstraLocalWeight_def,
    ite_eq_right (by omega)]

/-- `cohenLenstraRealizableMeasure R u` is a probability measure for every `u : ℕ`. -/
instance instIsProbabilityMeasureCohenLenstraRealizableMeasure (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℕ) :
    IsProbabilityMeasure (cohenLenstraRealizableMeasure R u) := by
  have : IsProbabilityMeasure (cohenLenstraLocalMeasure R u) :=
    isProbabilityMeasure_cohenLenstraLocalMeasure R u
  refine ⟨?_⟩
  rw [cohenLenstraRealizableMeasure_apply, Set.image_univ]
  let S := Set.range (Subtype.val : RealizableCoker R u → FinModIsoClass R)
  have hcompl0 : cohenLenstraLocalMeasure R u Sᶜ = 0 := by
    rw [← show (⋃ c : ↥Sᶜ, ({c.1} : Set (FinModIsoClass R))) = Sᶜ by ext c; simp,
      measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr (fun heq ↦ h (Subtype.ext heq)))
        (fun _ ↦ measurableSet_singleton _)]
    refine tsum_eq_zero_iff.mpr fun ⟨c, hc⟩ ↦ ?_
    rw [cohenLenstraLocalMeasure_apply_singleton,
      cohenLenstraLocalWeightClass_eq_zero_of_not R fun h ↦ hc ⟨⟨c, h⟩, rfl⟩, ENNReal.ofReal_zero]
  have hadd := measure_add_measure_compl (μ := cohenLenstraLocalMeasure R u) (s := S) (by trivial)
  rw [hcompl0, add_zero, measure_univ] at hadd; exact hadd

/-- Pushing `cohenLenstraRealizableMeasure R u` forward along `Subtype.val` recovers
`cohenLenstraLocalMeasure R u`. -/
theorem cohenLenstraRealizableMeasure_map_val (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) :
    (cohenLenstraRealizableMeasure R u).map Subtype.val = cohenLenstraLocalMeasure R u := by
  have : IsProbabilityMeasure (cohenLenstraLocalMeasure R u) :=
    isProbabilityMeasure_cohenLenstraLocalMeasure R u
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [Measure.map_apply (measurableEmbedding_realizableVal R u).measurable
    (measurableSet_singleton c)]
  by_cases hc : 0 ≤ cokerDimDiffClass R c + (u : ℤ)
  · rw [show (Subtype.val : RealizableCoker R u → FinModIsoClass R) ⁻¹' {c} = {⟨c, hc⟩} by
        ext x; simp [Subtype.ext_iff], cohenLenstraRealizableMeasure_singleton]
  · rw [show (Subtype.val : RealizableCoker R u → FinModIsoClass R) ⁻¹' {c} = ∅ by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; rintro rfl; exact hc x.2,
      measure_empty, cohenLenstraLocalMeasure_apply_singleton,
      cohenLenstraLocalWeightClass_eq_zero_of_not R hc, ENNReal.ofReal_zero]

end RealizableCoker

end Papers.arxiv_2609_10894
