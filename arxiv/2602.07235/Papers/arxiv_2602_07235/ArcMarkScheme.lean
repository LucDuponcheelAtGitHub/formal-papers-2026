module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.CircularColoring
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_07235.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Bitwise
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The ArcMark Distortion-Free Multi-Bit Watermarking Scheme

Formalizes the three-stage ArcMark watermarking scheme from Section 3 of `arXiv:2602.07235v2`:

1. **Message encoding** (Eq. (2)): binary-to-bit-vector bijection
   `finPowTwoEquivBitVec` and linear encoding `arcMarkCodeword` over `ZMod p`.
2. **Circular geometry** (Eqs. (3)–(4)): angles `tokenAngle`,
   `codeSymbolAngle`, `secretShiftAngle`, and `targetAngle` on `AddCircle (2 * Real.pi)`,
   together with the Lee/circular distance identity `dist_addCircle_eq_min_abs`.
3. **Optimal transport embedding** (Eqs. (5)–(6)): transport cost
   `arcMarkCost`, existence and canonical selection of an optimal coupling `arcMarkOptimalPlan`
   via `TauCeti.exists_isOptimalCoupling`, conditional token distributions `couplingCondPMF`,
   and the marginal recovery identity `sum_couplingCondPMF_div_r`.
4. **Minimum-score decoding** (Eqs. (11), (15)): angle estimate
   `estCodeAngle`, penalty scores `arcMarkPenaltyScore`, logarithmic penalty `arcMarkLogPenalty`,
   and minimum-penalty decoder `arcMarkDecode`.
5. **Bundled `WatermarkScheme`**: `arcMarkWatermarkScheme` over
   `arcMarkSecretSpace N r = ZMod r × Equiv.Perm (Fin N)` with uniform secret law
   `arcMarkSecretMeasure`, unconditional marginal distortion-freeness
   `isDistortionFree_arcMarkWatermarkScheme`, and joint measurability
   `isMeasurableScheme_arcMarkWatermarkScheme`.

## Source correspondence

- Section 3 (`mydraft.tex:270-353`, Eqs. (2)–(11)): all scheme declarations.
- Theorem 4.3 (`mydraft.tex:402-408`, Eq. (15)): `arcMarkLogPenalty`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section MessageEncoding

private lemma testBit_toNat_lt_two (a i : ℕ) : (a.testBit i).toNat < 2 := by
  cases a.testBit i <;> decide

private lemma sum_testBit_mul_two_pow :
    ∀ (k a : ℕ), a < 2 ^ k → ∑ j : Fin k, (a.testBit j.1).toNat * 2 ^ j.1 = a := by
  intro k
  induction k with
  | zero =>
      intro a ha
      have ha0 : a = 0 := by simp only [pow_zero] at ha; omega
      subst ha0; simp
  | succ k ih =>
      intro a ha
      rw [Fin.sum_univ_succ]
      have h0 : (a.testBit (0 : Fin (k + 1)).1).toNat * 2 ^ (0 : Fin (k + 1)).1 = a % 2 := by
        simp only [Fin.val_zero, pow_zero, mul_one]
        rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod <;> simp [Nat.testBit_zero, hmod]
      have htail : ∑ j : Fin k, (a.testBit j.succ.1).toNat * 2 ^ j.succ.1 =
          2 * ∑ j : Fin k, ((a / 2).testBit j.1).toNat * 2 ^ j.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have htb : a.testBit j.succ.1 = (a / 2).testBit j.1 := by
          simpa [Nat.div2_val] using Nat.testBit_succ a j.1
        rw [htb, Fin.val_succ, pow_succ']; ring
      have hdiv_lt : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      rw [h0, htail, ih (a / 2) hdiv_lt]; omega

private lemma sum_zmod_two_val_lt (k : ℕ) (b : Fin k → ZMod 2) :
    ∑ j : Fin k, (b j).val * 2 ^ j.1 < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hhead : ∑ j : Fin k, (b j.castSucc).val * 2 ^ j.1 < 2 ^ k := by
        simpa using ih (fun j ↦ b j.castSucc)
      have hlast : (b (Fin.last k)).val ≤ 1 := by
        have := ZMod.val_lt (b (Fin.last k)); omega
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
      have := Nat.mul_le_mul_right (2 ^ k) hlast
      omega

private lemma finPowTwoEquivBitVec_left_inv (k : ℕ) (m : Fin (2 ^ k)) :
    (⟨∑ j : Fin k, (((m.1.testBit j.1).toNat : ZMod 2)).val * 2 ^ j.1,
      sum_zmod_two_val_lt k (fun j ↦ ((m.1.testBit j.1).toNat : ZMod 2))⟩ : Fin (2 ^ k)) = m := by
  ext
  simp only [ZMod.val_natCast]
  have hcongr : ∑ j : Fin k, (m.1.testBit j.1).toNat % 2 * 2 ^ j.1 =
      ∑ j : Fin k, (m.1.testBit j.1).toNat * 2 ^ j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.mod_eq_of_lt (testBit_toNat_lt_two m.1 j.1)]
  rw [hcongr]
  exact sum_testBit_mul_two_pow k m.1 m.2

/-- Binary bit-decomposition equivalence between `Fin (2 ^ k)` and `k`-bit vectors
`Fin k → ZMod 2`. -/
@[nolint defsWithUnderscore]
def finPowTwoEquivBitVec (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) where
  toFun m j := ((m.1.testBit j.1).toNat : ZMod 2)
  invFun b := ⟨∑ j : Fin k, (b j).val * 2 ^ j.1, sum_zmod_two_val_lt k b⟩
  left_inv := finPowTwoEquivBitVec_left_inv k
  right_inv b := by
    let f : Fin (2 ^ k) → (Fin k → ZMod 2) := fun m j ↦ ((m.1.testBit j.1).toNat : ZMod 2)
    let g : (Fin k → ZMod 2) → Fin (2 ^ k) :=
      fun b ↦ ⟨∑ j : Fin k, (b j).val * 2 ^ j.1, sum_zmod_two_val_lt k b⟩
    have hleft : Function.LeftInverse g f := finPowTwoEquivBitVec_left_inv k
    have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → ZMod 2) := by simp [ZMod.card]
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hleft.injective, hcard⟩).2
    exact hleft.rightInverse_of_surjective hsurj b

theorem finPowTwoEquivBitVec_def (k : ℕ) :
    (finPowTwoEquivBitVec k : Fin (2 ^ k) → (Fin k → ZMod 2)) =
      fun m j ↦ ((m.1.testBit j.1).toNat : ZMod 2) := by rfl

@[simp]
theorem finPowTwoEquivBitVec_apply (k : ℕ) (m : Fin (2 ^ k)) (j : Fin k) :
    finPowTwoEquivBitVec k m j = ((m.1.testBit j.1).toNat : ZMod 2) := by rfl

@[simp]
theorem finPowTwoEquivBitVec_symm_apply_val (k : ℕ) (b : Fin k → ZMod 2) :
    ((finPowTwoEquivBitVec k).symm b : ℕ) = ∑ j : Fin k, (b j).val * 2 ^ j.1 := by rfl

@[simp]
theorem finPowTwoEquivBitVec_zero (k : ℕ) : finPowTwoEquivBitVec k 0 = 0 := by
  ext j; simp

/-- Random linear code word `C_m = m · G` over `ZMod p` for a `k`-bit message `m : Fin k → ZMod 2`
and generator matrix `G : Matrix (Fin k) (Fin n) (ZMod p)` (Eq. (2)). -/
@[nolint defsWithUnderscore]
def arcMarkCodeword {k n p : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod p))
    (m : Fin k → ZMod 2) : Fin n → ZMod p :=
  fun t ↦ ∑ j : Fin k, ((m j).val : ZMod p) * G j t

theorem arcMarkCodeword_def {k n p : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod p))
    (m : Fin k → ZMod 2) :
    arcMarkCodeword G m = fun t ↦ ∑ j : Fin k, ((m j).val : ZMod p) * G j t := by rfl

@[simp]
theorem arcMarkCodeword_apply {k n p : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod p))
    (m : Fin k → ZMod 2) (t : Fin n) :
    arcMarkCodeword G m t = ∑ j : Fin k, ((m j).val : ZMod p) * G j t := by rfl

@[simp]
theorem arcMarkCodeword_zero {k n p : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    arcMarkCodeword G 0 = 0 := by
  ext t; simp

end MessageEncoding

section CircularGeometry

/-- Circle angle `(2π * Π(i) / N) mod 2π` representing token `i : Fin N` under permutation
`π : Equiv.Perm (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def tokenAngle (N : ℕ) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * ((π i).1 : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))

theorem tokenAngle_def (N : ℕ) (π : Equiv.Perm (Fin N)) :
    tokenAngle N π =
      fun i ↦ ((2 * Real.pi * ((π i).1 : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

@[simp]
theorem tokenAngle_apply (N : ℕ) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    tokenAngle N π i =
      ((2 * Real.pi * ((π i).1 : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Offset code-symbol angle `(2π * c / p + φ) mod 2π` representing `C_m^{\text{ang}}(t)` in
Eq. (3) and Eq. (11). -/
@[nolint defsWithUnderscore]
noncomputable def codeSymbolAngle (p : ℕ) (φ : ℝ) (c : ZMod p) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (2 * Real.pi)) +
    (φ : AddCircle (2 * Real.pi))

theorem codeSymbolAngle_def (p : ℕ) (φ : ℝ) :
    codeSymbolAngle p φ = fun c ↦
      ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (2 * Real.pi)) +
        (φ : AddCircle (2 * Real.pi)) := by rfl

@[simp]
theorem codeSymbolAngle_apply (p : ℕ) (φ : ℝ) (c : ZMod p) :
    codeSymbolAngle p φ c =
      ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (2 * Real.pi)) +
        (φ : AddCircle (2 * Real.pi)) := by rfl

theorem codeSymbolAngle_eq_coe (p : ℕ) (φ : ℝ) (c : ZMod p) :
    codeSymbolAngle p φ c =
      ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) + φ : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [codeSymbolAngle_apply, AddCircle.coe_add]

/-- Circle angle `(2π * v / r) mod 2π` of the shared secret shift `v : ZMod r`. -/
@[nolint defsWithUnderscore]
noncomputable def secretShiftAngle (r : ℕ) (v : ZMod r) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * (v.val : ℝ) / (r : ℝ) : ℝ) : AddCircle (2 * Real.pi))

theorem secretShiftAngle_def (r : ℕ) :
    secretShiftAngle r =
      fun v ↦ ((2 * Real.pi * (v.val : ℝ) / (r : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

@[simp]
theorem secretShiftAngle_apply (r : ℕ) (v : ZMod r) :
    secretShiftAngle r v =
      ((2 * Real.pi * (v.val : ℝ) / (r : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Channel input angle `z_t = (2π * c / p + 2π * v / r + φ) mod 2π` (Eq. (3)). -/
@[nolint defsWithUnderscore]
noncomputable def targetAngle (p r : ℕ) (φ : ℝ) (c : ZMod p) (v : ZMod r) :
    AddCircle (2 * Real.pi) :=
  codeSymbolAngle p φ c + secretShiftAngle r v

theorem targetAngle_def (p r : ℕ) (φ : ℝ) (c : ZMod p) (v : ZMod r) :
    targetAngle p r φ c v = codeSymbolAngle p φ c + secretShiftAngle r v := by rfl

@[simp]
theorem targetAngle_apply (p r : ℕ) (φ : ℝ) (c : ZMod p) (v : ZMod r) :
    targetAngle p r φ c v =
      ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) : ℝ) : AddCircle (2 * Real.pi)) +
        (φ : AddCircle (2 * Real.pi)) +
        ((2 * Real.pi * (v.val : ℝ) / (r : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

theorem targetAngle_eq_coe (p r : ℕ) (φ : ℝ) (c : ZMod p) (v : ZMod r) :
    targetAngle p r φ c v =
      ((2 * Real.pi * (c.val : ℝ) / (p : ℝ) + 2 * Real.pi * (v.val : ℝ) / (r : ℝ) + φ : ℝ) :
        AddCircle (2 * Real.pi)) := by
  rw [targetAngle_def, codeSymbolAngle_eq_coe, secretShiftAngle_apply, ← AddCircle.coe_add]
  congr 1; ring

/-- Circular/Lee distance identity (Eq. (4)): for real representatives satisfying
`|x - y| ≤ 2π`, the `AddCircle (2 * Real.pi)` metric equals
`min |x - y| (2π - |x - y|)`. -/
theorem dist_addCircle_eq_min_abs {x y : ℝ} (hxy : |x - y| ≤ 2 * Real.pi) :
    dist (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)) =
      min |x - y| (2 * Real.pi - |x - y|) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact AddCircle.norm_coe_eq_min_of_abs_le (by positivity) hxy

end CircularGeometry

section OptimalTransportEmbedding

/-- Per-step optimal transport cost matrix entry
`C_{i, v} = d(tokenAngle N π i, targetAngle p r φ c v)` (Eq. (6)) as an
`ℝ≥0∞`-valued cost on `Fin N × ZMod r`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkCost (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (z : Fin N × ZMod r) : ℝ≥0∞ :=
  ENNReal.ofReal (dist (tokenAngle N π z.1) (targetAngle p r φ c z.2))

theorem arcMarkCost_def (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p) :
    arcMarkCost N p r φ π c =
      fun z ↦ ENNReal.ofReal (dist (tokenAngle N π z.1) (targetAngle p r φ c z.2)) := by rfl

@[simp]
theorem arcMarkCost_apply (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (z : Fin N × ZMod r) :
    arcMarkCost N p r φ π c z =
      ENNReal.ofReal (dist (tokenAngle N π z.1) (targetAngle p r φ c z.2)) := by rfl

theorem arcMarkCost_ne_top (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (z : Fin N × ZMod r) :
    arcMarkCost N p r φ π c z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem toReal_arcMarkCost (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N)) (c : ZMod p)
    (z : Fin N × ZMod r) :
    (arcMarkCost N p r φ π c z).toReal = dist (tokenAngle N π z.1) (targetAngle p r φ c z.2) :=
  ENNReal.toReal_ofReal dist_nonneg

private lemma polishSpace_of_countable_discrete (α : Type*) [TopologicalSpace α]
    [DiscreteTopology α] [Countable α] : PolishSpace α :=
  have _ : FirstCountableTopology α :=
    ⟨fun a ↦ ⟨{({a} : Set α)}, countable_singleton _, by simp [nhds_discrete]⟩⟩
  { toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := TopologicalSpace.IsCompletelyMetrizableSpace.discrete }

/-- Existence of an optimal transport coupling (Eq. (5)) between any base token
distribution `q : PMF (Fin N)` and the uniform shift law `PMF.uniformFintype (ZMod r)`, via
`TauCeti.exists_isOptimalCoupling`. -/
theorem exists_arcMarkOptimalCoupling (N p r : ℕ) [NeZero r] (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : PMF (Fin N)) :
    ∃ πOpt : Measure (Fin N × ZMod r),
      TauCeti.IsOptimalCoupling (arcMarkCost N p r φ π c) πOpt
        q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure := by
  let : TopologicalSpace (Fin N) := ⊥
  let : TopologicalSpace (ZMod r) := ⊥
  have : DiscreteTopology (Fin N) := discreteTopology_bot _
  have : DiscreteTopology (ZMod r) := discreteTopology_bot _
  have : PolishSpace (Fin N) := polishSpace_of_countable_discrete (Fin N)
  have : PolishSpace (ZMod r) := polishSpace_of_countable_discrete (ZMod r)
  exact TauCeti.exists_isOptimalCoupling q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure
    continuous_of_discreteTopology.lowerSemicontinuous

/-- Canonical optimal transport plan solving Eq. (5) for token distribution `q`,
permutation `π`, and code symbol `c`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkOptimalPlan (N p r : ℕ) [NeZero r] (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : PMF (Fin N)) : Measure (Fin N × ZMod r) :=
  (exists_arcMarkOptimalCoupling N p r φ π c q).choose

theorem arcMarkOptimalPlan_def (N p r : ℕ) [NeZero r] (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : PMF (Fin N)) :
    arcMarkOptimalPlan N p r φ π c q =
      (exists_arcMarkOptimalCoupling N p r φ π c q).choose := by rfl

theorem arcMarkOptimalPlan_spec (N p r : ℕ) [NeZero r] (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : PMF (Fin N)) :
    TauCeti.IsOptimalCoupling (arcMarkCost N p r φ π c)
      (arcMarkOptimalPlan N p r φ π c q)
      q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure :=
  (exists_arcMarkOptimalCoupling N p r φ π c q).choose_spec

theorem arcMarkOptimalPlan_isCoupling (N p r : ℕ) [NeZero r] (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (q : PMF (Fin N)) :
    TauCeti.IsCoupling (arcMarkOptimalPlan N p r φ π c q)
      q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure :=
  (arcMarkOptimalPlan_spec N p r φ π c q).toIsCoupling

theorem arcMarkOptimalPlan_lintegral_le (N p r : ℕ) [NeZero r] (φ : ℝ)
    (π : Equiv.Perm (Fin N)) (c : ZMod p) (q : PMF (Fin N))
    {σ : Measure (Fin N × ZMod r)}
    (hσ : TauCeti.IsCoupling σ q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure) :
    ∫⁻ z, arcMarkCost N p r φ π c z ∂(arcMarkOptimalPlan N p r φ π c q) ≤
      ∫⁻ z, arcMarkCost N p r φ π c z ∂σ :=
  (arcMarkOptimalPlan_spec N p r φ π c q).lintegral_le hσ

theorem arcMarkOptimalPlan_cost_sum_le (N p r : ℕ) [NeZero r] (φ : ℝ)
    (π : Equiv.Perm (Fin N)) (c : ZMod p) (q : PMF (Fin N))
    {σ : Measure (Fin N × ZMod r)}
    (hσ : TauCeti.IsCoupling σ q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure) :
    ∑ z : Fin N × ZMod r, dist (tokenAngle N π z.1) (targetAngle p r φ c z.2) *
        (arcMarkOptimalPlan N p r φ π c q {z}).toReal ≤
      ∑ z : Fin N × ZMod r, dist (tokenAngle N π z.1) (targetAngle p r φ c z.2) *
        (σ {z}).toReal := by
  have hprobOpt : IsProbabilityMeasure (arcMarkOptimalPlan N p r φ π c q) :=
    (arcMarkOptimalPlan_isCoupling N p r φ π c q).isProbabilityMeasure
  have hprobσ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hsum_eq : ∀ (μ : Measure (Fin N × ZMod r)), IsProbabilityMeasure μ →
      (∫⁻ z, arcMarkCost N p r φ π c z ∂μ).toReal =
        ∑ z : Fin N × ZMod r, dist (tokenAngle N π z.1) (targetAngle p r φ c z.2) *
          (μ {z}).toReal := fun μ hμ ↦ by
    rw [MeasureTheory.lintegral_fintype,
      ENNReal.toReal_sum fun z _ ↦
        ENNReal.mul_ne_top (arcMarkCost_ne_top N p r φ π c z) (measure_ne_top μ _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, toReal_arcMarkCost]
  have htopσ : ∫⁻ z, arcMarkCost N p r φ π c z ∂σ ≠ ⊤ := by
    rw [MeasureTheory.lintegral_fintype]
    exact ENNReal.sum_ne_top.mpr fun z _ ↦
      ENNReal.mul_ne_top (arcMarkCost_ne_top N p r φ π c z) (measure_ne_top σ _)
  rw [← hsum_eq _ hprobOpt, ← hsum_eq σ hprobσ]
  exact ENNReal.toReal_mono htopσ (arcMarkOptimalPlan_lintegral_le N p r φ π c q hσ)

private lemma sum_coupling_col_eq_inv {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (v : ZMod r) :
    ∑ i : Fin N, πOpt {(i, v)} = (r : ℝ≥0∞)⁻¹ := by
  have hdisj : Pairwise fun i₁ i₂ : Fin N ↦
      Disjoint ({(i₁, v)} : Set (Fin N × ZMod r)) {(i₂, v)} := fun _ _ hne ↦ by simp [hne]
  have hunion : (⋃ i : Fin N, ({(i, v)} : Set (Fin N × ZMod r))) = Set.univ ×ˢ {v} := by
    ext ⟨i, w⟩; simp [eq_comm]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin N)),
    ← measure_iUnion hdisj (fun i ↦ measurableSet_singleton (i, v)), hunion,
    hπ.measure_univ_prod (measurableSet_singleton v),
    PMF.toMeasure_apply_singleton _ v (measurableSet_singleton v),
    PMF.uniformFintype_apply, ZMod.card]

private lemma sum_coupling_row_eq {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (i : Fin N) :
    ∑ v : ZMod r, πOpt {(i, v)} = q i := by
  have hdisj : Pairwise fun v₁ v₂ : ZMod r ↦
      Disjoint ({(i, v₁)} : Set (Fin N × ZMod r)) {(i, v₂)} := fun _ _ hne ↦ by simp [hne]
  have hunion : (⋃ v : ZMod r, ({(i, v)} : Set (Fin N × ZMod r))) = {i} ×ˢ Set.univ := by
    ext ⟨j, w⟩; simp [eq_comm]
  rw [← tsum_fintype (L := SummationFilter.unconditional (ZMod r)),
    ← measure_iUnion hdisj (fun v ↦ measurableSet_singleton (i, v)), hunion,
    hπ.measure_prod_univ (measurableSet_singleton i),
    PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i)]

theorem arcMarkOptimalPlan_row_sum (N p r : ℕ) [NeZero r] (φ : ℝ)
    (π : Equiv.Perm (Fin N)) (c : ZMod p) (q : PMF (Fin N)) (i : Fin N) :
    ∑ v : ZMod r, arcMarkOptimalPlan N p r φ π c q {(i, v)} = q i :=
  sum_coupling_row_eq _ (arcMarkOptimalPlan_isCoupling N p r φ π c q) i

theorem arcMarkOptimalPlan_col_sum (N p r : ℕ) [NeZero r] (φ : ℝ)
    (π : Equiv.Perm (Fin N)) (c : ZMod p) (q : PMF (Fin N)) (v : ZMod r) :
    ∑ i : Fin N, arcMarkOptimalPlan N p r φ π c q {(i, v)} = (r : ℝ≥0∞)⁻¹ :=
  sum_coupling_col_eq_inv _ (arcMarkOptimalPlan_isCoupling N p r φ π c q) v

/-- Conditional token distribution `Q*_{X_t | V_t = v}(i) = r · πOpt {(i, v)}` extracted from any
coupling `πOpt` of `q` and the uniform distribution on `ZMod r`. -/
@[nolint defsWithUnderscore]
noncomputable def couplingCondPMF {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (v : ZMod r) : PMF (Fin N) :=
  PMF.ofFintype (fun i : Fin N ↦ (r : ℝ≥0∞) * πOpt {(i, v)}) <| by
    rw [← Finset.mul_sum, sum_coupling_col_eq_inv πOpt hπ v]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne r)) (ENNReal.natCast_ne_top r)

theorem couplingCondPMF_def {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (v : ZMod r) :
    couplingCondPMF πOpt hπ v =
      PMF.ofFintype (fun i : Fin N ↦ (r : ℝ≥0∞) * πOpt {(i, v)}) (by
        rw [← Finset.mul_sum, sum_coupling_col_eq_inv πOpt hπ v]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne r))
          (ENNReal.natCast_ne_top r)) := by rfl

@[simp]
theorem couplingCondPMF_apply {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (v : ZMod r) (i : Fin N) :
    couplingCondPMF πOpt hπ v i = (r : ℝ≥0∞) * πOpt {(i, v)} := by rfl

theorem toReal_couplingCondPMF_apply {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (v : ZMod r) (i : Fin N) :
    (couplingCondPMF πOpt hπ v i).toReal = (r : ℝ) * (πOpt {(i, v)}).toReal := by
  simp [ENNReal.toReal_mul]

/-- Marginal recovery identity: averaging `couplingCondPMF` uniformly over `v : ZMod r`
reproduces the base token distribution `q` pointwise. -/
theorem sum_couplingCondPMF_div_r {N r : ℕ} [NeZero r] (πOpt : Measure (Fin N × ZMod r))
    {q : PMF (Fin N)}
    (hπ : TauCeti.IsCoupling πOpt q.toMeasure (PMF.uniformFintype (ZMod r)).toMeasure)
    (i : Fin N) :
    (r : ℝ)⁻¹ * ∑ v : ZMod r, (couplingCondPMF πOpt hπ v i).toReal = (q i).toReal := by
  have hprob : IsProbabilityMeasure πOpt := hπ.isProbabilityMeasure
  have hfin : ∀ v : ZMod r, πOpt {(i, v)} ≠ ⊤ := fun v ↦ measure_ne_top πOpt _
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp_rw [toReal_couplingCondPMF_apply, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul, ← ENNReal.toReal_sum fun v _ ↦ hfin v,
    sum_coupling_row_eq πOpt hπ i]

end OptimalTransportEmbedding

section Decoder

/-- Estimated code-symbol angle `Ĉ(t) = (2π * Π(x) / N - 2π * v / r) mod 2π` recovered from
the observed token `x` and shared secret `(v, π)`. -/
@[nolint defsWithUnderscore]
noncomputable def estCodeAngle (N r : ℕ) (π : Equiv.Perm (Fin N)) (x : Fin N) (v : ZMod r) :
    AddCircle (2 * Real.pi) :=
  tokenAngle N π x - secretShiftAngle r v

theorem estCodeAngle_def (N r : ℕ) (π : Equiv.Perm (Fin N)) (x : Fin N) (v : ZMod r) :
    estCodeAngle N r π x v = tokenAngle N π x - secretShiftAngle r v := by rfl

@[simp]
theorem estCodeAngle_apply (N r : ℕ) (π : Equiv.Perm (Fin N)) (x : Fin N) (v : ZMod r) :
    estCodeAngle N r π x v =
      ((2 * Real.pi * ((π x).1 : ℝ) / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi)) -
        ((2 * Real.pi * (v.val : ℝ) / (r : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Shift invariance of circular distance between the channel target angle and token angle vs.
between the offset code-symbol angle and the decoded estimate `estCodeAngle`. -/
theorem dist_targetAngle_tokenAngle (N p r : ℕ) (φ : ℝ) (π : Equiv.Perm (Fin N))
    (c : ZMod p) (v : ZMod r) (x : Fin N) :
    dist (targetAngle p r φ c v) (tokenAngle N π x) =
      dist (codeSymbolAngle p φ c) (estCodeAngle N r π x v) := by
  rw [targetAngle_def, estCodeAngle_def, dist_eq_norm, dist_eq_norm]
  congr 1; abel

/-- Logarithmic penalty `f(d) = -log(1 - d / d_max)` (Eq. (15)) extended by `⊤`
for `d ≥ d_max` in `WithTop ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkLogPenalty (dMax d : ℝ) : WithTop ℝ :=
  if d < dMax then ((-Real.log (1 - d / dMax) : ℝ) : WithTop ℝ) else ⊤

theorem arcMarkLogPenalty_def (dMax : ℝ) :
    arcMarkLogPenalty dMax =
      fun d ↦ if d < dMax then ((-Real.log (1 - d / dMax) : ℝ) : WithTop ℝ) else ⊤ := by rfl

@[simp]
theorem arcMarkLogPenalty_apply (dMax d : ℝ) :
    arcMarkLogPenalty dMax d =
      if d < dMax then ((-Real.log (1 - d / dMax) : ℝ) : WithTop ℝ) else ⊤ := by rfl

theorem arcMarkLogPenalty_of_lt {dMax d : ℝ} (h : d < dMax) :
    arcMarkLogPenalty dMax d = ((-Real.log (1 - d / dMax) : ℝ) : WithTop ℝ) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem arcMarkLogPenalty_of_le {dMax d : ℝ} (h : dMax ≤ d) :
    arcMarkLogPenalty dMax d = ⊤ :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

theorem monotone_arcMarkLogPenalty {dMax : ℝ} (hd : 0 < dMax) :
    Monotone (arcMarkLogPenalty dMax) := by
  intro d₁ d₂ hle
  by_cases h2 : d₂ < dMax
  · have h1 : d₁ < dMax := lt_of_le_of_lt hle h2
    rw [arcMarkLogPenalty_of_lt h1, arcMarkLogPenalty_of_lt h2, WithTop.coe_le_coe,
      neg_le_neg_iff]
    have hpos : 0 < 1 - d₂ / dMax := sub_pos.mpr ((div_lt_one hd).mpr h2)
    have hsub : 1 - d₂ / dMax ≤ 1 - d₁ / dMax := by gcongr
    exact Real.log_le_log hpos hsub
  · rw [arcMarkLogPenalty_of_le (not_lt.mp h2)]
    exact le_top

/-- Lift of a real-valued penalty function `f : ℝ → ℝ` into `WithTop ℝ`. -/
@[nolint defsWithUnderscore]
def arcMarkRealPenalty (f : ℝ → ℝ) (d : ℝ) : WithTop ℝ :=
  (f d : WithTop ℝ)

theorem arcMarkRealPenalty_def (f : ℝ → ℝ) :
    arcMarkRealPenalty f = fun d ↦ (f d : WithTop ℝ) := by rfl

@[simp]
theorem arcMarkRealPenalty_apply (f : ℝ → ℝ) (d : ℝ) :
    arcMarkRealPenalty f d = (f d : WithTop ℝ) := by rfl

theorem monotone_arcMarkRealPenalty {f : ℝ → ℝ} (hf : Monotone f) :
    Monotone (arcMarkRealPenalty f) :=
  fun _ _ h ↦ WithTop.coe_le_coe.mpr (hf h)

/-- Total decoding score `D_m = ∑_{t=1}^n f(d(Ĉ(t), C_m^{\text{ang}}(t)))` (Eq. (11))
for candidate message `m : Fin (2 ^ k)`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkPenaltyScore {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N))
    (m : Fin (2 ^ k)) : WithTop ℝ :=
  ∑ t : Fin n,
    f (dist (estCodeAngle N r (s t).2 (x_vec t) (s t).1)
      (codeSymbolAngle p φ (arcMarkCodeword G (finPowTwoEquivBitVec k m) t)))

theorem arcMarkPenaltyScore_def {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N)) :
    arcMarkPenaltyScore φ G f x_vec s = fun m ↦
      ∑ t : Fin n,
        f (dist (estCodeAngle N r (s t).2 (x_vec t) (s t).1)
          (codeSymbolAngle p φ (arcMarkCodeword G (finPowTwoEquivBitVec k m) t))) := by rfl

@[simp]
theorem arcMarkPenaltyScore_apply {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N))
    (m : Fin (2 ^ k)) :
    arcMarkPenaltyScore φ G f x_vec s m =
      ∑ t : Fin n,
        f (dist (estCodeAngle N r (s t).2 (x_vec t) (s t).1)
          (codeSymbolAngle p φ (arcMarkCodeword G (finPowTwoEquivBitVec k m) t))) := by rfl

theorem arcMarkPenaltyScore_realPenalty {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N))
    (m : Fin (2 ^ k)) :
    arcMarkPenaltyScore φ G (arcMarkRealPenalty f) x_vec s m =
      ((∑ t : Fin n,
        f (dist (estCodeAngle N r (s t).2 (x_vec t) (s t).1)
          (codeSymbolAngle p φ (arcMarkCodeword G (finPowTwoEquivBitVec k m) t))) : ℝ) :
        WithTop ℝ) := by
  rw [arcMarkPenaltyScore_apply]; simp [WithTop.coe_sum]

/-- Minimum-penalty message decoder `M̂ = \arg\min_m D_m` over `Fin (2 ^ k)`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkDecode {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N)) : Fin (2 ^ k) :=
  (Finset.univ.exists_min_image (arcMarkPenaltyScore φ G f x_vec s)
    (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose

theorem arcMarkDecode_def {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N)) :
    arcMarkDecode φ G f x_vec s =
      (Finset.univ.exists_min_image (arcMarkPenaltyScore φ G f x_vec s)
        (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose := by rfl

theorem arcMarkDecode_le {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N))
    (m' : Fin (2 ^ k)) :
    arcMarkPenaltyScore φ G f x_vec s (arcMarkDecode φ G f x_vec s) ≤
      arcMarkPenaltyScore φ G f x_vec s m' :=
  (Finset.univ.exists_min_image (arcMarkPenaltyScore φ G f x_vec s)
    (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose_spec.2 m' (Finset.mem_univ m')

theorem arcMarkDecode_eq_of_lt {N p r k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (x_vec : Fin n → Fin N) (s : Fin n → ZMod r × Equiv.Perm (Fin N))
    {m₀ : Fin (2 ^ k)}
    (huniq : ∀ m' : Fin (2 ^ k), m' ≠ m₀ →
      arcMarkPenaltyScore φ G f x_vec s m₀ < arcMarkPenaltyScore φ G f x_vec s m') :
    arcMarkDecode φ G f x_vec s = m₀ := by
  by_contra hne
  exact not_lt.mpr (arcMarkDecode_le φ G f x_vec s m₀) (huniq _ hne)

end Decoder

section WatermarkSchemeAssembly

/-- Per-token shared secret space `S = ZMod r × Equiv.Perm (Fin N)` of ArcMark. -/
@[expose, nolint defsWithUnderscore]
def arcMarkSecretSpace (N r : ℕ) : Type :=
  ZMod r × Equiv.Perm (Fin N)

@[nolint defsWithUnderscore]
instance instMeasurableSpaceArcMarkSecretSpace (N r : ℕ) :
    MeasurableSpace (arcMarkSecretSpace N r) := ⊤

instance instDiscreteMeasurableSpaceArcMarkSecretSpace (N r : ℕ) :
    DiscreteMeasurableSpace (arcMarkSecretSpace N r) := inferInstance

@[nolint defsWithUnderscore]
instance instFintypeArcMarkSecretSpace (N r : ℕ) [NeZero r] : Fintype (arcMarkSecretSpace N r) :=
  inferInstanceAs (Fintype (ZMod r × Equiv.Perm (Fin N)))

@[nolint defsWithUnderscore]
instance instDecidableEqArcMarkSecretSpace (N r : ℕ) :
    DecidableEq (arcMarkSecretSpace N r) :=
  inferInstanceAs (DecidableEq (ZMod r × Equiv.Perm (Fin N)))

@[nolint defsWithUnderscore]
instance instInhabitedArcMarkSecretSpace (N r : ℕ) :
    Inhabited (arcMarkSecretSpace N r) := ⟨((0 : ZMod r), (1 : Equiv.Perm (Fin N)))⟩

@[simp]
theorem card_arcMarkSecretSpace (N r : ℕ) [NeZero r] :
    Fintype.card (arcMarkSecretSpace N r) = r * N.factorial := by
  change Fintype.card (ZMod r × Equiv.Perm (Fin N)) = _
  simp [ZMod.card, Fintype.card_perm, Fintype.card_fin]

/-- Uniform secret probability measure on `arcMarkSecretSpace N r`. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkSecretMeasure (N r : ℕ) [NeZero r] :
    Measure (arcMarkSecretSpace N r) :=
  (PMF.uniformFintype (arcMarkSecretSpace N r)).toMeasure

theorem arcMarkSecretMeasure_def (N r : ℕ) [NeZero r] :
    arcMarkSecretMeasure N r =
      (PMF.uniformFintype (arcMarkSecretSpace N r)).toMeasure := by rfl

instance instIsProbabilityMeasureArcMarkSecretMeasure (N r : ℕ) [NeZero r] :
    IsProbabilityMeasure (arcMarkSecretMeasure N r) := by
  rw [arcMarkSecretMeasure_def]; infer_instance

@[simp]
theorem arcMarkSecretMeasure_singleton (N r : ℕ) [NeZero r]
    (s : arcMarkSecretSpace N r) :
    arcMarkSecretMeasure N r {s} = ((r : ℝ≥0∞) * (N.factorial : ℝ≥0∞))⁻¹ := by
  rw [arcMarkSecretMeasure_def, PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
    PMF.uniformFintype_apply, card_arcMarkSecretSpace, Nat.cast_mul]

/-- Complete ArcMark watermarking scheme bundled as a `WatermarkScheme` over vocabulary `Fin N`,
per-token secret space `arcMarkSecretSpace N r`, blocklength `n`, and `2 ^ k` messages. -/
@[nolint defsWithUnderscore]
noncomputable def arcMarkWatermarkScheme (N p r : ℕ) [NeZero r] {k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ) :
    WatermarkScheme (Fin N) (arcMarkSecretSpace N r) n (2 ^ k) where
  stepDist t m _s_prev s _x_prev q :=
    couplingCondPMF
      (arcMarkOptimalPlan N p r φ s.2 (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q)
      (arcMarkOptimalPlan_isCoupling N p r φ s.2
        (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q) s.1
  decoder := arcMarkDecode φ G f

theorem arcMarkWatermarkScheme_def (N p r : ℕ) [NeZero r] {k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ) :
    arcMarkWatermarkScheme N p r φ G f =
      { stepDist := fun t m _s_prev s _x_prev q ↦
          couplingCondPMF
            (arcMarkOptimalPlan N p r φ s.2 (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q)
            (arcMarkOptimalPlan_isCoupling N p r φ s.2
              (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q) s.1
        decoder := arcMarkDecode φ G f } := by rfl

@[simp]
theorem arcMarkWatermarkScheme_stepDist (N p r : ℕ) [NeZero r] {k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (t : Fin n) (m : Fin (2 ^ k)) (s_prev : Fin t.1 → arcMarkSecretSpace N r)
    (s : arcMarkSecretSpace N r) (x_prev : Fin t.1 → Fin N) (q : PMF (Fin N)) :
    (arcMarkWatermarkScheme N p r φ G f).stepDist t m s_prev s x_prev q =
      couplingCondPMF
        (arcMarkOptimalPlan N p r φ s.2 (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q)
        (arcMarkOptimalPlan_isCoupling N p r φ s.2
          (arcMarkCodeword G (finPowTwoEquivBitVec k m) t) q) s.1 := by rfl

@[simp]
theorem arcMarkWatermarkScheme_decoder (N p r : ℕ) [NeZero r] {k n : ℕ}
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ) :
    (arcMarkWatermarkScheme N p r φ G f).decoder = arcMarkDecode φ G f := by rfl

/-- Unconditional distortion-freeness of `arcMarkWatermarkScheme` for all parameters
`N, p, r, φ, k, n, G, f` with `[NeZero r]`. -/
theorem isDistortionFree_arcMarkWatermarkScheme (N p r k n : ℕ) [NeZero r]
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ) :
    IsDistortionFree (arcMarkWatermarkScheme N p r φ G f) (arcMarkSecretMeasure N r) := by
  rw [isDistortionFree_def]
  intro t m x_prev q x
  refine ⟨Measurable.of_discrete, fun s_prev ↦ ?_⟩
  simp only [arcMarkWatermarkScheme_stepDist]
  set c : ZMod p := arcMarkCodeword G (finPowTwoEquivBitVec k m) t
  rw [arcMarkSecretMeasure_def, PMF.integral_eq_sum]
  simp only [smul_eq_mul, PMF.uniformFintype_apply, card_arcMarkSecretSpace,
    ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul]
  change (∑ s : ZMod r × Equiv.Perm (Fin N), ((r : ℝ) * (N.factorial : ℝ))⁻¹ *
    (couplingCondPMF (arcMarkOptimalPlan N p r φ s.2 c q)
      (arcMarkOptimalPlan_isCoupling N p r φ s.2 c q) s.1 x).toReal) = (q x).toReal
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrw : ∀ π : Equiv.Perm (Fin N),
      ∑ v : ZMod r, ((r : ℝ) * (N.factorial : ℝ))⁻¹ *
        (couplingCondPMF (arcMarkOptimalPlan N p r φ π c q)
          (arcMarkOptimalPlan_isCoupling N p r φ π c q) v x).toReal =
      (N.factorial : ℝ)⁻¹ * (q x).toReal := fun π ↦ by
    simp_rw [mul_inv_rev, mul_assoc, ← Finset.mul_sum, sum_couplingCondPMF_div_r]
  simp_rw [hrw, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hperm_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← mul_assoc, mul_inv_cancel₀ hperm_ne, one_mul]

/-- Joint measurability of `arcMarkWatermarkScheme` for any `[DiscreteMeasurableSpace Ω_Q]`
token-distribution random variable `Q : Ω_Q → PMF (Fin N)`. -/
theorem isMeasurableScheme_arcMarkWatermarkScheme {Ω_Q : Type*} [MeasurableSpace Ω_Q]
    [DiscreteMeasurableSpace Ω_Q] (N p r k n : ℕ) [NeZero r]
    (φ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) (f : ℝ → WithTop ℝ)
    (Q : Ω_Q → PMF (Fin N)) :
    IsMeasurableScheme (arcMarkWatermarkScheme N p r φ G f) Q := by
  classical
  rw [isMeasurableScheme_def]
  refine ⟨fun t m x_prev x ↦ ?_, fun x_vec ↦ Measurable.of_discrete⟩
  let g : arcMarkSecretSpace N r × Ω_Q → ℝ := fun p' ↦
    ((arcMarkWatermarkScheme N p r φ G f).stepDist t m
      (fun _ ↦ default) p'.1 x_prev (Q p'.2) x).toReal
  have hg_eq : ∀ p' : (Fin t.1 → arcMarkSecretSpace N r) × arcMarkSecretSpace N r × Ω_Q,
      ((arcMarkWatermarkScheme N p r φ G f).stepDist t m p'.1 p'.2.1 x_prev (Q p'.2.2) x).toReal =
        g p'.2 := fun p' ↦ by
    dsimp only [g]; rw [arcMarkWatermarkScheme_stepDist, arcMarkWatermarkScheme_stepDist]
  have hg_meas : Measurable g := by
    have hg_sum : g = fun p' : arcMarkSecretSpace N r × Ω_Q ↦
        ∑ s₀ : arcMarkSecretSpace N r, if p'.1 = s₀ then g (s₀, p'.2) else 0 := by
      ext p'; simp
    rw [hg_sum]
    refine Finset.measurable_sum Finset.univ fun s₀ _ ↦ ?_
    have hslice : Measurable (fun ω : Ω_Q ↦ g (s₀, ω)) := Measurable.of_discrete
    exact Measurable.ite ((measurableSet_singleton s₀).preimage measurable_fst)
      (hslice.comp measurable_snd) measurable_const
  rw [funext hg_eq]
  exact hg_meas.comp measurable_snd

end WatermarkSchemeAssembly

end Papers.arxiv_2602_07235
