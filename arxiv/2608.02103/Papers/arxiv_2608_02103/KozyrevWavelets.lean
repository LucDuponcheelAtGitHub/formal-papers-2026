module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.MonnaMap
public import Papers.arxiv_2608_02103.MonnaMeasure
public import Papers.arxiv_2608_02103.Wavelets
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Generalized Haar Wavelets on $[0, 1]$ and $p$-Adic Kozyrev Wavelets

Formalizes the unit-interval generalized Haar Hilbert basis `haarWaveletBasisI` on
$L^2([0, 1], \lambda)$ and the pullback Kozyrev wavelet Hilbert bases `kozyrevWaveletBasisPos` on
$L^2(\mathbb{Q}_p, \mu)$ and `kozyrevWaveletBasisI` on $L^2(\mathbb{Z}_p, \mu)$, together with the
explicit formula `kozyrevWaveletInt` on $\mathbb{Z}_p$ (`kozyrevWaveletBasisI_some_eq`), following
Section 2 (L415–440) and Section 3.1 (L655–696) of Bradley, Halwas, Nitsche, and Morán Ledezma,
*"$p$-Adic Diffusion and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2608_02103

open scoped unitInterval ENNReal NNReal InnerProductSpace
open MeasureTheory Topology

noncomputable section

section HaarWaveletsI

variable (p : ℕ) [Fact p.Prime]

private lemma hp1'' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0'' : (0 : ℝ) < p := zero_lt_one.trans (hp1'' p)

/-- Half-open $p$-adic grid cell $[n p^{-r}, (n + 1) p^{-r})$ viewed as a subset of $[0, 1]$. -/
def haarCellI (r : ℕ) (n : Fin (p ^ r)) : Set I :=
  Subtype.val ⁻¹' haarCell p (-(r : ℤ)) n.1

omit [Fact p.Prime] in
/-- Every `haarCellI p r n` is Borel measurable in `[0, 1]`. -/
lemma measurableSet_haarCellI (r : ℕ) (n : Fin (p ^ r)) : MeasurableSet (haarCellI p r n) :=
  (measurableSet_haarCell p (-(r : ℤ)) n.1).preimage measurable_subtype_coe

private lemma haarCell_neg_subset_Ico {r n : ℕ} (hn : n < p ^ r) :
    haarCell p (-(r : ℤ)) n ⊆ Set.Ico (0 : ℝ) 1 := by
  rw [haarCell_def]
  rintro x ⟨hlo, hhi⟩
  have hpr : (0 : ℝ) ≤ (p : ℝ) ^ (-(r : ℤ)) := zpow_nonneg (hp0'' p).le _
  have hn1 : (n : ℝ) + 1 ≤ (p : ℝ) ^ r := by
    rw [← Nat.cast_pow]; exact_mod_cast Nat.succ_le_of_lt hn
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hpr) hlo, lt_of_lt_of_le hhi ?_⟩
  calc ((n : ℝ) + 1) * (p : ℝ) ^ (-(r : ℤ))
      ≤ (p : ℝ) ^ r * (p : ℝ) ^ (-(r : ℤ)) := mul_le_mul_of_nonneg_right hn1 hpr
    _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (hp0'' p).ne', add_neg_cancel, zpow_zero]

omit [Fact p.Prime] in
/-- Child cell index bound `p * n + ℓ < p ^ (r + 1)`. -/
lemma haarCellI_child_lt {r : ℕ} (n : Fin (p ^ r)) (ℓ : Fin p) :
    p * n.1 + ℓ.1 < p ^ (r + 1) := by
  have hn1 : n.1 + 1 ≤ p ^ r := Nat.succ_le_of_lt n.2
  calc p * n.1 + ℓ.1 < p * n.1 + p := Nat.add_lt_add_left ℓ.2 _
    _ = p * (n.1 + 1) := by ring
    _ ≤ p * p ^ r := Nat.mul_le_mul_left p hn1
    _ = p ^ (r + 1) := (pow_succ' p r).symm

/-- Measure of `haarCellI p r n` on `[0, 1]` equals `p ^ (-r)`. -/
lemma volumeReal_haarCellI (r : ℕ) (n : Fin (p ^ r)) :
    (volume : Measure I).real (haarCellI p r n) = (p : ℝ) ^ (-(r : ℤ)) := by
  have hvol : (volume : Measure I) (haarCellI p r n) = ENNReal.ofReal ((p : ℝ) ^ (-(r : ℤ))) := by
    rw [haarCellI,
      ← Measure.map_apply measurable_subtype_coe (measurableSet_haarCell p (-(r : ℤ)) n.1),
      unitInterval.measurePreserving_coe.map_eq,
      Measure.restrict_apply (measurableSet_haarCell p (-(r : ℤ)) n.1),
      Set.inter_eq_left.mpr ((haarCell_neg_subset_Ico p n.2).trans Set.Ico_subset_Icc_self),
      haarCell_def, Real.volume_Ico]
    congr 1; ring
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (zpow_nonneg (hp0'' p).le _)]

omit [Fact p.Prime] in
lemma haarCellI_measure_ne_top (r : ℕ) (n : Fin (p ^ r)) :
    (volume : Measure I) (haarCellI p r n) ≠ ∞ :=
  measure_ne_top volume _

/-- $L^2([0, 1], \lambda)$ basis vector indexed by `none` (constant $1$) or
`some ⟨r, n, j⟩` (generalized Haar wavelet $\psi_{-r, n, j}^{(p)}$). -/
def haarWaveletILp :
    Option (Σ r : ℕ, Fin (p ^ r) × Fin (p - 1)) → Lp ℂ 2 (volume : Measure I)
  | none => indicatorConstLp 2 MeasurableSet.univ (measure_ne_top volume Set.univ) (1 : ℂ)
  | some ⟨r, n, j⟩ =>
      ∑ ℓ : Fin p, (Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) •
        indicatorConstLp 2
          (measurableSet_haarCellI p (r + 1) ⟨p * n.1 + ℓ.1, haarCellI_child_lt p n ℓ⟩)
          (haarCellI_measure_ne_top p _ _) (1 : ℂ)

omit [Fact p.Prime] in
private lemma haarWaveletILp_none_coeFn :
    (haarWaveletILp p none : I → ℂ) =ᵐ[volume] fun _ ↦ 1 := by
  filter_upwards [indicatorConstLp_coeFn (μ := (volume : Measure I)) (p := 2)
    (hs := MeasurableSet.univ) (hμs := measure_ne_top volume Set.univ) (c := (1 : ℂ))] with x hx
  simp only [haarWaveletILp]
  rw [hx, Set.indicator_univ]

theorem haarWaveletILp_some_coeFn (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ) =ᵐ[volume]
      fun x : I ↦ haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1) x := by
  let term (ℓ : Fin p) : Lp ℂ 2 (volume : Measure I) :=
    (Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
      padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) •
      indicatorConstLp 2
        (measurableSet_haarCellI p (r + 1) ⟨p * n.1 + ℓ.1, haarCellI_child_lt p n ℓ⟩)
        (haarCellI_measure_ne_top p _ _) (1 : ℂ)
  have hterm (ℓ : Fin p) : (term ℓ : I → ℂ) =ᵐ[volume] fun x : I ↦
      Complex.ofReal ((p : ℝ) ^ (-((-(r : ℤ) : ℤ) : ℝ) / 2)) *
        padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) *
        (haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1)).indicator (1 : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul (Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
        padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ))
      (indicatorConstLp 2
        (measurableSet_haarCellI p (r + 1) ⟨p * n.1 + ℓ.1, haarCellI_child_lt p n ℓ⟩)
        (haarCellI_measure_ne_top p _ _) (1 : ℂ)),
      indicatorConstLp_coeFn (μ := (volume : Measure I)) (p := 2)
        (hs := measurableSet_haarCellI p (r + 1) ⟨p * n.1 + ℓ.1, haarCellI_child_lt p n ℓ⟩)
        (hμs := haarCellI_measure_ne_top p _ _) (c := (1 : ℂ))] with x h1 h2
    have hcell : haarCellI p (r + 1) ⟨p * n.1 + ℓ.1, haarCellI_child_lt p n ℓ⟩ =
        Subtype.val ⁻¹' haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1) := by
      rw [haarCellI, show -((r + 1 : ℕ) : ℤ) = -(r : ℤ) - 1 by omega]
    have hpow : -((-(r : ℤ) : ℤ) : ℝ) / 2 = (r : ℝ) / 2 := by push_cast; ring
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, hcell, hpow]
    by_cases hx : (x : ℝ) ∈ haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1)
    · have hmem : x ∈ Subtype.val ⁻¹' haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1) := hx
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
    · have hnot : x ∉ Subtype.val ⁻¹' haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1) := hx
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
  have hsum : (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ) =ᵐ[volume]
      ∑ ℓ : Fin p, (term ℓ : I → ℂ) := by
    simpa [haarWaveletILp, term] using Lp.coeFn_finsetSum Finset.univ term
  filter_upwards [hsum, eventuallyEq_sum fun ℓ _ ↦ hterm ℓ] with x h1 h2
  rw [haarWavelet_eq_sum_indicator, h1]
  simpa [Finset.sum_apply] using h2

private lemma measurePreserving_projIcc :
    MeasurePreserving (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume : Measure I) := by
  refine ⟨continuous_projIcc.measurable, ?_⟩
  rw [← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map continuous_projIcc.measurable measurable_subtype_coe,
    show Set.projIcc (0 : ℝ) 1 zero_le_one ∘ ((↑) : I → ℝ) = id from
      funext (Set.projIcc_val zero_le_one), Measure.map_id]

private lemma memLp_extendIToPos (f : Lp ℂ 2 (volume : Measure I)) :
    MemLp ((Set.Icc (0 : ℝ) 1).indicator (fun x ↦ (f : I → ℂ) (Set.projIcc 0 1 zero_le_one x)))
      2 (volume.restrict (Set.Ici (0 : ℝ))) := by
  let μPos := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  have hrestr : μPos.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    dsimp only [μPos]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr Set.Icc_subset_Ici_self]
  have hmem : MemLp (fun x : ℝ ↦ (f : I → ℂ) (Set.projIcc 0 1 zero_le_one x))
      2 (μPos.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [hrestr]
    exact (Lp.memLp f).comp_measurePreserving measurePreserving_projIcc
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hmem

private def extendIToPosLp (f : Lp ℂ 2 (volume : Measure I)) :
    Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
  (memLp_extendIToPos f).toLp _

private lemma extendIToPosLp_coeFn (f : Lp ℂ 2 (volume : Measure I)) :
    (extendIToPosLp f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ (f : I → ℂ) (Set.projIcc 0 1 zero_le_one x)) :=
  (memLp_extendIToPos f).coeFn_toLp

private lemma inner_extendIToPosLp (f g : Lp ℂ 2 (volume : Measure I)) :
    ⟪extendIToPosLp f, extendIToPosLp g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let μPos := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  have hmp := measurePreserving_projIcc
  have hrestr : μPos.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    dsimp only [μPos]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr Set.Icc_subset_Ici_self]
  have hae : (fun x : ℝ ↦ ⟪(extendIToPosLp f : ℝ → ℂ) x, (extendIToPosLp g : ℝ → ℂ) x⟫_ℂ)
      =ᵐ[μPos] (Set.Icc (0 : ℝ) 1).indicator
        (fun x ↦ ⟪(f : I → ℂ) (Set.projIcc 0 1 zero_le_one x),
          (g : I → ℂ) (Set.projIcc 0 1 zero_le_one x)⟫_ℂ) := by
    filter_upwards [extendIToPosLp_coeFn f, extendIToPosLp_coeFn g] with x hf hg
    rw [hf, hg]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      exact inner_zero_left (0 : ℂ)
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hae, integral_indicator measurableSet_Icc]
  change ∫ x, ⟪(f : I → ℂ) (Set.projIcc 0 1 zero_le_one x),
      (g : I → ℂ) (Set.projIcc 0 1 zero_le_one x)⟫_ℂ ∂(μPos.restrict (Set.Icc 0 1)) = _
  rw [hrestr]
  have hsm : AEStronglyMeasurable (fun y : I ↦ ⟪(f : I → ℂ) y, (g : I → ℂ) y⟫_ℂ)
      (Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (volume.restrict (Set.Icc 0 1))) := by
    rw [hmp.map_eq]
    exact (Lp.aestronglyMeasurable f).inner (𝕜 := ℂ) (Lp.aestronglyMeasurable g)
  have hin := integral_map (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hin
  exact hin.symm

private lemma extendIToPosLp_haarWaveletILp (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    extendIToPosLp (haarWaveletILp p (some ⟨r, n, j⟩)) = haarWaveletLp p (-(r : ℤ)) n.1 j := by
  ext1
  have h1 : (extendIToPosLp (haarWaveletILp p (some ⟨r, n, j⟩)) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦
        (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ) (Set.projIcc 0 1 zero_le_one x)) :=
    extendIToPosLp_coeFn _
  have hproj_ae : (fun x : ℝ ↦ (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ)
      (Set.projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1) (Set.projIcc 0 1 zero_le_one x : ℝ) :=
    measurePreserving_projIcc.quasiMeasurePreserving.ae_eq_comp
      (haarWaveletILp_some_coeFn p r n j)
  have hS1 : (({1} : Set ℝ)ᶜ : Set ℝ) ∈ ae (volume.restrict (Set.Ici (0 : ℝ))) :=
    ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)
  have hproj_pos : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))),
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ)
        (Set.projIcc 0 1 zero_le_one x)) x =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1)
        (Set.projIcc 0 1 zero_le_one x : ℝ)) x := by
    have hae_ind : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))),
        x ∈ Set.Icc (0 : ℝ) 1 → (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ)
          (Set.projIcc 0 1 zero_le_one x) =
        haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1) (Set.projIcc 0 1 zero_le_one x : ℝ) := by
      have h' : ∀ᵐ x ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Icc (0 : ℝ) 1)),
          (haarWaveletILp p (some ⟨r, n, j⟩) : I → ℂ) (Set.projIcc 0 1 zero_le_one x) =
          haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1) (Set.projIcc 0 1 zero_le_one x : ℝ) := by
        rw [Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr Set.Icc_subset_Ici_self]
        exact hproj_ae
      exact (ae_restrict_iff' measurableSet_Icc).mp h'
    filter_upwards [hae_ind] with x hx
    by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hm, hx hm]
    · simp [Set.indicator_of_notMem hm]
  filter_upwards [h1, hproj_pos, hS1, (haarWaveletLp_coeFn p (-(r : ℤ)) n.1 j).symm] with
      x hx1 hx2 hx_ne1 hlp
  rw [hx1, hx2]
  by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hm, Set.projIcc_of_mem zero_le_one hm, hlp]
  · rw [Set.indicator_of_notMem hm]
    by_contra hne
    rw [← hlp] at hne
    have hmem : x ∈ Set.Ico (0 : ℝ) 1 :=
      haarWavelet_support_subset_Ico p n.2 (Function.mem_support.mpr (Ne.symm hne))
    exact hm (Set.Ico_subset_Icc_self hmem)

theorem orthonormal_haarWaveletILp :
    Orthonormal ℂ (haarWaveletILp p) := by
  refine orthonormal_iff_ite.mpr fun idx₁ idx₂ ↦ ?_
  rcases idx₁ with _ | ⟨r₁, n₁, j₁⟩ <;> rcases idx₂ with _ | ⟨r₂, n₂, j₂⟩
  · simp only [haarWaveletILp, ite_true]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
      (measure_ne_top volume _) (measure_ne_top volume _), Set.inter_self,
      Measure.real, measure_univ, ENNReal.toReal_one, RCLike.ofReal_one]
  · simp only [haarWaveletILp, reduceCtorEq, ite_false]
    rw [inner_sum]
    simp_rw [inner_smul_right, L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
      (measure_ne_top volume _) (haarCellI_measure_ne_top p _ _),
      Set.univ_inter, volumeReal_haarCellI]
    have hconst : ∀ ℓ : Fin p,
        (Complex.ofReal ((p : ℝ) ^ ((r₂ : ℝ) / 2)) *
          padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) *
        Complex.ofReal ((p : ℝ) ^ (-((r₂ + 1 : ℕ) : ℤ))) =
        (Complex.ofReal ((p : ℝ) ^ ((r₂ : ℝ) / 2)) *
          Complex.ofReal ((p : ℝ) ^ (-((r₂ + 1 : ℕ) : ℤ)))) *
          padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) := fun ℓ ↦ by ring
    change ∑ ℓ : Fin p, (Complex.ofReal ((p : ℝ) ^ ((r₂ : ℝ) / 2)) *
        padicWaveletChar p ((j₂.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) *
      Complex.ofReal ((p : ℝ) ^ (-((r₂ + 1 : ℕ) : ℤ))) = 0
    simp_rw [hconst, ← Finset.mul_sum, sum_padicWaveletChar_mean p j₂, mul_zero]
  · have hsym : ⟪haarWaveletILp p (some ⟨r₁, n₁, j₁⟩), haarWaveletILp p none⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      have h0 : ⟪haarWaveletILp p none, haarWaveletILp p (some ⟨r₁, n₁, j₁⟩)⟫_ℂ = 0 := by
        simp only [haarWaveletILp, inner_sum, inner_smul_right]
        simp_rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _
          (measure_ne_top volume _) (haarCellI_measure_ne_top p _ _),
          Set.univ_inter, volumeReal_haarCellI]
        have hconst : ∀ ℓ : Fin p,
            (Complex.ofReal ((p : ℝ) ^ ((r₁ : ℝ) / 2)) *
              padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) *
            Complex.ofReal ((p : ℝ) ^ (-((r₁ + 1 : ℕ) : ℤ))) =
            (Complex.ofReal ((p : ℝ) ^ ((r₁ : ℝ) / 2)) *
              Complex.ofReal ((p : ℝ) ^ (-((r₁ + 1 : ℕ) : ℤ)))) *
              padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) := fun ℓ ↦ by ring
        change ∑ ℓ : Fin p, (Complex.ofReal ((p : ℝ) ^ ((r₁ : ℝ) / 2)) *
            padicWaveletChar p ((j₁.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ)) *
          Complex.ofReal ((p : ℝ) ^ (-((r₁ + 1 : ℕ) : ℤ))) = 0
        simp_rw [hconst, ← Finset.mul_sum, sum_padicWaveletChar_mean p j₁, mul_zero]
      rw [h0, map_zero]
    rw [hsym]; simp
  · rw [← inner_extendIToPosLp, extendIToPosLp_haarWaveletILp, extendIToPosLp_haarWaveletILp]
    have horth := orthonormal_iff_ite.mp (orthonormal_haarWaveletLp p)
      (-(r₁ : ℤ), n₁.1, j₁) (-(r₂ : ℤ), n₂.1, j₂)
    dsimp only at horth
    have hidx : ((-(r₁ : ℤ), n₁.1, j₁) = (-(r₂ : ℤ), n₂.1, j₂)) ↔
        (Option.some (⟨r₁, n₁, j₁⟩ : Σ r : ℕ, Fin (p ^ r) × Fin (p - 1)) =
          some ⟨r₂, n₂, j₂⟩) := by
      constructor
      · intro h
        have hr : r₁ = r₂ := by
          have := congrArg Prod.fst h; dsimp at this; omega
        subst hr
        have hn : n₁ = n₂ := Fin.ext (congrArg (Prod.fst ∘ Prod.snd) h)
        have hj : j₁ = j₂ := congrArg (Prod.snd ∘ Prod.snd) h
        subst hn; subst hj; rfl
      · intro h; cases h; rfl
    rw [horth]
    by_cases h : ((-(r₁ : ℤ), n₁.1, j₁) = (-(r₂ : ℤ), n₂.1, j₂))
    · simp [h, hidx.mp h]
    · simp [h, mt hidx.mpr h]

theorem orthogonal_span_haarWaveletILp_eq_bot :
    (Submodule.span ℂ (Set.range (haarWaveletILp p)))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro f hf_mem; rw [Submodule.mem_bot]
  have hf_orth : ∀ idx, ⟪haarWaveletILp p idx, f⟫_ℂ = 0 := fun idx ↦ by
    have h := (Submodule.mem_orthogonal _ f).mp hf_mem (haarWaveletILp p idx)
      (Submodule.subset_span ⟨idx, rfl⟩)
    simpa [inner_conj_symm] using h
  let F := extendIToPosLp f
  have hF_orth : ∀ R : ℤ, ∀ N : ℕ, ∀ J : Fin (p - 1), ⟪haarWaveletLp p R N J, F⟫_ℂ = 0 := by
    intro R N J
    by_cases hR : R ≤ 0
    · let r : ℕ := (-R).toNat
      have hr : R = -(r : ℤ) := by omega
      by_cases hN : N < p ^ r
      · rw [hr, ← extendIToPosLp_haarWaveletILp p r ⟨N, hN⟩ J, inner_extendIToPosLp]
        exact hf_orth (some ⟨r, ⟨N, hN⟩, J⟩)
      · push Not at hN
        have hdisj : Disjoint (haarCell p R N) (Set.Ico (0 : ℝ) 1) := by
          refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          rw [haarCell_def] at hx1
          have h1 : (1 : ℝ) ≤ (N : ℝ) * (p : ℝ) ^ R := by
            have hNr : (p : ℝ) ^ r ≤ N := by rw [← Nat.cast_pow]; exact_mod_cast hN
            calc (1 : ℝ) = (p : ℝ) ^ r * (p : ℝ) ^ R := by
                  rw [hr, ← zpow_natCast, ← zpow_add₀ (hp0'' p).ne', add_neg_cancel, zpow_zero]
              _ ≤ (N : ℝ) * (p : ℝ) ^ R :=
                  mul_le_mul_of_nonneg_right hNr (zpow_nonneg (hp0'' p).le _)
          linarith [hx1.1, hx2.2]
        have hae : (fun x : ℝ ↦ ⟪(haarWaveletLp p R N J : ℝ → ℂ) x, (F : ℝ → ℂ) x⟫_ℂ)
            =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] 0 := by
          have hS1 : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))), x ≠ (1 : ℝ) :=
            ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)
          filter_upwards [haarWaveletLp_coeFn p R N J, extendIToPosLp_coeFn f, hS1] with
              x hψ hFx hx1
          rw [hψ, hFx, Pi.zero_apply]
          by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
          · have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
            have hnot : x ∉ haarCell p R N := Set.disjoint_right.mp hdisj hxIco
            have h0 : haarWavelet p R N (J.1 + 1) x = 0 := by
              rw [haarWavelet_eq_sum_indicator]
              refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
              have hnotℓ : x ∉ haarCell p (R - 1) (p * N + ℓ.1) := fun hmem ↦ hnot <| by
                rw [← iUnion_haarCell_children p R N]
                exact Set.mem_iUnion.mpr ⟨ℓ, hmem⟩
              simp [Set.indicator_of_notMem hnotℓ]
            simp [h0]
          · simp [Set.indicator_of_notMem hxI]
        rw [L2.inner_def, integral_congr_ae hae]
        simp only [Pi.zero_apply, integral_zero]
    · push Not at hR
      by_cases hN0 : N = 0
      · subst hN0
        let c : ℂ := Complex.ofReal ((p : ℝ) ^ (-(R : ℝ) / 2))
        have hae : (fun x : ℝ ↦ ⟪(haarWaveletLp p R 0 J : ℝ → ℂ) x, (F : ℝ → ℂ) x⟫_ℂ)
            =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
            fun x ↦ star c * ((Set.Icc (0 : ℝ) 1).indicator (fun y ↦
              (f : I → ℂ) (Set.projIcc 0 1 zero_le_one y)) x) := by
          have hS1 : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))), x ≠ (1 : ℝ) :=
            ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)
          filter_upwards [haarWaveletLp_coeFn p R 0 J, extendIToPosLp_coeFn f, hS1] with
              x hψ hFx hx1
          rw [hψ, hFx]
          by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
          · have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
            have hpR1 : (1 : ℝ) ≤ (p : ℝ) ^ (R - 1) := one_le_zpow₀ (hp1'' p).le (by omega)
            have h0mem : x ∈ haarCell p (R - 1) (p * 0 + 0) := by
              rw [haarCell_def]
              refine ⟨by simpa using hxIco.1, ?_⟩
              simpa using lt_of_lt_of_le hxIco.2 hpR1
            have hother (ℓ : Fin p) (hℓ : ℓ ≠ 0) : x ∉ haarCell p (R - 1) (p * 0 + ℓ.1) := by
              intro hm
              rw [haarCell_def] at hm
              have h1le : (1 : ℝ) ≤ ℓ.1 := by
                exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hℓ)
              have hle : (1 : ℝ) ≤ ((p * 0 + ℓ.1 : ℕ) : ℝ) * (p : ℝ) ^ (R - 1) := by
                simpa using mul_le_mul h1le hpR1 zero_le_one (by positivity)
              linarith [hm.1, hxIco.2]
            have h0ℓ (ℓ : Fin p) (hℓ : ℓ ≠ 0) :
                Complex.ofReal ((p : ℝ) ^ (-(R : ℝ) / 2)) *
                  padicWaveletChar p ((J.1 + 1 : ℕ) : ℤ) (ℓ.1 : ℤ) *
                  (haarCell p (R - 1) (p * 0 + ℓ.1)).indicator (1 : ℝ → ℂ) x = 0 := by
              rw [Set.indicator_of_notMem (hother ℓ hℓ), mul_zero]
            have hval : haarWavelet p R 0 (J.1 + 1) x = c := by
              rw [haarWavelet_eq_sum_indicator,
                Finset.sum_eq_single (0 : Fin p) (fun ℓ _ hℓ ↦ h0ℓ ℓ hℓ)
                  (fun h ↦ absurd (Finset.mem_univ _) h),
                Fin.val_zero, Set.indicator_of_mem h0mem, Pi.one_apply, mul_one]
              rw [padicWaveletChar_def]; simp [c]
            rw [hval, RCLike.inner_apply, RCLike.star_def, mul_comm]
          · simp [Set.indicator_of_notMem hxI]
        rw [L2.inner_def, integral_congr_ae hae, integral_const_mul]
        have heq_int : ∫ x, (Set.Icc (0 : ℝ) 1).indicator (fun y ↦
            (f : I → ℂ) (Set.projIcc 0 1 zero_le_one y)) x ∂(volume.restrict (Set.Ici (0 : ℝ))) =
            ⟪haarWaveletILp p none, f⟫_ℂ := by
          have hmp := measurePreserving_projIcc
          have hrestr : (volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Icc (0 : ℝ) 1) =
              volume.restrict (Set.Icc (0 : ℝ) 1) := by
            rw [Measure.restrict_restrict measurableSet_Icc,
              Set.inter_eq_left.mpr Set.Icc_subset_Ici_self]
          rw [integral_indicator measurableSet_Icc]
          change ∫ x, (f : I → ℂ) (Set.projIcc 0 1 zero_le_one x)
            ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Icc (0 : ℝ) 1)) = _
          rw [hrestr]
          have hsm : AEStronglyMeasurable (fun y : I ↦ (f : I → ℂ) y) (volume : Measure I) :=
            Lp.aestronglyMeasurable f
          have hsm' : AEStronglyMeasurable (fun y : I ↦ (f : I → ℂ) y)
              (Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one)
                (volume.restrict (Set.Icc 0 1))) := by
            rw [hmp.map_eq]; exact hsm
          have hin := integral_map (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            hmp.measurable.aemeasurable hsm'
          rw [hmp.map_eq] at hin
          rw [← hin, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [haarWaveletILp_none_coeFn p] with y hy
          simp [hy, RCLike.inner_apply]
        rw [heq_int, hf_orth none, mul_zero]
      · have hdisj : Disjoint (haarCell p R N) (Set.Ico (0 : ℝ) 1) := by
          refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          rw [haarCell_def] at hx1
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          have hpR1 : (1 : ℝ) ≤ (p : ℝ) ^ R := one_le_zpow₀ (hp1'' p).le (by omega)
          have h1 : (1 : ℝ) ≤ (N : ℝ) * (p : ℝ) ^ R := by nlinarith
          linarith [hx1.1, hx2.2]
        have hae : (fun x : ℝ ↦ ⟪(haarWaveletLp p R N J : ℝ → ℂ) x, (F : ℝ → ℂ) x⟫_ℂ)
            =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] 0 := by
          have hS1 : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))), x ≠ (1 : ℝ) :=
            ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)
          filter_upwards [haarWaveletLp_coeFn p R N J, extendIToPosLp_coeFn f, hS1] with
              x hψ hFx hx1
          rw [hψ, hFx, Pi.zero_apply]
          by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
          · have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
            have hnot : x ∉ haarCell p R N := Set.disjoint_right.mp hdisj hxIco
            have h0 : haarWavelet p R N (J.1 + 1) x = 0 := by
              rw [haarWavelet_eq_sum_indicator]
              refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
              have hnotℓ : x ∉ haarCell p (R - 1) (p * N + ℓ.1) := fun hmem ↦ hnot <| by
                rw [← iUnion_haarCell_children p R N]
                exact Set.mem_iUnion.mpr ⟨ℓ, hmem⟩
              simp [Set.indicator_of_notMem hnotℓ]
            simp [h0]
          · simp [Set.indicator_of_notMem hxI]
        rw [L2.inner_def, integral_congr_ae hae]
        simp only [Pi.zero_apply, integral_zero]
  have hF_zero : F = 0 := by
    have hmem : F ∈ (Submodule.span ℂ (Set.range fun idx : ℤ × ℕ × Fin (p - 1) ↦
        haarWaveletLp p idx.1 idx.2.1 idx.2.2))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hu
      rcases hy with ⟨⟨R, N, J⟩, rfl⟩
      exact hF_orth R N J
    have hbot := orthogonal_span_haarWaveletLp_eq_bot p
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hnorm : ⟪f, f⟫_ℂ = 0 := by
    dsimp only [F] at hF_zero
    rw [← inner_extendIToPosLp, hF_zero, inner_zero_left]
  exact inner_self_eq_zero.mp hnorm

/-- Orthonormal Hilbert basis of generalized Haar wavelets on $L^2([0, 1], \lambda)$. -/
def haarWaveletBasisI :
    HilbertBasis (Option (Σ r : ℕ, Fin (p ^ r) × Fin (p - 1))) ℂ (Lp ℂ 2 (volume : Measure I)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_haarWaveletILp p)
    (orthogonal_span_haarWaveletILp_eq_bot p)

@[simp] theorem haarWaveletBasisI_apply
    (idx : Option (Σ r : ℕ, Fin (p ^ r) × Fin (p - 1))) :
    haarWaveletBasisI p idx = haarWaveletILp p idx :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_haarWaveletILp p)
    (orthogonal_span_haarWaveletILp_eq_bot p)) idx

end HaarWaveletsI

section KozyrevWavelets

variable (p : ℕ) [Fact p.Prime]

/-- Orthonormal Hilbert basis of Kozyrev wavelets on $L^2(\mathbb{Q}_p, \mu)$ obtained by
pulling back `haarWaveletBasisPos` via `monnaPullbackRealLIE`. -/
def kozyrevWaveletBasisPos :
    HilbertBasis (ℤ × ℕ × Fin (p - 1)) ℂ (Lp ℂ 2 (padicHaar p)) :=
  (haarWaveletBasisPos p).mapₗᵢ (monnaPullbackRealLIE p)

@[simp] theorem kozyrevWaveletBasisPos_apply (idx : ℤ × ℕ × Fin (p - 1)) :
    kozyrevWaveletBasisPos p idx = monnaPullbackRealLIE p (haarWaveletBasisPos p idx) :=
  HilbertBasis.mapₗᵢ_apply _ _ idx

/-- Orthonormal Hilbert basis of Kozyrev wavelets on $L^2(\mathbb{Z}_p, \mu)$ obtained by
pulling back `haarWaveletBasisI` via `monnaPullbackLIE`. -/
def kozyrevWaveletBasisI :
    HilbertBasis (Option (Σ r : ℕ, Fin (p ^ r) × Fin (p - 1))) ℂ (Lp ℂ 2 (padicIntHaar p)) :=
  (haarWaveletBasisI p).mapₗᵢ (monnaPullbackLIE p)

@[simp] theorem kozyrevWaveletBasisI_apply
    (idx : Option (Σ r : ℕ, Fin (p ^ r) × Fin (p - 1))) :
    kozyrevWaveletBasisI p idx = monnaPullbackLIE p (haarWaveletBasisI p idx) :=
  HilbertBasis.mapₗᵢ_apply _ _ idx

theorem kozyrevWaveletBasisI_none :
    (kozyrevWaveletBasisI p none : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] 1 := by
  rw [kozyrevWaveletBasisI_apply, monnaPullbackLIE_def, haarWaveletBasisI_apply]
  have h1 := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (monnaMod0MeasureIso p).measurePreserving (monnaMod0MeasureIso p).measurePreserving_invFun
    (monnaMod0MeasureIso p).right_inv_ae (haarWaveletILp p none)
  have h2 := (monnaMod0MeasureIso p).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (haarWaveletILp_none_coeFn p)
  exact h1.trans h2

/-- Explicit Kozyrev wavelet on $\mathbb{Z}_p$:
$\Psi_{j, a, r}(z) = p^{r/2} e^{2\pi i (j + 1) d_r(z) / p} \mathbf{1}_{a + p^r \mathbb{Z}_p}(z)$. -/
def kozyrevWaveletInt (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) (z : ℤ_[p]) : ℂ :=
  if ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ)) then
    Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
      padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (z.digit r : ℤ)
  else 0

/-- Definitional unfolding of `kozyrevWaveletInt`. -/
theorem kozyrevWaveletInt_def (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) (z : ℤ_[p]) :
    kozyrevWaveletInt p r a j z =
      if ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ)) then
        Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
          padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (z.digit r : ℤ)
      else 0 := by rfl

private lemma measurable_kozyrevWaveletInt (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) :
    Measurable (kozyrevWaveletInt p r a j) := by
  have hball : MeasurableSet {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(r : ℤ))} :=
    measurableSet_closedBall (x := a) (ε := (p : ℝ) ^ (-(r : ℤ)))
  have hdig : Measurable fun z : ℤ_[p] ↦ z.digit r := by
    have hpow : Measurable fun z : ℤ_[p] ↦ z.appr (r + 1) :=
      (PadicInt.continuous_appr (r + 1)).measurable
    have heq : (fun z : ℤ_[p] ↦ z.digit r) = fun z ↦ z.appr (r + 1) / p ^ r :=
      funext fun z ↦ PadicInt.digit_eq_appr_div z r
    rw [heq]
    exact (measurable_from_nat (f := fun n ↦ n / p ^ r)).comp hpow
  refine Measurable.ite hball (measurable_const.mul
    ((measurable_from_nat (f := fun d ↦ padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (d : ℤ))).comp
      hdig)) measurable_const

lemma memLp_kozyrevWaveletInt (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) :
    MemLp (kozyrevWaveletInt p r a j) 2 (padicIntHaar p) := by
  have : IsFiniteMeasure (padicIntHaar p) := ⟨padicIntHaar_univ p ▸ ENNReal.one_lt_top⟩
  refine MemLp.of_bound (measurable_kozyrevWaveletInt p r a j).aestronglyMeasurable
    ((p : ℝ) ^ ((r : ℝ) / 2)) (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [kozyrevWaveletInt]
  split_ifs with h
  · rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (hp0'' p).le _)]
    have hc : ‖padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (z.digit r : ℤ)‖ = 1 := by
      rw [padicWaveletChar_def]
      rw [show (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℤ) : ℂ) * ((z.digit r : ℤ) : ℂ) /
          (p : ℂ)) = (((2 * Real.pi * (((j.1 + 1 : ℕ) : ℝ) * (z.digit r : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
          Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hc, mul_one]
  · simp only [norm_zero]; positivity

/-- $L^2(\mathbb{Z}_p, \mu)$ representing the Kozyrev wavelet `kozyrevWaveletInt p r a j`. -/
def kozyrevWaveletIntLp (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) : Lp ℂ 2 (padicIntHaar p) :=
  (memLp_kozyrevWaveletInt p r a j).toLp _

theorem kozyrevWaveletIntLp_coeFn (r : ℕ) (a : ℤ_[p]) (j : Fin (p - 1)) :
    (kozyrevWaveletIntLp p r a j : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] kozyrevWaveletInt p r a j :=
  (memLp_kozyrevWaveletInt p r a j).coeFn_toLp

lemma padicRevDigits_lt {r a : ℕ} (ha : a < p ^ r) : padicRevDigits p r a < p ^ r := by
  have hne : (monnaInt p (a : ℤ_[p]) : ℝ) ≠ 1 := fun h1 ↦ by
    have hdk := congrArg (fun z : ℤ_[p] ↦ z.digit r) (eq_neg_one_of_monnaInt_eq_one p h1)
    rw [digit_natCast_eq_zero_of_lt p ha le_rfl, PadicInt.neg_one_digit] at hdk
    have := (Fact.out : p.Prime).two_le; omega
  exact_mod_cast (div_lt_one (pow_pos (hp0'' p) r)).mp
    ((monnaInt_natCast_eq_div p ha).symm ▸ lt_of_le_of_ne (monnaInt p _).2.2 hne)

lemma padicRevDigits_padicRevDigits {r a : ℕ} (ha : a < p ^ r) :
    padicRevDigits p r (padicRevDigits p r a) = a := by
  let d : ℕ → ℕ := fun i ↦ if hi : i < r then (a : ℤ_[p]).digit (r - 1 - i) else 0
  have hd : ∀ i, d i < p := fun i ↦ by
    dsimp only [d]; split_ifs with hi
    · exact PadicInt.digit_lt _ _
    · exact (Fact.out : p.Prime).pos
  have hsum : (∑' i : ℕ, (d i : ℤ_[p]) * (p : ℤ_[p]) ^ i) = (padicRevDigits p r a : ℤ_[p]) := by
    have hfin : ∑ i ∈ Finset.range r, (d i : ℤ_[p]) * (p : ℤ_[p]) ^ i =
        (padicRevDigits p r a : ℤ_[p]) := by
      rw [padicRevDigits_def, Nat.cast_sum]
      calc ∑ i ∈ Finset.range r, (d i : ℤ_[p]) * (p : ℤ_[p]) ^ i
          = ∑ i ∈ Finset.range r, ((a : ℤ_[p]).digit (r - 1 - i) : ℤ_[p]) * (p : ℤ_[p]) ^ i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [d, Finset.mem_range.mp hi]
        _ = ∑ i ∈ Finset.range r, ((a : ℤ_[p]).digit i : ℤ_[p]) *
              (p : ℤ_[p]) ^ (r - 1 - i) := by
            rw [← Finset.sum_range_reflect (fun i ↦ ((a : ℤ_[p]).digit i : ℤ_[p]) *
              (p : ℤ_[p]) ^ (r - 1 - i)) r]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' := Finset.mem_range.mp hi
            rw [Nat.sub_sub_self (by omega)]
        _ = _ := by push_cast; rfl
    rw [← hfin]
    exact tsum_eq_sum fun i hi ↦ by simp [d, Finset.mem_range.not.mp hi]
  have hdig (i : ℕ) (hi : i < r) :
      ((padicRevDigits p r a : ℕ) : ℤ_[p]).digit i = (a : ℤ_[p]).digit (r - 1 - i) := by
    rw [← hsum, PadicInt.digit_tsum_natCast_mul_pow hd i]
    simp [d, hi]
  calc padicRevDigits p r (padicRevDigits p r a)
      = ∑ i ∈ Finset.range r, ((padicRevDigits p r a : ℕ) : ℤ_[p]).digit i *
          p ^ (r - 1 - i) := by rw [padicRevDigits_def]
    _ = ∑ i ∈ Finset.range r, (a : ℤ_[p]).digit (r - 1 - i) * p ^ (r - 1 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hdig i (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range r, (a : ℤ_[p]).digit i * p ^ i :=
        Finset.sum_range_reflect (fun i ↦ (a : ℤ_[p]).digit i * p ^ i) r
    _ = (a : ℤ_[p]).appr r := (PadicInt.appr_eq_sum_digit_mul_pow (a : ℤ_[p]) r).symm
    _ = a := by rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt ha]

theorem kozyrevWaveletBasisI_some_eq (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    kozyrevWaveletBasisI p (some ⟨r, n, j⟩) =
      kozyrevWaveletIntLp p r ((padicRevDigits p r n.1 : ℕ) : ℤ_[p]) j := by
  let a : ℕ := padicRevDigits p r n.1
  have ha : a < p ^ r := padicRevDigits_lt p n.2
  have hrev : padicRevDigits p r a = n.1 := padicRevDigits_padicRevDigits p n.2
  ext1
  rw [kozyrevWaveletBasisI_apply, monnaPullbackLIE_def, haarWaveletBasisI_apply]
  have h1 := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (monnaMod0MeasureIso p).measurePreserving (monnaMod0MeasureIso p).measurePreserving_invFun
    (monnaMod0MeasureIso p).right_inv_ae (haarWaveletILp p (some ⟨r, n, j⟩))
  have h2 := (monnaMod0MeasureIso p).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (haarWaveletILp_some_coeFn p r n j)
  conv at h2 => rhs; rw [monnaMod0MeasureIso_toFun]
  have hbad : padicIntHaar p
      (Set.range (fun b : Fin (p ^ (r + 1)) ↦ (b.1 : ℤ_[p]) - (p : ℤ_[p]) ^ (r + 1))) = 0 := by
    rw [Set.range_eq_iUnion]
    exact measure_iUnion_null fun b ↦ measure_singleton _
  have hbad_ae : ∀ᵐ z ∂(padicIntHaar p), ∀ b : Fin (p ^ (r + 1)),
      z ≠ (b.1 : ℤ_[p]) - (p : ℤ_[p]) ^ (r + 1) := by
    have hmem : ∀ᵐ z ∂(padicIntHaar p), z ∉
        Set.range (fun b : Fin (p ^ (r + 1)) ↦ (b.1 : ℤ_[p]) - (p : ℤ_[p]) ^ (r + 1)) := by
      rw [ae_iff]
      convert hbad using 2
      ext z; simp
    filter_upwards [hmem] with z hz b hzb
    exact hz ⟨b, hzb.symm⟩
  have hae_match : (fun z : ℤ_[p] ↦ haarWavelet p (-(r : ℤ)) n.1 (j.1 + 1) (monnaInt p z))
      =ᵐ[padicIntHaar p] kozyrevWaveletInt p r (a : ℤ_[p]) j := by
    filter_upwards [hbad_ae] with z hz_good
    let b := z.appr r
    have hb : b < p ^ r := z.appr_lt r
    let z' : ℤ_[p] := (PadicInt.digitShift (p := p))^[r] z
    have hdecomp : z = (b : ℤ_[p]) + (p : ℤ_[p]) ^ r * z' :=
      PadicInt.eq_appr_add_pow_mul_iterate_digitShift z r
    let ℓ : Fin p := ⟨z.digit r, z.digit_lt r⟩
    have hdig0 : z'.digit 0 = ℓ.1 := by
      dsimp only [ℓ, z']
      simpa using PadicInt.digit_iterate_digitShift z r 0
    have hz'_split : z' = (ℓ.1 : ℤ_[p]) + (p : ℤ_[p]) * z'.digitShift := by
      conv_lhs => rw [PadicInt.eq_digit_zero_add_mul_digitShift z', hdig0]
    have hz'_ds_ne : z'.digitShift ≠ -1 := fun hneg ↦ by
      let m := z.appr (r + 1)
      have hb1 : m < p ^ (r + 1) := z.appr_lt (r + 1)
      have hds_eq : (PadicInt.digitShift (p := p))^[r + 1] z = z'.digitShift :=
        Function.iterate_succ_apply' _ r z
      have hdec1 := PadicInt.eq_appr_add_pow_mul_iterate_digitShift z (r + 1)
      have heq : z = (m : ℤ_[p]) - (p : ℤ_[p]) ^ (r + 1) := by
        conv_lhs => rw [hdec1, hds_eq, hneg]
        dsimp only [m]
        ring
      exact hz_good ⟨m, hb1⟩ heq
    have hds_lt : (monnaInt p z'.digitShift : ℝ) < 1 :=
      lt_of_le_of_ne (monnaInt p _).2.2 fun h1 ↦
        hz'_ds_ne (eq_neg_one_of_monnaInt_eq_one p h1)
    have hℓ_p1 : ℓ.1 < p ^ 1 := by simp [ℓ.2]
    have hrev1 : padicRevDigits p 1 ℓ.1 = ℓ.1 := by
      have hdig_ell : (ℓ.1 : ℤ_[p]).digit 0 = ℓ.1 := by
        have h := PadicInt.appr_eq_sum_digit_mul_pow (ℓ.1 : ℤ_[p]) 1
        rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt hℓ_p1, Finset.sum_range_one, pow_zero,
          mul_one] at h
        exact h.symm
      rw [padicRevDigits_def, Finset.sum_range_one, tsub_self, pow_zero, mul_one, hdig_ell]
    have hz'_monna : (monnaInt p z' : ℝ) = ((ℓ.1 : ℝ) + (monnaInt p z'.digitShift : ℝ)) / p := by
      have hm := monnaInt_add_p_pow_mul p hℓ_p1 z'.digitShift
      rw [pow_one, ← hz'_split, monnaInt_natCast_eq_div p hℓ_p1, hrev1, pow_one, zpow_neg,
        zpow_natCast, pow_one, inv_mul_eq_div, ← add_div] at hm
      exact hm
    have hz'_lt : (monnaInt p z' : ℝ) < 1 := by
      rw [hz'_monna, div_lt_one (hp0'' p)]
      have hℓ1 : (ℓ.1 : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt ℓ.2
      linarith
    have hmonna : (monnaInt p z : ℝ) = ((padicRevDigits p r b : ℝ) + (monnaInt p z' : ℝ)) /
        (p : ℝ) ^ r := by
      have hm := monnaInt_add_p_pow_mul p hb z'
      rw [← hdecomp, monnaInt_natCast_eq_div p hb, zpow_neg, zpow_natCast, inv_mul_eq_div,
        ← add_div] at hm
      exact hm
    have hnorm_iff : ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) ↔ b = a :=
      (PadicInt.appr_eq_iff_norm_sub_le z ha).symm
    dsimp only [kozyrevWaveletInt]
    by_cases hba : b = a
    · have hnorm : ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := hnorm_iff.mpr hba
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnorm h)]
      have hrev_b : padicRevDigits p r b = n.1 := hba ▸ hrev
      have hmonna_cell : (monnaInt p z : ℝ) ∈ haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1) := by
        have hp_pos : (0 : ℝ) < p := hp0'' p
        have hpr_pos : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp_pos r
        have hpr1 : (p : ℝ) ^ (-(r : ℤ) - 1) = ((p : ℝ) ^ r * p)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne', zpow_neg, zpow_neg, zpow_natCast, zpow_one,
            mul_inv]
        have hds0 : 0 ≤ (monnaInt p z'.digitShift : ℝ) := (monnaInt p _).2.1
        have hval : (monnaInt p z : ℝ) =
            ((p * n.1 + ℓ.1 : ℕ) + (monnaInt p z'.digitShift : ℝ)) *
              (p : ℝ) ^ (-(r : ℤ) - 1) := by
          rw [hmonna, hrev_b, hz'_monna, hpr1, Nat.cast_add, Nat.cast_mul]
          field_simp [hp_pos.ne', hpr_pos.ne']
          ring
        rw [haarCell_def]
        refine ⟨?_, ?_⟩
        · rw [hval]; exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hp_pos.le _)
        · rw [hval]; exact mul_lt_mul_of_pos_right (by linarith) (zpow_pos hp_pos _)
      have hdisj (ℓ' : Fin p) (hℓ' : ℓ' ≠ ℓ) :
          (monnaInt p z : ℝ) ∉ haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ'.1) := fun hm ↦
        Set.disjoint_left.mp (pairwiseDisjoint_haarCell p (-(r : ℤ) - 1)
          (Set.mem_univ (p * n.1 + ℓ'.1)) (Set.mem_univ (p * n.1 + ℓ.1))
          (by intro heq; apply hℓ'; ext; omega)) hm hmonna_cell
      rw [haarWavelet_eq_sum_indicator, Finset.sum_eq_single ℓ
        (fun ℓ' _ hne ↦ by simp [Set.indicator_of_notMem (hdisj ℓ' hne)])
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hmonna_cell, Pi.one_apply,
        mul_one]
      have hpow : -((-(r : ℤ) : ℤ) : ℝ) / 2 = (r : ℝ) / 2 := by push_cast; ring
      rw [hpow]
    · have hnorm : ¬‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := mt hnorm_iff.mp hba
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnorm)]
      have hrev_ne : padicRevDigits p r b ≠ n.1 := fun heq ↦ by
        have h1' := congrArg (padicRevDigits p r) heq
        rw [padicRevDigits_padicRevDigits p hb] at h1'
        exact hba h1'
      have hnot_cell : (monnaInt p z : ℝ) ∉ haarCell p (-(r : ℤ)) n.1 := by
        rw [haarCell_def]
        rintro ⟨hlo, hhi⟩
        have hpr_pos : (0 : ℝ) < (p : ℝ) ^ r := pow_pos (hp0'' p) r
        have hlo' : (n.1 : ℝ) ≤ (padicRevDigits p r b : ℝ) + (monnaInt p z' : ℝ) := by
          rw [hmonna, zpow_neg, zpow_natCast] at hlo
          have hlo1 : (n.1 : ℝ) * ((p : ℝ) ^ r)⁻¹ ≤
              ((padicRevDigits p r b : ℝ) + (monnaInt p z' : ℝ)) / (p : ℝ) ^ r := hlo
          rw [← div_eq_mul_inv] at hlo1
          exact (div_le_div_iff_of_pos_right hpr_pos).mp hlo1
        have hhi' : (padicRevDigits p r b : ℝ) + (monnaInt p z' : ℝ) < (n.1 : ℝ) + 1 := by
          rw [hmonna] at hhi
          have hhi2 := mul_lt_mul_of_pos_right hhi hpr_pos
          rw [div_mul_cancel₀ _ hpr_pos.ne', mul_assoc, ← zpow_natCast (p : ℝ) r,
            ← zpow_add₀ (hp0'' p).ne', neg_add_cancel, zpow_zero, mul_one] at hhi2
          exact hhi2
        have hz'0 : 0 ≤ (monnaInt p z' : ℝ) := (monnaInt p z').2.1
        rcases lt_or_gt_of_ne hrev_ne with hlt | hgt
        · have : (padicRevDigits p r b : ℝ) + 1 ≤ n.1 := by exact_mod_cast hlt
          linarith
        · have : (n.1 : ℝ) + 1 ≤ padicRevDigits p r b := by exact_mod_cast hgt
          linarith
      rw [haarWavelet_eq_sum_indicator]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hnotℓ : (monnaInt p z : ℝ) ∉ haarCell p (-(r : ℤ) - 1) (p * n.1 + ℓ.1) := fun hm ↦
        hnot_cell <| by
          rw [← iUnion_haarCell_children p (-(r : ℤ)) n.1]
          exact Set.mem_iUnion.mpr ⟨ℓ, hm⟩
      simp [Set.indicator_of_notMem hnotℓ]
  exact h1.trans (h2.trans (hae_match.trans (kozyrevWaveletIntLp_coeFn p r (a : ℤ_[p]) j).symm))

end KozyrevWavelets

end

end Papers.arxiv_2608_02103
