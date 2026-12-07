module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Følner Sequences, Generic Points, Bounded Observables, and Wiener's Lemma

Formalizes Subsection 2.3 (`sections/thmK.tex`, lines 204–340) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:
Lemma 2.5, generic-point facts (G1)–(G4),
`IsBoundedMeasurable` (including `IsBoundedMeasurable.norm_integral_le`), $L^2$ Cauchy–Schwarz,
double-average vanishing, `IsWeaklyMixingFunction`, the compact dual group `DualGroup Γ`,
the Bochner–Herglotz spectral measure `spectralMeasure ν f`, and Lemma 2.6 parts (a)–(d).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Finite-window averages and relative density bridges -/

section FolnerSumAvgProps
variable {ι E : Type*}

theorem norm_folnerSumAvg_le_folnerSumAvg_norm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset ι) (f : ι → E) : ‖folnerSumAvg F f‖ ≤ folnerSumAvg F (fun i ↦ ‖f i‖) :=
  norm_folnerSumAvg_le F f
theorem norm_folnerSumAvg_le_bound [SeminormedAddCommGroup E] [NormedSpace ℝ E] {F : Finset ι}
    (f : ι → E) {B : ℝ} (hB : ∀ i ∈ F, ‖f i‖ ≤ B) (hB0 : 0 ≤ B) : ‖folnerSumAvg F f‖ ≤ B :=
  norm_folnerSumAvg_le_of_le hB0 hB
theorem norm_folnerSumAvg_sq_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] (F : Finset ι)
    (x : ι → E) : ‖folnerSumAvg F x‖ ^ 2 ≤ folnerSumAvg F (fun i ↦ ‖x i‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_folnerSumAvg_le F x) 2).trans
    (sq_folnerSumAvg_le F fun i ↦ ‖x i‖)
theorem folnerRelDensity_eq_folnerSumAvg (F : Finset ι) (A : Set ι) :
    AddCommGroup.folnerRelDensity F A = folnerSumAvg F (A.indicator fun _ ↦ (1 : ℝ)) :=
  (folnerSumAvg_indicator_one F A).symm
private lemma folnerSumAvg_comm {κ : Type*} [AddCommMonoid E] [Module ℝ E] (F : Finset ι)
    (H : Finset κ) (g : ι → κ → E) : folnerSumAvg F (fun i ↦ folnerSumAvg H (fun j ↦ g i j)) =
      folnerSumAvg H (fun j ↦ folnerSumAvg F (fun i ↦ g i j)) := by
  simp only [folnerSumAvg_def, ← Finset.smul_sum]; rw [Finset.sum_comm, smul_comm]
theorem folnerSumAvg_mul_conj_folnerSumAvg (H : Finset ι) (a : ι → ℂ) :
    folnerSumAvg H a * conj (folnerSumAvg H a) =
      folnerSumAvg H (fun h ↦ folnerSumAvg H (fun h' ↦ a h * conj (a h'))) := by
  rw [folnerSumAvg_def, Complex.real_smul, map_mul, Complex.conj_ofReal, map_sum,
    mul_mul_mul_comm, Finset.sum_mul_sum]
  simp only [folnerSumAvg_def, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem folnerSumAvg_image_add_right {Γ : Type*} [AddGroup Γ] [DecidableEq Γ] [AddCommMonoid E]
    [Module ℝ E] (F : Finset Γ) (f : Γ → E) (c : Γ) :
    folnerSumAvg (F.image (· + c)) f = folnerSumAvg F (fun γ ↦ f (γ + c)) := by
  rw [folnerSumAvg_def, folnerSumAvg_def, Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h,
    Finset.card_image_of_injective _ (add_left_injective c)]
private lemma folnerSumAvg_comp_sub {Γ : Type*} [AddGroup Γ] [AddCommMonoid E] [Module ℝ E]
    (F : Finset Γ) (f : Γ → E) (δ : Γ) : folnerSumAvg F (fun γ ↦ f (γ - δ)) =
      folnerSumAvg (F.map (Equiv.addRight (-δ)).toEmbedding) f := by
  simp [folnerSumAvg_def, sub_eq_add_neg]
end FolnerSumAvgProps

/-! ### 2. Følner sequence invariance, shifts, and cardinality growth -/

section FolnerSeqProps
variable {Γ : Type*} [AddCommGroup Γ]

private lemma isFolnerSeq_card_pos {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (N : ℕ) :
    (0 : ℝ) < (Φ N).card := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
theorem isFolnerSeq_image_add_const [DecidableEq Γ] {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (h : Γ) :
    AddCommGroup.IsFolnerSeq (fun N ↦ (Φ N).image (· + h)) := hΦ.image_add_right fun _ ↦ h
theorem isFolnerSeq_image_sub [DecidableEq Γ] {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (h : ℕ → Γ) :
    AddCommGroup.IsFolnerSeq (fun N ↦ (Φ N).image (h N - ·)) := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image] at hΦ ⊢
  refine ⟨fun N ↦ (hΦ.1 N).image _, fun g ↦ (hΦ.2 (-g)).congr fun N ↦ ?_⟩
  set Ψ := (Φ N).image (h N - ·)
  have hinter : (Ψ ∩ Ψ.image (g + ·)).card = (Φ N ∩ (Φ N).image (-g + ·)).card := by
    refine Finset.card_bij (fun x _ ↦ h N - x) (fun x hx ↦ ?_)
      (fun _ _ _ _ heq ↦ sub_right_injective heq) (fun y hy ↦ ⟨h N - y, ?_, sub_sub_cancel _ _⟩)
    · rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, hb, hbx⟩
      rcases Finset.mem_image.mp hb with ⟨b, hb', rfl⟩
      exact Finset.mem_inter.mpr ⟨by simpa using ha,
        Finset.mem_image.mpr ⟨b, hb', by rw [← hbx]; abel⟩⟩
    · rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_image.mp hy2 with ⟨b, hb, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hy1, rfl⟩,
        Finset.mem_image.mpr ⟨h N - b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by abel⟩⟩
  rw [hinter, Finset.card_image_of_injective _ sub_right_injective]
theorem isFolnerSeq_image_const_sub [DecidableEq Γ] {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (h : Γ) :
    AddCommGroup.IsFolnerSeq (fun N ↦ (Φ N).image (h - ·)) := isFolnerSeq_image_sub hΦ fun _ ↦ h
theorem tendsto_folner_sdiff_div [DecidableEq Γ] {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (g : Γ) :
    Tendsto (fun N ↦ (((Φ N \ (Φ N).image (g + ·)).card : ℝ) / ((Φ N).card : ℝ))) atTop (𝓝 0) := by
  have hsub := ((AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ).2 g).const_sub 1
  rw [sub_self] at hsub; refine hsub.congr fun N ↦ ?_; have hc := isFolnerSeq_card_pos hΦ N
  have hcard : ((Φ N \ (Φ N).image (g + ·)).card : ℝ) +
      ((Φ N ∩ (Φ N).image (g + ·)).card : ℝ) = (Φ N).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (Φ N) ((Φ N).image (g + ·))
  rw [show ((Φ N \ (Φ N).image (g + ·)).card : ℝ) =
      (Φ N).card - (Φ N ∩ (Φ N).image (g + ·)).card by linarith, sub_div, div_self hc.ne']
theorem norm_folnerSumAvg_shift_sub_le [DecidableEq Γ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Finset Γ) (hF : F.Nonempty) (f : Γ → E) {B : ℝ} (hB : ∀ γ, ‖f γ‖ ≤ B)
    (g : Γ) : ‖folnerSumAvg F (fun γ ↦ f (g + γ)) - folnerSumAvg F f‖ ≤
      2 * B * (((F \ F.image (g + ·)).card : ℝ) / (F.card : ℝ)) := by
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hsum : ∑ γ ∈ F, f (g + γ) = ∑ δ ∈ F.image (g + ·), f δ :=
    (Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h).symm
  have hcard : (F.image (g + ·) \ F).card = (F \ F.image (g + ·)).card := by
    have h1 := Finset.card_sdiff_add_card_inter (F.image (g + ·)) F
    have h2 := Finset.card_sdiff_add_card_inter F (F.image (g + ·))
    rw [Finset.card_image_of_injective _ (add_right_injective g), Finset.inter_comm] at h1; omega
  rw [folnerSumAvg_def, folnerSumAvg_def, ← smul_sub, hsum, ← Finset.sum_sdiff_sub_sum_sdiff,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  have hbd : ∀ S : Finset Γ, ‖∑ x ∈ S, f x‖ ≤ B * S.card := fun S ↦
    (norm_sum_le S f).trans (by simpa [mul_comm] using Finset.sum_le_sum fun x _ ↦ hB x)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hbd _) (hbd _)))
    (inv_nonneg.mpr hc.le)).trans_eq (by rw [hcard]; field_simp; ring)
theorem tendsto_folnerSumAvg_shift_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (f : Γ → E) {B : ℝ}
    (hB : ∀ γ, ‖f γ‖ ≤ B) (g : Γ) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f (g + γ)) - folnerSumAvg (Φ N) f)
      atTop (𝓝 0) := by
  classical
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := (tendsto_folner_sdiff_div hΦ g).const_mul (2 * B); rw [mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_folnerSumAvg_shift_sub_le (Φ N) (hΦ.nonempty N) f hB g) hlim
private lemma tendsto_folnerSumAvg_add_right_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (f : Γ → E) {B : ℝ}
    (hB : ∀ γ, ‖f γ‖ ≤ B) (g : Γ) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ + g)) - folnerSumAvg (Φ N) f)
      atTop (𝓝 0) := by
  simpa only [add_comm _ g] using tendsto_folnerSumAvg_shift_sub hΦ f hB g
/-- In an infinite abelian group `Γ`, `(Φ N).card → ∞` along any Følner sequence. -/
theorem lem_folner_grow [Infinite Γ] {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ (Φ N).card) atTop atTop := hΦ.tendsto_card_atTop
theorem lem_folner_grow_real [Infinite Γ] {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ ((Φ N).card : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hΦ.tendsto_card_atTop
theorem infinite_of_eventually_lt_folnerRelDensity [Infinite Γ] {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) {R : Set Γ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ N in atTop, c < AddCommGroup.folnerRelDensity (Φ N) R) : R.Infinite := by
  classical
  intro hR
  have hlim : Tendsto (fun N ↦ (hR.toFinset.card : ℝ) / ((Φ N).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (lem_folner_grow_real hΦ)
  obtain ⟨N, hN1, hN2⟩ := (h.and (hlim.eventually (gt_mem_nhds hc))).exists
  refine not_lt.mpr (le_trans ?_ hN2.le) hN1
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
  gcongr; intro x hx; simpa using (Finset.mem_filter.mp hx).2
theorem infinite_of_upperBanachDensity_pos [Infinite Γ] {R : Set Γ}
    (hR : 0 < AddCommGroup.upperBanachDensity R) : R.Infinite := by
  obtain ⟨Φ, c, hΦ, hc, hlim⟩ := AddCommGroup.exists_isFolnerSeq_tendsto_folnerRelDensity hR
  exact infinite_of_eventually_lt_folnerRelDensity hΦ (half_pos hc)
    (hlim.eventually (lt_mem_nhds (half_lt_self hc)))
end FolnerSeqProps

/-! ### 3. Generic-point properties `(G1)–(G4)`, support, and ergodicity -/

section GenericPortmanteau
variable {Γ Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [VAdd Γ Y]

theorem eventually_lt_folnerRelDensity_of_isFolnerGeneric {ν : Measure Y} [IsFiniteMeasure ν]
    {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y) {O : Set Y} (hO : IsOpen O)
    {c : ℝ} (hc : ENNReal.ofReal c < ν O) :
    ∀ᶠ N in atTop, c < AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ y ∈ O} := by
  obtain ⟨F, hFO, hFc, hcF⟩ := hO.exists_lt_isClosed hc
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hFc
    (Set.disjoint_compl_left_iff_subset.mpr hFO)
  have h1 : ν.real F ≤ ∫ x, f x ∂ν := by
    rw [← integral_indicator_one hFc.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hFc.measurableSet)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x ↦ ?_
    by_cases hx : x ∈ F
    · have h1x : f x = 1 := hf1 hx; simp [hx, h1x]
    · simp [hx, (hf01 x).1]
  have h2 : c < ν.real F := by
    rcases lt_or_ge c 0 with h | h
    · exact h.trans_le measureReal_nonneg
    · rw [measureReal_def]; exact (ENNReal.ofReal_lt_iff_lt_toReal h (measure_ne_top _ _)).mp hcF
  filter_upwards [(hy f).eventually (lt_mem_nhds (h2.trans_le h1))] with N hN
  rw [folnerRelDensity_eq_folnerSumAvg]
  refine hN.trans_le (folnerSumAvg_mono fun γ _ ↦ ?_)
  by_cases h : γ +ᵥ y ∈ O
  · simp [h, (hf01 (γ +ᵥ y)).2]
  · have h0 : f (γ +ᵥ y) = 0 := hf0 h; simp [h, h0]
theorem exists_eventually_lt_folnerRelDensity_of_isFolnerGeneric {ν : Measure Y}
    [IsFiniteMeasure ν] {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y)
    {O : Set Y} (hO : IsOpen O) (hpos : 0 < ν O) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N in atTop, c < AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ y ∈ O} := by
  have hfin : ν O ≠ ⊤ := measure_ne_top _ _
  have hr : 0 < (ν O).toReal := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨(ν O).toReal / 2, by positivity,
    eventually_lt_folnerRelDensity_of_isFolnerGeneric hy hO ?_⟩
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin]; linarith
/-- Portmanteau lower bound `(G1)` for open sets at a generic point `y ∈ gen(ν, Φ)`. -/
theorem measureReal_le_liminf_folnerRelDensity {ν : Measure Y} [IsFiniteMeasure ν]
    {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y) {O : Set Y} (hO : IsOpen O) :
    ν.real O ≤
      Filter.liminf (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ y ∈ O}) atTop := by
  have hbdd := isCoboundedUnder_ge_of_le atTop
    fun N ↦ AddCommGroup.folnerRelDensity_le_one (Φ N) {γ : Γ | γ +ᵥ y ∈ O}
  rcases eq_or_ne (ν O) 0 with h0 | hne
  · simp only [measureReal_def, h0, ENNReal.toReal_zero]
    exact le_liminf_of_le hbdd (.of_forall fun N ↦ AddCommGroup.folnerRelDensity_nonneg (Φ N) _)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < ν.real O := ENNReal.toReal_pos hne (measure_ne_top _ _)
    let δ := min ε (ν.real O / 2)
    have hnn : 0 ≤ ν.real O - δ := by linarith [min_le_right ε (ν.real O / 2)]
    have hc : ENNReal.ofReal (ν.real O - δ) < ν O := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hnn (measure_ne_top _ _), ← measureReal_def]
      linarith [lt_min hε (half_pos hpos)]
    have hle := le_liminf_of_le hbdd
      ((eventually_lt_folnerRelDensity_of_isFolnerGeneric hy hO hc).mono fun _ h ↦ h.le)
    linarith [min_le_left ε (ν.real O / 2)]
/-- Fact `(G2)`: `ν.support` lies in the orbit closure of any point `y` generic for `ν`. -/
theorem support_subset_closure_orbit_of_isFolnerGeneric {ν : Measure Y} [IsFiniteMeasure ν]
    {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y) :
    ν.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ y) := by
  classical
  intro p hp; rw [mem_closure_iff]; intro O hO hpO
  have hpos : 0 < ν O := (Measure.mem_support_iff_forall p).mp hp O (hO.mem_nhds hpO)
  obtain ⟨c, hc, hev⟩ := exists_eventually_lt_folnerRelDensity_of_isFolnerGeneric hy hO hpos
  obtain ⟨N, hN⟩ := hev.exists; rw [AddCommGroup.folnerRelDensity_eq_card_filter_div] at hN
  have hcard : 0 < ((Φ N).filter (· ∈ {γ : Γ | γ +ᵥ y ∈ O})).card := by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hN; linarith
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hcard
  exact ⟨γ +ᵥ y, (Finset.mem_filter.mp hγ).2, γ, rfl⟩
theorem mem_support_of_isFolnerGeneric {ν : Measure Y} [IsProbabilityMeasure ν]
    {Φ : ℕ → Finset Γ} (hΦ : ∀ N, (Φ N).Nonempty) {y : Y} (hy : IsFolnerGeneric ν Φ y)
    (hrec : ∀ O : Set Y, IsOpen O → y ∈ O →
      0 < AddCommGroup.folnerUpperDensity Φ {γ : Γ | γ +ᵥ y ∈ O}) : y ∈ ν.support := by
  rw [Measure.mem_support_iff_forall]; intro U hU; by_contra! hU0
  obtain ⟨F, hF_nhds, hF_closed, hFU⟩ := exists_mem_nhds_isClosed_subset hU
  have hF0 : ν F = 0 := measure_mono_null hFU (nonpos_iff_eq_zero.mp hU0)
  have hFc : ν Fᶜ = 1 := by
    rw [measure_compl hF_closed.measurableSet (measure_ne_top _ _), hF0, tsub_zero, measure_univ]
  set δ := AddCommGroup.folnerUpperDensity Φ {γ : Γ | γ +ᵥ y ∈ interior F}
  have hδ : 0 < δ := hrec (interior F) isOpen_interior (mem_interior_iff_mem_nhds.mpr hF_nhds)
  have hδ1 : δ ≤ 1 := AddCommGroup.folnerUpperDensity_le_one Φ _
  have hc : ENNReal.ofReal (1 - δ / 2) < ν Fᶜ := by
    rw [hFc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by linarith)
  have hev := eventually_lt_folnerRelDensity_of_isFolnerGeneric hy hF_closed.isOpen_compl hc
  have hle : δ ≤ δ / 2 := AddCommGroup.folnerUpperDensity_le_of_eventually (hev.mono fun N hN ↦ by
    have hsum : AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ y ∈ interior F} +
        AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ y ∈ Fᶜ} ≤ 1 := by
      rw [folnerRelDensity_eq_folnerSumAvg, folnerRelDensity_eq_folnerSumAvg, ← folnerSumAvg_add]
      refine (folnerSumAvg_mono fun γ _ ↦ ?_).trans_eq (folnerSumAvg_const (hΦ N) 1)
      by_cases hγ : γ +ᵥ y ∈ interior F
      · have hγF : γ +ᵥ y ∈ F := interior_subset hγ; simp [hγ, hγF]
      · by_cases hγF : γ +ᵥ y ∈ F <;> simp [hγ, hγF]
    linarith)
  linarith
end GenericPortmanteau

section GenericVAddAndErgodic
variable {Γ Y Z : Type*}

theorem isFolnerGeneric_tendsto_complex [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [VAdd Γ Y] {ν : Measure Y} [IsFiniteMeasure ν] {Φ : ℕ → Finset Γ} {y : Y}
    (hy : IsFolnerGeneric ν Φ y) (f : C(Y, ℂ)) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let fr : C(Y, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(Y, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hfr : Integrable fr ν :=
    fr.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi : Integrable fi ν :=
    fi.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : ∫ x, f x ∂ν = ((∫ x, fr x ∂ν : ℝ) : ℂ) + ((∫ x, fi x ∂ν : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hfr.ofReal (hfi.ofReal.mul_const _)]
    exact integral_congr_ae (.of_forall fun x ↦ (Complex.re_add_im (f x)).symm)
  rw [hint]
  refine (((Complex.continuous_ofReal.tendsto _).comp (hy fr)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hy fi)).mul_const Complex.I)).congr fun N ↦ ?_
  simp only [Function.comp_apply, folnerSumAvg_def, fr, fi, ContinuousMap.coe_mk,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ Complex.re_add_im (f (γ +ᵥ y)))
/-- Fact `(G3)`: continuous maps intertwining the orbit of `y` push `IsFolnerGeneric` forward. -/
theorem isFolnerGeneric_map_continuous [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [VAdd Γ Y] [VAdd Γ Z] {ν : Measure Y} {Φ : ℕ → Finset Γ} {y : Y}
    (hy : IsFolnerGeneric ν Φ y) {P : Y → Z} (hP : Continuous P)
    (hPe : ∀ γ : Γ, P (γ +ᵥ y) = γ +ᵥ P y) : IsFolnerGeneric (ν.map P) Φ (P y) := hy.map ⟨P, hP⟩ hPe
theorem image_support_subset_support_map [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Y} {P : Y → Z}
    (hP : Continuous P) : P '' ν.support ⊆ (ν.map P).support := by
  rintro _ ⟨x, hx, rfl⟩; rw [Measure.mem_support_iff_forall] at hx ⊢; intro U hU
  exact (hx _ (hP.continuousAt.preimage_mem_nhds hU)).trans_le
    (Measure.le_map_apply hP.measurable.aemeasurable U)
theorem vadd_mem_support [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [VAdd Γ Y]
    [ContinuousConstVAdd Γ Y] {ν : Measure Y} [VAddInvariantMeasure Γ Y ν] {x : Y}
    (hx : x ∈ ν.support) (γ : Γ) : γ +ᵥ x ∈ ν.support := by
  have himg := image_support_subset_support_map (ν := ν) (continuous_const_vadd γ) ⟨x, hx, rfl⟩
  rwa [(measurePreserving_vadd γ ν).map_eq] at himg
theorem ergodicVAdd_ae_eq_const [MeasurableSpace Y] [VAdd Γ Y] {ν : Measure Y}
    [ErgodicVAdd Γ Y ν] [Nonempty Z] [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    {g : Y → Z} (hg : Measurable g) (hinv : ∀ γ : Γ, (fun y ↦ g (γ +ᵥ y)) =ᵐ[ν] g) :
    ∃ c : Z, g =ᵐ[ν] fun _ ↦ c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  refine eventuallyEmptyOrUniv_iff.mp
    (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) (μ := ν) (hg hU)
      fun γ ↦ (hinv γ).mono fun y hy ↦ ?_)
  have hy' : g (γ +ᵥ y) = g y := hy; change (g (γ +ᵥ y) ∈ U) ↔ (g y ∈ U); rw [hy']
theorem ergodicVAdd_map_ae [MeasurableSpace Y] [VAdd Γ Y] [MeasurableSpace Z] [VAdd Γ Z]
    [MeasurableConstVAdd Γ Z] {ν : Measure Y} [ErgodicVAdd Γ Y ν] {P : Y → Z} (hP : Measurable P)
    (hPe : ∀ γ : Γ, ∀ᵐ x ∂ν, P (γ +ᵥ x) = γ +ᵥ P x) : ErgodicVAdd Γ Z (ν.map P) where
  measure_preimage_vadd γ s hs := by
    rw [Measure.map_apply hP (hs.preimage (measurable_const_vadd γ)), Measure.map_apply hP hs]
    have h1 : P ⁻¹' ((γ +ᵥ ·) ⁻¹' s) =ᵐ[ν] (γ +ᵥ ·) ⁻¹' (P ⁻¹' s) :=
      (hPe γ).mono fun x hx ↦ by change (γ +ᵥ P x ∈ s) ↔ (P (γ +ᵥ x) ∈ s); rw [hx]
    rw [measure_congr h1]; exact VAddInvariantMeasure.measure_preimage_vadd (μ := ν) γ (hP hs)
  aeconst_of_forall_preimage_vadd_ae_eq {s} hs hinv := by
    have h := ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) (μ := ν) (hP hs) fun γ ↦ by
      obtain ⟨hd1, hd2⟩ := ae_eq_set.mp (hinv γ)
      rw [Measure.map_apply hP ((hs.preimage (measurable_const_vadd γ)).diff hs),
        Set.preimage_sdiff] at hd1
      rw [Measure.map_apply hP (hs.diff (hs.preimage (measurable_const_vadd γ))),
        Set.preimage_sdiff] at hd2
      have h0 : ((γ +ᵥ ·) ⁻¹' (P ⁻¹' s) : Set Y) =ᵐ[ν] P ⁻¹' ((γ +ᵥ ·) ⁻¹' s) :=
        (hPe γ).mono fun x hx ↦ by change (P (γ +ᵥ x) ∈ s) ↔ (γ +ᵥ P x ∈ s); rw [hx]
      exact h0.trans (ae_eq_set.mpr ⟨hd1, hd2⟩)
    rw [eventuallyEmptyOrUniv_iff] at h ⊢
    exact h.imp (ae_map_iff hP.aemeasurable hs).mpr (ae_map_iff hP.aemeasurable hs.compl).mpr
end GenericVAddAndErgodic

section GenericGroup
variable {Γ Y : Type*} [AddCommGroup Γ] [TopologicalSpace Y] [AddAction Γ Y]

theorem isFolnerGeneric_vadd [CompactSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) {y : Y} (hy : IsFolnerGeneric ν Φ y)
    (h : Γ) : IsFolnerGeneric ν Φ (h +ᵥ y) := fun f ↦ by
  have hsum := (hy f).add (tendsto_folnerSumAvg_add_right_sub hΦ (fun γ ↦ f (γ +ᵥ y))
    (fun γ ↦ f.norm_coe_le_norm (γ +ᵥ y)) h)
  rw [add_zero] at hsum
  exact hsum.congr fun N ↦ (add_sub_cancel _ _).trans
    (folnerSumAvg_congr fun γ _ ↦ by rw [← add_vadd])
theorem frequently_vadd_mem_of_isOpen [Infinite Γ] [CompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y : Y} (hy : IsFolnerGeneric ν Φ y) {O : Set Y} (hO : IsOpen O) (hpos : 0 < ν O) :
    ∃ᶠ γ in Filter.cofinite, (γ : Γ) +ᵥ y ∈ O := by
  change ∃ᶠ γ in Filter.cofinite, γ ∈ {γ : Γ | γ +ᵥ y ∈ O}
  rw [← Set.infinite_iff_frequently_cofinite]
  obtain ⟨c, hc, hev⟩ := exists_eventually_lt_folnerRelDensity_of_isFolnerGeneric hy hO hpos
  exact infinite_of_eventually_lt_folnerRelDensity hΦ hc hev
theorem closure_orbit_subset_of_mem_closure_orbit [ContinuousConstVAdd Γ Y] {w x : Y}
    (hx : x ∈ closure (Set.range fun γ : Γ ↦ γ +ᵥ w)) :
    closure (Set.range fun γ : Γ ↦ γ +ᵥ x) ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ w) := by
  refine closure_minimal ?_ isClosed_closure; rintro _ ⟨γ, rfl⟩
  have hx' := image_closure_subset_closure_image (f := (γ +ᵥ ·))
    (s := Set.range fun δ : Γ ↦ δ +ᵥ w) (continuous_const_vadd γ) ⟨x, hx, rfl⟩
  refine closure_mono ?_ hx'; rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩; exact ⟨γ + δ, add_vadd γ δ w⟩
end GenericGroup

/-! ### 4. Bounded measurable complex functions -/

section BoundedMeasurable
/-- A complex-valued function `f : Y → ℂ` is bounded measurable if it is measurable and uniformly
bounded in norm. -/
@[expose]
def IsBoundedMeasurable {Y : Type*} [MeasurableSpace Y] (f : Y → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C
theorem isBoundedMeasurable_def {Y : Type*} [MeasurableSpace Y] (f : Y → ℂ) :
    IsBoundedMeasurable f = (Measurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) := rfl
@[simp, grind =]
theorem isBoundedMeasurable_iff {Y : Type*} [MeasurableSpace Y] {f : Y → ℂ} :
    IsBoundedMeasurable f ↔ Measurable f ∧ ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C := Iff.rfl

namespace IsBoundedMeasurable
variable {Y : Type*} [MeasurableSpace Y] {f g : Y → ℂ}

theorem meas (hf : IsBoundedMeasurable f) : Measurable f := hf.1
theorem bound (hf : IsBoundedMeasurable f) : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C := hf.2
theorem exists_bound_nonneg (hf : IsBoundedMeasurable f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C :=
  let ⟨C, hC⟩ := hf.bound; ⟨max C 0, le_max_right _ _, fun y ↦ (hC y).trans (le_max_left _ _)⟩
theorem add (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun y ↦ f y + g y) :=
  let ⟨C, hC⟩ := hf.bound; let ⟨D, hD⟩ := hg.bound
  ⟨hf.meas.add hg.meas, C + D, fun y ↦ (norm_add_le _ _).trans (add_le_add (hC y) (hD y))⟩
theorem neg (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun y ↦ -f y) :=
  let ⟨C, hC⟩ := hf.bound; ⟨hf.meas.neg, C, fun y ↦ by simpa using hC y⟩
theorem sub (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun y ↦ f y - g y) :=
  let ⟨C, hC⟩ := hf.bound; let ⟨D, hD⟩ := hg.bound
  ⟨hf.meas.sub hg.meas, C + D, fun y ↦ (norm_sub_le _ _).trans (add_le_add (hC y) (hD y))⟩
theorem mul (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun y ↦ f y * g y) :=
  let ⟨C, hC0, hC⟩ := hf.exists_bound_nonneg; let ⟨D, hD⟩ := hg.bound
  ⟨hf.meas.mul hg.meas, C * D, fun y ↦ by
    rw [norm_mul]; exact mul_le_mul (hC y) (hD y) (norm_nonneg _) hC0⟩
theorem const_mul (hf : IsBoundedMeasurable f) (c : ℂ) :
    IsBoundedMeasurable (fun y ↦ c * f y) :=
  let ⟨C, hC⟩ := hf.bound
  ⟨hf.meas.const_mul c, ‖c‖ * C, fun y ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)⟩
theorem conj' (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun y ↦ conj (f y)) :=
  let ⟨C, hC⟩ := hf.bound
  ⟨Complex.continuous_conj.measurable.comp hf.meas, C, fun y ↦ by simpa using hC y⟩
protected theorem «conj» (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (fun y ↦ conj (f y)) := hf.conj'
theorem const (c : ℂ) : IsBoundedMeasurable (fun _ : Y ↦ c) :=
  ⟨measurable_const, ‖c‖, fun _ ↦ le_rfl⟩
theorem of_continuous [TopologicalSpace Y] [CompactSpace Y] [OpensMeasurableSpace Y]
    (h : C(Y, ℂ)) : IsBoundedMeasurable (fun y ↦ h y) :=
  ⟨h.continuous.measurable, ‖h‖, fun y ↦ h.norm_coe_le_norm y⟩
theorem comp {Z : Type*} [MeasurableSpace Z] {f : Z → ℂ} (hf : IsBoundedMeasurable f)
    {P : Y → Z} (hP : Measurable P) : IsBoundedMeasurable (f ∘ P) :=
  let ⟨C, hC⟩ := hf.bound; ⟨hf.meas.comp hP, C, fun y ↦ hC (P y)⟩
theorem indicator {s : Set Y} (hs : MeasurableSet s) :
    IsBoundedMeasurable (s.indicator fun _ ↦ (1 : ℂ)) :=
  ⟨measurable_const.indicator hs, 1, fun y ↦ by by_cases h : y ∈ s <;> simp [h]⟩
theorem sum {ι : Type*} (F : Finset ι) {f : ι → Y → ℂ}
    (hf : ∀ i ∈ F, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun y ↦ ∑ i ∈ F, f i y) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using const (Y := Y) 0
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem smul_real (hf : IsBoundedMeasurable f) (c : ℝ) :
    IsBoundedMeasurable (fun y ↦ c • f y) := by
  simpa [Complex.real_smul] using hf.const_mul (c : ℂ)
theorem folnerSumAvg {ι : Type*} (F : Finset ι) {f : ι → Y → ℂ}
    (hf : ∀ i ∈ F, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun y ↦ MeasureTheory.folnerSumAvg F (fun i ↦ f i y)) :=
  (sum F hf).smul_real _
theorem integrable {μ : Measure Y} [IsFiniteMeasure μ] (hf : IsBoundedMeasurable f) :
    Integrable f μ :=
  let ⟨C, hC⟩ := hf.bound; Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)
theorem memLp {μ : Measure Y} [IsFiniteMeasure μ] (hf : IsBoundedMeasurable f) (p : ℝ≥0∞) :
    MemLp f p μ :=
  let ⟨C, hC⟩ := hf.bound; MemLp.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)
theorem norm_integral_le {μ : Measure Y} [IsProbabilityMeasure μ] {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) : ‖∫ y, f y ∂μ‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (.of_forall hC)
end IsBoundedMeasurable
end BoundedMeasurable

/-! ### 5. $L^2$ Cauchy–Schwarz, correlations, and double averages -/

section CauchySchwarzAndDoubleAvg
variable {Γ Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem integral_mul_sq_le {F G : Y → ℝ} (hF : Integrable (fun y ↦ F y ^ 2) μ)
    (hG : Integrable (fun y ↦ G y ^ 2) μ) (hFG : Integrable (fun y ↦ F y * G y) μ) :
    (∫ y, F y * G y ∂μ) ^ 2 ≤ (∫ y, F y ^ 2 ∂μ) * ∫ y, G y ^ 2 ∂μ := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ y, G y ^ 2 ∂μ) * (t * t) + (-2 * ∫ y, F y * G y ∂μ) * t +
      ∫ y, F y ^ 2 ∂μ := fun t ↦ by
    have heq : (fun y ↦ (F y - t * G y) ^ 2) =
        fun y ↦ F y ^ 2 + (-(2 * t) * (F y * G y) + t ^ 2 * G y ^ 2) := by funext y; ring
    have h2 : Integrable (fun y ↦ -(2 * t) * (F y * G y) + t ^ 2 * G y ^ 2) μ :=
      (hFG.const_mul _).add (hG.const_mul _)
    have hint : ∫ y, (F y - t * G y) ^ 2 ∂μ = (∫ y, G y ^ 2 ∂μ) * (t * t) +
        (-2 * ∫ y, F y * G y ∂μ) * t + ∫ y, F y ^ 2 ∂μ := by
      rw [heq, integral_add hF h2, integral_add (hFG.const_mul _) (hG.const_mul _),
        integral_const_mul, integral_const_mul]; ring
    rw [← hint]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hd := discrim_le_zero hquad; rw [discrim] at hd; nlinarith
theorem integrable_norm_mul_norm {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ ‖f y‖ * ‖g y‖) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm) (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]
theorem integrable_mul_conj {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ f y * conj (g y)) μ :=
  (integrable_norm_mul_norm hf hg).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable.star) (.of_forall fun y ↦ by simp)
theorem norm_integral_mul_conj_sq_le {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, f y * conj (g y) ∂μ‖ ^ 2 ≤ (∫ y, ‖f y‖ ^ 2 ∂μ) * ∫ y, ‖g y‖ ^ 2 ∂μ := by
  have h1 : ‖∫ y, f y * conj (g y) ∂μ‖ ≤ ∫ y, ‖f y‖ * ‖g y‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans (le_of_eq (by congr 1; funext y; simp))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (integral_mul_sq_le
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
    (integrable_norm_mul_norm hf hg))
theorem norm_integral_mul_conj_le {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, f y * conj (g y) ∂μ‖ ≤
      Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (norm_integral_mul_conj_sq_le hf hg)
theorem integral_norm_add_sq_le {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ y, ‖f y + g y‖ ^ 2 ∂μ ≤ 2 * ∫ y, ‖f y‖ ^ 2 ∂μ + 2 * ∫ y, ‖g y‖ ^ 2 ∂μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf2.const_mul _)
    (hg2.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    ((hf2.const_mul _).add (hg2.const_mul _)) (.of_forall fun y ↦ ?_)
  nlinarith [norm_add_le (f y) (g y), sq_nonneg (‖f y‖ - ‖g y‖), norm_nonneg (f y + g y)]
/-- Koopman matrix coefficient / self-correlation `⟨v ∘ T^β, v⟩_μ = ∫ v(β +ᵥ y) conj(v y) dμ`. -/
@[expose]
noncomputable def koopmanCorr [VAdd Γ Y] (μ : Measure Y) (v : Y → ℂ) (β : Γ) : ℂ :=
  ∫ y, v (β +ᵥ y) * conj (v y) ∂μ
theorem koopmanCorr_def [VAdd Γ Y] (μ : Measure Y) (v : Y → ℂ) (β : Γ) :
    koopmanCorr μ v β = ∫ y, v (β +ᵥ y) * conj (v y) ∂μ := rfl
@[simp, grind =]
theorem koopmanCorr_apply [VAdd Γ Y] (μ : Measure Y) (v : Y → ℂ) (β : Γ) :
    koopmanCorr μ v β = ∫ y, v (β +ᵥ y) * conj (v y) ∂μ := rfl
theorem integral_shift_mul_conj [AddCommGroup Γ] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    [VAddInvariantMeasure Γ Y μ] (v : Y → ℂ) (γ δ : Γ) :
    ∫ y, v (γ +ᵥ y) * conj (v (δ +ᵥ y)) ∂μ = koopmanCorr μ v (γ - δ) := by
  rw [koopmanCorr_def, ← integral_vadd_eq_self (μ := μ) (g := δ)
    (fun y ↦ v ((γ - δ) +ᵥ y) * conj (v y))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [← add_vadd, sub_add_cancel])
theorem norm_koopmanCorr_le [VAdd Γ Y] [IsProbabilityMeasure μ] {v : Y → ℂ} {C : ℝ}
    (hv : ∀ y, ‖v y‖ ≤ C) (β : Γ) : ‖koopmanCorr μ v β‖ ≤ C ^ 2 :=
  IsBoundedMeasurable.norm_integral_le (μ := μ) fun y ↦ by
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hv (β +ᵥ y)) (hv y) (norm_nonneg _) ((norm_nonneg (v y)).trans (hv y))
theorem integral_normSq_sum [AddCommGroup Γ] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    [VAddInvariantMeasure Γ Y μ] {v : Y → ℂ} (hv : MemLp v 2 μ) (F : Finset Γ) (a : Γ → ℂ) :
    ((∫ y, ‖∑ γ ∈ F, a γ * v (γ +ᵥ y)‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ γ ∈ F, ∑ δ ∈ F, a γ * conj (a δ) * koopmanCorr μ v (γ - δ) := by
  have hvγ : ∀ γ : Γ, MemLp (fun y ↦ v (γ +ᵥ y)) 2 μ :=
    fun γ ↦ hv.comp_measurePreserving (measurePreserving_vadd γ μ)
  rw [← integral_complex_ofReal]
  have heq : (fun y ↦ ((‖∑ γ ∈ F, a γ * v (γ +ᵥ y)‖ ^ 2 : ℝ) : ℂ)) =
      fun y ↦ ∑ γ ∈ F, ∑ δ ∈ F, a γ * conj (a δ) * (v (γ +ᵥ y) * conj (v (δ +ᵥ y))) := by
    funext y; rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
  rw [heq, integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun δ _ ↦
    (integrable_mul_conj (hvγ γ) (hvγ δ)).const_mul _]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [integral_finsetSum _ fun δ _ ↦ (integrable_mul_conj (hvγ γ) (hvγ δ)).const_mul _]
  exact Finset.sum_congr rfl fun δ _ ↦ by rw [integral_const_mul, integral_shift_mul_conj]
theorem tendsto_double_folnerSumAvg [AddCommGroup Γ] {c : Γ → ℝ} (hc0 : ∀ β, 0 ≤ c β)
    (hc : ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
      Tendsto (fun M ↦ folnerSumAvg (Θ M) c) atTop (𝓝 0))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ folnerSumAvg (Φ N) (fun δ ↦ c (γ - δ))))
      atTop (𝓝 0) := by
  have hmax : ∀ N, ∃ δ ∈ Φ N, ∀ δ' ∈ Φ N,
      folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ')) ≤ folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ)) :=
    fun N ↦ Finset.exists_max_image _ _ (hΦ.nonempty N)
  choose δ _ hδmax using hmax
  refine squeeze_zero
    (fun _ ↦ folnerSumAvg_nonneg fun _ _ ↦ folnerSumAvg_nonneg fun _ _ ↦ hc0 _)
    (fun N ↦ ?_) (hc _ (hΦ.map_addRight fun N ↦ -δ N))
  rw [folnerSumAvg_comm, ← folnerSumAvg_comp_sub]
  exact (folnerSumAvg_mono fun δ' hδ' ↦ hδmax N δ' hδ').trans_eq
    (folnerSumAvg_const (hΦ.nonempty N) _)
end CauchySchwarzAndDoubleAvg

/-! ### 6. Spectral / Wiener lemma (parts (a)–(d)) and weak mixing -/

section WienerAB
variable {Γ : Type*} [AddCommGroup Γ]

theorem tendsto_folnerSumAvg_character {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (ψ : Γ → ℂ) (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ1 : ∀ a, ‖ψ a‖ = 1) {g : Γ}
    (hg : ψ g ≠ 1) : Tendsto (fun N ↦ folnerSumAvg (Φ N) ψ) atTop (𝓝 0) := by
  have h := tendsto_folnerSumAvg_shift_sub hΦ ψ (B := 1) (fun γ ↦ (hψ1 γ).le) g
  have hsh : ∀ N, folnerSumAvg (Φ N) (fun γ ↦ ψ (g + γ)) - folnerSumAvg (Φ N) ψ =
      (ψ g - 1) * folnerSumAvg (Φ N) ψ := fun N ↦ by
    simp only [hψ, folnerSumAvg_def]; rw [sub_mul, one_mul, ← Finset.mul_sum]
    simp only [Complex.real_smul]; ring
  simp only [hsh] at h; have h2 := h.const_mul (ψ g - 1)⁻¹; rw [mul_zero] at h2
  exact h2.congr fun N ↦ by rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hg), one_mul]
/-- Wiener's lemma, part (a): character averages converge to `1` if `ψ ≡ 1` and `0` otherwise. -/
theorem lem_wiener_a {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (ψ : Γ → ℂ)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ1 : ∀ a, ‖ψ a‖ = 1) [Decidable (∀ γ, ψ γ = 1)] :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) ψ) atTop (𝓝 (if ∀ γ, ψ γ = 1 then 1 else 0)) := by
  split_ifs with h1
  · exact tendsto_const_nhds.congr fun N ↦ ((folnerSumAvg_congr fun γ _ ↦ h1 γ).trans
      (folnerSumAvg_const (hΦ.nonempty N) (1 : ℂ))).symm
  · push Not at h1; rcases h1 with ⟨g, hg⟩; exact tendsto_folnerSumAvg_character hΦ ψ hψ hψ1 hg
theorem lem_wiener_a_addChar {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (ψ : AddChar Γ Circle) [Decidable (ψ = 1)] :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ (ψ γ : ℂ))) atTop
      (𝓝 (if ψ = 1 then 1 else 0)) := by
  classical
  have h := lem_wiener_a hΦ (fun γ ↦ (ψ γ : ℂ))
    (fun a b ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul]) (fun a ↦ Circle.norm_coe (ψ a))
  have hiff : (∀ γ, (ψ γ : ℂ) = 1) ↔ ψ = 1 :=
    ⟨fun hall ↦ DFunLike.ext ψ 1 fun γ ↦ Subtype.ext (hall γ), fun h0 γ ↦ by simp [h0]⟩
  simpa [hiff] using h
/-- Wiener's lemma, part (b) (mean ergodic theorem for unitary representations). -/
theorem lem_wiener_b {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Γ → H →ₗᵢ[ℂ] H} (hV0 : V 0 = LinearIsometry.id)
    (hVadd : ∀ γ₁ γ₂ : Γ, V (γ₁ + γ₂) = (V γ₁).comp (V γ₂))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (v : H) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ V γ v))
      atTop (𝓝 ((MeasureTheory.unitaryFixedSubspace V).starProjection v)) :=
  MeasureTheory.tendsto_folnerSumAvg_orthogonalProjection hV0 hVadd hΦ v
end WienerAB

section WeakMixingDefs
/-- A function `v : Y → ℂ` is weakly mixing for `(Y, μ)` under `Γ` if its Koopman self-correlations
have vanishing Cesàro averages along every Følner sequence in `Γ`. -/
@[expose]
def IsWeaklyMixingFunction (Γ : Type*) [AddCommGroup Γ] {Y : Type*} [MeasurableSpace Y]
    [AddAction Γ Y] (μ : Measure Y) (v : Y → ℂ) : Prop :=
  ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
    Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖)) atTop (𝓝 0)
theorem isWeaklyMixingFunction_def (Γ : Type*) [AddCommGroup Γ] {Y : Type*} [MeasurableSpace Y]
    [AddAction Γ Y] (μ : Measure Y) (v : Y → ℂ) : IsWeaklyMixingFunction Γ μ v =
      ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
        Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖))
          atTop (𝓝 0) := rfl
@[simp, grind =]
theorem isWeaklyMixingFunction_iff {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] {μ : Measure Y} {v : Y → ℂ} : IsWeaklyMixingFunction Γ μ v ↔
      ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
        Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖))
          atTop (𝓝 0) := Iff.rfl
theorem IsWeaklyMixingFunction.comp {Γ Y Z : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [MeasurableSpace Z] [AddAction Γ Y] [AddAction Γ Z] [MeasurableConstVAdd Γ Z] {μ : Measure Y}
    {P : Y → Z} (hP : Measurable P) (hPe : ∀ (γ : Γ) y, P (γ +ᵥ y) = γ +ᵥ P y) {v : Z → ℂ}
    (hv : Measurable v) (hwm : IsWeaklyMixingFunction Γ (μ.map P) v) :
    IsWeaklyMixingFunction Γ μ (fun y ↦ v (P y)) := fun Θ hΘ ↦
  (hwm Θ hΘ).congr fun _ ↦ folnerSumAvg_congr fun β _ ↦ congrArg Norm.norm <| by
    have hm : Measurable (fun z : Z ↦ v (β +ᵥ z) * conj (v z)) :=
      (hv.comp (measurable_const_vadd β)).mul (Complex.continuous_conj.measurable.comp hv)
    change ∫ z, (fun z ↦ v (β +ᵥ z) * conj (v z)) z ∂(μ.map P) = _
    rw [integral_map hP.aemeasurable hm.aestronglyMeasurable]; simp [hPe]
end WeakMixingDefs

section WienerCDAndWeakMixing
variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [AddAction Γ Y]
  [MeasurableConstVAdd Γ Y]

/-- Twisted Koopman linear isometry `V_γ = conj(ψ γ) • U_γ` on `Lp ℂ 2 ν`. -/
@[expose]
noncomputable def twistedKoopmanIsometry (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (ψ : AddChar Γ Circle) (γ : Γ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toLinearMap := conj (ψ γ : ℂ) •
    (Lp.compMeasurePreservingₗᵢ ℂ (γ +ᵥ ·) (measurePreserving_vadd γ ν)).toLinearMap
  norm_map' x := by simp [norm_smul]
/-- The `ψ`-eigenspace `H_ψ ⊆ Lp ℂ 2 ν` of the Koopman representation. -/
noncomputable abbrev koopmanEigenspace (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (ψ : AddChar Γ Circle) : Submodule ℂ (Lp ℂ 2 ν) :=
  MeasureTheory.unitaryFixedSubspace (twistedKoopmanIsometry ν ψ)
private lemma twistedKoopmanIsometry_apply (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (ψ : AddChar Γ Circle) (γ : Γ) (f : Lp ℂ 2 ν) : twistedKoopmanIsometry ν ψ γ f =
      conj (ψ γ : ℂ) • Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) f := rfl
private lemma koopmanIsometry_zero_apply (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving ((0 : Γ) +ᵥ ·) (measurePreserving_vadd (0 : Γ) ν) f = f := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd (0 : Γ) ν)] with y hy
  rw [hy, Function.comp_apply, zero_vadd]
private lemma koopmanIsometry_add_apply (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (γ₁ γ₂ : Γ) (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving ((γ₁ + γ₂) +ᵥ ·) (measurePreserving_vadd (γ₁ + γ₂) ν) f =
      Lp.compMeasurePreserving (γ₁ +ᵥ ·) (measurePreserving_vadd γ₁ ν)
        (Lp.compMeasurePreserving (γ₂ +ᵥ ·) (measurePreserving_vadd γ₂ ν) f) := by
  rw [Lp.ext_iff]
  set u₂ := Lp.compMeasurePreserving (γ₂ +ᵥ ·) (measurePreserving_vadd γ₂ ν) f
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd (γ₁ + γ₂) ν),
    Lp.coeFn_compMeasurePreserving u₂ (measurePreserving_vadd γ₁ ν),
    (measurePreserving_vadd γ₁ ν).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd γ₂ ν))] with y h12 h1 h2
  have h2' : u₂ (γ₁ +ᵥ y) = f (γ₂ +ᵥ (γ₁ +ᵥ y)) := h2
  rw [h12, h1, Function.comp_apply, Function.comp_apply, h2', ← add_vadd, add_comm]
private lemma twistedKoopmanIsometry_zero (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (ψ : AddChar Γ Circle) : twistedKoopmanIsometry ν ψ 0 = LinearIsometry.id := by
  ext f : 1
  change conj (ψ 0 : ℂ) •
      Lp.compMeasurePreserving ((0 : Γ) +ᵥ ·) (measurePreserving_vadd (0 : Γ) ν) f = f
  rw [AddChar.map_zero_eq_one, Circle.coe_one, map_one, one_smul, koopmanIsometry_zero_apply]
private lemma twistedKoopmanIsometry_add (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (ψ : AddChar Γ Circle) (γ₁ γ₂ : Γ) : twistedKoopmanIsometry ν ψ (γ₁ + γ₂) =
      (twistedKoopmanIsometry ν ψ γ₁).comp (twistedKoopmanIsometry ν ψ γ₂) := by
  ext f : 1
  change conj (ψ (γ₁ + γ₂) : ℂ) •
      Lp.compMeasurePreserving ((γ₁ + γ₂) +ᵥ ·) (measurePreserving_vadd (γ₁ + γ₂) ν) f =
    conj (ψ γ₁ : ℂ) • Lp.compMeasurePreserving (γ₁ +ᵥ ·) (measurePreserving_vadd γ₁ ν)
      (conj (ψ γ₂ : ℂ) • Lp.compMeasurePreserving (γ₂ +ᵥ ·) (measurePreserving_vadd γ₂ ν) f)
  have hsmul : Lp.compMeasurePreserving (γ₁ +ᵥ ·) (measurePreserving_vadd γ₁ ν)
      (conj (ψ γ₂ : ℂ) • Lp.compMeasurePreserving (γ₂ +ᵥ ·) (measurePreserving_vadd γ₂ ν) f) =
      conj (ψ γ₂ : ℂ) • Lp.compMeasurePreserving (γ₁ +ᵥ ·) (measurePreserving_vadd γ₁ ν)
        (Lp.compMeasurePreserving (γ₂ +ᵥ ·) (measurePreserving_vadd γ₂ ν) f) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (γ₁ +ᵥ ·) (measurePreserving_vadd γ₁ ν)).map_smul _ _
  rw [hsmul, koopmanIsometry_add_apply, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul, smul_smul]
/-- Wiener's lemma, part (c) (spectral atom formula). -/
theorem lem_wiener_c_atom (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ}
    (hf : MemLp f 2 ν) (ψ : AddChar Γ Circle) {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto
      (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ conj (ψ γ : ℂ) * ∫ y, f (γ +ᵥ y) * conj (f y) ∂ν))
      atTop (𝓝 (((‖(koopmanEigenspace ν ψ).starProjection (hf.toLp f)‖ ^ 2 : ℝ) : ℂ))) := by
  let fLp := hf.toLp f
  have hinner := ((innerSL ℂ fLp).continuous.tendsto _).comp
    (lem_wiener_b (twistedKoopmanIsometry_zero ν ψ) (twistedKoopmanIsometry_add ν ψ) hΦ fLp)
  set p := (koopmanEigenspace ν ψ).starProjection fLp
  have horth : ⟪fLp - p, p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (koopmanEigenspace ν ψ) (fLp - p)).mp
      (Submodule.sub_starProjection_mem_orthogonal fLp) p
      (Submodule.starProjection_apply_mem _ fLp))
  have hfp : ⟪fLp, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪fLp, p⟫_ℂ = ⟪p, p⟫_ℂ := sub_eq_zero.mp (by rwa [inner_sub_left] at horth)
    rw [h1, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hfp]; refine hinner.congr fun N ↦ ?_
  dsimp only [Function.comp_apply, innerSL_apply_apply]
  rw [folnerSumAvg_def, folnerSumAvg_def, Complex.real_smul, ← Complex.coe_smul, inner_smul_right]
  congr 1
  refine (inner_sum (Φ N) (fun γ ↦ twistedKoopmanIsometry ν ψ γ fLp) fLp).trans
    (Finset.sum_congr rfl fun γ _ ↦ ?_)
  refine (inner_smul_right fLp
    (Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) fLp)
    (conj (ψ γ : ℂ))).trans ?_
  congr 1; rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving fLp (measurePreserving_vadd γ ν),
    (measurePreserving_vadd γ ν).quasiMeasurePreserving.ae hf.coeFn_toLp] with y hy1 hy2 hy3
  have hy3' : fLp (γ +ᵥ y) = f (γ +ᵥ y) := hy3
  rw [Function.comp_apply] at hy2; rw [RCLike.inner_apply, hy1, hy2, hy3', mul_comm]
/-- Wiener's lemma, part (c) (atomless characterization via eigenfunction orthogonality). -/
theorem lem_wiener_c_no_atoms_iff (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ}
    (hf : MemLp f 2 ν) :
    (∀ ψ : AddChar Γ Circle, (koopmanEigenspace ν ψ).starProjection (hf.toLp f) = 0) ↔
      ∀ h : Y → ℂ, MemLp h 2 ν → IsGroupEigenfunction (Γ := Γ) ν h →
        ∫ y, f y * conj (h y) ∂ν = 0 := by
  let fLp := hf.toLp f
  constructor
  · intro hproj h hh heig
    let hLp := hh.toLp h
    have hint_eq : ∫ y, f y * conj (h y) ∂ν = ⟪hLp, fLp⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with y hyf hyh
      rw [RCLike.inner_apply, hyf, hyh, mul_comm]
    rw [hint_eq]; rcases eq_or_ne hLp 0 with h0 | hne
    · simp [h0]
    · rcases heig with ⟨ψ₀, hψ₀⟩
      let U : Γ → Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
        fun γ ↦ Lp.compMeasurePreservingₗᵢ ℂ (γ +ᵥ ·) (measurePreserving_vadd γ ν)
      have hU : ∀ γ : Γ, U γ hLp = ψ₀ γ • hLp := fun γ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_compMeasurePreserving hLp (measurePreserving_vadd γ ν),
          (measurePreserving_vadd γ ν).quasiMeasurePreserving.ae hh.coeFn_toLp,
          hψ₀ γ, Lp.coeFn_smul (ψ₀ γ) hLp, hh.coeFn_toLp] with y h1 h2 h3 h4 h5
        have h2' : hLp (γ +ᵥ y) = h (γ +ᵥ y) := h2
        change (Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) hLp : Y → ℂ) y = _
        rw [h1, Function.comp_apply, h2', h3, h4, Pi.smul_apply, h5, smul_eq_mul]
      have hnorm : ∀ γ : Γ, ‖ψ₀ γ‖ = 1 := fun γ ↦ by
        have hn := (((U γ).norm_map hLp).symm.trans (congrArg Norm.norm (hU γ))).trans
          (norm_smul _ _)
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hne) (by linarith)
      have hψ0 : ψ₀ 0 = 1 := by
        have h0eq : hLp = ψ₀ 0 • hLp := (koopmanIsometry_zero_apply ν hLp).symm.trans (hU 0)
        have hsub : (ψ₀ 0 - 1) • hLp = 0 := by rw [sub_smul, one_smul, ← h0eq, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
      have hψadd : ∀ a b : Γ, ψ₀ (a + b) = ψ₀ a * ψ₀ b := fun a b ↦
        smul_left_injective ℂ hne <| calc
          ψ₀ (a + b) • hLp = U (a + b) hLp := (hU (a + b)).symm
          _ = U a (U b hLp) := koopmanIsometry_add_apply ν a b hLp
          _ = U a (ψ₀ b • hLp) := by rw [hU b]
          _ = ψ₀ b • U a hLp := (U a).map_smul (ψ₀ b) hLp
          _ = (ψ₀ a * ψ₀ b) • hLp := by rw [hU a, smul_smul, mul_comm]
      let ψ : AddChar Γ Circle :=
        ⟨fun γ ↦ ⟨ψ₀ γ, mem_sphere_zero_iff_norm.mpr (hnorm γ)⟩, Subtype.ext hψ0,
          fun a b ↦ Subtype.ext (hψadd a b)⟩
      have hh_mem : hLp ∈ koopmanEigenspace ν ψ :=
        MeasureTheory.mem_unitaryFixedSubspace_iff.mpr fun γ ↦ by
          change conj (ψ₀ γ) • U γ hLp = hLp
          rw [hU γ, smul_smul, mul_comm, Complex.mul_conj', hnorm γ]; simp
      have horth := (Submodule.mem_orthogonal (koopmanEigenspace ν ψ)
        (fLp - (koopmanEigenspace ν ψ).starProjection fLp)).mp
        (Submodule.sub_starProjection_mem_orthogonal fLp) hLp hh_mem
      rwa [hproj ψ, sub_zero] at horth
  · intro hortho ψ
    set p := (koopmanEigenspace ν ψ).starProjection fLp
    have hp_mem : p ∈ koopmanEigenspace ν ψ := Submodule.starProjection_apply_mem _ fLp
    have hp_eig : IsGroupEigenfunction (Γ := Γ) ν p := ⟨fun γ ↦ (ψ γ : ℂ), fun γ ↦ by
      have hfix := MeasureTheory.mem_unitaryFixedSubspace_iff.mp hp_mem γ
      set c : ℂ := (ψ γ : ℂ) with hc_def
      have hc1 : c * conj c = 1 := by rw [hc_def, Complex.mul_conj', Circle.norm_coe]; norm_num
      have hmul : Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) p = c • p := by
        rw [← one_smul ℂ (Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) p),
          ← hc1, mul_smul, hc_def, ← twistedKoopmanIsometry_apply, hfix]
      filter_upwards [Lp.coeFn_compMeasurePreserving p (measurePreserving_vadd γ ν),
        Lp.coeFn_smul c p] with y h1 h2
      rw [Function.comp_apply] at h1; rw [← h1, hmul, h2, Pi.smul_apply, smul_eq_mul]⟩
    have horth_fp := (Submodule.mem_orthogonal (koopmanEigenspace ν ψ) (fLp - p)).mp
      (Submodule.sub_starProjection_mem_orthogonal fLp) p hp_mem
    have hpp : ⟪p, p⟫_ℂ = 0 := by
      have h1 : ⟪p, p⟫_ℂ = ⟪p, fLp⟫_ℂ :=
        (sub_eq_zero.mp (by rwa [inner_sub_right] at horth_fp)).symm
      rw [h1, L2.inner_def]
      refine (integral_congr_ae (hf.coeFn_toLp.mono fun y hy ↦ ?_)).trans
        (hortho p (Lp.memLp p) hp_eig)
      rw [RCLike.inner_apply, hy, mul_comm]
    exact inner_self_eq_zero.mp hpp
/-- Unconditional Koopman–von Neumann / Wiener theorem: any `v ∈ L^2(μ)` orthogonal to all
`L^2(μ)` group Koopman eigenfunctions satisfies `IsWeaklyMixingFunction Γ μ v`. -/
theorem isWeaklyMixingFunction_of_ortho_eigenfunction (μ : Measure Y) [SigmaFinite μ]
    [VAddInvariantMeasure Γ Y μ] {v : Y → ℂ} (hv : MemLp v 2 μ)
    (hortho : ∀ h : Y → ℂ, MemLp h 2 μ → IsGroupEigenfunction (Γ := Γ) μ h →
      ∫ y, v y * conj (h y) ∂μ = 0) : IsWeaklyMixingFunction Γ μ v :=
  fun _ hΘ ↦
    MeasureTheory.tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction μ hv hortho hΘ

private noncomputable def unitPhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)
private lemma norm_unitPhase_le (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [unitPhase]
  · rw [unitPhase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
private lemma unitPhase_mul_self (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [unitPhase]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [unitPhase, div_mul_eq_mul_div, mul_comm, Complex.mul_conj', div_eq_iff hnz, sq]
private lemma memLp_finsetSum {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ F, MemLp (f i) 2 μ) : MemLp (fun y ↦ ∑ i ∈ F, f i y) 2 μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace IsWeaklyMixingFunction
theorem tendsto_l2_avg {μ : Measure Y} [VAddInvariantMeasure Γ Y μ] {v : Y → ℂ}
    (hv : MemLp v 2 μ) (hwm : IsWeaklyMixingFunction Γ μ v) {Φ : ℕ → Finset Γ}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (a : ℕ → Γ → ℂ) (ha : ∀ N γ, ‖a N γ‖ ≤ 1) :
    Tendsto (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ a N γ * v (γ +ᵥ y))‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hd := tendsto_double_folnerSumAvg (c := fun β ↦ ‖koopmanCorr μ v β‖)
    (fun _ ↦ norm_nonneg _) hwm hΦ
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun N ↦ ?_) hd
  have hpull : ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ a N γ * v (γ +ᵥ y))‖ ^ 2 ∂μ =
      (((Φ N).card : ℝ)⁻¹) ^ 2 * ∫ y, ‖∑ γ ∈ Φ N, a N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]; congr 1; funext y
    rw [folnerSumAvg_def, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  rw [hpull]
  have key := integral_normSq_sum (μ := μ) hv (Φ N) (a N)
  have h1 : ∫ y, ‖∑ γ ∈ Φ N, a N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ ≤
      ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, ‖koopmanCorr μ v (γ - δ)‖ := by
    have h0 : 0 ≤ ∫ y, ‖∑ γ ∈ Φ N, a N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    calc
      ∫ y, ‖∑ γ ∈ Φ N, a N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ
        = ‖((∫ y, ‖∑ γ ∈ Φ N, a N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      _ = ‖∑ γ ∈ Φ N, ∑ δ ∈ Φ N, a N γ * conj (a N δ) * koopmanCorr μ v (γ - δ)‖ := by rw [key]
      _ ≤ ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, ‖a N γ * conj (a N δ) * koopmanCorr μ v (γ - δ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, ‖koopmanCorr μ v (γ - δ)‖ :=
          Finset.sum_le_sum fun γ _ ↦ Finset.sum_le_sum fun δ _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hp : ‖a N γ‖ * ‖a N δ‖ ≤ 1 := by
              nlinarith [ha N γ, ha N δ, norm_nonneg (a N γ), norm_nonneg (a N δ)]
            nlinarith [norm_nonneg (koopmanCorr μ v (γ - δ))]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  simp only [folnerSumAvg_def, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tendsto_corr_memLp {μ : Measure Y} [VAddInvariantMeasure Γ Y μ] {v : Y → ℂ}
    (hv : MemLp v 2 μ) (hwm : IsWeaklyMixingFunction Γ μ v) {g : Y → ℂ} (hg : MemLp g 2 μ)
    {Θ : ℕ → Finset Γ} (hΘ : AddCommGroup.IsFolnerSeq Θ) :
    Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (g y) ∂μ‖))
      atTop (𝓝 0) := by
  set z : Γ → ℂ := fun β ↦ ∫ y, v (β +ᵥ y) * conj (g y) ∂μ
  have hl2 := hwm.tendsto_l2_avg hv hΘ (fun _ β ↦ unitPhase (z β)) fun _ _ ↦ norm_unitPhase_le _
  have hvγ : ∀ γ : Γ, MemLp (fun y ↦ v (γ +ᵥ y)) 2 μ :=
    fun γ ↦ hv.comp_measurePreserving (measurePreserving_vadd γ μ)
  set Cg := ∫ y, ‖g y‖ ^ 2 ∂μ
  have hsq : ∀ M, (folnerSumAvg (Θ M) (fun β ↦ ‖z β‖)) ^ 2 ≤
      (∫ y, ‖folnerSumAvg (Θ M) (fun γ ↦ unitPhase (z γ) * v (γ +ᵥ y))‖ ^ 2 ∂μ) * Cg := fun M ↦ by
    set r : ℝ := ((Θ M).card : ℝ)⁻¹
    have hmem : MemLp (fun y ↦ folnerSumAvg (Θ M) (fun γ ↦ unitPhase (z γ) * v (γ +ᵥ y))) 2 μ := by
      have heq : (fun y ↦ folnerSumAvg (Θ M) (fun γ ↦ unitPhase (z γ) * v (γ +ᵥ y))) =
          fun y ↦ (r : ℂ) * ∑ γ ∈ Θ M, unitPhase (z γ) * v (γ +ᵥ y) := by
        funext y; simp [folnerSumAvg_def, r, Complex.real_smul]
      rw [heq]
      exact (memLp_finsetSum (Θ M) fun γ _ ↦ (hvγ γ).const_mul (unitPhase (z γ))).const_mul _
    have h1 : ((folnerSumAvg (Θ M) (fun β ↦ ‖z β‖) : ℝ) : ℂ) =
        ∫ y, folnerSumAvg (Θ M) (fun γ ↦ unitPhase (z γ) * v (γ +ᵥ y)) * conj (g y) ∂μ := by
      have hrw : (fun y ↦ folnerSumAvg (Θ M) (fun γ ↦ unitPhase (z γ) * v (γ +ᵥ y)) * conj (g y)) =
          fun y ↦ ∑ γ ∈ Θ M, ((r : ℂ) * unitPhase (z γ)) * (v (γ +ᵥ y) * conj (g y)) := by
        funext y; simp only [folnerSumAvg_def, ← show r = ((Θ M).card : ℝ)⁻¹ from rfl,
          Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrw, integral_finsetSum (Θ M) fun γ _ ↦ (integrable_mul_conj (hvγ γ) hg).const_mul _]
      simp only [folnerSumAvg_def, ← show r = ((Θ M).card : ℝ)⁻¹ from rfl, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [integral_const_mul, mul_assoc, unitPhase_mul_self (z γ)]
    have hcs := norm_integral_mul_conj_sq_le hmem hg
    rwa [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
  have hlim : Tendsto (fun M ↦ (folnerSumAvg (Θ M) (fun β ↦ ‖z β‖)) ^ 2) atTop (𝓝 0) := by
    have hmul := hl2.mul_const Cg; rw [zero_mul] at hmul
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hsq hmul
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim; simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun M ↦ Real.sqrt_sq (folnerSumAvg_nonneg fun _ _ ↦ norm_nonneg _)
theorem tendsto_corr_bounded {μ : Measure Y} [IsFiniteMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {v : Y → ℂ} (hv : IsBoundedMeasurable v) (hwm : IsWeaklyMixingFunction Γ μ v) {g : Y → ℂ}
    (hg : IsBoundedMeasurable g) {Θ : ℕ → Finset Γ} (hΘ : AddCommGroup.IsFolnerSeq Θ) :
    Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (g y) ∂μ‖))
      atTop (𝓝 0) := hwm.tendsto_corr_memLp (hv.memLp 2) (hg.memLp 2) hΘ
theorem ortho_eigenfunction [Countable Γ] {μ : Measure Y} [VAddInvariantMeasure Γ Y μ]
    {v : Y → ℂ} (hv : MemLp v 2 μ) (hwm : IsWeaklyMixingFunction Γ μ v) {h : Y → ℂ}
    (hh : MemLp h 2 μ) (he : IsGroupEigenfunction (Γ := Γ) μ h) :
    ∫ y, v y * conj (h y) ∂μ = 0 := by
  refine (lem_wiener_c_no_atoms_iff μ hv).mp (fun ψ ↦ ?_) h hh he
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  have hatom := (lem_wiener_c_atom μ hv ψ hΦ).norm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hatom
  have hzero : Tendsto (fun N ↦ ‖folnerSumAvg (Φ N)
      (fun γ ↦ conj (ψ γ : ℂ) * ∫ y, v (γ +ᵥ y) * conj (v y) ∂μ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (hwm Φ hΦ)
    refine (norm_folnerSumAvg_le (Φ N) _).trans (folnerSumAvg_mono fun γ _ ↦ ?_)
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hatom hzero))
end IsWeaklyMixingFunction

/-- Wiener's lemma, part (d): if `f ∈ L^2(ν)` is orthogonal to every `L^2(ν)` group Koopman
eigenfunction, then `𝔼_{β ∈ Θ_M} |⟨U_β f, g⟩| → 0` for all `g ∈ L^2(ν)`. -/
theorem lem_wiener_d (ν : Measure Y) [SigmaFinite ν] [VAddInvariantMeasure Γ Y ν] {f g : Y → ℂ}
    (hf : MemLp f 2 ν)
    (hortho : ∀ h : Y → ℂ, MemLp h 2 ν → IsGroupEigenfunction (Γ := Γ) ν h →
      ∫ y, f y * conj (h y) ∂ν = 0)
    (hg : MemLp g 2 ν) {Θ : ℕ → Finset Γ} (hΘ : AddCommGroup.IsFolnerSeq Θ) :
    Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, f (β +ᵥ y) * conj (g y) ∂ν‖))
      atTop (𝓝 0) :=
  (isWeaklyMixingFunction_of_ortho_eigenfunction ν hf hortho).tendsto_corr_memLp hf hg hΘ
end WienerCDAndWeakMixing

/-! ### 7. Compact dual group `DualGroup` and Bochner–Herglotz spectral measure `σ_f` -/

section SpectralMeasure

/-- The closed subgroup of homomorphisms `Γ → Circle` inside the product space `Γ → Circle`. -/
@[expose]
def dualGroupSubgroup (Γ : Type*) [AddCommGroup Γ] : Subgroup (Γ → Circle) where
  carrier := {ψ : Γ → Circle | ψ 0 = 1 ∧ ∀ a b : Γ, ψ (a + b) = ψ a * ψ b}
  mul_mem' {ψ₁ ψ₂} h₁ h₂ :=
    ⟨by simp [h₁.1, h₂.1], fun a b ↦ by simp [h₁.2, h₂.2, mul_mul_mul_comm]⟩
  one_mem' := ⟨rfl, fun _ _ ↦ (one_mul 1).symm⟩
  inv_mem' {ψ} h := ⟨by simp [h.1], fun a b ↦ by simp [h.2, mul_comm]⟩

/-- The Pontryagin dual group `Γ̂` of a discrete abelian group `Γ`, realized as the compact
closed subgroup of homomorphisms `Γ → Circle` inside `Γ → Circle`. -/
abbrev DualGroup (Γ : Type*) [AddCommGroup Γ] : Type _ := ↥(dualGroupSubgroup Γ)

theorem isClosed_dualGroupSubgroup (Γ : Type*) [AddCommGroup Γ] :
    IsClosed (dualGroupSubgroup Γ : Set (Γ → Circle)) := by
  have heq : (dualGroupSubgroup Γ : Set (Γ → Circle)) =
      {ψ : Γ → Circle | ψ 0 = 1} ∩
        ⋂ a : Γ, ⋂ b : Γ, {ψ : Γ → Circle | ψ (a + b) = ψ a * ψ b} := by
    ext ψ; simp [dualGroupSubgroup]
  rw [heq]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).mul (continuous_apply b))

instance instCompactSpaceDualGroup (Γ : Type*) [AddCommGroup Γ] :
    CompactSpace (DualGroup Γ) :=
  isCompact_iff_compactSpace.mp (isClosed_dualGroupSubgroup Γ).isCompact

instance instSecondCountableTopologyDualGroup (Γ : Type*) [AddCommGroup Γ] [Countable Γ] :
    SecondCountableTopology (DualGroup Γ) :=
  TopologicalSpace.Subtype.secondCountableTopology (dualGroupSubgroup Γ : Set (Γ → Circle))

instance instBorelSpaceDualGroup (Γ : Type*) [AddCommGroup Γ] [Countable Γ] :
    BorelSpace (DualGroup Γ) :=
  Subtype.borelSpace _

/-- View an element `ψ : DualGroup Γ` as an additive character `AddChar Γ Circle`. -/
@[expose]
def DualGroup.toAddChar {Γ : Type*} [AddCommGroup Γ] (ψ : DualGroup Γ) : AddChar Γ Circle where
  toFun := ψ.1
  map_zero_eq_one' := ψ.2.1
  map_add_eq_mul' := ψ.2.2

/-- View an additive character `ψ : AddChar Γ Circle` as an element of `DualGroup Γ`. -/
@[expose]
def DualGroup.ofAddChar {Γ : Type*} [AddCommGroup Γ] (ψ : AddChar Γ Circle) : DualGroup Γ :=
  ⟨ψ, ψ.map_zero_eq_one, ψ.map_add_eq_mul⟩

@[simp]
lemma DualGroup.toAddChar_ofAddChar {Γ : Type*} [AddCommGroup Γ] (ψ : AddChar Γ Circle) :
    (DualGroup.ofAddChar ψ).toAddChar = ψ := rfl

@[simp]
lemma DualGroup.ofAddChar_toAddChar {Γ : Type*} [AddCommGroup Γ] (ψ : DualGroup Γ) :
    DualGroup.ofAddChar ψ.toAddChar = ψ := rfl

lemma DualGroup.continuous_eval {Γ : Type*} [AddCommGroup Γ] (γ : Γ) :
    Continuous (fun ψ : DualGroup Γ ↦ (ψ.1 γ : ℂ)) :=
  continuous_subtype_val.comp ((continuous_apply γ).comp continuous_subtype_val)

private lemma DualGroup.map_neg {Γ : Type*} [AddCommGroup Γ] (ψ : DualGroup Γ) (γ : Γ) :
    ψ.1 (-γ) = (ψ.1 γ)⁻¹ := by
  have h := ψ.2.2 (-γ) γ
  rw [neg_add_cancel, ψ.2.1] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private lemma DualGroup.conj_apply {Γ : Type*} [AddCommGroup Γ] (ψ : DualGroup Γ) (γ : Γ) :
    conj (ψ.1 γ : ℂ) = (ψ.1 (-γ) : ℂ) := by
  rw [DualGroup.map_neg, Circle.coe_inv_eq_conj]

private noncomputable def ratAddCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ))
    (fun q hq ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨k, rfl⟩
      change (QuotientAddGroup.mk ((k • (1 : ℚ) : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩)

private lemma exists_dualGroup_apply_ne_one {Γ : Type*} [AddCommGroup Γ] {a : Γ} (ha : a ≠ 0) :
    ∃ ψ : DualGroup Γ, ψ.1 a ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  refine ⟨⟨fun γ ↦ AddCircle.toCircle (ratAddCircleToReal (c γ)), ?_, ?_⟩, ?_⟩
  · simp [map_zero]
  · intro x y; simp [map_add, AddCircle.toCircle_add]
  · intro h1
    apply hc
    have h0 : ratAddCircleToReal (c a) = 0 :=
      AddCircle.injective_toCircle one_ne_zero (h1.trans AddCircle.toCircle_zero.symm)
    rcases QuotientAddGroup.mk_surjective (c a) with ⟨q, hq⟩
    rw [← hq] at h0 ⊢
    change (QuotientAddGroup.mk (q : ℝ) : AddCircle (1 : ℝ)) = 0 at h0
    rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0 with ⟨k, hk⟩
    have hkq : (k : ℚ) = q := Rat.cast_injective (α := ℝ) (by simpa using hk)
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by simp [hkq]⟩

private lemma continuous_finsetSum_complex {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_dualGroup_haar {Γ : Type*} [AddCommGroup Γ] [Countable Γ] (γ : Γ)
    [Decidable (γ = 0)] :
    ∫ ψ : DualGroup Γ, (ψ.1 γ : ℂ)
      ∂(Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (DualGroup Γ))) =
      if γ = 0 then 1 else 0 := by
  set m : Measure (DualGroup Γ) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (DualGroup Γ))
  have : IsProbabilityMeasure m :=
    ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  split_ifs with hγ
  · subst hγ
    have heq : (fun ψ : DualGroup Γ ↦ (ψ.1 0 : ℂ)) = fun _ ↦ (1 : ℂ) :=
      funext fun ψ ↦ by rw [ψ.2.1]; rfl
    rw [heq, integral_const]; simp
  · obtain ⟨χ, hχ⟩ := exists_dualGroup_apply_ne_one hγ
    have hinv := MeasureTheory.integral_mul_left_eq_self (μ := m)
      (fun ψ : DualGroup Γ ↦ (ψ.1 γ : ℂ)) χ
    have hmul : (fun ψ : DualGroup Γ ↦ ((χ * ψ).1 γ : ℂ)) =
        fun ψ : DualGroup Γ ↦ (χ.1 γ : ℂ) * (ψ.1 γ : ℂ) :=
      funext fun ψ ↦ Circle.coe_mul (χ.1 γ) (ψ.1 γ)
    rw [hmul, integral_const_mul] at hinv
    have hne : (χ.1 γ : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hχ (Subtype.ext h)
    have h0 : ((χ.1 γ : ℂ) - 1) * ∫ ψ : DualGroup Γ, (ψ.1 γ : ℂ) ∂m = 0 := by
      rw [sub_mul, one_mul, hinv, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left hne

private lemma exists_spectralMeasure {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    {ν : Measure Y} [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ} (hf : MemLp f 2 ν) :
    ∃ σ : Measure (DualGroup Γ), IsFiniteMeasure σ ∧
      ∀ γ : Γ, ∫ ψ : DualGroup Γ, (ψ.1 γ : ℂ) ∂σ = koopmanCorr ν f γ := by
  classical
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  set m : Measure (DualGroup Γ) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (DualGroup Γ))
  have : IsProbabilityMeasure m :=
    ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  set D : ℕ → DualGroup Γ → ℝ := fun N ψ ↦
    ((Φ N).card : ℝ)⁻¹ * ∫ y, ‖∑ γ ∈ Φ N, conj (ψ.1 γ : ℂ) * f (γ +ᵥ y)‖ ^ 2 ∂ν
  have hD_nonneg : ∀ N ψ, 0 ≤ D N ψ := fun N ψ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hD_expand : ∀ N (ψ : DualGroup Γ), ((D N ψ : ℝ) : ℂ) =
      (((Φ N).card : ℂ)⁻¹) *
        ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, (ψ.1 (δ - γ) : ℂ) * koopmanCorr ν f (γ - δ) := fun N ψ ↦ by
    simp only [D, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    rw [integral_normSq_sum hf (Φ N) (fun γ ↦ conj (ψ.1 γ : ℂ))]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [starRingEnd_self_apply, DualGroup.conj_apply, ← Circle.coe_mul, ← ψ.2.2,
      neg_add_eq_sub]
  have hD_cont : ∀ N, Continuous (D N) := fun N ↦ by
    have hC : Continuous (fun ψ : DualGroup Γ ↦ ((D N ψ : ℝ) : ℂ)) := by
      have heq : (fun ψ : DualGroup Γ ↦ ((D N ψ : ℝ) : ℂ)) =
          fun ψ ↦ (((Φ N).card : ℂ)⁻¹) *
            ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, (ψ.1 (δ - γ) : ℂ) * koopmanCorr ν f (γ - δ) :=
        funext (hD_expand N)
      rw [heq]
      refine continuous_const.mul (continuous_finsetSum_complex _ fun γ _ ↦
        continuous_finsetSum_complex _ fun δ _ ↦
          (DualGroup.continuous_eval (δ - γ)).mul continuous_const)
    exact (Complex.continuous_re.comp hC).congr fun ψ ↦ Complex.ofReal_re (D N ψ)
  have hD_int_eval : ∀ N (β : Γ),
      ∫ ψ : DualGroup Γ, (ψ.1 β : ℂ) * ((D N ψ : ℝ) : ℂ) ∂m =
        (((Φ N ∩ (Φ N).image (β + ·)).card : ℝ) / ((Φ N).card : ℝ) : ℂ) *
          koopmanCorr ν f β := fun N β ↦ by
    have heq : (fun ψ : DualGroup Γ ↦ (ψ.1 β : ℂ) * ((D N ψ : ℝ) : ℂ)) =
        fun ψ ↦ (((Φ N).card : ℂ)⁻¹) *
          ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, koopmanCorr ν f (γ - δ) * (ψ.1 (β + (δ - γ)) : ℂ) := by
      funext ψ
      rw [hD_expand N ψ, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [ψ.2.2 β (δ - γ), Circle.coe_mul]
      ring
    rw [heq, integral_const_mul]
    rw [integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun δ _ ↦
      ((DualGroup.continuous_eval (β + (δ - γ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _]
    have hsum : (∑ γ ∈ Φ N, ∫ ψ : DualGroup Γ,
        ∑ δ ∈ Φ N, koopmanCorr ν f (γ - δ) * (ψ.1 (β + (δ - γ)) : ℂ) ∂m) =
        ((Φ N ∩ (Φ N).image (β + ·)).card : ℂ) * koopmanCorr ν f β := by
      have hterm : ∀ γ ∈ Φ N, (∫ ψ : DualGroup Γ,
          ∑ δ ∈ Φ N, koopmanCorr ν f (γ - δ) * (ψ.1 (β + (δ - γ)) : ℂ) ∂m) =
          if γ ∈ (Φ N).image (β + ·) then koopmanCorr ν f β else 0 := fun γ _ ↦ by
        rw [integral_finsetSum _ fun δ _ ↦
          ((DualGroup.continuous_eval (β + (δ - γ))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _]
        have hinner : ∀ δ ∈ Φ N, (∫ ψ : DualGroup Γ,
            koopmanCorr ν f (γ - δ) * (ψ.1 (β + (δ - γ)) : ℂ) ∂m) =
            if δ = γ - β then koopmanCorr ν f β else 0 := fun δ _ ↦ by
          rw [integral_const_mul, integral_dualGroup_haar]
          have hiff : β + (δ - γ) = 0 ↔ δ = γ - β := by
            constructor <;> intro h
            · rw [← sub_eq_zero]
              calc δ - (γ - β) = β + (δ - γ) := by abel
                _ = 0 := h
            · rw [h]; abel
          split_ifs with h1 h2 h2
          · have hsub : γ - δ = β := by rw [h2, sub_sub_cancel]
            rw [hsub, mul_one]
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        have hmem : γ - β ∈ Φ N ↔ γ ∈ (Φ N).image (β + ·) := by
          simp only [Finset.mem_image]
          exact ⟨fun h ↦ ⟨γ - β, h, add_sub_cancel β γ⟩,
            fun ⟨δ, hδ, hdeq⟩ ↦ by rwa [← hdeq, add_sub_cancel_left]⟩
        by_cases hm : γ ∈ (Φ N).image (β + ·)
        · have hm' : γ - β ∈ Φ N := hmem.mpr hm
          simp only [hm, hm', ↓reduceIte]
        · have hm' : γ - β ∉ Φ N := mt hmem.mp hm
          simp only [hm, hm', ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Φ N).filter (fun γ ↦ γ ∈ (Φ N).image (β + ·)) =
          Φ N ∩ (Φ N).image (β + ·) := by
        ext γ; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hfilt]
    rw [hsum, Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring
  have hD_int_real : ∀ N, ∫ ψ : DualGroup Γ, D N ψ ∂m = ∫ y, ‖f y‖ ^ 2 ∂ν := fun N ↦ by
    have h0 := hD_int_eval N 0
    have hlhs : ∫ ψ : DualGroup Γ, (ψ.1 0 : ℂ) * ((D N ψ : ℝ) : ℂ) ∂m =
        ((∫ ψ : DualGroup Γ, D N ψ ∂m : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext ψ; rw [ψ.2.1]; simp
    have hcard : (Φ N ∩ (Φ N).image ((0 : Γ) + ·)).card = (Φ N).card := by
      have : (Φ N).image ((0 : Γ) + ·) = Φ N := by ext x; simp
      rw [this, Finset.inter_self]
    have hcpos : ((Φ N).card : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.cast_pos (α := ℝ).mpr (hΦ.nonempty N).card_pos).ne'
    have hcorr0 : koopmanCorr ν f (0 : Γ) = ((∫ y, ‖f y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      rw [koopmanCorr_def, ← integral_complex_ofReal]
      congr 1; funext y; rw [zero_vadd, Complex.mul_conj', Complex.ofReal_pow]
    rw [hlhs, hcard, Complex.ofReal_natCast, div_self hcpos, one_mul, hcorr0] at h0
    exact Complex.ofReal_injective h0
  set C : NNReal := Real.toNNReal (∫ y, ‖f y‖ ^ 2 ∂ν)
  have hD_int_ofReal : ∀ N, ∫⁻ ψ : DualGroup Γ, ENNReal.ofReal (D N ψ) ∂m = (C : ℝ≥0∞) :=
    fun N ↦ by
      have hInt : Integrable (D N) m :=
        (hD_cont N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall (hD_nonneg N)), hD_int_real N]
      simp [C, ENNReal.ofReal]
  let μs : ℕ → FiniteMeasure (DualGroup Γ) := fun N ↦
    ⟨m.withDensity (fun ψ ↦ ENNReal.ofReal (D N ψ)),
      ⟨by rw [withDensity_apply _ .univ, setLIntegral_univ, hD_int_ofReal N]
          exact ENNReal.coe_lt_top⟩⟩
  have hmass : ∀ N, (μs N).mass ≤ C := fun N ↦ by
    change (ENNReal.toNNReal ((μs N : Measure (DualGroup Γ)) Set.univ)) ≤ C
    have huniv : (μs N : Measure (DualGroup Γ)) Set.univ = (C : ℝ≥0∞) := by
      change m.withDensity (fun ψ ↦ ENNReal.ofReal (D N ψ)) Set.univ = (C : ℝ≥0∞)
      rw [withDensity_apply _ .univ, setLIntegral_univ, hD_int_ofReal N]
    rw [huniv, ENNReal.toNNReal_coe]
  obtain ⟨σ, -, hσ_cl⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (DualGroup Γ) C).exists_mapClusterPt
      (f := atTop) (u := μs) (Filter.tendsto_principal.mpr (Eventually.of_forall hmass))
  refine ⟨(σ : Measure (DualGroup Γ)), inferInstance, fun β ↦ ?_⟩
  let gβ : BoundedContinuousFunction (DualGroup Γ) ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨fun ψ ↦ (ψ.1 β : ℂ), DualGroup.continuous_eval β⟩ 2
      fun ψ₁ ψ₂ ↦ by
        calc dist (ψ₁.1 β : ℂ) (ψ₂.1 β : ℂ)
            ≤ ‖(ψ₁.1 β : ℂ)‖ + ‖(ψ₂.1 β : ℂ)‖ := dist_le_norm_add_norm _ _
          _ = 1 + 1 := by simp
          _ = 2 := by norm_num
  have hcont_eval : Continuous (fun μ : FiniteMeasure (DualGroup Γ) ↦
      ∫ ψ : DualGroup Γ, gβ ψ ∂(μ : Measure (DualGroup Γ))) :=
    continuous_iff_continuousAt.mpr fun μ ↦
      (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp tendsto_id gβ
  have hcl_val : ClusterPt (∫ ψ : DualGroup Γ, gβ ψ ∂(σ : Measure (DualGroup Γ)))
      (Filter.map (fun N ↦ ∫ ψ : DualGroup Γ, gβ ψ ∂(μs N : Measure (DualGroup Γ))) atTop) := by
    simpa [Filter.map_map, Function.comp_def] using
      hσ_cl.map hcont_eval.continuousAt tendsto_map
  have hμs_val : ∀ N, ∫ ψ : DualGroup Γ, gβ ψ ∂(μs N : Measure (DualGroup Γ)) =
      (((Φ N ∩ (Φ N).image (β + ·)).card : ℝ) / ((Φ N).card : ℝ) : ℂ) *
        koopmanCorr ν f β := fun N ↦ by
    change ∫ ψ : DualGroup Γ, (ψ.1 β : ℂ) ∂(m.withDensity fun ψ ↦ ENNReal.ofReal (D N ψ)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      ((hD_cont N).measurable.ennreal_ofReal) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun ψ : DualGroup Γ ↦ (ENNReal.ofReal (D N ψ)).toReal • (ψ.1 β : ℂ)) =
        fun ψ ↦ (ψ.1 β : ℂ) * ((D N ψ : ℝ) : ℂ) := by
      funext ψ
      rw [ENNReal.toReal_ofReal (hD_nonneg N ψ), Complex.real_smul, mul_comm]
    rw [heq, hD_int_eval N β]
  have htend : Tendsto (fun N ↦ ∫ ψ : DualGroup Γ, gβ ψ ∂(μs N : Measure (DualGroup Γ)))
      atTop (𝓝 (koopmanCorr ν f β)) := by
    simp_rw [hμs_val]
    have h1 := ((AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ).2 β)
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa using h2.mul_const (koopmanCorr ν f β)
  exact eq_of_nhds_neBot (hcl_val.neBot.mono (inf_le_inf_left _ htend))

/-- The Bochner–Herglotz spectral measure `σ_f` on the compact dual group `DualGroup Γ` associated
to a function `f ∈ L^2(ν)` (and `0` outside `L^2(ν)`), satisfying
`∫ ψ, (ψ.1 γ : ℂ) ∂(spectralMeasure ν f) = ∫ y, f (γ +ᵥ y) * conj (f y) ∂ν` for all `γ : Γ`. -/
noncomputable def spectralMeasure {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] (f : Y → ℂ) : Measure (DualGroup Γ) :=
  by
    classical
    exact if hf : MemLp f 2 ν then Classical.choose (exists_spectralMeasure hf) else 0

instance instIsFiniteMeasureSpectralMeasure {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] (f : Y → ℂ) :
    IsFiniteMeasure (spectralMeasure (Γ := Γ) ν f) := by
  classical
  unfold spectralMeasure
  split_ifs with hf
  · exact (Classical.choose_spec (exists_spectralMeasure hf)).1
  · infer_instance

/-- Bochner–Herglotz Fourier identity for the spectral measure `σ_f`:
`∫ ψ, ψ(γ) dσ_f(ψ) = ⟨U_γ f, f⟩ = ∫ y, f(γ +ᵥ y) * conj (f y) dν`. -/
theorem integral_spectralMeasure_apply {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ} (hf : MemLp f 2 ν) (γ : Γ) :
    ∫ ψ : DualGroup Γ, (ψ.1 γ : ℂ) ∂spectralMeasure (Γ := Γ) ν f =
      ∫ y, f (γ +ᵥ y) * conj (f y) ∂ν := by
  classical
  unfold spectralMeasure
  simp only [hf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_spectralMeasure hf)).2 γ

/-- Total mass of the spectral measure: `σ_f(Γ̂) = ‖f‖₂²`. -/
theorem spectralMeasure_univ {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (spectralMeasure (Γ := Γ) ν f Set.univ).toReal = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have h0 := integral_spectralMeasure_apply (Γ := Γ) ν hf 0
  have hlhs : ∫ ψ : DualGroup Γ, (ψ.1 0 : ℂ) ∂spectralMeasure (Γ := Γ) ν f =
      (((spectralMeasure (Γ := Γ) ν f Set.univ).toReal : ℝ) : ℂ) := by
    have heq : (fun ψ : DualGroup Γ ↦ (ψ.1 0 : ℂ)) = fun _ ↦ (1 : ℂ) :=
      funext fun ψ ↦ by rw [ψ.2.1]; rfl
    rw [heq, integral_const, Complex.real_smul, mul_one, Measure.real_def]
  have hrhs : ∫ y, f ((0 : Γ) +ᵥ y) * conj (f y) ∂ν =
      ((∫ y, ‖f y‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext y; rw [zero_vadd, Complex.mul_conj', Complex.ofReal_pow]
  rw [hlhs, hrhs] at h0
  exact Complex.ofReal_injective h0

/-- Wiener's lemma, part (c) (Lemma 2.6(c), spectral measure atom formula): for every `f ∈ L^2(ν)`
and `ψ ∈ Γ̂`, `σ_f({ψ}) = ‖P_ψ f‖²`. -/
theorem lem_wiener_c {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ} (hf : MemLp f 2 ν)
    (ψ : DualGroup Γ) :
    (spectralMeasure (Γ := Γ) ν f {ψ}).toReal =
      ‖(koopmanEigenspace ν ψ.toAddChar).starProjection (hf.toLp f)‖ ^ 2 := by
  classical
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  have hlim1 := lem_wiener_c_atom (Γ := Γ) ν hf ψ.toAddChar hΦ
  set σ : Measure (DualGroup Γ) := spectralMeasure (Γ := Γ) ν f
  have havg : ∀ N, folnerSumAvg (Φ N)
        (fun γ ↦ conj ((ψ.toAddChar γ : Circle) : ℂ) * ∫ y, f (γ +ᵥ y) * conj (f y) ∂ν) =
      ∫ ψ' : DualGroup Γ,
        folnerSumAvg (Φ N) (fun γ ↦ ((ψ' * ψ⁻¹).1 γ : ℂ)) ∂σ := fun N ↦ by
    have hstep : ∀ γ : Γ,
        conj ((ψ.toAddChar γ : Circle) : ℂ) * ∫ y, f (γ +ᵥ y) * conj (f y) ∂ν =
          ∫ ψ' : DualGroup Γ, ((ψ' * ψ⁻¹).1 γ : ℂ) ∂σ := fun γ ↦ by
      rw [← integral_spectralMeasure_apply (Γ := Γ) ν hf γ, ← integral_const_mul]
      congr 1; funext ψ'
      change conj (ψ.1 γ : ℂ) * (ψ'.1 γ : ℂ) = ((ψ'.1 γ * (ψ.1 γ)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, mul_comm]
    simp_rw [hstep, folnerSumAvg_def]
    symm
    rw [integral_smul]
    congr 1
    exact integral_finsetSum (Φ N) fun γ _ ↦
      ((DualGroup.continuous_eval γ).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.congr (.of_forall fun ψ' ↦ by
          change (ψ'.1 γ : ℂ) * conj (ψ.1 γ : ℂ) = ((ψ'.1 γ * (ψ.1 γ)⁻¹ : Circle) : ℂ)
          rw [Circle.coe_mul, Circle.coe_inv_eq_conj])
  have hlim2 : Tendsto (fun N ↦ ∫ ψ' : DualGroup Γ,
        folnerSumAvg (Φ N) (fun γ ↦ ((ψ' * ψ⁻¹).1 γ : ℂ)) ∂σ)
      atTop (𝓝 (((σ {ψ}).toReal : ℝ) : ℂ)) := by
    have hind : ∫ ψ' : DualGroup Γ, ({ψ} : Set (DualGroup Γ)).indicator (fun _ ↦ (1 : ℂ)) ψ' ∂σ =
        (((σ {ψ}).toReal : ℝ) : ℂ) := by
      rw [integral_indicator_const (1 : ℂ) (isClosed_singleton.measurableSet),
        Complex.real_smul, mul_one, Measure.real_def]
    rw [← hind]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦ ?_)
      (integrable_const (1 : ℝ)) (fun N ↦ .of_forall fun ψ' ↦ ?_) (.of_forall fun ψ' ↦ ?_)
    · have hcont : Continuous (fun ψ' : DualGroup Γ ↦
          folnerSumAvg (Φ N) (fun γ ↦ ((ψ' * ψ⁻¹).1 γ : ℂ))) := by
        simp only [folnerSumAvg_def]
        exact continuous_const.smul (continuous_finsetSum_complex _ fun γ _ ↦
          ((DualGroup.continuous_eval γ).mul continuous_const).congr fun ψ' ↦ by
            change (ψ'.1 γ : ℂ) * conj (ψ.1 γ : ℂ) = ((ψ'.1 γ * (ψ.1 γ)⁻¹ : Circle) : ℂ)
            rw [Circle.coe_mul, Circle.coe_inv_eq_conj])
      exact hcont.aestronglyMeasurable
    · rw [folnerSumAvg_def, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hc : (0 : ℝ) < (Φ N).card := Nat.cast_pos.mpr (hΦ.nonempty N).card_pos
      calc ((Φ N).card : ℝ)⁻¹ * ‖∑ γ ∈ Φ N, ((ψ' * ψ⁻¹).1 γ : ℂ)‖
          ≤ ((Φ N).card : ℝ)⁻¹ * ∑ γ ∈ Φ N, ‖((ψ' * ψ⁻¹).1 γ : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
        _ = 1 := by simp [hc.ne']
    · have hw := lem_wiener_a_addChar hΦ (ψ' * ψ⁻¹).toAddChar
      have hiff : (ψ' * ψ⁻¹).toAddChar = 1 ↔ ψ' = ψ := by
        constructor
        · intro h1
          have : ψ' * ψ⁻¹ = 1 := by
            apply Subtype.ext; funext γ
            have := congrArg (fun φ : AddChar Γ Circle ↦ φ γ) h1
            exact this
          exact mul_inv_eq_one.mp this
        · rintro rfl; ext γ; simp [DualGroup.toAddChar]
      have hval : (if (ψ' * ψ⁻¹).toAddChar = 1 then (1 : ℂ) else 0) =
          ({ψ} : Set (DualGroup Γ)).indicator (fun _ ↦ (1 : ℂ)) ψ' := by
        split_ifs with h1
        · rw [hiff.mp h1, Set.indicator_of_mem (Set.mem_singleton ψ)]
        · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (mt hiff.mpr h1))]
      rw [hval] at hw
      exact hw
  simp_rw [havg] at hlim1
  exact Complex.ofReal_injective (tendsto_nhds_unique hlim2 hlim1)

/-- Wiener's lemma, part (c) (Lemma 2.6(c), atomless characterization): `σ_f` has no atoms
if and only if `f` is orthogonal to every `L^2(ν)` group Koopman eigenfunction. -/
theorem lem_wiener_c_spectral_no_atoms_iff {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] {f : Y → ℂ} (hf : MemLp f 2 ν) :
    (∀ ψ : DualGroup Γ, spectralMeasure (Γ := Γ) ν f {ψ} = 0) ↔
      ∀ h : Y → ℂ, MemLp h 2 ν → IsGroupEigenfunction (Γ := Γ) ν h →
        ∫ y, f y * conj (h y) ∂ν = 0 := by
  rw [← lem_wiener_c_no_atoms_iff ν hf]
  constructor
  · intro hno ψ
    have h0 := hno (DualGroup.ofAddChar ψ)
    have hsq := lem_wiener_c ν hf (DualGroup.ofAddChar ψ)
    rw [h0, ENNReal.toReal_zero, DualGroup.toAddChar_ofAddChar] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
  · intro hproj ψ
    have hsq := lem_wiener_c ν hf ψ
    rw [hproj ψ.toAddChar, norm_zero, zero_pow two_ne_zero] at hsq
    exact (ENNReal.toReal_eq_zero_iff _).mp hsq |>.resolve_right (measure_ne_top _ _)

/-- Wiener's lemma, part (d) (Lemma 2.6(d), spectral measure form): if `σ_f` has no atoms, then
`𝔼_{β ∈ Θ_M} |⟨U_β f, g⟩| → 0` for every `g ∈ L^2(ν)` and every Følner sequence `Θ`. -/
theorem lem_wiener_d_spectral {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [SigmaFinite ν] [VAddInvariantMeasure Γ Y ν] {f g : Y → ℂ} (hf : MemLp f 2 ν)
    (hnoatom : ∀ ψ : DualGroup Γ, spectralMeasure (Γ := Γ) ν f {ψ} = 0)
    (hg : MemLp g 2 ν) {Θ : ℕ → Finset Γ} (hΘ : AddCommGroup.IsFolnerSeq Θ) :
    Tendsto (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, f (β +ᵥ y) * conj (g y) ∂ν‖))
      atTop (𝓝 0) :=
  lem_wiener_d ν hf ((lem_wiener_c_spectral_no_atoms_iff ν hf).mp hnoatom) hg hΘ

end SpectralMeasure

end Papers.arxiv_2610_39637
