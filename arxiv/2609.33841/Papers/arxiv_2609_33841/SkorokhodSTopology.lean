module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841,
   https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.SkorokhodSTopologyDualBV
public import Papers.arxiv_2609_33841.SkorokhodSTopologyLSC

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Regular Submetric Property of Skorokhod's `S`-Topology

This module proves that the `S`-topology (`sTopology T`) on the Skorokhod space
`CadlagOnIcc T` (`0 ≤ T`) is a regular submetric space (Example 4.11,
`Cadlaguity_ArXiv.tex:463–516`) of Adam Jakubowski, *Càdlàguity and compactness in submetric
spaces* (`arXiv:2609.33841v1`).

Specifically, combining Banach–Steinhaus with the dual total-variation bound
(`totalVariationOn_toReal_le_of_stieltjesIntegralOn_le`) shows that `sConverges` sequences
have uniformly bounded uniform norm `‖x‖_∞` and upcrossings `N^{a,b}(x)`. Conversely,
padding stopping-time step approximations and extracting a Cantor diagonal subsequence yields
relative sequential compactness for sets bounded in `‖x‖_∞` and `N_η(x)` (equivalently
`N^{a,b}(x)`). Applying Theorem 4.9 (`isRegularSubmetricSpace_of_seqLowerSemicontinuous`)
concludes `IsRegularSubmetricSpace` for `(CadlagOnIcc T, sTopology T)`.

## Main declarations

- `Papers.arxiv_2609_33841.bdd_totalVariationOn_of_weakStarBVConvergesOn`: uniform total
  variation bound for weak-* convergent sequences in `𝔹𝕍` via Banach–Steinhaus.
- `Papers.arxiv_2609_33841.bdd_uniformNormOn_of_sConverges`,
  `Papers.arxiv_2609_33841.bdd_upcrossingsOn_of_sConverges`: boundedness of `‖x‖_∞` and
  `N^{a,b}(x)` along `S`-convergent sequences.
- `Papers.arxiv_2609_33841.exists_sConvergent_subseq_of_bounded_oscillations`: compactness
  extraction from uniform norm and oscillation bounds.
- `Papers.arxiv_2609_33841.isRelativelySeqCompact_sTopology_iff_oscillations`,
  `Papers.arxiv_2609_33841.isRelativelySeqCompact_sTopology_iff_upcrossings`: full
  characterizations of relative `S`-compactness (Eqs. (12)–(14)).
- `Papers.arxiv_2609_33841.isRegularSubmetricSpace_sTopology`: unconditional proof of
  Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter MeasureTheory TopologicalSpace
open scoped Topology

section BanachSteinhausBounds

private lemma stieltjesIntegralOn_congr_Icc {T : ℝ} (hT : 0 ≤ T) {f₁ f₂ v : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, f₁ t = f₂ t) :
    stieltjesIntegralOn T f₁ v = stieltjesIntegralOn T f₂ v := by
  rw [stieltjesIntegralOn_def, stieltjesIntegralOn_def]
  have h0 : f₁ 0 = f₂ 0 := hf 0 ⟨le_rfl, hT⟩
  have hsum : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        f₁ ((k : ℝ) / ((m : ℝ) + 1) * T) *
          (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T))) =
      ∑ k ∈ Finset.range (m + 1),
        f₂ ((k : ℝ) / ((m : ℝ) + 1) * T) *
          (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)) := by
    intro m
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by
      have : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk.le
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hdiv : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk_le (by positivity)
    have hmem : (k : ℝ) / ((m : ℝ) + 1) * T ∈ Set.Icc (0 : ℝ) T :=
      ⟨by positivity, by calc (k : ℝ) / ((m : ℝ) + 1) * T ≤ 1 * T :=
          mul_le_mul_of_nonneg_right hdiv hT
        _ = T := one_mul T⟩
    rw [hf _ hmem]
  simp_rw [hsum, h0]

private noncomputable def stieltjesCLM {T : ℝ} (hT : 0 ≤ T) (v : ℝ → ℝ)
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ stieltjesIntegralOn T (fun t ↦ f (Set.projIcc 0 T hT t)) v
      map_add' := fun f g ↦ by
        have hf : ContinuousOn (fun t ↦ f (Set.projIcc 0 T hT t)) (Set.Icc (0 : ℝ) T) :=
          (f.continuous.comp continuous_projIcc).continuousOn
        have hg : ContinuousOn (fun t ↦ g (Set.projIcc 0 T hT t)) (Set.Icc (0 : ℝ) T) :=
          (g.continuous.comp continuous_projIcc).continuousOn
        exact stieltjesIntegralOn_add_left hT hf hg hv
      map_smul' := fun c f ↦ by
        have hf : ContinuousOn (fun t ↦ f (Set.projIcc 0 T hT t)) (Set.Icc (0 : ℝ) T) :=
          (f.continuous.comp continuous_projIcc).continuousOn
        simpa [RingHom.id_apply] using stieltjesIntegralOn_smul_left hT c hf hv }
    (totalVariationOn T v).toReal
    fun f ↦ by
      have hf : ContinuousOn (fun t ↦ f (Set.projIcc 0 T hT t)) (Set.Icc (0 : ℝ) T) :=
        (f.continuous.comp continuous_projIcc).continuousOn
      have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, |f (Set.projIcc 0 T hT t)| ≤ ‖f‖ := fun t _ ↦
        ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 T hT t)
      have hle := abs_stieltjesIntegralOn_le hT (norm_nonneg f) hf hbound hv
      rw [Real.norm_eq_abs]
      simpa [mul_comm] using hle

/-- Uniform total-variation bound for weak-* convergent sequences in `𝔹𝕍` on `[0, T]` via the
Banach–Steinhaus uniform boundedness principle. -/
theorem bdd_totalVariationOn_of_weakStarBVConvergesOn {T : ℝ} (hT : 0 ≤ T) {v : ℕ → ℝ → ℝ}
    {v₀ : ℝ → ℝ} (hv_cad : ∀ n : ℕ, IsCadlagOn T (v n))
    (hv_tv : ∀ n : ℕ, totalVariationOn T (v n) < ⊤)
    (hweak : weakStarBVConvergesOn T v v₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (totalVariationOn T (v n)).toReal ≤ M := by
  have hv_evar : ∀ n : ℕ, eVariationOn (v n) (Set.Icc (0 : ℝ) T) < ⊤ := fun n ↦
    lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv_tv n)
  let Λ : ℕ → C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ := fun n ↦ stieltjesCLM hT (v n) (hv_evar n)
  have hpt_bdd : ∀ f : C(Set.Icc (0 : ℝ) T, ℝ), ∃ C : ℝ, ∀ n : ℕ, ‖Λ n f‖ ≤ C := by
    intro f
    have hf_cont : ContinuousOn (fun t ↦ f (Set.projIcc 0 T hT t)) (Set.Icc (0 : ℝ) T) :=
      (f.continuous.comp continuous_projIcc).continuousOn
    rw [weakStarBVConvergesOn_def] at hweak
    have hlim := hweak _ hf_cont
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (Metric.isBounded_range_of_tendsto (fun n ↦ stieltjesIntegralOn T _ (v n)) hlim)
    refine ⟨C, fun n ↦ ?_⟩
    have hmem := hC ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus hpt_bdd
  let M := max M₀ 0
  refine ⟨M, le_max_right _ _, fun n ↦ ?_⟩
  refine totalVariationOn_toReal_le_of_stieltjesIntegralOn_le hT (le_max_right _ _)
    (hv_cad n) (hv_evar n) fun g hg hg_unit ↦ ?_
  let gC : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨(Set.Icc (0 : ℝ) T).domRestrict g, hg.domRestrict⟩
  have hgC_norm : ‖gC‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro p
    rw [Real.norm_eq_abs]
    exact hg_unit p.1 p.2
  have heq_int : stieltjesIntegralOn T g (v n) = Λ n gC := by
    refine stieltjesIntegralOn_congr_Icc hT fun t ht ↦ ?_
    change g t = g (Set.projIcc 0 T hT t).1
    rw [Set.projIcc_of_mem hT ht]
  rw [heq_int, ← Real.norm_eq_abs]
  calc ‖Λ n gC‖ ≤ ‖Λ n‖ * ‖gC‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M₀ * 1 := mul_le_mul (hM₀ n) hgC_norm (norm_nonneg gC) (by
        exact (norm_nonneg (Λ 0)).trans (hM₀ 0))
    _ ≤ M := by simp only [mul_one]; exact le_max_left _ _

/-- Every `S`-convergent sequence in `CadlagOnIcc T` (`0 ≤ T`) has uniformly bounded `‖u n‖_∞`. -/
theorem bdd_uniformNormOn_of_sConverges {T : ℝ} (hT : 0 ≤ T) {u : ℕ → CadlagOnIcc T}
    {x₀ : CadlagOnIcc T} (hu : sConverges u x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, uniformNormOn T (u n) ≤ C := by
  rw [sConverges_def, isSConvergentOn_def] at hu
  rcases hu 1 zero_lt_one with ⟨v, v₀, hv, _, huv, _, hweak⟩
  obtain ⟨M, hM, hM_tv⟩ := bdd_totalVariationOn_of_weakStarBVConvergesOn hT
    (fun n ↦ (hv n).1) (fun n ↦ (hv n).2) hweak
  refine ⟨M + 1, by linarith, fun n ↦ ?_⟩
  refine uniformNormOn_le_of_nonneg hT fun t ht ↦ ?_
  have hv_evar : eVariationOn (v n) (Set.Icc (0 : ℝ) T) < ⊤ :=
    lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv n).2
  have htv_eq : (totalVariationOn T (v n)).toReal =
      |v n 0| + (eVariationOn (v n) (Set.Icc (0 : ℝ) T)).toReal := by
    rw [totalVariationOn_def, ENNReal.toReal_add ENNReal.ofReal_ne_top hv_evar.ne,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hv_diff : |v n t - v n 0| ≤ (eVariationOn (v n) (Set.Icc (0 : ℝ) T)).toReal := by
    let p : ℕ → ℝ := fun i ↦ if i = 0 then 0 else t
    have hp_mono : Monotone p := fun a b hab ↦ by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [p, ha, hb, ↓reduceIte]
      · exact le_rfl
      · exact ht.1
      · exfalso; omega
      · exact le_rfl
    have hp_Icc : ∀ i : ℕ, p i ∈ Set.Icc (0 : ℝ) T := fun i ↦ by
      by_cases hi : i = 0 <;> simp only [p, hi, ↓reduceIte]
      · exact ⟨le_rfl, hT⟩
      · exact ht
    have hsum := sum_abs_monotone_le_eVariationOn (n := 1) hv_evar hp_mono hp_Icc
    simpa [p] using hsum
  have hvt : |v n t| ≤ M := by
    have htri : |v n t| ≤ |v n 0| + |v n t - v n 0| := by
      simpa [sub_eq_add_neg] using abs_add_le (v n 0) (v n t - v n 0)
    linarith [hM_tv n]
  have huvt : |u n t - v n t| ≤ 1 :=
    (abs_le_uniformNormOn_of_isCadlagOn hT
      (isCadlagOn_sub (u n).isCadlagOn (hv n).1) ht).trans (huv n)
  have htri : |u n t| ≤ |u n t - v n t| + |v n t| := by
    simpa [sub_eq_add_neg] using abs_add_le (u n t - v n t) (v n t)
  linarith

/-- Every `S`-convergent sequence in `CadlagOnIcc T` (`0 ≤ T`) has uniformly bounded
upcrossings `N^{a,b}(u n)` for any `a < b`. -/
theorem bdd_upcrossingsOn_of_sConverges {T a b : ℝ} (hT : 0 ≤ T) (hab : a < b)
    {u : ℕ → CadlagOnIcc T} {x₀ : CadlagOnIcc T} (hu : sConverges u x₀) :
    ∃ K : ℕ, ∀ n : ℕ, upcrossingsOn T a b (u n) ≤ K := by
  rw [sConverges_def, isSConvergentOn_def] at hu
  let ε := (b - a) / 4
  have hε : 0 < ε := by positivity
  rcases hu ε hε with ⟨v, _, hv, _, huv, _, hweak⟩
  obtain ⟨M, hM, hM_tv⟩ := bdd_totalVariationOn_of_weakStarBVConvergesOn hT
    (fun n ↦ (hv n).1) (fun n ↦ (hv n).2) hweak
  let K := Nat.floor (M / ((b - a) / 2))
  refine ⟨K, fun n ↦ ?_⟩
  rw [upcrossingsOn_def]
  refine csSup_le ⟨0, by change HasUpcrossings T a b (u n) 0; rw [hasUpcrossings_def]; exact
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩⟩ ?_
  intro k hk
  change HasUpcrossings T a b (u n) k at hk
  rw [hasUpcrossings_def] at hk
  rcases hk with ⟨t, ht_mono, ht_Icc, ht_up⟩
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · have hv_evar : eVariationOn (v n) (Set.Icc (0 : ℝ) T) < ⊤ :=
      lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv n).2
    have htv_le : (eVariationOn (v n) (Set.Icc (0 : ℝ) T)).toReal ≤ M := by
      have htv_eq : (totalVariationOn T (v n)).toReal =
          |v n 0| + (eVariationOn (v n) (Set.Icc (0 : ℝ) T)).toReal := by
        rw [totalVariationOn_def, ENNReal.toReal_add ENNReal.ofReal_ne_top hv_evar.ne,
          ENNReal.toReal_ofReal (abs_nonneg _)]
      linarith [hM_tv n, abs_nonneg (v n 0)]
    let p : ℕ → ℝ := fun r ↦
      if hr : r < 2 * k then t ⟨r, hr⟩ else t ⟨2 * k - 1, by omega⟩
    have hp_mono : Monotone p := by
      intro x y hxy
      by_cases hx : x < 2 * k <;> by_cases hy : y < 2 * k <;>
        simp only [p, hx, hy, ↓reduceDIte]
      · exact ht_mono.monotone (Fin.mk_le_mk.mpr hxy)
      · exact ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      · exfalso; omega
      · exact le_rfl
    have hp_Icc : ∀ r : ℕ, p r ∈ Set.Icc (0 : ℝ) T := fun r ↦ by
      by_cases hr : r < 2 * k <;> simp only [p, hr, ↓reduceDIte]
      · exact ht_Icc _
      · exact ht_Icc _
    have hsum_evar : ∑ r ∈ Finset.range (2 * k), |v n (p (r + 1)) - v n (p r)| ≤ M :=
      (sum_abs_monotone_le_eVariationOn hv_evar hp_mono hp_Icc).trans htv_le
    have hstep_ge : ∀ i : Fin k,
        (b - a) / 2 ≤ |v n (p (2 * i.1 + 1)) - v n (p (2 * i.1))| := by
      intro i
      have h1 : 2 * i.1 < 2 * k := by omega
      have h2 : 2 * i.1 + 1 < 2 * k := by omega
      simp only [p, h1, h2, ↓reduceDIte]
      have hclose1 : |u n (t ⟨2 * i.1, h1⟩) - v n (t ⟨2 * i.1, h1⟩)| ≤ ε :=
        (abs_le_uniformNormOn_of_isCadlagOn hT
          (isCadlagOn_sub (u n).isCadlagOn (hv n).1) (ht_Icc _)).trans (huv n)
      have hclose2 : |u n (t ⟨2 * i.1 + 1, h2⟩) - v n (t ⟨2 * i.1 + 1, h2⟩)| ≤ ε :=
        (abs_le_uniformNormOn_of_isCadlagOn hT
          (isCadlagOn_sub (u n).isCadlagOn (hv n).1) (ht_Icc _)).trans (huv n)
      have hu1 := (ht_up i).1
      have hu2 := (ht_up i).2
      have hdiff : (b - a) / 2 ≤ v n (t ⟨2 * i.1 + 1, h2⟩) - v n (t ⟨2 * i.1, h1⟩) := by
        have hv1 : v n (t ⟨2 * i.1, h1⟩) < a + ε := by linarith [(abs_le.mp hclose1).1]
        have hv2 : b - ε < v n (t ⟨2 * i.1 + 1, h2⟩) := by linarith [(abs_le.mp hclose2).2]
        dsimp only [ε] at *; linarith
      exact hdiff.trans (le_abs_self _)
    have hsum_even : (k : ℝ) * ((b - a) / 2) ≤
        ∑ r ∈ Finset.range (2 * k), |v n (p (r + 1)) - v n (p r)| := by
      have hsplit_aux : ∀ (f : ℕ → ℝ) (m : ℕ),
          ∑ r ∈ Finset.range (2 * m), |f (r + 1) - f r| =
            ∑ i ∈ Finset.range m,
              (|f (2 * i + 1) - f (2 * i)| + |f (2 * i + 2) - f (2 * i + 1)|) := by
        intro f m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]
          ring_nf
      rw [hsplit_aux (fun r ↦ v n (p r)) k]
      calc (k : ℝ) * ((b - a) / 2) = ∑ _i ∈ Finset.range k, ((b - a) / 2) := by
            simp [Finset.sum_const]
        _ ≤ ∑ i ∈ Finset.range k, (|v n (p (2 * i + 1)) - v n (p (2 * i))| +
              |v n (p (2 * i + 2)) - v n (p (2 * i + 1))|) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            have h1 := hstep_ge ⟨i, hi⟩
            linarith [abs_nonneg (v n (p (2 * i + 2)) - v n (p (2 * i + 1)))]
    have hle_div : (k : ℝ) ≤ M / ((b - a) / 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact Nat.le_floor hle_div

end BanachSteinhausBounds

section CompactnessExtraction

private noncomputable def padFinFun {L K : ℕ} (_hLK : L ≤ K) (f : Fin (L + 2) → ℝ) :
    Fin (K + 2) → ℝ :=
  fun j ↦ f ⟨min j.1 (L + 1), by omega⟩

private lemma padFinFun_monotone {L K : ℕ} (hLK : L ≤ K) {τ : Fin (L + 2) → ℝ}
    (hτ : Monotone τ) :
    Monotone (padFinFun hLK τ) := fun a b hab ↦ by
  apply hτ
  exact Fin.mk_le_mk.mpr (min_le_min (Fin.le_def.mp hab) le_rfl)

private lemma padFinFun_stepCadlag {L K : ℕ} (hLK : L ≤ K) (τ c : Fin (L + 2) → ℝ) :
    stepCadlag (padFinFun hLK τ) (padFinFun hLK c) = stepCadlag τ c := by
  ext t
  rw [stepCadlag_def, stepCadlag_def]
  have h0 : padFinFun hLK c 0 = c 0 := by simp [padFinFun]
  rw [h0]
  congr 1
  have hsplit : (∑ j : Fin (K + 1),
      if padFinFun hLK τ j.succ ≤ t then
        padFinFun hLK c j.succ - padFinFun hLK c j.castSucc else 0) =
      ∑ j : Fin (K + 1),
        if hj : j.1 < L + 1 then
          (if τ ⟨j.1 + 1, by omega⟩ ≤ t then
            c ⟨j.1 + 1, by omega⟩ - c ⟨j.1, by omega⟩ else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < L + 1
    · have hmin1 : min (j.1 + 1) (L + 1) = j.1 + 1 := by omega
      have hmin0 : min j.1 (L + 1) = j.1 := by omega
      simp only [hj, ↓reduceDIte, padFinFun, Fin.val_succ, Fin.val_castSucc, hmin1, hmin0]
    · have hmin1 : min (j.1 + 1) (L + 1) = L + 1 := by omega
      have hmin0 : min j.1 (L + 1) = L + 1 := by omega
      simp only [hj, ↓reduceDIte, padFinFun, Fin.val_succ, Fin.val_castSucc, hmin1, hmin0,
        sub_self]
      split_ifs <;> rfl
  rw [hsplit]
  have hsum_nat : (∑ j : Fin (K + 1),
      if hj : j.1 < L + 1 then
        (if τ ⟨j.1 + 1, by omega⟩ ≤ t then
          c ⟨j.1 + 1, by omega⟩ - c ⟨j.1, by omega⟩ else 0)
      else 0) =
      ∑ j : Fin (L + 1),
        if τ j.succ ≤ t then c j.succ - c j.castSucc else 0 := by
    let g : ℕ → ℝ := fun r ↦
      if hr : r < L + 1 then
        (if τ ⟨r + 1, by omega⟩ ≤ t then c ⟨r + 1, by omega⟩ - c ⟨r, by omega⟩ else 0)
      else 0
    have hl : (∑ j : Fin (K + 1),
        if hj : j.1 < L + 1 then
          (if τ ⟨j.1 + 1, by omega⟩ ≤ t then
            c ⟨j.1 + 1, by omega⟩ - c ⟨j.1, by omega⟩ else 0)
        else 0) = ∑ r ∈ Finset.range (K + 1), g r := by
      rw [← Fin.sum_univ_eq_sum_range]
    have hr' : (∑ j : Fin (L + 1),
        if τ j.succ ≤ t then c j.succ - c j.castSucc else 0) =
        ∑ r ∈ Finset.range (L + 1), g r := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 < L + 1 := j.2
      simp only [g, hj, ↓reduceDIte]
      rfl
    rw [hl, hr']
    rw [show K + 1 = (L + 1) + (K - L) by omega, Finset.sum_range_add]
    have hzero : (∑ x ∈ Finset.range (K - L), g (L + 1 + x)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        dsimp only [g]
        exact dite_eq_right (by omega)
    rw [hzero, add_zero]
  exact hsum_nat

private lemma exists_subseq_bounded_converges_coord {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (u : ℕ → Fin N → ℝ) (hu : ∀ n j, u n j ∈ Set.Icc a b) :
    ∃ (φ : ℕ → ℕ) (l : Fin N → ℝ), StrictMono φ ∧ (∀ j, l j ∈ Set.Icc a b) ∧
      ∀ j : Fin N, Tendsto (fun k ↦ u (φ k) j) atTop (𝓝 (l j)) := by
  have hstep : ∀ k ≤ N, ∃ (φ : ℕ → ℕ) (l : Fin N → ℝ), StrictMono φ ∧
      (∀ j, l j ∈ Set.Icc a b) ∧
      ∀ j : Fin N, j.1 < k → Tendsto (fun r ↦ u (φ r) j) atTop (𝓝 (l j)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨id, fun _ ↦ a, strictMono_id, fun _ ↦ ⟨le_rfl, hab⟩, fun j hj ↦ by omega⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨φ, l, hφ, hl_Icc, hlim⟩
      let hk_lt : k < N := hk
      let j₀ : Fin N := ⟨k, hk_lt⟩
      have hseq : ∀ r : ℕ, u (φ r) j₀ ∈ Set.Icc a b := fun r ↦ hu (φ r) j₀
      rcases (isCompact_Icc : IsCompact (Set.Icc a b)).isSeqCompact hseq with
        ⟨l₀, hl₀_mem, ψ, hψ_mono, hψ_lim⟩
      let l' : Fin N → ℝ := fun j ↦ if j = j₀ then l₀ else l j
      refine ⟨φ ∘ ψ, l', hφ.comp hψ_mono, fun j ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjj : j = j₀ <;> simp [l', hjj, hl₀_mem, hl_Icc]
      · by_cases hjj : j = j₀
        · subst hjj; simp only [l', ↓reduceIte]; exact hψ_lim
        · have hj_lt : j.1 < k := by
            have hne : j.1 ≠ k := fun h ↦ hjj (Fin.ext h)
            omega
          simp only [l', hjj, ↓reduceIte]
          exact (hlim j hj_lt).comp hψ_mono.tendsto_atTop
  rcases hstep N le_rfl with ⟨φ, l, hφ, hl_Icc, hlim⟩
  exact ⟨φ, l, hφ, hl_Icc, fun j ↦ hlim j j.2⟩

private lemma exists_subseq_weakStar_stepCadlag {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (N : ℕ)
    (τ c : ℕ → Fin (N + 1) → ℝ)
    (hτ_Icc : ∀ n j, τ n j ∈ Set.Icc (0 : ℝ) T)
    (hc_Icc : ∀ n j, c n j ∈ Set.Icc (-M) M) :
    ∃ (φ : ℕ → ℕ) (τ₀ c₀ : Fin (N + 1) → ℝ),
      StrictMono φ ∧ (∀ j, τ₀ j ∈ Set.Icc (0 : ℝ) T) ∧
      weakStarBVConvergesOn T (fun r ↦ stepCadlag (τ (φ r)) (c (φ r))) (stepCadlag τ₀ c₀) := by
  rcases exists_subseq_bounded_converges_coord hT τ hτ_Icc with
    ⟨φ₁, τ₀, hφ₁, hτ₀_Icc, hτ_lim⟩
  rcases exists_subseq_bounded_converges_coord (by linarith : -M ≤ M) (fun k ↦ c (φ₁ k))
    (fun k j ↦ hc_Icc (φ₁ k) j) with ⟨φ₂, c₀, hφ₂, _, hc_lim⟩
  refine ⟨φ₁ ∘ φ₂, τ₀, c₀, hφ₁.comp hφ₂, hτ₀_Icc,
    (weakStarBVConvergesOn_def _ _ _).mpr fun f hf ↦ ?_⟩
  have heq_r : ∀ r : ℕ,
      stieltjesIntegralOn T f (stepCadlag (τ (φ₁ (φ₂ r))) (c (φ₁ (φ₂ r)))) =
        f 0 * c (φ₁ (φ₂ r)) 0 +
          ∑ j : Fin N, (c (φ₁ (φ₂ r)) j.succ - c (φ₁ (φ₂ r)) j.castSucc) *
            f (τ (φ₁ (φ₂ r)) j.succ) := fun r ↦
    stieltjesIntegralOn_stepCadlag hT _ _ (fun j ↦ hτ_Icc _ j) hf
  have heq_0 : stieltjesIntegralOn T f (stepCadlag τ₀ c₀) =
      f 0 * c₀ 0 + ∑ j : Fin N, (c₀ j.succ - c₀ j.castSucc) * f (τ₀ j.succ) :=
    stieltjesIntegralOn_stepCadlag hT τ₀ c₀ hτ₀_Icc hf
  simp_rw [Function.comp_apply, heq_r, heq_0]
  have hterm : ∀ j : Fin N, Tendsto
      (fun r ↦ (c (φ₁ (φ₂ r)) j.succ - c (φ₁ (φ₂ r)) j.castSucc) * f (τ (φ₁ (φ₂ r)) j.succ))
      atTop (𝓝 ((c₀ j.succ - c₀ j.castSucc) * f (τ₀ j.succ))) := fun j ↦ by
    have hcdiff : Tendsto (fun r ↦ c (φ₁ (φ₂ r)) j.succ - c (φ₁ (φ₂ r)) j.castSucc) atTop
        (𝓝 (c₀ j.succ - c₀ j.castSucc)) :=
      (hc_lim j.succ).sub (hc_lim j.castSucc)
    have hf_tau : Tendsto (fun r ↦ f (τ (φ₁ (φ₂ r)) j.succ)) atTop (𝓝 (f (τ₀ j.succ))) := by
      have hτ_sub := (hτ_lim j.succ).comp hφ₂.tendsto_atTop
      have htend_within : Tendsto (fun r ↦ τ (φ₁ (φ₂ r)) j.succ) atTop
          (𝓝[Set.Icc (0 : ℝ) T] (τ₀ j.succ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_sub
          (Eventually.of_forall fun r ↦ hτ_Icc _ j.succ)
      exact (hf (τ₀ j.succ) (hτ₀_Icc j.succ)).tendsto.comp htend_within
    exact hcdiff.mul hf_tau
  have hsum_lim : ∀ s : Finset (Fin N), Tendsto
      (fun r ↦ ∑ j ∈ s,
        (c (φ₁ (φ₂ r)) j.succ - c (φ₁ (φ₂ r)) j.castSucc) * f (τ (φ₁ (φ₂ r)) j.succ))
      atTop (𝓝 (∑ j ∈ s, (c₀ j.succ - c₀ j.castSucc) * f (τ₀ j.succ))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hterm a).add ih
  exact (tendsto_const_nhds.mul (hc_lim 0)).add (hsum_lim Finset.univ)

private lemma exists_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ))
    (htail : ∀ (m : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P m φ →
      P m (fun k ↦ φ (ψ k))) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ m : ℕ, P m (fun k ↦ d (k + m + 1)) := by
  let nextSub : ∀ m : ℕ, {φ : ℕ → ℕ // StrictMono φ} → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun m p ↦
      ⟨Classical.choose (hstep m p.1 p.2), (Classical.choose_spec (hstep m p.1 p.2)).1⟩
  let Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      ⟨prev.1 ∘ (nextSub m prev).1, prev.2.comp (nextSub m prev).2⟩
  have hΦ_P : ∀ m : ℕ, P m (Φ (m + 1)).1 := fun m ↦
    (Classical.choose_spec (hstep m (Φ m).1 (Φ m).2)).2
  let d : ℕ → ℕ := fun k ↦ (Φ k).1 k
  have hd_mono : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hnext_ge : k + 1 ≤ (nextSub k (Φ k)).1 (k + 1) :=
      (nextSub k (Φ k)).2.id_le (k + 1)
    have hlt : k < (nextSub k (Φ k)).1 (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) hnext_ge
    exact (Φ k).2 hlt
  refine ⟨d, hd_mono, fun m ↦ ?_⟩
  let shift : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun s prev ↦
      ⟨prev.1 ∘ (nextSub (m + 1 + s) (Φ (m + 1 + s))).1,
        prev.2.comp (nextSub (m + 1 + s) (Φ (m + 1 + s))).2⟩
  have hΦ_eq : ∀ s : ℕ, (Φ (m + 1 + s)).1 = (Φ (m + 1)).1 ∘ (shift s).1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      change (Φ (m + 1 + s)).1 ∘ (nextSub (m + 1 + s) (Φ (m + 1 + s))).1 =
        (Φ (m + 1)).1 ∘ ((shift s).1 ∘ (nextSub (m + 1 + s) (Φ (m + 1 + s))).1)
      rw [ih]
      rfl
  let u : ℕ → ℕ := fun k ↦ (shift k).1 (m + 1 + k)
  have hu_mono : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [u]
    have h1 : (shift (k + 1)).1 (m + 1 + (k + 1)) =
        (shift k).1 ((nextSub (m + 1 + k) (Φ (m + 1 + k))).1 (m + 1 + (k + 1))) := rfl
    rw [h1]
    apply (shift k).2
    have hge : m + 1 + (k + 1) ≤ (nextSub (m + 1 + k) (Φ (m + 1 + k))).1 (m + 1 + (k + 1)) :=
      (nextSub (m + 1 + k) (Φ (m + 1 + k))).2.id_le _
    omega
  have heq : (fun k ↦ d (k + m + 1)) = fun k ↦ (Φ (m + 1)).1 (u k) := by
    ext k
    have hk : k + m + 1 = m + 1 + k := by omega
    dsimp only [d, u]
    rw [hk, hΦ_eq k]
    rfl
  rw [heq]
  exact htail m (Φ (m + 1)).1 u hu_mono (hΦ_P m)

private lemma abs_le_of_weakStarBVConvergesOn {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 ≤ δ)
    {w : ℕ → ℝ → ℝ} {v₀ : ℝ → ℝ}
    (hw_cad : ∀ n : ℕ, IsCadlagOn T (w n)) (hv₀_cad : IsCadlagOn T v₀)
    (hw_evar : ∀ n : ℕ, eVariationOn (w n) (Set.Icc (0 : ℝ) T) < ⊤)
    (hv₀_evar : eVariationOn v₀ (Set.Icc (0 : ℝ) T) < ⊤)
    (hw_bound : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T, |w n s| ≤ δ)
    (hweak : weakStarBVConvergesOn T w v₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, |v₀ t| ≤ δ := by
  rw [weakStarBVConvergesOn_def] at hweak
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT_eq | htT
  · rw [htT_eq]
    have hlim : Tendsto (fun n : ℕ ↦ w n T) atTop (𝓝 (v₀ T)) := by
      simpa [stieltjesIntegralOn_one] using hweak (fun _ ↦ 1) continuousOn_const
    have hnorm : Tendsto (fun n : ℕ ↦ |w n T|) atTop (𝓝 |v₀ T|) :=
      continuous_abs.continuousAt.tendsto.comp hlim
    exact le_of_tendsto hnorm (Eventually.of_forall fun n ↦ hw_bound n T ⟨hT, le_rfl⟩)
  · suffices hforall : ∀ η > 0, |v₀ t| ≤ δ + η by
      by_contra hgt
      push Not at hgt
      have := hforall ((|v₀ t| - δ) / 2) (by linarith)
      linarith
    intro η hη
    have hrc := ((isCadlagOn_def T v₀).mp hv₀_cad).1 t ⟨ht.1, htT⟩
    have hball : ∀ᶠ s in 𝓝[>] t, |v₀ s - v₀ t| ≤ η :=
      (Metric.tendsto_nhds.mp hrc.tendsto η hη).mono fun s hs ↦ by
        simpa [Real.dist_eq] using hs.le
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hball with ⟨b₀, htb₀, hb₀⟩
    let b := (t + min b₀ T) / 2
    have htb : t < b := by dsimp only [b]; linarith [lt_min htb₀ htT]
    have hbT : b ≤ T := by dsimp only [b]; linarith [min_le_right b₀ T, htT]
    have hbb₀ : b < b₀ := by dsimp only [b]; linarith [min_le_left b₀ T, lt_min htb₀ htT]
    have hclose : ∀ s ∈ Set.Icc t b, |v₀ s - v₀ t| ≤ η := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hts
      · simp only [sub_self, abs_zero]; exact hη.le
      · exact hb₀ ⟨hts, hs.2.trans_lt hbb₀⟩
    let c := (t + b) / 2
    let r := (b - t) / 2
    let g : ℝ → ℝ := fun s ↦ max 0 (1 - |s - c| / r)
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hg_cont : Continuous g :=
      continuous_const.max
        (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const r))
    have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun _ ↦ le_max_left _ _
    have hg_zero : ∀ s : ℝ, s ∉ Set.Icc t b → g s = 0 := fun s hs ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      refine max_eq_left ?_
      have h1 : 1 ≤ |s - c| / r := (one_le_div hr_pos).mpr ?_
      · linarith
      · rcases hs with hlt | hgt
        · rw [abs_of_neg (by dsimp only [c]; linarith)]; dsimp only [c, r]; linarith
        · rw [abs_of_nonneg (by dsimp only [c]; linarith)]; dsimp only [c, r]; linarith
    let I := ∫ s in (0 : ℝ)..T, g s
    have hI_pos : 0 < I := by
      let u₀ := c - r / 2
      let w₀ := c + r / 2
      have hu₀_ge : 0 ≤ u₀ := by dsimp only [u₀, c, r]; linarith [ht.1]
      have hw₀_le : w₀ ≤ T := by dsimp only [w₀, c, r]; linarith
      have hu₀_w₀ : u₀ < w₀ := by dsimp only [u₀, w₀]; linarith
      have hg_int : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y ↦
        hg_cont.intervalIntegrable x y
      have h1 : 0 ≤ ∫ s in (0 : ℝ)..u₀, g s :=
        intervalIntegral.integral_nonneg hu₀_ge fun s _ ↦ hg_nonneg s
      have h2 : 0 ≤ ∫ s in w₀..T, g s :=
        intervalIntegral.integral_nonneg hw₀_le fun s _ ↦ hg_nonneg s
      have hmid : (1 / 2 : ℝ) * (w₀ - u₀) ≤ ∫ s in u₀..w₀, g s := by
        have hconst : ∫ _ in u₀..w₀, (1 / 2 : ℝ) = (1 / 2 : ℝ) * (w₀ - u₀) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hu₀_w₀.le intervalIntegrable_const (hg_int u₀ w₀)
          fun s hs ↦ ?_
        have hle1 : |s - c| ≤ r / 2 := abs_le.mpr
          ⟨by dsimp only [u₀] at hs; linarith [hs.1], by dsimp only [w₀] at hs; linarith [hs.2]⟩
        have hle2 : |s - c| / r ≤ 1 / 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
        exact le_trans (by linarith) (le_max_right _ _)
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 u₀) (hg_int u₀ w₀)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 w₀) (hg_int w₀ T)
      have hpos : 0 < (1 / 2 : ℝ) * (w₀ - u₀) := by linarith
      dsimp only [I]
      linarith
    obtain ⟨hG_cont, hG_v₀⟩ :=
      stieltjesIntegralOn_integral_tail hT hg_cont.continuousOn hv₀_cad hv₀_evar
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..T, g s * w n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..T, g s * v₀ s)) := by
      have hweak_G := hweak (fun t ↦ ∫ s in t..T, g s) hG_cont
      have heq_n : ∀ n : ℕ,
          stieltjesIntegralOn T (fun t ↦ ∫ s in t..T, g s) (w n) =
            ∫ s in (0 : ℝ)..T, g s * w n s := fun n ↦
        (stieltjesIntegralOn_integral_tail hT hg_cont.continuousOn (hw_cad n) (hw_evar n)).2
      simpa [heq_n, hG_v₀] using hweak_G
    have hbound_w : ∀ n : ℕ, |∫ s in (0 : ℝ)..T, g s * w n s| ≤ δ * I := by
      intro n
      have hwn_int : IntervalIntegrable (fun s ↦ g s * w n s) volume 0 T := by
        have hv_int := intervalIntegrable_of_isCadlagOn hT (hw_cad n)
        let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
        have : IsFiniteMeasure μ := by
          constructor
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact measure_Ioc_lt_top
        have hg_aesm : AEStronglyMeasurable g μ :=
          (hg_cont.continuousOn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc
        have hv_aesm : AEStronglyMeasurable (w n) μ :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv_int).aestronglyMeasurable
        have hbdd : ∀ᵐ s ∂μ, ‖g s * w n s‖ ≤ 1 * δ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ?_ (hw_bound n s hs_Icc) (abs_nonneg _) zero_le_one
          rw [abs_of_nonneg (hg_nonneg s)]
          exact max_le zero_le_one (sub_le_self 1 (by positivity))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (MeasureTheory.Integrable.of_bound (hg_aesm.mul hv_aesm) (1 * δ) hbdd)
      have hδg_int : IntervalIntegrable (fun s ↦ δ * g s) volume 0 T :=
        (hg_cont.intervalIntegrable 0 T).const_mul δ
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ g s * w n s) (a := 0) (b := T) (μ := volume) hT
      have hmono : (∫ s in (0 : ℝ)..T, ‖g s * w n s‖) ≤ ∫ s in (0 : ℝ)..T, δ * g s := by
        refine intervalIntegral.integral_mono_on hT hwn_int.norm hδg_int fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg s)]
        calc g s * |w n s| ≤ g s * δ :=
              mul_le_mul_of_nonneg_left (hw_bound n s hs) (hg_nonneg s)
          _ = δ * g s := mul_comm _ _
      rw [← Real.norm_eq_abs]
      have hconst_mul : ∫ s in (0 : ℝ)..T, δ * g s = δ * I :=
        intervalIntegral.integral_const_mul δ g
      linarith
    have hv₀_int_bound : |∫ s in (0 : ℝ)..T, g s * v₀ s| ≤ δ * I :=
      le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim_int)
        (Eventually.of_forall hbound_w)
    have hv₀_avg : |(∫ s in (0 : ℝ)..T, g s * v₀ s) - v₀ t * I| ≤ η * I := by
      have hv₀_int : IntervalIntegrable (fun s ↦ g s * v₀ s) volume 0 T := by
        have hv_int := intervalIntegrable_of_isCadlagOn hT hv₀_cad
        let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
        have : IsFiniteMeasure μ := by
          constructor
          rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact measure_Ioc_lt_top
        have hg_aesm : AEStronglyMeasurable g μ :=
          (hg_cont.continuousOn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc
        have hv_aesm : AEStronglyMeasurable v₀ μ :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv_int).aestronglyMeasurable
        have hbdd : ∀ᵐ s ∂μ, ‖g s * v₀ s‖ ≤ 1 * uniformNormOn T v₀ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ?_ (abs_le_uniformNormOn_of_isCadlagOn hT hv₀_cad hs_Icc)
            (abs_nonneg _) zero_le_one
          rw [abs_of_nonneg (hg_nonneg s)]
          exact max_le zero_le_one (sub_le_self 1 (by positivity))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
          (MeasureTheory.Integrable.of_bound (hg_aesm.mul hv_aesm) (1 * uniformNormOn T v₀) hbdd)
      have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable 0 T
      have hgy_int : IntervalIntegrable (fun s ↦ g s * v₀ t) volume 0 T := hg_int.mul_const _
      have heq₁ : v₀ t * I = ∫ s in (0 : ℝ)..T, g s * v₀ t := by
        dsimp only [I]
        rw [intervalIntegral.integral_mul_const]
        ring
      have heq₂ : (∫ s in (0 : ℝ)..T, g s * v₀ s) - ∫ s in (0 : ℝ)..T, g s * v₀ t =
          ∫ s in (0 : ℝ)..T, g s * (v₀ s - v₀ t) := by
        rw [← intervalIntegral.integral_sub hv₀_int hgy_int]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      have hdiff_int : IntervalIntegrable (fun s ↦ g s * (v₀ s - v₀ t)) volume 0 T := by
        have heq' : (fun s ↦ g s * (v₀ s - v₀ t)) = fun s ↦ g s * v₀ s - g s * v₀ t := by
          ext s; ring
        rw [heq']
        exact hv₀_int.sub hgy_int
      have hηg_int : IntervalIntegrable (fun s ↦ η * g s) volume 0 T := hg_int.const_mul η
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ g s * (v₀ s - v₀ t)) (a := 0) (b := T) (μ := volume) hT
      have hmono : (∫ s in (0 : ℝ)..T, ‖g s * (v₀ s - v₀ t)‖) ≤ ∫ s in (0 : ℝ)..T, η * g s := by
        refine intervalIntegral.integral_mono_on hT hdiff_int.norm hηg_int fun s _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg s)]
        by_cases hs : s ∈ Set.Icc t b
        · calc g s * |v₀ s - v₀ t| ≤ g s * η :=
              mul_le_mul_of_nonneg_left (hclose s hs) (hg_nonneg s)
            _ = η * g s := mul_comm _ _
        · rw [hg_zero s hs, zero_mul, mul_zero]
      rw [heq₁, heq₂, ← Real.norm_eq_abs]
      have hconst_mul : ∫ s in (0 : ℝ)..T, η * g s = η * I :=
        intervalIntegral.integral_const_mul η g
      linarith
    have hmul : |v₀ t| * I ≤ (δ + η) * I := by
      calc |v₀ t| * I
          = |v₀ t * I| := by rw [abs_mul, abs_of_pos hI_pos]
        _ ≤ |∫ s in (0 : ℝ)..T, g s * v₀ s| +
            |(∫ s in (0 : ℝ)..T, g s * v₀ s) - v₀ t * I| := by
          have h1 := abs_sub_le (v₀ t * I) (∫ s in (0 : ℝ)..T, g s * v₀ s) 0
          simp only [sub_zero] at h1
          rw [abs_sub_comm (v₀ t * I)] at h1
          linarith
        _ ≤ δ * I + η * I := add_le_add hv₀_int_bound hv₀_avg
        _ = (δ + η) * I := by ring
    exact le_of_mul_le_mul_right hmul hI_pos

/-- Compactness extraction for `S`-convergence: every sequence in `CadlagOnIcc T` (`0 ≤ T`)
with bounded `‖x n‖_∞` and bounded `N_η(x n)` for all `η > 0` admits an `S`-convergent
subsequence. -/
theorem exists_sConvergent_subseq_of_bounded_oscillations {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (x : ℕ → CadlagOnIcc T) (hx_norm : ∀ n : ℕ, uniformNormOn T (x n) ≤ M)
    (hx_osc : ∀ η > 0, ∃ C : ℕ, ∀ n : ℕ, oscillationsOn T η (x n) ≤ C) :
    ∃ (x₀ : CadlagOnIcc T) (φ : ℕ → ℕ), StrictMono φ ∧ sConverges (x ∘ φ) x₀ := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  choose K hK using fun m : ℕ ↦ hx_osc (ε m / 2) (by positivity)
  have hex_step : ∀ m n : ℕ, ∃ (τ c : Fin (K m + 2) → ℝ),
      Monotone τ ∧ (∀ j, τ j ∈ Set.Icc (0 : ℝ) T) ∧
      (∀ j, c j ∈ Set.Icc (-M) M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |x n t - stepCadlag τ c t| ≤ ε m) := by
    intro m n
    rcases exists_stepCadlag_approx hT (hε_pos m) (x n).isCadlagOn with
      ⟨τ', c', hτ'_mono, _, hτ'_Icc, hc'_mem, hclose⟩
    have hL : oscillationsOn T (ε m / 2) (x n) ≤ K m := hK m n
    refine ⟨padFinFun hL τ', padFinFun hL c', padFinFun_monotone hL hτ'_mono,
      fun j ↦ hτ'_Icc _, fun j ↦ ?_, fun t ht ↦ ?_⟩
    · rcases hc'_mem ⟨min j.1 (oscillationsOn T (ε m / 2) (x n) + 1), by omega⟩ with ⟨s, hs, heq⟩
      have hbd : |x n s| ≤ M :=
        (abs_le_uniformNormOn_of_isCadlagOn hT (x n).isCadlagOn hs).trans (hx_norm n)
      rw [padFinFun, heq]
      exact abs_le.mp hbd
    · rw [padFinFun_stepCadlag]
      exact hclose t ht
  choose τ c hτ_mono hτ_Icc hc_Icc hclose using hex_step
  let w : ℕ → ℕ → ℝ → ℝ := fun m n ↦ stepCadlag (τ m n) (c m n)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m φ ↦
    ∃ v₀ : ℝ → ℝ, IsCadlagOn T v₀ ∧ totalVariationOn T v₀ < ⊤ ∧
      weakStarBVConvergesOn T (fun r ↦ w m (φ r)) v₀
  have hP_step : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ) := by
    intro m φ _
    rcases exists_subseq_weakStar_stepCadlag hT hM (K m + 1)
        (fun k ↦ τ m (φ k)) (fun k ↦ c m (φ k))
        (fun k j ↦ hτ_Icc m (φ k) j) (fun k j ↦ hc_Icc m (φ k) j) with
      ⟨ψ, τ₀, c₀, hψ, _, hweak⟩
    exact ⟨ψ, hψ, stepCadlag τ₀ c₀, isCadlagOn_stepCadlag T τ₀ c₀,
      totalVariationOn_stepCadlag_lt_top T τ₀ c₀, hweak⟩
  have hP_tail : ∀ (m : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P m φ →
      P m (fun k ↦ φ (ψ k)) := by
    intro m φ ψ hψ ⟨v₀, hv₀_cad, hv₀_tv, hweak⟩
    rw [weakStarBVConvergesOn_def] at hweak
    exact ⟨v₀, hv₀_cad, hv₀_tv,
      (weakStarBVConvergesOn_def _ _ _).mpr fun f hf ↦ (hweak f hf).comp hψ.tendsto_atTop⟩
  obtain ⟨d, hd_mono, hd_P⟩ := exists_diagonal_subseq P hP_step hP_tail
  have hex_v₀ : ∀ m : ℕ, ∃ v₀ : ℝ → ℝ, IsCadlagOn T v₀ ∧ totalVariationOn T v₀ < ⊤ ∧
      weakStarBVConvergesOn T (fun r ↦ w m (d r)) v₀ := by
    intro m
    rcases hd_P m with ⟨v₀, hv₀_cad, hv₀_tv, hweak⟩
    rw [weakStarBVConvergesOn_def] at hweak
    refine ⟨v₀, hv₀_cad, hv₀_tv, (weakStarBVConvergesOn_def _ _ _).mpr fun f hf ↦ ?_⟩
    exact (tendsto_add_atTop_iff_nat (m + 1)).mp (hweak f hf)
  choose v₀ hv₀_cad hv₀_tv hv₀_weak using hex_v₀
  have hv₀_cauchy_diff : ∀ m₁ m₂ : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      |v₀ m₁ t - v₀ m₂ t| ≤ ε m₁ + ε m₂ := by
    intro m₁ m₂
    have hw_cad : ∀ r : ℕ, IsCadlagOn T (fun t ↦ w m₁ (d r) t - w m₂ (d r) t) := fun r ↦
      isCadlagOn_sub (isCadlagOn_stepCadlag T _ _) (isCadlagOn_stepCadlag T _ _)
    have hw_evar : ∀ r : ℕ,
        eVariationOn (fun t ↦ w m₁ (d r) t - w m₂ (d r) t) (Set.Icc (0 : ℝ) T) < ⊤ := fun r ↦ by
      have htv1 := totalVariationOn_stepCadlag_lt_top T (τ m₁ (d r)) (c m₁ (d r))
      have htv2 := totalVariationOn_stepCadlag_lt_top T (τ m₂ (d r)) (c m₂ (d r))
      have he1 : eVariationOn (w m₁ (d r)) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) htv1
      have he2 : eVariationOn (w m₂ (d r)) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) htv2
      refine lt_of_le_of_lt (eVariationOn_add_le (w m₁ (d r)) (fun t ↦ -w m₂ (d r) t) _) ?_
      have hneg : eVariationOn (fun t ↦ -w m₂ (d r) t) (Set.Icc (0 : ℝ) T) =
          eVariationOn (w m₂ (d r)) (Set.Icc (0 : ℝ) T) := by
        simp only [eVariationOn, edist_neg_neg]
      rw [hneg]
      exact ENNReal.add_lt_top.mpr ⟨he1, he2⟩
    have hv₀_diff_evar :
        eVariationOn (fun t ↦ v₀ m₁ t - v₀ m₂ t) (Set.Icc (0 : ℝ) T) < ⊤ := by
      have he1 : eVariationOn (v₀ m₁) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv₀_tv m₁)
      have he2 : eVariationOn (v₀ m₂) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv₀_tv m₂)
      refine lt_of_le_of_lt (eVariationOn_add_le (v₀ m₁) (fun t ↦ -v₀ m₂ t) _) ?_
      have hneg : eVariationOn (fun t ↦ -v₀ m₂ t) (Set.Icc (0 : ℝ) T) =
          eVariationOn (v₀ m₂) (Set.Icc (0 : ℝ) T) := by
        simp only [eVariationOn, edist_neg_neg]
      rw [hneg]
      exact ENNReal.add_lt_top.mpr ⟨he1, he2⟩
    have hw_bd : ∀ r : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T, |w m₁ (d r) s - w m₂ (d r) s| ≤ ε m₁ + ε m₂ :=
      fun r s hs ↦ by
        have h1 := hclose m₁ (d r) s hs
        have h2 := hclose m₂ (d r) s hs
        have htri : |w m₁ (d r) s - w m₂ (d r) s| ≤
            |x (d r) s - w m₁ (d r) s| + |x (d r) s - w m₂ (d r) s| := by
          calc |w m₁ (d r) s - w m₂ (d r) s|
              = |-(x (d r) s - w m₁ (d r) s) + (x (d r) s - w m₂ (d r) s)| := by ring_nf
            _ ≤ |-(x (d r) s - w m₁ (d r) s)| + |x (d r) s - w m₂ (d r) s| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        linarith
    have hweak_diff : weakStarBVConvergesOn T (fun r t ↦ w m₁ (d r) t - w m₂ (d r) t)
        (fun t ↦ v₀ m₁ t - v₀ m₂ t) := by
      rw [weakStarBVConvergesOn_def]
      intro f hf
      have he1 : ∀ r : ℕ, eVariationOn (w m₁ (d r)) (Set.Icc (0 : ℝ) T) < ⊤ := fun r ↦
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self)
          (totalVariationOn_stepCadlag_lt_top T (τ m₁ (d r)) (c m₁ (d r)))
      have he2 : ∀ r : ℕ, eVariationOn (w m₂ (d r)) (Set.Icc (0 : ℝ) T) < ⊤ := fun r ↦
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self)
          (totalVariationOn_stepCadlag_lt_top T (τ m₂ (d r)) (c m₂ (d r)))
      have hv1 : eVariationOn (v₀ m₁) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv₀_tv m₁)
      have hv2 : eVariationOn (v₀ m₂) (Set.Icc (0 : ℝ) T) < ⊤ :=
        lt_of_le_of_lt (by rw [totalVariationOn_def]; exact le_add_self) (hv₀_tv m₂)
      have hl : (fun r ↦ stieltjesIntegralOn T f (fun t ↦ w m₁ (d r) t - w m₂ (d r) t)) =
          fun r ↦ stieltjesIntegralOn T f (w m₁ (d r)) - stieltjesIntegralOn T f (w m₂ (d r)) := by
        ext r
        exact stieltjesIntegralOn_sub_right hT hf (he1 r) (he2 r)
      rw [hl, stieltjesIntegralOn_sub_right hT hf hv1 hv2]
      have hw1 := (weakStarBVConvergesOn_def _ _ _).mp (hv₀_weak m₁) f hf
      have hw2 := (weakStarBVConvergesOn_def _ _ _).mp (hv₀_weak m₂) f hf
      exact hw1.sub hw2
    exact abs_le_of_weakStarBVConvergesOn hT (by positivity) hw_cad
      (isCadlagOn_sub (hv₀_cad m₁) (hv₀_cad m₂)) hw_evar hv₀_diff_evar hw_bd hweak_diff
  have hv₀_cauchy : ∀ t ∈ Set.Icc (0 : ℝ) T, CauchySeq (fun m : ℕ ↦ v₀ m t) := by
    intro t ht
    refine Metric.cauchySeq_iff.mpr fun η hη ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (show 0 < η / 2 by positivity)
    refine ⟨M₀, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : ε m₁ ≤ ε M₀ := by
      dsimp only [ε]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h2 : ε m₂ ≤ ε M₀ := by
      dsimp only [ε]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hm12 := hv₀_cauchy_diff m₁ m₂ t ht
    have hlt : ε M₀ < η / 2 := hM₀
    linarith
  let x₀_raw : ℝ → ℝ := fun t ↦ Filter.limUnder atTop (fun m : ℕ ↦ v₀ m t)
  have hx₀_close : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, |v₀ m t - x₀_raw t| ≤ ε m := by
    intro m t ht
    rcases cauchySeq_tendsto_of_complete (hv₀_cauchy t ht) with ⟨l, hl⟩
    have hl_eq : x₀_raw t = l := hl.limUnder_eq
    rw [hl_eq]
    have hlim_sub : Tendsto (fun k : ℕ ↦ |v₀ m t - v₀ k t|) atTop (𝓝 |v₀ m t - l|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hl)
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ε m + ε k) atTop (𝓝 (ε m)) := by
      have hdiv : Tendsto ε atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    exact le_of_tendsto_of_tendsto hlim_sub hlim_rhs
      (Eventually.of_forall fun k ↦ hv₀_cauchy_diff m k t ht)
  have hx₀_cad : IsCadlagOn T x₀_raw := by
    refine isCadlagOn_of_tendstoUniformlyOn hT hv₀_cad fun η hη ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hη
    refine ⟨M₀, fun m hm t ht ↦ ?_⟩
    have h1 : ε m ≤ ε M₀ := by
      dsimp only [ε]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact (hx₀_close m t ht).trans (h1.trans hM₀.le)
  let x₀ := CadlagOnIcc.ofCadlagOn hT x₀_raw hx₀_cad
  refine ⟨x₀, d, hd_mono, ?_⟩
  rw [sConverges_def, isSConvergentOn_def]
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  have hm_le : ε m ≤ η := hm.le
  refine ⟨fun r ↦ w m (d r), v₀ m,
    fun r ↦ ⟨isCadlagOn_stepCadlag T _ _, totalVariationOn_stepCadlag_lt_top T _ _⟩,
    ⟨hv₀_cad m, hv₀_tv m⟩, fun r ↦ ?_, ?_, hv₀_weak m⟩
  · exact uniformNormOn_le_of_nonneg hT fun t ht ↦ (hclose m (d r) t ht).trans hm_le
  · refine uniformNormOn_le_of_nonneg hT fun t ht ↦ ?_
    dsimp only [x₀]
    rw [CadlagOnIcc.ofCadlagOn_apply hT x₀_raw hx₀_cad ht, abs_sub_comm]
    exact (hx₀_close m t ht).trans hm_le

end CompactnessExtraction

section SCompactnessAndRegularity

/-- Criterion for relative `S`-compactness via uniform norm and oscillations (Eqs. (12), (14),
`Cadlaguity_ArXiv.tex:501–511`). -/
theorem isRelativelySeqCompact_sTopology_iff_oscillations {T : ℝ} (hT : 0 ≤ T)
    (J : Set (CadlagOnIcc T)) :
    @IsRelativelySeqCompact (CadlagOnIcc T) (sTopology T) J ↔
      (∃ C : ℝ, ∀ x ∈ J, uniformNormOn T x ≤ C) ∧
      (∀ η : ℝ, 0 < η → ∃ C : ℕ, ∀ x ∈ J, oscillationsOn T η x ≤ C) := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  constructor
  · intro hJ
    refine ⟨?_, ?_⟩
    · by_contra hunbdd
      push Not at hunbdd
      have hex : ∀ n : ℕ, ∃ x ∈ J, (n : ℝ) < uniformNormOn T x := fun n ↦ hunbdd (n : ℝ)
      choose u huJ hun using hex
      rcases (isRelativelySeqCompact_def J).mp hJ u huJ with ⟨x₀, φ, hφ, hlim⟩
      rcases exists_subseq_sConverges_of_tendsto_sTopology hT hlim with ⟨ψ, hψ, hconv⟩
      obtain ⟨C, _, hC⟩ := bdd_uniformNormOn_of_sConverges hT hconv
      let k := Nat.ceil C + 1
      have h1 : uniformNormOn T (u (φ (ψ k))) ≤ C := hC k
      have h2 := hun (φ (ψ k))
      have h3 : (k : ℝ) ≤ ((φ (ψ k) : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((hφ.comp hψ).id_le k)
      have h4 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have hk : (k : ℝ) = (Nat.ceil C : ℝ) + 1 := by simp [k]
      linarith
    · -- First bound uniformNormOn on J, then bound all rational upcrossings, then oscillations!
      have hbdd_norm : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ J, uniformNormOn T x ≤ M := by
        by_contra hunbdd
        push Not at hunbdd
        have hex : ∀ n : ℕ, ∃ x ∈ J, (n : ℝ) < uniformNormOn T x := fun n ↦
          hunbdd (n : ℝ) (by positivity)
        choose u huJ hun using hex
        rcases (isRelativelySeqCompact_def J).mp hJ u huJ with ⟨x₀, φ, hφ, hlim⟩
        rcases exists_subseq_sConverges_of_tendsto_sTopology hT hlim with ⟨ψ, hψ, hconv⟩
        obtain ⟨C, _, hC⟩ := bdd_uniformNormOn_of_sConverges hT hconv
        let k := Nat.ceil C + 1
        have h1 : uniformNormOn T (u (φ (ψ k))) ≤ C := hC k
        have h2 := hun (φ (ψ k))
        have h3 : (k : ℝ) ≤ ((φ (ψ k) : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((hφ.comp hψ).id_le k)
        have h4 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
        have hk : (k : ℝ) = (Nat.ceil C : ℝ) + 1 := by simp [k]
        linarith
      obtain ⟨M, hM, hJM⟩ := hbdd_norm
      have hbdd_up : ∀ a b : ℝ, a < b → ∃ K : ℕ, ∀ x ∈ J, upcrossingsOn T a b x ≤ K := by
        intro a b hab
        by_contra hunbdd
        push Not at hunbdd
        have hex : ∀ n : ℕ, ∃ x ∈ J, n < upcrossingsOn T a b x := fun n ↦ hunbdd n
        choose u huJ hun using hex
        rcases (isRelativelySeqCompact_def J).mp hJ u huJ with ⟨x₀, φ, hφ, hlim⟩
        rcases exists_subseq_sConverges_of_tendsto_sTopology hT hlim with ⟨ψ, hψ, hconv⟩
        obtain ⟨K, hK⟩ := bdd_upcrossingsOn_of_sConverges hT hab hconv
        have h1 : upcrossingsOn T a b (u (φ (ψ K))) ≤ K := hK K
        have h2 := hun (φ (ψ K))
        have h3 : K ≤ φ (ψ K) := (hφ.comp hψ).id_le K
        omega
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / (η / 3))
      have hN' : 2 * M < (N : ℝ) * (η / 3) := (div_lt_iff₀ (by positivity)).mp hN
      let fK : ℕ → ℕ := fun r ↦
        Classical.choose (hbdd_up (-M + (r : ℝ) * (η / 3))
          (-M + ((r : ℝ) + 1) * (η / 3)) (by linarith))
      refine ⟨∑ r ∈ Finset.range N, (2 * fK r + 1), fun x hx ↦ ?_⟩
      have hxM : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ M := fun t ht ↦
        (abs_le_uniformNormOn_of_isCadlagOn hT x.isCadlagOn ht).trans (hJM x hx)
      refine (oscillationsOn_le_of_bounded_upcrossings hT hη hM hN' x.isCadlagOn hxM).trans
        (Finset.sum_le_sum fun r _ ↦ ?_)
      have hspec : upcrossingsOn T (-M + (r : ℝ) * (η / 3))
          (-M + ((r : ℝ) + 1) * (η / 3)) x ≤ fK r :=
        Classical.choose_spec
          (hbdd_up (-M + (r : ℝ) * (η / 3)) (-M + ((r : ℝ) + 1) * (η / 3)) (by linarith)) x hx
      omega
  · rintro ⟨⟨C, hC⟩, hosc⟩
    rw [isRelativelySeqCompact_def]
    intro u huJ
    let M := max C 0
    rcases exists_sConvergent_subseq_of_bounded_oscillations hT (le_max_right C 0) u
        (fun n ↦ (hC (u n) (huJ n)).trans (le_max_left C 0))
        (fun η hη ↦ by
          rcases hosc η hη with ⟨K, hK⟩
          exact ⟨K, fun n ↦ hK (u n) (huJ n)⟩) with ⟨x₀, φ, hφ, hconv⟩
    exact ⟨x₀, φ, hφ, tendsto_sTopology_of_sConverges hconv⟩

/-- Criterion for relative `S`-compactness via uniform norm and upcrossings (Eqs. (12)–(13),
`Cadlaguity_ArXiv.tex:501–511`). -/
theorem isRelativelySeqCompact_sTopology_iff_upcrossings {T : ℝ} (hT : 0 ≤ T)
    (J : Set (CadlagOnIcc T)) :
    @IsRelativelySeqCompact (CadlagOnIcc T) (sTopology T) J ↔
      (∃ C : ℝ, ∀ x ∈ J, uniformNormOn T x ≤ C) ∧
      (∀ a b : ℝ, a < b → ∃ C : ℕ, ∀ x ∈ J, upcrossingsOn T a b x ≤ C) := by
  rw [isRelativelySeqCompact_sTopology_iff_oscillations hT J]
  constructor
  · rintro ⟨hnorm, hosc⟩
    refine ⟨hnorm, fun a b hab ↦ ?_⟩
    rcases hosc (b - a) (sub_pos.mpr hab) with ⟨C, hC⟩
    exact ⟨C, fun x hx ↦ (upcrossingsOn_le_oscillationsOn hT hab x.isCadlagOn).trans (hC x hx)⟩
  · rintro ⟨⟨C, hC⟩, hup⟩
    refine ⟨⟨C, hC⟩, fun η hη ↦ ?_⟩
    let M := max C 0
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / (η / 3))
    have hN' : 2 * M < (N : ℝ) * (η / 3) := (div_lt_iff₀ (by positivity)).mp hN
    let fK : ℕ → ℕ := fun r ↦
      Classical.choose (hup (-M + (r : ℝ) * (η / 3)) (-M + ((r : ℝ) + 1) * (η / 3)) (by linarith))
    refine ⟨∑ r ∈ Finset.range N, (2 * fK r + 1), fun x hx ↦ ?_⟩
    have hxM : ∀ t ∈ Set.Icc (0 : ℝ) T, |x t| ≤ M := fun t ht ↦
      (abs_le_uniformNormOn_of_isCadlagOn hT x.isCadlagOn ht).trans
        ((hC x hx).trans (le_max_left C 0))
    refine (oscillationsOn_le_of_bounded_upcrossings hT hη (le_max_right C 0) hN'
      x.isCadlagOn hxM).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hspec : upcrossingsOn T (-M + (r : ℝ) * (η / 3))
        (-M + ((r : ℝ) + 1) * (η / 3)) x ≤ fK r :=
      Classical.choose_spec
        (hup (-M + (r : ℝ) * (η / 3)) (-M + ((r : ℝ) + 1) * (η / 3)) (by linarith)) x hx
    dsimp only [M] at hspec
    omega

private lemma uniformNormOn_congr_Icc {T : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, f₁ t = f₂ t) :
    uniformNormOn T f₁ = uniformNormOn T f₂ := by
  rw [uniformNormOn_def, uniformNormOn_def]
  congr 1
  exact Set.image_congr fun t ht ↦ by rw [hf t ht]

private lemma upcrossingsOn_congr_Icc {T a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, f₁ t = f₂ t) :
    upcrossingsOn T a b f₁ = upcrossingsOn T a b f₂ := by
  have hiff : ∀ k : ℕ, HasUpcrossings T a b f₁ k ↔ HasUpcrossings T a b f₂ k := by
    intro k
    simp only [hasUpcrossings_def]
    constructor <;> rintro ⟨t, hm, hIcc, hup⟩ <;> refine ⟨t, hm, hIcc, fun i ↦ ?_⟩
    · rw [← hf _ (hIcc _), ← hf _ (hIcc _)]; exact hup i
    · rw [hf _ (hIcc _), hf _ (hIcc _)]; exact hup i
  rw [upcrossingsOn_def, upcrossingsOn_def]
  congr 1
  ext k
  exact hiff k

private lemma oscillationsOn_congr_Icc {T η : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, f₁ t = f₂ t) :
    oscillationsOn T η f₁ = oscillationsOn T η f₂ := by
  have hiff : ∀ k : ℕ, HasOscillations T η f₁ k ↔ HasOscillations T η f₂ k := by
    intro k
    simp only [hasOscillations_def]
    constructor <;> rintro ⟨t, hm, hIcc, hosc⟩ <;> refine ⟨t, hm, hIcc, fun i ↦ ?_⟩
    · rw [← hf _ (hIcc _), ← hf _ (hIcc _)]; exact hosc i
    · rw [hf _ (hIcc _), hf _ (hIcc _)]; exact hosc i
  rw [oscillationsOn_def, oscillationsOn_def]
  congr 1
  ext k
  exact hiff k

private lemma sConverges_ofCadlagOn {T : ℝ} (hT : 0 ≤ T) {u : ℕ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hu : ∀ n : ℕ, IsCadlagOn T (u n)) (hx₀ : IsCadlagOn T x₀)
    (hconv : IsSConvergentOn T u x₀) :
    sConverges (fun n ↦ CadlagOnIcc.ofCadlagOn hT (u n) (hu n))
      (CadlagOnIcc.ofCadlagOn hT x₀ hx₀) := by
  rw [sConverges_def, isSConvergentOn_def]
  intro ε hε
  rcases (isSConvergentOn_def T u x₀).mp hconv ε hε with
    ⟨v, v₀, hv, hv₀, hnu, hx₀u, hweak⟩
  refine ⟨v, v₀, hv, hv₀, fun n ↦ ?_, ?_, hweak⟩
  · rw [uniformNormOn_congr_Icc (f₂ := fun t ↦ u n t - v n t) fun t ht ↦ by
      rw [CadlagOnIcc.ofCadlagOn_apply hT (u n) (hu n) ht]]
    exact hnu n
  · rw [uniformNormOn_congr_Icc (f₂ := fun t ↦ x₀ t - v₀ t) fun t ht ↦ by
      rw [CadlagOnIcc.ofCadlagOn_apply hT x₀ hx₀ ht]]
    exact hx₀u

/-- Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`): the Skorokhod space `𝔻([0, T])`
(`CadlagOnIcc T`, `0 ≤ T`) equipped with Skorokhod's `S`-topology (`sTopology T`) is a
regular submetric space. -/
theorem isRegularSubmetricSpace_sTopology {T : ℝ} (hT : 0 ≤ T) :
    @IsRegularSubmetricSpace (CadlagOnIcc T) (sTopology T) := by
  let : TopologicalSpace (CadlagOnIcc T) := sTopology T
  refine isRegularSubmetricSpace_of_sTopology_criteria
    (isSubmetrizableSpace_sTopology hT) (fun x ↦ x) (fun x ↦ x.isCadlagOn)
    (fun u x₀ hu ↦ let ⟨φ, hφ, hs⟩ := exists_subseq_sConverges_of_tendsto_sTopology hT hu
      ⟨φ, hφ, (sConverges_def _ _).mp hs⟩)
    ?_ ?_ ?_ (Or.inl (isRelativelySeqCompact_sTopology_iff_upcrossings hT))
  · intro u x₀ hu hx₀ hconv c hc
    have hs := tendsto_sTopology_of_sConverges (sConverges_ofCadlagOn hT hu hx₀ hconv)
    have hc' : c < uniformNormOn T (CadlagOnIcc.ofCadlagOn hT x₀ hx₀) := by
      rwa [uniformNormOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT x₀ hx₀ ht]
    have hev := ((isSeqLowerSemicontinuous_def _).mp
      (isSeqLowerSemicontinuous_uniformNormOn_sTopology hT)) _ _ hs c hc'
    refine hev.mono fun n hn ↦ ?_
    rwa [uniformNormOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT (u n) (hu n) ht] at hn
  · intro a b hab u x₀ hu hx₀ hconv c hc
    have hs := tendsto_sTopology_of_sConverges (sConverges_ofCadlagOn hT hu hx₀ hconv)
    have hc' : c < (upcrossingsOn T a b (CadlagOnIcc.ofCadlagOn hT x₀ hx₀) : ℝ) := by
      rwa [upcrossingsOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT x₀ hx₀ ht]
    have hev := ((isSeqLowerSemicontinuous_def _).mp
      (isSeqLowerSemicontinuous_upcrossingsOn_sTopology hT hab)) _ _ hs c hc'
    refine hev.mono fun n hn ↦ ?_
    rwa [upcrossingsOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT (u n) (hu n) ht] at hn
  · intro η hη u x₀ hu hx₀ hconv c hc
    have hs := tendsto_sTopology_of_sConverges (sConverges_ofCadlagOn hT hu hx₀ hconv)
    have hc' : c < (oscillationsOn T η (CadlagOnIcc.ofCadlagOn hT x₀ hx₀) : ℝ) := by
      rwa [oscillationsOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT x₀ hx₀ ht]
    have hev := ((isSeqLowerSemicontinuous_def _).mp
      (isSeqLowerSemicontinuous_oscillationsOn_sTopology hT hη)) _ _ hs c hc'
    refine hev.mono fun n hn ↦ ?_
    rwa [oscillationsOn_congr_Icc fun t ht ↦ CadlagOnIcc.ofCadlagOn_apply hT (u n) (hu n) ht] at hn

end SCompactnessAndRegularity

end Papers.arxiv_2609_33841
