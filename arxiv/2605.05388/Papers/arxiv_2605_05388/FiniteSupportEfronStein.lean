module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05388.Defs
public import Papers.arxiv_2605_05388.HybridSequence
public import Papers.arxiv_2605_05388.RhoConstant

import Papers.arxiv_2605_05388.CirculationDecomposition
import Papers.arxiv_2605_05388.CyclicFourier
import Papers.arxiv_2605_05388.ProductMultilinearity

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Finite-Support Identically Distributed Efron--Stein Inequality

Formalizes Theorem 5 of
`Efron-Stein.tex` (*The Efron-Stein inequality for identically
distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388v1`, lines 159--197).

## Main declarations

* `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_of_cycleLen_le`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_of_cycleLen_le_sup_div_two`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_cycleLen_le`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_cycleLen_le_sup_div_two`:
  complex- and real-valued bounds assuming each coordinate pair law decomposes into simple cycles
  of length at most $m_i$.
* `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_le_sup_div_two`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_le_sup_div_two`:
  the complex- and real-valued finite-support Efron--Stein inequalities with constants $\rho(k)$
  and $\max_i k_i / 2$.

## Source correspondence

* `Efron-Stein.tex`:
  - Theorem 5 (lines 159--197):
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex`,
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_le_sup_div_two`,
    `Papers.arxiv_2605_05388.efronStein_finiteSupport`,
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_le_sup_div_two`.

## Formalization Notes

* In Theorem 5 of `Efron-Stein.tex`, $f$ is assumed bounded and measurable; since each
  coordinate pair $(X_i, Y_i)$ is supported almost surely on a finite set $S_i$, boundedness on
  $\prod_i S_i$ is automatic, so global boundedness on the ambient product space $\prod_i \alpha_i$
  is not required.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section FiniteSupportEfronStein

private lemma simpleCycle_nextVertex_eq_cyclicShift {n : ℕ} {S : Fin n → Type*}
    (c : ∀ i, SimpleCycle (S i)) (hm : ∀ j, 1 ≤ (c j).len) (i : Fin n) (k : Fin (c i).len) :
    (c i).nextVertex k = (c i).vertex (cyclicShift (fun j ↦ (c j).len) hm i k) := by
  rw [SimpleCycle.nextVertex_def, SimpleCycle.vertex_def]
  simp only [cyclicShift_val]

private lemma single_cycle_efronStein_complex {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, MeasurableSpace (S i)] (φ : ∀ i, S i → α i) (hφ : ∀ i, Measurable (φ i))
    (c : ∀ i, SimpleCycle (S i)) {m : Fin n → ℕ} (hcm : ∀ i, (c i).len ≤ m i)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ z, ‖hybridInterp f (fun i w ↦ (w i).1) (fun i w ↦ (w i).2) (Fin.last n) z -
        hybridInterp f (fun i w ↦ (w i).1) (fun i w ↦ (w i).2) 0 z‖ ^ 2
        ∂(Measure.pi fun i ↦ (c i).measure.map (Prod.map (φ i) (φ i))) ≤
      rhoConst m * ∑ j : Fin n,
        ∫ z, ‖hybridInterp f (fun i w ↦ (w i).1) (fun i w ↦ (w i).2) j.succ z -
          hybridInterp f (fun i w ↦ (w i).1) (fun i w ↦ (w i).2) j.castSucc z‖ ^ 2
          ∂(Measure.pi fun i ↦ (c i).measure.map (Prod.map (φ i) (φ i))) := by
  let L : Fin n → ℕ := fun i ↦ (c i).len
  have hL : ∀ i, 1 ≤ L i := fun i ↦ (c i).one_le_len
  have hne : ∀ i, NeZero (L i) := fun i ↦ ⟨Nat.ne_of_gt (hL i)⟩
  let σ : ∀ i, Measure (α i × α i) := fun i ↦ (c i).measure.map (Prod.map (φ i) (φ i))
  have hσ_prob : ∀ i, IsProbabilityMeasure (σ i) := fun i ↦ inferInstance
  let ψ : ∀ i, Fin (L i) → α i × α i :=
    fun i k ↦ (φ i ((c i).vertex k), φ i ((c i).nextVertex k))
  have hψ_mp : ∀ i, MeasurePreserving (ψ i) (uniformOn (Set.univ : Set (Fin (L i)))) (σ i) :=
    fun i ↦ (((hφ i).prodMap (hφ i)).measurePreserving (c i).measure).comp
      (c i).measurePreserving_edge
  let Ψ : (∀ i, Fin (L i)) → (∀ i, α i × α i) := fun x i ↦ ψ i (x i)
  let U : Measure (∀ i, Fin (L i)) :=
    Measure.pi fun i ↦ uniformOn (Set.univ : Set (Fin (L i)))
  have hΨ_mp : MeasurePreserving Ψ U (Measure.pi σ) :=
    measurePreserving_pi _ σ hψ_mp
  let Fst : ∀ i, (∀ j, α j × α j) → α i := fun i z ↦ (z i).1
  let Snd : ∀ i, (∀ j, α j × α j) → α i := fun i z ↦ (z i).2
  have hFst : ∀ i, Measurable (Fst i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hSnd : ∀ i, Measurable (Snd i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let g : (∀ i, Fin (L i)) → ℂ := fun x ↦ f (fun i ↦ φ i ((c i).vertex (x i)))
  have h_lhs_eq :
      (fun x ↦ ‖hybridInterp f Fst Snd (Fin.last n) (Ψ x) -
          hybridInterp f Fst Snd 0 (Ψ x)‖ ^ 2) =
        fun x ↦ ‖g x - g (cyclicShiftVec L hL x)‖ ^ 2 := by
    funext x
    have h1 : hybridInterp f Fst Snd (Fin.last n) (Ψ x) = g x := by
      simp [Fst, Ψ, ψ, g]
    have h2 : hybridInterp f Fst Snd 0 (Ψ x) = g (cyclicShiftVec L hL x) := by
      simp only [hybridInterp_zero, Snd, Ψ, ψ, g, cyclicShiftVec_apply]
      exact congrArg f (funext fun i ↦ congrArg (φ i)
        (simpleCycle_nextVertex_eq_cyclicShift c hL i (x i)))
    rw [h1, h2]
  let T : Fin n → (∀ i, Fin (L i)) → (∀ i, Fin (L i)) :=
    fun j y (i : Fin n) ↦ if (i : ℕ) ≤ (j : ℕ) then y i else cyclicShift L hL i (y i)
  have h_rhs_eq : ∀ j : Fin n,
      (fun x ↦ ‖hybridInterp f Fst Snd j.succ (Ψ x) -
          hybridInterp f Fst Snd j.castSucc (Ψ x)‖ ^ 2) =
        fun x ↦
          ‖g (T j x) - g (Function.update (T j x) j (cyclicShift L hL j (T j x j)))‖ ^ 2 := by
    intro j
    funext x
    have h1 : hybridCoord Fst Snd j.succ (Ψ x) = fun i ↦ φ i ((c i).vertex (T j x i)) := by
      funext i
      rw [hybridCoord_apply, Fin.val_succ]
      dsimp only [T]
      by_cases hij : (i : ℕ) ≤ (j : ℕ)
      · have hilt : (i : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_le hij
        simp [hij, hilt, Fst, Ψ, ψ]
      · have hinot : ¬ (i : ℕ) < (j : ℕ) + 1 := by omega
        simp only [hij, ↓reduceIte, hinot, Snd, Ψ, ψ]
        exact congrArg (φ i) (simpleCycle_nextVertex_eq_cyclicShift c hL i (x i))
    have h2 : hybridCoord Fst Snd j.castSucc (Ψ x) =
        fun i ↦
          φ i ((c i).vertex (Function.update (T j x) j (cyclicShift L hL j (T j x j)) i)) := by
      funext i
      rw [hybridCoord_apply, Fin.val_castSucc]
      dsimp only [T]
      by_cases hij : i = j
      · subst hij
        simp only [le_refl, ↓reduceIte, Nat.lt_irrefl, Function.update_self, Snd, Ψ, ψ]
        exact congrArg (φ i) (simpleCycle_nextVertex_eq_cyclicShift c hL i (x i))
      · have hne_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        rw [Function.update_of_ne hij]
        by_cases hilt : (i : ℕ) < (j : ℕ)
        · have hle : (i : ℕ) ≤ (j : ℕ) := hilt.le
          simp [hilt, hle, Fst, Ψ, ψ]
        · have hnle : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
          simp only [hilt, ↓reduceIte, hnle, Snd, Ψ, ψ]
          exact congrArg (φ i) (simpleCycle_nextVertex_eq_cyclicShift c hL i (x i))
    simp only [hybridInterp_apply, g, h1, h2]
  have hT_mp : ∀ j : Fin n, MeasurePreserving (T j) U U := by
    intro j
    have hT_eq : T j = fun y (i : Fin n) ↦
        (if (i : ℕ) ≤ (j : ℕ) then (id : Fin (L i) → Fin (L i)) else cyclicShift L hL i) (y i) := by
      funext y i
      dsimp only [T]
      split_ifs <;> rfl
    rw [hT_eq]
    refine measurePreserving_pi _ _ fun i ↦ ?_
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · simpa [hij] using MeasurePreserving.id (uniformOn (Set.univ : Set (Fin (L i))))
    · simp only [hij, ↓reduceIte]
      exact bijective_measurePreserving_uniformOn (cyclicShift_bijective L hL i)
  have h_meas_lhs : Measurable fun z : ∀ i, α i × α i ↦
      ‖hybridInterp f Fst Snd (Fin.last n) z - hybridInterp f Fst Snd 0 z‖ ^ 2 :=
    ((measurable_hybridInterp hf_meas hFst hSnd _).sub
      (measurable_hybridInterp hf_meas hFst hSnd _)).norm.pow_const 2
  have h_meas_rhs : ∀ j : Fin n, Measurable fun z : ∀ i, α i × α i ↦
      ‖hybridInterp f Fst Snd j.succ z - hybridInterp f Fst Snd j.castSucc z‖ ^ 2 := fun j ↦
    ((measurable_hybridInterp hf_meas hFst hSnd _).sub
      (measurable_hybridInterp hf_meas hFst hSnd _)).norm.pow_const 2
  have h_lhs_int :
      ∫ z, ‖hybridInterp f Fst Snd (Fin.last n) z - hybridInterp f Fst Snd 0 z‖ ^ 2
          ∂(Measure.pi σ) =
        (∏ i : Fin n, (L i : ℝ))⁻¹ *
          ∑ x : ∀ i, Fin (L i), ‖g x - g (cyclicShiftVec L hL x)‖ ^ 2 := by
    rw [← hΨ_mp.map_eq, integral_map hΨ_mp.measurable.aemeasurable
      (hΨ_mp.map_eq ▸ h_meas_lhs.aestronglyMeasurable)]
    simp_rw [h_lhs_eq]
    exact integral_pi_uniformOn_fin L hL _
  have h_rhs_int : ∀ j : Fin n,
      ∫ z, ‖hybridInterp f Fst Snd j.succ z - hybridInterp f Fst Snd j.castSucc z‖ ^ 2
          ∂(Measure.pi σ) =
        (∏ i : Fin n, (L i : ℝ))⁻¹ *
          ∑ x : ∀ i, Fin (L i), ‖g x - g (Function.update x j (cyclicShift L hL j (x j)))‖ ^ 2 := by
    intro j
    let H : (∀ i, Fin (L i)) → ℝ :=
      fun y ↦ ‖g y - g (Function.update y j (cyclicShift L hL j (y j)))‖ ^ 2
    have hH_meas : Measurable H := measurable_of_countable H
    rw [← hΨ_mp.map_eq, integral_map hΨ_mp.measurable.aemeasurable
      (hΨ_mp.map_eq ▸ (h_meas_rhs j).aestronglyMeasurable)]
    simp_rw [h_rhs_eq j]
    rw [show (fun x ↦
        ‖g (T j x) - g (Function.update (T j x) j (cyclicShift L hL j (T j x j)))‖ ^ 2) =
        fun x ↦ H (T j x) from rfl]
    rw [← integral_map (hT_mp j).measurable.aemeasurable
      ((hT_mp j).map_eq ▸ hH_meas.aestronglyMeasurable), (hT_mp j).map_eq]
    exact integral_pi_uniformOn_fin L hL H
  change ∫ z, ‖hybridInterp f Fst Snd (Fin.last n) z - hybridInterp f Fst Snd 0 z‖ ^ 2
      ∂(Measure.pi σ) ≤
    rhoConst m * ∑ j : Fin n,
      ∫ z, ‖hybridInterp f Fst Snd j.succ z - hybridInterp f Fst Snd j.castSucc z‖ ^ 2
        ∂(Measure.pi σ)
  rw [h_lhs_int]
  simp_rw [h_rhs_int]
  exact cyclicShift_efronStein_uniform L hL g (rhoConst m)
    (sin_sum_sq_le_rhoConst_mul_sum_fin hcm)

private lemma isProbabilityMeasure_sum_ofReal_smul_local {γ : Type*} [MeasurableSpace γ]
    {R : ℕ} {w : Fin R → ℝ} {σ : Fin R → Measure γ}
    (hσ : ∀ r, IsProbabilityMeasure (σ r))
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1) :
    IsProbabilityMeasure (∑ r : Fin R, ENNReal.ofReal (w r) • σ r) := by
  refine ⟨?_⟩
  rw [_root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hw_nonneg r), hw_sum, ENNReal.ofReal_one]

private lemma exists_abs_le_of_finite {γ : Type*} [Finite γ] (H : γ → ℝ) :
    ∃ C : ℝ, ∀ z, |H z| ≤ C := by
  rcases isEmpty_or_nonempty γ with _ | _
  · exact ⟨0, fun z ↦ (IsEmpty.false z).elim⟩
  · obtain ⟨z₀, hz₀⟩ := Finite.exists_max (fun z ↦ |H z|)
    exact ⟨|H z₀|, hz₀⟩

/-- **Finite-support complex Efron--Stein inequality with arbitrary cycle-length decomposition**:
if each coordinate pair law `(X i, Y i)` decomposes on a finite support `S : Finset (α i)` as a
convex combination of simple cycle laws of length at most `m i`, then the complex Efron--Stein
inequality holds with constant `rhoConst m`. -/
theorem efronStein_finiteSupport_complex_of_cycleLen_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X Y : ∀ i, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {m : Fin n → ℕ}
    (hdecomp : ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ m i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val))
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      rhoConst m * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P := by
  choose S R w c hw_nonneg hw_sum hlen hmap_eq using hdecomp
  let ν : ∀ i, Measure (α i × α i) := fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))
  let val2 : ∀ i, ↥(S i) × ↥(S i) → α i × α i := fun _ ↦ Prod.map Subtype.val Subtype.val
  have hval2 : ∀ i, Measurable (val2 i) :=
    fun i ↦ (measurable_subtype_coe (p := (· ∈ S i))).prodMap
      (measurable_subtype_coe (p := (· ∈ S i)))
  let μS : ∀ i, Measure (↥(S i) × ↥(S i)) :=
    fun i ↦ ∑ r : Fin (R i), ENNReal.ofReal (w i r) • (c i r).measure
  let σ : ∀ i, Fin (R i) → Measure (α i × α i) :=
    fun i r ↦ (c i r).measure.map (val2 i)
  have hσS_prob : ∀ i r, IsProbabilityMeasure ((c i r).measure) := fun _ _ ↦ inferInstance
  have hμS_prob : ∀ i, IsProbabilityMeasure (μS i) := fun i ↦
    isProbabilityMeasure_sum_ofReal_smul_local (hσS_prob i) (hw_nonneg i) (hw_sum i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    dsimp [ν]
    rw [hmap_eq i]
    have : IsProbabilityMeasure (μS i) := hμS_prob i
    infer_instance
  let ι : (∀ i, ↥(S i) × ↥(S i)) → (∀ i, α i × α i) := fun z i ↦ val2 i (z i)
  have hι_mp : MeasurePreserving ι (Measure.pi μS) (Measure.pi ν) :=
    measurePreserving_pi μS ν fun i ↦ ⟨hval2 i, (hmap_eq i).symm⟩
  have hι_mp_r : ∀ r : (∀ i, Fin (R i)),
      MeasurePreserving ι (Measure.pi fun i ↦ (c i (r i)).measure)
        (Measure.pi fun i ↦ σ i (r i)) :=
    fun r ↦ measurePreserving_pi _ _ fun i ↦ (hval2 i).measurePreserving (c i (r i)).measure
  have h_expand : ∀ {G : (∀ i, α i × α i) → ℝ}, Measurable G →
      ∫ z, G z ∂(Measure.pi ν) =
        ∑ r : (∀ i, Fin (R i)), (∏ i, w i (r i)) *
          ∫ z, G z ∂(Measure.pi fun i ↦ σ i (r i)) := by
    intro G hG_meas
    rw [← hι_mp.map_eq, integral_map hι_mp.measurable.aemeasurable
      (hι_mp.map_eq ▸ hG_meas.aestronglyMeasurable)]
    have hexp := integral_pi_sum_smul (ν := μS) hσS_prob hw_nonneg hw_sum (fun _ ↦ rfl)
      (G := fun x ↦ G (ι x)) (hG_meas.comp hι_mp.measurable) (exists_abs_le_of_finite _)
    rw [hexp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    symm
    rw [← (hι_mp_r r).map_eq, integral_map (hι_mp_r r).measurable.aemeasurable
      ((hι_mp_r r).map_eq ▸ hG_meas.aestronglyMeasurable)]
  let Φ : Ω → ∀ i, α i × α i := fun ω i ↦ (X i ω, Y i ω)
  have hΦ_ae : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hY i)
  have hP_pi : P.map Φ = Measure.pi ν := iIndepFun.map_pair_eq_pi hX hY hind
  let Fst : ∀ i, (∀ j, α j × α j) → α i := fun i z ↦ (z i).1
  let Snd : ∀ i, (∀ j, α j × α j) → α i := fun i z ↦ (z i).2
  have hFst : ∀ i, Measurable (Fst i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hSnd : ∀ i, Measurable (Snd i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let G_lhs : (∀ i, α i × α i) → ℝ :=
    fun z ↦ ‖hybridInterp f Fst Snd (Fin.last n) z - hybridInterp f Fst Snd 0 z‖ ^ 2
  let G_rhs : Fin n → (∀ i, α i × α i) → ℝ :=
    fun j z ↦ ‖hybridInterp f Fst Snd j.succ z - hybridInterp f Fst Snd j.castSucc z‖ ^ 2
  have hG_lhs_meas : Measurable G_lhs :=
    ((measurable_hybridInterp hf_meas hFst hSnd _).sub
      (measurable_hybridInterp hf_meas hFst hSnd _)).norm.pow_const 2
  have hG_rhs_meas : ∀ j, Measurable (G_rhs j) := fun j ↦
    ((measurable_hybridInterp hf_meas hFst hSnd _).sub
      (measurable_hybridInterp hf_meas hFst hSnd _)).norm.pow_const 2
  have h_lhs_map :
      ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P =
        ∫ z, G_lhs z ∂(Measure.pi ν) := by
    have hcomp : ∀ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 =
        G_lhs (Φ ω) := fun ω ↦ by
      simp [G_lhs, hybridInterp_apply, Fst, Snd, Φ]
    simp_rw [hcomp]
    rw [← hP_pi, integral_map hΦ_ae (hP_pi ▸ hG_lhs_meas.aestronglyMeasurable)]
  have h_rhs_map : ∀ j : Fin n,
      ∫ ω, ‖hybridInterp f X Y j.succ ω - hybridInterp f X Y j.castSucc ω‖ ^ 2 ∂P =
        ∫ z, G_rhs j z ∂(Measure.pi ν) := by
    intro j
    have hcomp : ∀ ω,
        ‖hybridInterp f X Y j.succ ω - hybridInterp f X Y j.castSucc ω‖ ^ 2 =
          G_rhs j (Φ ω) := fun ω ↦ by
      simp [G_rhs, hybridInterp_apply, hybridCoord_def, Fst, Snd, Φ]
    simp_rw [hcomp]
    rw [← hP_pi, integral_map hΦ_ae (hP_pi ▸ (hG_rhs_meas j).aestronglyMeasurable)]
  rw [h_lhs_map]
  simp_rw [h_rhs_map]
  rw [h_expand hG_lhs_meas]
  have h_rhs_expand :
      rhoConst m * ∑ j : Fin n, ∫ z, G_rhs j z ∂(Measure.pi ν) =
        ∑ r : (∀ i, Fin (R i)), (∏ i, w i (r i)) *
          (rhoConst m * ∑ j : Fin n, ∫ z, G_rhs j z ∂(Measure.pi fun i ↦ σ i (r i))) := by
    have hsum_eq :
        ∑ j : Fin n, ∫ z, G_rhs j z ∂(Measure.pi ν) =
          ∑ r : (∀ i, Fin (R i)), (∏ i, w i (r i)) *
            ∑ j : Fin n, ∫ z, G_rhs j z ∂(Measure.pi fun i ↦ σ i (r i)) := by
      simp_rw [fun j ↦ h_expand (hG_rhs_meas j)]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [h_rhs_expand]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nonneg i (r i))
  exact single_cycle_efronStein_complex (fun i (x : ↥(S i)) ↦ x.1) (fun _ ↦ measurable_subtype_coe)
    (fun i ↦ c i (r i)) (fun i ↦ hlen i (r i)) hf_meas

/-- **Upper-bound form of `efronStein_finiteSupport_complex_of_cycleLen_le`**:
replaces $\rho(m)$ by $\max_i m_i / 2$. -/
theorem efronStein_finiteSupport_complex_of_cycleLen_le_sup_div_two {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X Y : ∀ i, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {m : Fin n → ℕ}
    (hdecomp : ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ m i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val))
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      ((↑(Finset.univ.sup m) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P := by
  have hmain := efronStein_finiteSupport_complex_of_cycleLen_le hX hY hind hdecomp hf_meas
  have hsum_nonneg : 0 ≤ ∑ i : Fin n,
      ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact hmain.trans (mul_le_mul_of_nonneg_right (rhoConst_le_sup_div_two m) hsum_nonneg)

private lemma complex_ofReal_hybridInterp_sq {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (f : (∀ i, α i) → ℝ) (X Y : ∀ i, Ω → α i) (s t : Fin (n + 1)) (ω : Ω) :
    ‖hybridInterp (fun x ↦ (f x : ℂ)) X Y s ω - hybridInterp (fun x ↦ (f x : ℂ)) X Y t ω‖ ^ 2 =
      (hybridInterp f X Y s ω - hybridInterp f X Y t ω) ^ 2 := by
  simp only [hybridInterp_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Real-valued Efron--Stein inequality with arbitrary cycle-length decomposition**. -/
theorem efronStein_finiteSupport_of_cycleLen_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X Y : ∀ i, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {m : Fin n → ℕ}
    (hdecomp : ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ m i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val))
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      rhoConst m * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  let fC : (∀ i, α i) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_meas : Measurable fC := Complex.continuous_ofReal.measurable.comp hf_meas
  have hC_complex := efronStein_finiteSupport_complex_of_cycleLen_le hX hY hind hdecomp hfC_meas
  simpa only [fC, complex_ofReal_hybridInterp_sq] using hC_complex

/-- **Upper-bound form of `efronStein_finiteSupport_of_cycleLen_le`**:
replaces $\rho(m)$ by $\max_i m_i / 2$. -/
theorem efronStein_finiteSupport_of_cycleLen_le_sup_div_two {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {X Y : ∀ i, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {m : Fin n → ℕ}
    (hdecomp : ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ m i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val))
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ((↑(Finset.univ.sup m) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  let fC : (∀ i, α i) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_meas : Measurable fC := Complex.continuous_ofReal.measurable.comp hf_meas
  have hC_complex :=
    efronStein_finiteSupport_complex_of_cycleLen_le_sup_div_two hX hY hind hdecomp hfC_meas
  simpa only [fC, complex_ofReal_hybridInterp_sq] using hC_complex

private lemma exists_cycle_decomp_of_finset_support {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P) {k : Fin n → ℕ}
    (hsupp : ∀ i, ∃ S : Finset (α i), S.card ≤ k i ∧ ∀ᵐ ω ∂P, X i ω ∈ S) :
    ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ k i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val) := by
  intro i
  obtain ⟨S, hSk, hS⟩ := hsupp i
  obtain ⟨μS, hμS_prob, hμS_marg, hμS_push, _, _⟩ :=
    exists_finset_measure_bridge (hX i) (hY i) (hident i) hS
  obtain ⟨R, w, c, hw_pos, hw_sum, hμS_eq, _⟩ :=
    exists_convex_cycle_measure_decomp_of_map_fst_eq_map_snd μS hμS_marg
  refine ⟨S, R, w, c, fun r ↦ (hw_pos r).le, hw_sum, fun r ↦ ?_, ?_⟩
  · have hlen_card : (c r).len ≤ Fintype.card (↥S) := (c r).len_le_card
    rw [Fintype.card_coe] at hlen_card
    exact hlen_card.trans hSk
  · rw [hμS_push, hμS_eq]

/-- **Complex-valued finite-support Efron--Stein inequality**: for mutually independent,
identically distributed pairs `(X i, Y i)` where `X i` takes at most `k i` values almost surely,
and any measurable complex-valued function `f`,
`E‖Z_n - Z_0‖² ≤ ρ(k) ∑_i E‖Z_i - Z_{i-1}‖²`. -/
theorem efronStein_finiteSupport_complex {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {k : Fin n → ℕ}
    (hsupp : ∀ i, ∃ S : Finset (α i), S.card ≤ k i ∧ ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      rhoConst k * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P :=
  efronStein_finiteSupport_complex_of_cycleLen_le hX hY hind
    (exists_cycle_decomp_of_finset_support hX hY hident hsupp) hf_meas

/-- **Upper-bound form of `efronStein_finiteSupport_complex`**:
replaces $\rho(k)$ by $\max_i k_i / 2$. -/
theorem efronStein_finiteSupport_complex_le_sup_div_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {k : Fin n → ℕ}
    (hsupp : ∀ i, ∃ S : Finset (α i), S.card ≤ k i ∧ ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      ((↑(Finset.univ.sup k) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P :=
  efronStein_finiteSupport_complex_of_cycleLen_le_sup_div_two hX hY hind
    (exists_cycle_decomp_of_finset_support hX hY hident hsupp) hf_meas

/-- **Finite-support Efron--Stein inequality**: for mutually independent, identically distributed
pairs `(X i, Y i)` where `X i` takes at most `k i` values almost surely, and any measurable
real-valued function `f`,
`E[(Z_n - Z_0)²] ≤ ρ(k) ∑_i E[(Z_i - Z_{i-1})²]`. -/
theorem efronStein_finiteSupport {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {k : Fin n → ℕ}
    (hsupp : ∀ i, ∃ S : Finset (α i), S.card ≤ k i ∧ ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      rhoConst k * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P :=
  efronStein_finiteSupport_of_cycleLen_le hX hY hind
    (exists_cycle_decomp_of_finset_support hX hY hident hsupp) hf_meas

/-- **Upper-bound form of `efronStein_finiteSupport`**:
replaces $\rho(k)$ by $\max_i k_i / 2$. -/
theorem efronStein_finiteSupport_le_sup_div_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) {k : Fin n → ℕ}
    (hsupp : ∀ i, ∃ S : Finset (α i), S.card ≤ k i ∧ ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ((↑(Finset.univ.sup k) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P :=
  efronStein_finiteSupport_of_cycleLen_le_sup_div_two hX hY hind
    (exists_cycle_decomp_of_finset_support hX hY hident hsupp) hf_meas

end FiniteSupportEfronStein

end Papers.arxiv_2605_05388
