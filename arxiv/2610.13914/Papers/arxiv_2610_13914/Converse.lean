module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_13914.Model
public import Papers.arxiv_2610_13914.Polytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Converse for Two-User Two-File Demand-Private Coded Caching

Formalizes Section IV-B (`converse.tex`)
of Eswar and Ravi, establishing user-swapping symmetry for $(2, 2)$ demand-private schemes,
Lemma 1 on conditional distributional invariance given user demands,
one-shot entropy lower bounds corresponding to `(DP1)`–`(DP8)` with explicit shared-randomness
terms, and the asymptotic converse showing that every tuple in `IsAchievablePrivateTuple`
satisfies `SatisfiesDPBounds` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13914.DemandPrivateScheme.swapUsers`: user-index involution exchanging
  User 0 and User 1 on a $(2, 2)$ demand-private coded caching scheme.
- `Papers.arxiv_2610_13914.cond_law_priv_user1`,
  `Papers.arxiv_2610_13914.cond_law_priv_user1_swap`,
  `Papers.arxiv_2610_13914.cond_law_priv_user0`,
  `Papers.arxiv_2610_13914.cond_law_priv_user0_swap`: conditional distributional invariance
  of $(X_{\overline{D}}, Z_k, W_j)$ under demand privacy (`converse.tex`, Lemma 1).
- `Papers.arxiv_2610_13914.oneShot_dp1` through `Papers.arxiv_2610_13914.oneShot_dp8`,
  `Papers.arxiv_2610_13914.oneShot_satisfiesDPBounds`: one-shot rate-memory lower bounds
  incorporating the shared-randomness entropy terms $\log_2 |\mathcal{S}_k|$.
- `Papers.arxiv_2610_13914.isAchievablePrivateTuple_imp_satisfiesDPBounds`: asymptotic
  converse proving that any achievable tuple `(F₀, F₁, M₀, M₁, R)` satisfies `(DP1)`–`(DP8)`.

## Source correspondence

In `converse.tex`:
- Lemma 1 (`converse.tex`, eqs. `(55)`–`(56)`): `cond_law_priv_user1`,
  `cond_law_priv_user1_swap`, `cond_law_priv_user0`, `cond_law_priv_user0_swap`.
- Subsection IV-B1 (`(DP1)` and `(DP2)`, eqs. `(57)`–`(65)`): `oneShot_dp1`, `oneShot_dp2`.
- Subsection IV-B2 (`(DP3)` and `(DP4)`, eqs. `(66)`–`(79)`): `oneShot_dp4`, `oneShot_dp3`.
- Subsection IV-B3 (`(DP5)` and `(DP6)`, eqs. `(80)`–`(89)`): `oneShot_dp5`, `oneShot_dp6`.
- Non-private cut-set bounds `(DP7)` and `(DP8)`: `oneShot_dp7`, `oneShot_dp8`.
- Asymptotic converse (`results.tex`, Theorem 2):
  `isAchievablePrivateTuple_imp_satisfiesDPBounds`.

## Formalization Notes

In `model.tex` eqs. (6)–(7), $Z_k = (C_k(S_k, \overline{W}), S_k)$ places no cardinality bound on
$\mathcal{S}_k$, whereas `converse.tex` eqs. (59), (79), and (87) bound
$H(Z_k \mid \dots) \le M_k$ without a $\log_2 |\mathcal{S}_k|$ term. In the one-shot setting, $Z_k$
takes values in $[2^{M_k}] \times \mathcal{S}_k$, so `oneShot_dp1`–`oneShot_dp8` include the sharp
$\log_2 |\mathcal{S}_k|$ terms; under `IsAchievablePrivateTuple` (which requires sublinear
shared-randomness rate $\frac{1}{n_m}\log_2 |\mathcal{S}_k^{(m)}| \to 0$), these terms vanish
in the blocklength limit and `SatisfiesDPBounds` holds unconditionally.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_13914

section BitEntropyHelpers

variable {Ω X Y Z W : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

omit [MeasurableSingletonClass X] in
private lemma shannonEntropyBitsRV_eq_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {U₁ : Ω₁ → X} {U₂ : Ω₂ → X} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (h : P₁.map U₁ = P₂.map U₂) :
    shannonEntropyBitsRV U₁ P₁ = shannonEntropyBitsRV U₂ P₂ := by
  simp only [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, h]

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
private lemma condEntropyBitsRV_eq_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {U₁ : Ω₁ → X} {V₁ : Ω₁ → Y} {U₂ : Ω₂ → X} {V₂ : Ω₂ → Y}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (h : P₁.map (fun ω => (U₁ ω, V₁ ω)) = P₂.map (fun ω => (U₂ ω, V₂ ω))) :
    condEntropyBitsRV U₁ V₁ P₁ = condEntropyBitsRV U₂ V₂ P₂ := by
  simp only [condEntropyBitsRV_def, condEntropyRVReal_def, h]

private lemma shannonEntropyBitsRV_comp_le {U : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) {f : X → Y} (hf : Measurable f) :
    shannonEntropyBitsRV (f ∘ U) P ≤ shannonEntropyBitsRV U P :=
  div_le_div_of_nonneg_right (shannonEntropyRVReal_comp_le hU hf) log_two_pos.le

private lemma shannonEntropyBitsRV_prod_le_add {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyBitsRV (fun ω => (U ω, V ω)) P ≤
      shannonEntropyBitsRV U P + shannonEntropyBitsRV V P := by
  rw [shannonEntropyBitsRV_prod_eq_left hU hV]
  linarith [condEntropyBitsRV_le_shannonEntropyBitsRV hV hU]

private lemma condEntropyBitsRV_prod_le_add {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyBitsRV (fun ω => (U ω, V ω)) W P ≤
      condEntropyBitsRV U W P + condEntropyBitsRV V W P := by
  rw [condEntropyBitsRV_prod_left hU hV hW]
  linarith [condEntropyBitsRV_prod_right_le hU hV hW]

private lemma shannonEntropyBitsRV_submodular {A : Ω → X} {B : Ω → Y} {C : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    shannonEntropyBitsRV (fun ω => (A ω, (B ω, C ω))) P + shannonEntropyBitsRV C P ≤
      shannonEntropyBitsRV (fun ω => (A ω, C ω)) P +
        shannonEntropyBitsRV (fun ω => (B ω, C ω)) P := by
  have hsub := condEntropyBitsRV_submodular hA hB hC (aemeasurable_const (b := ()))
  simpa only [condEntropyBitsRV_def, shannonEntropyBitsRV_def,
    condEntropyRVReal_const_right () (hA.prodMk (hB.prodMk hC)),
    condEntropyRVReal_const_right () hC,
    condEntropyRVReal_const_right () (hA.prodMk hC),
    condEntropyRVReal_const_right () (hB.prodMk hC)] using hsub

private lemma condEntropyBitsRV_eq_zero_of_ae_comp {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Y → X} (hg : Measurable g) (hV : AEMeasurable V P)
    (hae : U =ᵐ[P] g ∘ V) :
    condEntropyBitsRV U V P = 0 := by
  have hmap : P.map (fun ω => (U ω, V ω)) = P.map (fun ω => ((g ∘ V) ω, V ω)) :=
    Measure.map_congr (hae.mono fun ω h => by simp [h])
  rw [condEntropyBitsRV_eq_of_map_eq hmap, condEntropyBitsRV_comp_self hg hV]

private lemma shannonEntropyBitsRV_prod_eq_of_ae_comp {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Y → X} (hg : Measurable g) (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hae : U =ᵐ[P] g ∘ V) :
    shannonEntropyBitsRV (fun ω => (U ω, V ω)) P = shannonEntropyBitsRV V P :=
  condEntropyBitsRV_eq_zero_add hU hV (condEntropyBitsRV_eq_zero_of_ae_comp hg hV hae)

private lemma condEntropyBitsRV_prod_eq_of_ae_comp {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → X} (hg : Measurable g)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hae : U =ᵐ[P] g ∘ V) :
    condEntropyBitsRV (fun ω => (U ω, V ω)) W P = condEntropyBitsRV V W P := by
  refine condEntropyBitsRV_eq_zero_cond_add hU hV hW ?_
  exact condEntropyBitsRV_eq_zero_of_ae_comp (hg.comp measurable_fst) (hV.prodMk hW)
    (hae.mono fun ω h => h)

end BitEntropyHelpers

section UserSwapSymmetry

private lemma jointMeasure_singleton {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (ω : SampleSpace F S) :
    jointMeasure F pS pD {ω} =
      fileMeasure F {ω.1} *
        ((∏ k : Fin K, (pS k).toMeasure {ω.2.1 k}) *
          (∏ k : Fin K, (pD k).toMeasure {ω.2.2 k})) := by
  rcases ω with ⟨w, s, d⟩
  rw [jointMeasure_def, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  have hs : ({s} : Set (RandSpace S)) = Set.pi Set.univ (fun k => {s k}) := by
    ext x; simp [funext_iff]
  have hd : ({d} : Set (DemandSpace N K)) = Set.pi Set.univ (fun k => {d k}) := by
    ext x; simp [funext_iff]
  rw [randMeasure_def, demandMeasure_def, hs, hd, Measure.pi_pi, Measure.pi_pi]

private lemma swap_prod_fin_two {α : Type*} [CommMonoid α] (f : Fin 2 → α) :
    ∏ k : Fin 2, f (otherUser k) = ∏ j : Fin 2, f j := by
  have ho0 : otherUser 0 = 1 := rfl
  have ho1 : otherUser 1 = 0 := rfl
  rw [Fin.prod_univ_two, Fin.prod_univ_two, ho0, ho1, mul_comm]

private lemma swap_maxRate_aux {F : Fin 2 → ℕ} {M : Fin 2 → ℕ} {pD : Fin 2 → PMF (Fin 2)}
    (sch : DemandPrivateScheme 2 2 M F pD) :
    Finset.univ.sup (fun d : DemandSpace 2 2 => sch.rate (d ∘ otherUser)) =
      Finset.univ.sup sch.rate := by
  refine le_antisymm
    (Finset.sup_le fun d _ => Finset.le_sup (f := sch.rate) (Finset.mem_univ (d ∘ otherUser)))
    (Finset.sup_le fun d _ => ?_)
  have hd : d = (d ∘ otherUser) ∘ otherUser := by funext k; simp
  rw [hd]
  exact Finset.le_sup (f := fun d' : DemandSpace 2 2 => sch.rate (d' ∘ otherUser))
    (Finset.mem_univ (d ∘ otherUser))

/-- User-swapping symmetry exchanging User 0 and User 1 on a $(2, 2)$ demand-private coded
caching scheme. -/
@[expose] def DemandPrivateScheme.swapUsers {M₀ M₁ : ℕ} {F : Fin 2 → ℕ} {pD : Fin 2 → PMF (Fin 2)}
    (sch : DemandPrivateScheme 2 2 ![M₀, M₁] F pD) :
    DemandPrivateScheme 2 2 ![M₁, M₀] F (fun k => pD (otherUser k)) where
  randCard k := sch.randCard (otherUser k)
  randCard_pos k := sch.randCard_pos (otherUser k)
  randPMF k := sch.randPMF (otherUser k)
  rate d := sch.rate (d ∘ otherUser)
  cacheEnc k s_k w :=
    Fin.cast (by fin_cases k <;> rfl) (sch.cacheEnc (otherUser k) s_k w)
  deliveryEnc d w s :=
    sch.deliveryEnc (d ∘ otherUser) w
      (fun j => Fin.cast (congrArg sch.randCard (otherUser_otherUser j)) (s (otherUser j)))
  dec k d_k s_k x c_k :=
    sch.dec (otherUser k) d_k s_k
      (Fin.cast (congrArg (2 ^ ·) (le_antisymm
        (Finset.sup_le fun d _ => Finset.le_sup (f := sch.rate) (Finset.mem_univ (d ∘ otherUser)))
        (Finset.sup_le fun d _ => by
          have hd : d = (d ∘ otherUser) ∘ otherUser :=
            funext fun r => congrArg d (otherUser_otherUser r).symm
          rw [hd]
          exact Finset.le_sup (f := fun d' : DemandSpace 2 2 => sch.rate (d' ∘ otherUser))
            (Finset.mem_univ (d ∘ otherUser))))) x)
      (Fin.cast (by fin_cases k <;> rfl) c_k)
  dec_eq k w s d := by
    fin_cases k
    · ext
      exact congrArg Fin.val (sch.dec_eq 1 w
        (fun j => Fin.cast (congrArg sch.randCard (otherUser_otherUser j)) (s (otherUser j)))
        (d ∘ otherUser))
    · ext
      exact congrArg Fin.val (sch.dec_eq 0 w
        (fun j => Fin.cast (congrArg sch.randCard (otherUser_otherUser j)) (s (otherUser j)))
        (d ∘ otherUser))
  private_cond k := by
    let S' : Fin 2 → ℕ := fun j => sch.randCard (otherUser j)
    let pS' : ∀ j : Fin 2, PMF (Fin (S' j)) := fun j => sch.randPMF (otherUser j)
    let pD' : Fin 2 → PMF (Fin 2) := fun j => pD (otherUser j)
    let P' := jointMeasure F pS' pD'
    let P := jointMeasure F sch.randPMF pD
    let toΦ : SampleSpace F S' → SampleSpace F sch.randCard :=
      fun ω => (ω.1, fun j => Fin.cast (congrArg sch.randCard (otherUser_otherUser j))
        (ω.2.1 (otherUser j)), ω.2.2 ∘ otherUser)
    let invΦ : SampleSpace F sch.randCard → SampleSpace F S' :=
      fun ω => (ω.1, fun j => ω.2.1 (otherUser j), ω.2.2 ∘ otherUser)
    let Φ : SampleSpace F S' ≃ᵐ SampleSpace F sch.randCard :=
      { toFun := toΦ
        invFun := invΦ
        left_inv := fun ⟨w, s, d⟩ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · funext j; fin_cases j <;> rfl
          · funext j; simp [toΦ, invΦ]
        right_inv := fun ⟨w, s, d⟩ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · funext j; fin_cases j <;> rfl
          · funext j; simp [toΦ, invΦ]
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hP_map : P'.map Φ = P := by
      refine Measure.ext_iff_singleton.mpr fun ω => ?_
      rw [Measure.map_apply Φ.measurable (measurableSet_singleton ω)]
      have hpre : Φ ⁻¹' {ω} = {invΦ ω} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h => by rw [← h]; exact (Φ.left_inv x).symm,
          fun h => by rw [h]; exact Φ.right_inv ω⟩
      rw [hpre, jointMeasure_singleton, jointMeasure_singleton]
      dsimp only [invΦ, pS', pD', Function.comp_apply]
      rw [swap_prod_fin_two (fun j => (sch.randPMF j).toMeasure {ω.2.1 j}),
        swap_prod_fin_two (fun j => (pD j).toMeasure {ω.2.2 j})]
    let U₀ := otherDemandsRV (F := F) (S := sch.randCard) (otherUser k)
    let V₀ : SampleSpace F sch.randCard →
        (Fin (2 ^ (![M₀, M₁] (otherUser k))) × Fin (sch.randCard (otherUser k))) ×
          Fin 2 × Fin (2 ^ Finset.univ.sup sch.rate) :=
      fun ω => ((sch.cacheEnc (otherUser k) (ω.2.1 (otherUser k)) ω.1, ω.2.1 (otherUser k)),
        ω.2.2 (otherUser k),
        Fin.castLE (Nat.pow_le_pow_right (by decide) (Finset.le_sup (Finset.mem_univ ω.2.2)))
          (sch.deliveryEnc ω.2.2 ω.1 ω.2.1))
    have hind₀ : U₀ ⟂ᵢ[P] V₀ :=
      (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).1 (sch.private_cond (otherUser k))
    have hind_comp : (U₀ ∘ Φ) ⟂ᵢ[P'] (V₀ ∘ Φ) := by
      rw [← hP_map, indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable] at hind₀
      rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
      have h1 : P'.map (fun ω => ((U₀ ∘ Φ) ω, (V₀ ∘ Φ) ω)) =
          (P'.map Φ).map (fun ω => (U₀ ω, V₀ ω)) := by
        rw [Measure.map_map Measurable.of_discrete Φ.measurable]; rfl
      have h2 : P'.map (U₀ ∘ Φ) = (P'.map Φ).map U₀ := by
        rw [Measure.map_map Measurable.of_discrete Φ.measurable]
      have h3 : P'.map (V₀ ∘ Φ) = (P'.map Φ).map V₀ := by
        rw [Measure.map_map Measurable.of_discrete Φ.measurable]
      rw [h1, h2, h3, hind₀]
    let e_dom : {j : Fin 2 // j ≠ k} → {j : Fin 2 // j ≠ otherUser k} :=
      fun j => ⟨otherUser j.1, fun h => j.2 (otherUser.injective h)⟩
    let ψ₁ : ({j : Fin 2 // j ≠ otherUser k} → Fin 2) → ({j : Fin 2 // j ≠ k} → Fin 2) :=
      fun f j => f (e_dom j)
    let ψ₂ : (Fin (2 ^ (![M₀, M₁] (otherUser k))) × Fin (sch.randCard (otherUser k))) ×
        Fin 2 × Fin (2 ^ Finset.univ.sup sch.rate) →
        (Fin (2 ^ (![M₁, M₀] k)) × Fin (S' k)) × Fin 2 ×
          Fin (2 ^ Finset.univ.sup (fun d : DemandSpace 2 2 => sch.rate (d ∘ otherUser))) :=
      fun t => ((Fin.cast (by fin_cases k <;> rfl) t.1.1, t.1.2),
        t.2.1, Fin.cast (congrArg (2 ^ ·) (swap_maxRate_aux sch).symm) t.2.2)
    have hU_eq : (otherDemandsRV (F := F) (S := S') k) = ψ₁ ∘ (U₀ ∘ Φ) := by
      funext ω j
      dsimp only [Function.comp_apply, ψ₁, U₀, Φ, MeasurableEquiv.coe_mk, toΦ, e_dom]
      rw [otherDemandsRV_apply, otherDemandsRV_apply, deleteIdx_apply, deleteIdx_apply]
      exact congrArg ω.2.2 (otherUser_otherUser j.1).symm
    have hV_eq : (fun ω : SampleSpace F S' =>
        ((Fin.cast (by fin_cases k <;> rfl)
            (sch.cacheEnc (otherUser k) (ω.2.1 k) ω.1),
          ω.2.1 k), ω.2.2 k,
          Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := fun d : DemandSpace 2 2 => sch.rate (d ∘ otherUser))
              (Finset.mem_univ ω.2.2)))
            (sch.deliveryEnc (ω.2.2 ∘ otherUser) ω.1
              (fun j => Fin.cast (congrArg sch.randCard (otherUser_otherUser j))
                (ω.2.1 (otherUser j)))))) = ψ₂ ∘ (V₀ ∘ Φ) := by
      funext ω
      dsimp only [Function.comp_apply, ψ₂, V₀, Φ, MeasurableEquiv.coe_mk, toΦ]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only [Fin.val_cast]; fin_cases k <;> rfl
      · apply Fin.ext; dsimp only [Fin.val_cast]; fin_cases k <;> rfl
      · simp
      · ext; rfl
    rw [(mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable), hU_eq, hV_eq]
    exact hind_comp.comp Measurable.of_discrete Measurable.of_discrete

/-- Swapping users preserves the worst-case broadcast rate `maxRate`. -/
@[simp] theorem DemandPrivateScheme.swapUsers_maxRate {M₀ M₁ : ℕ} {F : Fin 2 → ℕ}
    {pD : Fin 2 → PMF (Fin 2)} (sch : DemandPrivateScheme 2 2 ![M₀, M₁] F pD) :
    sch.swapUsers.maxRate = sch.maxRate :=
  swap_maxRate_aux sch

/-- Swapping users exchanges the shared-randomness cardinalities `randCard`. -/
@[simp] theorem DemandPrivateScheme.swapUsers_randCard {M₀ M₁ : ℕ} {F : Fin 2 → ℕ}
    {pD : Fin 2 → PMF (Fin 2)} (sch : DemandPrivateScheme 2 2 ![M₀, M₁] F pD) (k : Fin 2) :
    sch.swapUsers.randCard k = sch.randCard (otherUser k) := rfl

end UserSwapSymmetry

section ConverseLemma

private lemma demandAtRV_preimage_ne_zero {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (k j : Fin 2) :
    jointMeasure F sch.randPMF (uniformDemandPMF 2 2) (demandAtRV k ⁻¹' {j}) ≠ 0 := by
  have hunif : uniformDemandPMF 2 2 k = PMF.uniformFintype (Fin 2) := rfl
  rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
    jointMeasure_map_demandAtRV, hunif,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private def mkDemand (k : Fin 2) (d_k d_other : Fin 2) : DemandSpace 2 2 :=
  fun r => if r = k then d_k else d_other

private lemma mkDemand_one (i j : Fin 2) : mkDemand 1 j i = ![i, j] := by
  funext r; fin_cases r <;> rfl

private lemma mkDemand_zero (i j : Fin 2) : mkDemand 0 j i = ![j, i] := by
  funext r; fin_cases r <;> rfl

private lemma cond_law_priv_user {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (k i j : Fin 2) :
    let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
    (P[|demandRV ← mkDemand k j i]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, fileAtRV j ω)) =
      (P[|demandAtRV k ← j]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, fileAtRV j ω)) := by
  intro P
  have hind_priv : otherDemandsRV k ⟂ᵢ[P]
      (fun ω => (sch.cacheContentRV k ω, demandAtRV k ω, sch.txRV ω)) :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 (sch.mutualInfoBitsRV_private k)
  let φ₁ : ({r : Fin 2 // r ≠ k} → Fin 2) → Fin 2 := fun f => f ⟨otherUser k, otherUser_ne k⟩
  let ψ₁ : (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin 2 × Fin (2 ^ sch.maxRate) →
      Fin (2 ^ sch.maxRate) × (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin 2 :=
    fun t => (t.2.2, t.1, t.2.1)
  have hind : demandAtRV (otherUser k) ⟂ᵢ[P]
      (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, demandAtRV k ω)) :=
    hind_priv.comp (φ := φ₁) (ψ := ψ₁) Measurable.of_discrete Measurable.of_discrete
  have hind_d : demandAtRV (otherUser k) ⟂ᵢ[P] demandAtRV k :=
    hind.comp (φ := id)
      (ψ := fun t : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin 2 =>
        t.2.2)
      measurable_id Measurable.of_discrete
  have hP_dother : P (demandAtRV (otherUser k) ⁻¹' {i}) ≠ 0 :=
    demandAtRV_preimage_ne_zero sch (otherUser k) i
  have hcond_other :=
    cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete hind hP_dother
  have hpre : (demandRV (F := F) (S := sch.randCard)) ⁻¹' {mkDemand k j i} =
      demandAtRV (otherUser k) ⁻¹' {i} ∩ demandAtRV k ⁻¹' {j} := by
    have ho0 : otherUser ⟨0, by decide⟩ = 1 := rfl
    have ho1 : otherUser ⟨1, by decide⟩ = 0 := rfl
    fin_cases k
    · ext ω
      dsimp only
      rw [ho0]
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, demandRV_apply,
        demandAtRV_apply, mkDemand, funext_iff, Fin.forall_fin_two]
      tauto
    · ext ω
      dsimp only
      rw [ho1]
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, demandRV_apply,
        demandAtRV_apply, mkDemand, funext_iff, Fin.forall_fin_two]
      tauto
  have hpair_eq :
      (P[|demandRV ← mkDemand k j i]).map (fun ω => (sch.txRV ω, sch.cacheContentRV k ω)) =
        (P[|demandAtRV k ← j]).map (fun ω => (sch.txRV ω, sch.cacheContentRV k ω)) := by
    refine Measure.ext_iff_singleton.mpr fun ⟨x, z⟩ => ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, z)),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, z)),
      cond_apply (Measurable.of_discrete (measurableSet_singleton (mkDemand k j i))),
      cond_apply (Measurable.of_discrete (measurableSet_singleton j))]
    let E : Set (SampleSpace F sch.randCard) :=
      (fun ω => (sch.txRV ω, sch.cacheContentRV k ω)) ⁻¹' {(x, z)}
    have hcond_E : (P[|demandAtRV (otherUser k) ← i]) (demandAtRV k ⁻¹' {j} ∩ E) =
        P (demandAtRV k ⁻¹' {j} ∩ E) := by
      have hset : demandAtRV k ⁻¹' {j} ∩ E =
          (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, demandAtRV k ω)) ⁻¹' {(x, z, j)} := by
        ext ω; simp [E]; tauto
      rw [hset, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hcond_other,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    change (P (demandRV ⁻¹' {mkDemand k j i}))⁻¹ * P (demandRV ⁻¹' {mkDemand k j i} ∩ E) =
      (P (demandAtRV k ⁻¹' {j}))⁻¹ * P (demandAtRV k ⁻¹' {j} ∩ E)
    rw [hpre, hind_d.measure_inter_preimage_eq_mul {i} {j} (measurableSet_singleton i)
        (measurableSet_singleton j),
      inter_assoc,
      ENNReal.mul_inv (Or.inl hP_dother) (Or.inr (demandAtRV_preimage_ne_zero sch k j)),
      mul_comm (P (demandAtRV (otherUser k) ⁻¹' {i}))⁻¹, mul_assoc,
      ← cond_apply (Measurable.of_discrete (measurableSet_singleton i)), hcond_E]
  let g : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M k) × Fin (sch.randCard k)) →
      Fin (2 ^ sch.maxRate) × (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin (2 ^ F j) :=
    fun t => (t.1, t.2, sch.dec k j t.2.2 t.1 t.2.1)
  have hdec_point : ∀ ω : SampleSpace F sch.randCard, demandAtRV k ω = j →
      (sch.txRV ω, sch.cacheContentRV k ω, fileAtRV j ω) =
        g (sch.txRV ω, sch.cacheContentRV k ω) := by
    intro ω hdk
    dsimp only [g]
    subst j
    exact Prod.ext rfl (Prod.ext rfl (sch.dec_eq k ω.1 ω.2.1 ω.2.2).symm)
  have hnull₁ : (P[|demandRV ← mkDemand k j i]) {ω | demandAtRV k ω ≠ j} = 0 := by
    rw [cond_apply (Measurable.of_discrete (measurableSet_singleton (mkDemand k j i)))]
    have hemp : (demandRV (F := F) (S := sch.randCard)) ⁻¹' {mkDemand k j i} ∩
        {ω | demandAtRV k ω ≠ j} = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and, not_not]
      intro h
      rw [demandAtRV_apply, ← demandRV_apply, h]
      fin_cases k <;> rfl
    rw [hemp, measure_empty, mul_zero]
  have hnull₂ : (P[|demandAtRV k ← j]) {ω | demandAtRV k ω ≠ j} = 0 := by
    rw [cond_apply (Measurable.of_discrete (measurableSet_singleton j))]
    have hemp : (demandAtRV (F := F) (S := sch.randCard) k) ⁻¹' {j} ∩
        {ω | demandAtRV k ω ≠ j} = ∅ := by
      ext ω; simp
    rw [hemp, measure_empty, mul_zero]
  have hae₁ : (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, fileAtRV j ω)) =ᵐ[
      P[|demandRV ← mkDemand k j i]] g ∘ (fun ω => (sch.txRV ω, sch.cacheContentRV k ω)) :=
    ae_iff.mpr (measure_mono_null (t := {ω | demandAtRV k ω ≠ j})
      (fun ω hne hdk => hne (hdec_point ω hdk)) hnull₁)
  have hae₂ : (fun ω => (sch.txRV ω, sch.cacheContentRV k ω, fileAtRV j ω)) =ᵐ[
      P[|demandAtRV k ← j]] g ∘ (fun ω => (sch.txRV ω, sch.cacheContentRV k ω)) :=
    ae_iff.mpr (measure_mono_null (t := {ω | demandAtRV k ω ≠ j})
      (fun ω hne hdk => hne (hdec_point ω hdk)) hnull₂)
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpair_eq]

/-- Conditional distributional invariance for User 1: given `D₁ = j`, the joint law of
`(X_{\overline{D}}, Z₁, W_j)` is invariant under conditioning on `D₀ = i`. -/
theorem cond_law_priv_user1 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (i j : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![i, j]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV j ω)) =
      ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandAtRV 1 ← j]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV j ω)) := by
  simpa only [mkDemand_one] using cond_law_priv_user sch 1 i j

/-- Conditional distributional invariance for User 1 across `D₀ = i` vs `D₀ = otherUser i`. -/
theorem cond_law_priv_user1_swap {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (i j : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![i, j]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV j ω)) =
      ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![otherUser i, j]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV j ω)) :=
  (cond_law_priv_user1 sch i j).trans (cond_law_priv_user1 sch (otherUser i) j).symm

/-- Conditional distributional invariance for User 0: given `D₀ = j`, the joint law of
`(X_{\overline{D}}, Z₀, W_j)` is invariant under conditioning on `D₁ = i`. -/
theorem cond_law_priv_user0 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (i j : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![j, i]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 0 ω, fileAtRV j ω)) =
      ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandAtRV 0 ← j]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 0 ω, fileAtRV j ω)) := by
  simpa only [mkDemand_zero] using cond_law_priv_user sch 0 i j

/-- Conditional distributional invariance for User 0 across `D₁ = i` vs `D₁ = otherUser i`. -/
theorem cond_law_priv_user0_swap {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (i j : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![j, i]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 0 ω, fileAtRV j ω)) =
      ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← ![j, otherUser i]]).map
        (fun ω => (sch.txRV ω, sch.cacheContentRV 0 ω, fileAtRV j ω)) :=
  (cond_law_priv_user0 sch i j).trans (cond_law_priv_user0 sch (otherUser i) j).symm

end ConverseLemma

section OneShotHelpers

private lemma randEntropyBits_nonneg {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ}
    {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD) (k : Fin K) :
    0 ≤ Real.log (sch.randCard k : ℝ) / Real.log 2 := by
  have h1 : (1 : ℝ) ≤ (sch.randCard k : ℝ) := by
    exact_mod_cast sch.randCard_pos k
  exact div_nonneg (Real.log_nonneg h1) log_two_pos.le

private lemma shannonEntropyBitsRV_cacheContentRV_le {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ}
    {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD) (k : Fin K)
    (μ : Measure (SampleSpace F sch.randCard)) [IsProbabilityMeasure μ] :
    shannonEntropyBitsRV (sch.cacheContentRV k) μ ≤
      (M k : ℝ) + Real.log (sch.randCard k : ℝ) / Real.log 2 := by
  have hle := shannonEntropyBitsRV_le_log_card (sch.cacheContentRV k) μ
  have hcard : Real.log (Fintype.card (Fin (2 ^ M k) × Fin (sch.randCard k))) =
      (M k : ℝ) * Real.log 2 + Real.log (sch.randCard k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (sch.randCard_pos k).ne'),
      Real.log_pow]
  rw [hcard, add_div, mul_div_cancel_right₀ _ log_two_pos.ne'] at hle
  exact hle

private lemma ae_fileAtRV_eq_dec_of_null {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ}
    {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD) (k : Fin K) (j : Fin N)
    (μ : Measure (SampleSpace F sch.randCard)) (hnull : μ {ω | demandAtRV k ω ≠ j} = 0) :
    fileAtRV j =ᵐ[μ]
      (fun t : (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin (2 ^ sch.maxRate) =>
        sch.dec k j t.1.2 t.2 t.1.1) ∘
        (fun ω => (sch.cacheContentRV k ω, sch.txRV ω)) := by
  have hpoint : ∀ ω : SampleSpace F sch.randCard, demandAtRV k ω = j →
      fileAtRV j ω =
        ((fun t : (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin (2 ^ sch.maxRate) =>
          sch.dec k j t.1.2 t.2 t.1.1) ∘
          (fun ω => (sch.cacheContentRV k ω, sch.txRV ω))) ω := by
    intro ω hdk
    dsimp only [Function.comp_apply]
    subst j
    exact (sch.dec_eq k ω.1 ω.2.1 ω.2.2).symm
  exact ae_iff.mpr
    (measure_mono_null (t := {ω | demandAtRV k ω ≠ j}) (fun ω hne hdk => hne (hpoint ω hdk)) hnull)

private lemma null_demandAt_of_cond_demandRV {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2) (k : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d])
      {ω | demandAtRV k ω ≠ d k} = 0 := by
  rw [cond_apply (Measurable.of_discrete (measurableSet_singleton d))]
  have hemp : (demandRV (F := F) (S := sch.randCard)) ⁻¹' {d} ∩
      {ω | demandAtRV k ω ≠ d k} = ∅ := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_and, not_not]
    intro h
    rw [demandAtRV_apply, ← demandRV_apply, h]
  rw [hemp, measure_empty, mul_zero]

private lemma null_demandAt_of_cond_demandAt {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (k j : Fin 2) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandAtRV k ← j])
      {ω | demandAtRV k ω ≠ j} = 0 := by
  rw [cond_apply (Measurable.of_discrete (measurableSet_singleton j))]
  have hemp : (demandAtRV (F := F) (S := sch.randCard) k) ⁻¹' {j} ∩
      {ω | demandAtRV k ω ≠ j} = ∅ := by
    ext ω; simp
  rw [hemp, measure_empty, mul_zero]

private lemma cond_demandRV_map_files_rand {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2)
    {α : Type*} [MeasurableSpace α] (g : FileLibrary F × RandSpace sch.randCard → α) :
    ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d]).map
        (fun ω => g (ω.1, ω.2.1)) =
      (jointMeasure F sch.randPMF (uniformDemandPMF 2 2)).map (fun ω => g (ω.1, ω.2.1)) := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  have hP : P (demandRV ⁻¹' {d}) ≠ 0 :=
    jointMeasure_preimage_demandRV_ne_zero F sch.randPMF d
  have hind := (indepFun_files_rand_demand F sch.randPMF (uniformDemandPMF 2 2)).symm
  have hm := cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete hind hP
  have h1 : (P[|demandRV ← d]).map (fun ω => g (ω.1, ω.2.1)) =
      ((P[|demandRV ← d]).map (fun ω => (ω.1, ω.2.1))).map g := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have h2 : P.map (fun ω => g (ω.1, ω.2.1)) =
      (P.map (fun ω => (ω.1, ω.2.1))).map g := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  rw [h1, h2, hm]

private lemma cond_demandRV_entropy_files_two {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2) :
    shannonEntropyBitsRV (fun ω => (fileAtRV 0 ω, fileAtRV 1 ω))
        ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d]) =
      (F 0 : ℝ) + (F 1 : ℝ) := by
  exact (shannonEntropyBitsRV_eq_of_map_eq
      (cond_demandRV_map_files_rand sch d (fun t => (t.1 0, t.1 1)))).trans
    (shannonEntropyBitsRV_filesRV_two F sch.randPMF (uniformDemandPMF 2 2))

private lemma cond_demandRV_entropy_fileAt {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2) (i : Fin 2) :
    shannonEntropyBitsRV (fileAtRV i)
        ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d]) =
      (F i : ℝ) := by
  exact (shannonEntropyBitsRV_eq_of_map_eq
      (cond_demandRV_map_files_rand sch d (fun t => t.1 i))).trans
    (shannonEntropyBitsRV_fileAtRV F sch.randPMF (uniformDemandPMF 2 2) i)

private lemma cond_demandRV_condEntropy_file1_file0 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2) :
    condEntropyBitsRV (fileAtRV 1) (fileAtRV 0)
        ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d]) =
      (F 1 : ℝ) := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  have hmap : (P[|demandRV ← d]).map (fun ω => (fileAtRV 1 ω, fileAtRV 0 ω)) =
      P.map (fun ω => (fileAtRV 1 ω, fileAtRV 0 ω)) :=
    cond_demandRV_map_files_rand sch d (fun t => (t.1 1, t.1 0))
  rw [condEntropyBitsRV_eq_of_map_eq hmap]
  have hchain := shannonEntropyBitsRV_prod_eq_left
    (U := fileAtRV (F := F) (S := sch.randCard) 0)
    (V := fileAtRV (F := F) (S := sch.randCard) 1)
    (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [shannonEntropyBitsRV_filesRV_two, shannonEntropyBitsRV_fileAtRV] at hchain
  linarith

private lemma isProbabilityMeasure_cond_demandRV {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (d : DemandSpace 2 2) :
    IsProbabilityMeasure ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandRV ← d]) :=
  cond_isProbabilityMeasure (jointMeasure_preimage_demandRV_ne_zero F sch.randPMF d)

private lemma isProbabilityMeasure_cond_demandAt {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) (k j : Fin 2) :
    IsProbabilityMeasure
      ((jointMeasure F sch.randPMF (uniformDemandPMF 2 2))[|demandAtRV k ← j]) :=
  cond_isProbabilityMeasure (demandAtRV_preimage_ne_zero sch k j)

private lemma condEntropyBitsRV_file_le_cache {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ}
    {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD) (k : Fin K) (j : Fin N)
    (μ : Measure (SampleSpace F sch.randCard)) [IsProbabilityMeasure μ]
    (hnull : μ {ω | demandAtRV k ω ≠ j} = 0) :
    condEntropyBitsRV (fileAtRV j) sch.txRV μ ≤
      (M k : ℝ) + Real.log (sch.randCard k : ℝ) / Real.log 2 := by
  have hae := ae_fileAtRV_eq_dec_of_null sch k j μ hnull
  have h0 : condEntropyBitsRV (fileAtRV j)
      (fun ω => (sch.cacheContentRV k ω, sch.txRV ω)) μ = 0 :=
    condEntropyBitsRV_eq_zero_of_ae_comp Measurable.of_discrete
      Measurable.of_discrete.aemeasurable hae
  have hchain₁ := condEntropyBitsRV_prod_left
    (U := fileAtRV (F := F) (S := sch.randCard) j) (V := sch.cacheContentRV k)
    (W := sch.txRV) (P := μ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hcomm : condEntropyBitsRV (fun ω => (fileAtRV j ω, sch.cacheContentRV k ω)) sch.txRV μ =
      condEntropyBitsRV (fun ω => (sch.cacheContentRV k ω, fileAtRV j ω)) sch.txRV μ := by
    change condEntropyBitsRV
        (MeasurableEquiv.prodComm ∘ fun ω => (sch.cacheContentRV k ω, fileAtRV j ω))
        sch.txRV μ = _
    exact condEntropyBitsRV_comp_equiv_left MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hchain₂ := condEntropyBitsRV_prod_left
    (U := sch.cacheContentRV k) (V := fileAtRV (F := F) (S := sch.randCard) j)
    (W := sch.txRV) (P := μ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hnn := condEntropyBitsRV_nonneg (sch.cacheContentRV k)
    (fun ω => (fileAtRV j ω, sch.txRV ω)) μ
  have hle1 := condEntropyBitsRV_le_shannonEntropyBitsRV
    (U := sch.cacheContentRV k) (V := sch.txRV) (P := μ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hle2 := shannonEntropyBitsRV_cacheContentRV_le sch k μ
  linarith

private lemma shannonEntropyBitsRV_cache_tx_eq_with_file {N K : ℕ} {M : Fin K → ℕ}
    {F : Fin N → ℕ} {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD)
    (k : Fin K) (j : Fin N) (μ : Measure (SampleSpace F sch.randCard))
    [IsProbabilityMeasure μ] (hnull : μ {ω | demandAtRV k ω ≠ j} = 0) :
    shannonEntropyBitsRV (fun ω => (sch.cacheContentRV k ω, sch.txRV ω)) μ =
      shannonEntropyBitsRV (fun ω => (fileAtRV j ω, (sch.cacheContentRV k ω, sch.txRV ω))) μ :=
  (shannonEntropyBitsRV_prod_eq_of_ae_comp Measurable.of_discrete
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (ae_fileAtRV_eq_dec_of_null sch k j μ hnull)).symm

private lemma condEntropyBitsRV_cache_tx_ge_file {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ}
    {pD : Fin K → PMF (Fin N)} (sch : DemandPrivateScheme N K M F pD) (k : Fin K) (j : Fin N)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (W : SampleSpace F sch.randCard → α) (μ : Measure (SampleSpace F sch.randCard))
    [IsProbabilityMeasure μ] (hnull : μ {ω | demandAtRV k ω ≠ j} = 0) :
    condEntropyBitsRV (fileAtRV j) W μ ≤
      condEntropyBitsRV (fun ω => (sch.cacheContentRV k ω, sch.txRV ω)) W μ := by
  have hae := ae_fileAtRV_eq_dec_of_null sch k j μ hnull
  have h1 := condEntropyBitsRV_prod_eq_of_ae_comp (W := W) Measurable.of_discrete
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hae
  have hcomm :
      condEntropyBitsRV (fun ω => (fileAtRV j ω, (sch.cacheContentRV k ω, sch.txRV ω))) W μ =
        condEntropyBitsRV (fun ω => ((sch.cacheContentRV k ω, sch.txRV ω), fileAtRV j ω)) W μ := by
    change condEntropyBitsRV
        (MeasurableEquiv.prodComm ∘
          fun ω => ((sch.cacheContentRV k ω, sch.txRV ω), fileAtRV j ω)) W μ = _
    exact condEntropyBitsRV_comp_equiv_left MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hchain := condEntropyBitsRV_prod_left
    (U := fun ω => (sch.cacheContentRV k ω, sch.txRV ω))
    (V := fileAtRV (F := F) (S := sch.randCard) j) (W := W) (P := μ)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hnn := condEntropyBitsRV_nonneg (fun ω => (sch.cacheContentRV k ω, sch.txRV ω))
    (fun ω => (fileAtRV j ω, W ω)) μ
  linarith

private lemma two_mul_chain_subadd {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {A : Ω → X} {B : Ω → Y} {C : Ω → Z} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ) :
    2 * shannonEntropyBitsRV C μ + condEntropyBitsRV (fun ω => (A ω, B ω)) C μ ≤
      shannonEntropyBitsRV (fun ω => (A ω, C ω)) μ +
        shannonEntropyBitsRV (fun ω => (B ω, C ω)) μ := by
  have h1 := shannonEntropyBitsRV_prod_eq_right hA hC (P := μ)
  have h2 := shannonEntropyBitsRV_prod_eq_right hB hC (P := μ)
  have h3 := condEntropyBitsRV_prod_le_add hA hB hC (P := μ)
  linarith

end OneShotHelpers

section OneShotBounds

/-- One-shot rate-memory bound corresponding to `(DP1)`. -/
theorem oneShot_dp1 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (F 0 : ℝ) + (F 1 : ℝ) - 2 * (M 0 : ℝ) ≤
      (sch.maxRate : ℝ) + 2 * (Real.log (sch.randCard 0 : ℝ) / Real.log 2) := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  let μ₀₁ := P[|demandRV ← ![0, 1]]
  let μ₁₁ := P[|demandRV ← ![1, 1]]
  have : IsProbabilityMeasure μ₀₁ := isProbabilityMeasure_cond_demandRV sch ![0, 1]
  have : IsProbabilityMeasure μ₁₁ := isProbabilityMeasure_cond_demandRV sch ![1, 1]
  have hW₀ : condEntropyBitsRV (fileAtRV 0) sch.txRV μ₀₁ ≤
      (M 0 : ℝ) + Real.log (sch.randCard 0 : ℝ) / Real.log 2 :=
    condEntropyBitsRV_file_le_cache sch 0 0 μ₀₁ (null_demandAt_of_cond_demandRV sch ![0, 1] 0)
  have hW₁_11 : condEntropyBitsRV (fileAtRV 1) sch.txRV μ₁₁ ≤
      (M 0 : ℝ) + Real.log (sch.randCard 0 : ℝ) / Real.log 2 :=
    condEntropyBitsRV_file_le_cache sch 0 1 μ₁₁ (null_demandAt_of_cond_demandRV sch ![1, 1] 0)
  have hswap := cond_law_priv_user1_swap sch 0 1
  have hother : (![otherUser (0 : Fin 2), (1 : Fin 2)] : DemandSpace 2 2) = ![1, 1] := by
    funext r; fin_cases r <;> rfl
  rw [hother] at hswap
  let proj : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 1) →
      Fin (2 ^ F 1) × Fin (2 ^ sch.maxRate) := fun t => (t.2.2, t.1)
  have hW₁_map : μ₀₁.map (fun ω => (fileAtRV 1 ω, sch.txRV ω)) =
      μ₁₁.map (fun ω => (fileAtRV 1 ω, sch.txRV ω)) := by
    have h1 : μ₀₁.map (fun ω => (fileAtRV 1 ω, sch.txRV ω)) =
        (μ₀₁.map (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV 1 ω))).map proj := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
    have h2 : μ₁₁.map (fun ω => (fileAtRV 1 ω, sch.txRV ω)) =
        (μ₁₁.map (fun ω => (sch.txRV ω, sch.cacheContentRV 1 ω, fileAtRV 1 ω))).map proj := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
    rw [h1, h2, hswap]
  have hW₁ : condEntropyBitsRV (fileAtRV 1) sch.txRV μ₀₁ ≤
      (M 0 : ℝ) + Real.log (sch.randCard 0 : ℝ) / Real.log 2 := by
    rw [condEntropyBitsRV_eq_of_map_eq hW₁_map]
    exact hW₁_11
  have hfiles : (F 0 : ℝ) + (F 1 : ℝ) =
      shannonEntropyBitsRV (fun ω => (fileAtRV 0 ω, fileAtRV 1 ω)) μ₀₁ :=
    (cond_demandRV_entropy_files_two sch ![0, 1]).symm
  have hdrop : shannonEntropyBitsRV (fun ω => (fileAtRV 0 ω, fileAtRV 1 ω)) μ₀₁ ≤
      shannonEntropyBitsRV (fun ω => ((fileAtRV 0 ω, fileAtRV 1 ω), sch.txRV ω)) μ₀₁ := by
    change shannonEntropyBitsRV
        (Prod.fst ∘ fun ω => ((fileAtRV 0 ω, fileAtRV 1 ω), sch.txRV ω)) μ₀₁ ≤ _
    exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable measurable_fst
  have hchain := shannonEntropyBitsRV_prod_eq_right
    (U := fun ω => (fileAtRV (F := F) (S := sch.randCard) 0 ω, fileAtRV 1 ω))
    (V := sch.txRV) (P := μ₀₁)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hsub := condEntropyBitsRV_prod_le_add
    (U := fileAtRV (F := F) (S := sch.randCard) 0)
    (V := fileAtRV (F := F) (S := sch.randCard) 1)
    (W := sch.txRV) (P := μ₀₁)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have htx : shannonEntropyBitsRV sch.txRV μ₀₁ ≤ (sch.maxRate : ℝ) :=
    shannonEntropyBitsRV_fin_two_pow_le sch.txRV μ₀₁
  linarith

/-- One-shot rate-memory bound corresponding to `(DP2)`. -/
theorem oneShot_dp2 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (F 0 : ℝ) + (F 1 : ℝ) - 2 * (M 1 : ℝ) ≤
      (sch.maxRate : ℝ) + 2 * (Real.log (sch.randCard 1 : ℝ) / Real.log 2) := by
  obtain ⟨M₀, M₁, rfl⟩ : ∃ M₀ M₁, M = ![M₀, M₁] :=
    ⟨M 0, M 1, funext fun k => by fin_cases k <;> rfl⟩
  let sch' : DemandPrivateScheme 2 2 ![M₁, M₀] F (uniformDemandPMF 2 2) := sch.swapUsers
  have h1 := oneShot_dp1 sch'
  have hmax : sch'.maxRate = sch.maxRate := sch.swapUsers_maxRate
  have hrc : sch'.randCard 0 = sch.randCard 1 := sch.swapUsers_randCard 0
  rw [hmax, hrc] at h1
  simpa using h1

/-- One-shot rate-memory bound corresponding to `(DP4)`. -/
theorem oneShot_dp4 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (3 * (F 0 : ℝ) + 2 * (F 1 : ℝ) - (M 0 : ℝ) - 2 * (M 1 : ℝ)) / 3 ≤
      (sch.maxRate : ℝ) +
        (Real.log (sch.randCard 0 : ℝ) / Real.log 2 +
          2 * (Real.log (sch.randCard 1 : ℝ) / Real.log 2)) / 3 := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  let Z₀ := sch.cacheContentRV 0
  let Z₁ := sch.cacheContentRV 1
  let X := sch.txRV
  let W₀ := fileAtRV (F := F) (S := sch.randCard) 0
  let W₁ := fileAtRV (F := F) (S := sch.randCard) 1
  let μ_d0_0 := P[|demandAtRV 0 ← 0]
  let μ_d1_0 := P[|demandAtRV 1 ← 0]
  let μ₀₀ := P[|demandRV ← ![0, 0]]
  let μ₁₀ := P[|demandRV ← ![1, 0]]
  let μ₀₁ := P[|demandRV ← ![0, 1]]
  have : IsProbabilityMeasure μ_d0_0 := isProbabilityMeasure_cond_demandAt sch 0 0
  have : IsProbabilityMeasure μ_d1_0 := isProbabilityMeasure_cond_demandAt sch 1 0
  have : IsProbabilityMeasure μ₀₀ := isProbabilityMeasure_cond_demandRV sch ![0, 0]
  have : IsProbabilityMeasure μ₁₀ := isProbabilityMeasure_cond_demandRV sch ![1, 0]
  have : IsProbabilityMeasure μ₀₁ := isProbabilityMeasure_cond_demandRV sch ![0, 1]
  let H_aux : ℝ :=
    shannonEntropyBitsRV (fun ω => (Z₀ ω, X ω)) μ_d0_0 +
      shannonEntropyBitsRV (fun ω => (Z₁ ω, X ω)) μ_d1_0 +
      shannonEntropyBitsRV (fun ω => (Z₁ ω, X ω)) μ₁₀
  have h_upper : H_aux ≤ (M 0 : ℝ) + 2 * (M 1 : ℝ) + 3 * (sch.maxRate : ℝ) +
      Real.log (sch.randCard 0 : ℝ) / Real.log 2 +
      2 * (Real.log (sch.randCard 1 : ℝ) / Real.log 2) := by
    have h1 := shannonEntropyBitsRV_prod_le_add (U := Z₀) (V := X) (P := μ_d0_0)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 := shannonEntropyBitsRV_prod_le_add (U := Z₁) (V := X) (P := μ_d1_0)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h3 := shannonEntropyBitsRV_prod_le_add (U := Z₁) (V := X) (P := μ₁₀)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hz0 := shannonEntropyBitsRV_cacheContentRV_le sch 0 μ_d0_0
    have hz1 := shannonEntropyBitsRV_cacheContentRV_le sch 1 μ_d1_0
    have hz1' := shannonEntropyBitsRV_cacheContentRV_le sch 1 μ₁₀
    have hx1 := shannonEntropyBitsRV_fin_two_pow_le X μ_d0_0
    have hx2 := shannonEntropyBitsRV_fin_two_pow_le X μ_d1_0
    have hx3 := shannonEntropyBitsRV_fin_two_pow_le X μ₁₀
    dsimp only [H_aux]
    linarith
  -- Step 1: lower bound first two terms of H_aux via Lemma 1 and submodularity
  let rearrange₀ : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ F 0) →
      (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × (Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate)) :=
    fun t => (t.2.1, (t.2.2, t.1))
  let rearrange₁ : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0) →
      (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × (Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate)) :=
    fun t => (t.2.1, (t.2.2, t.1))
  have hterm1 : shannonEntropyBitsRV (fun ω => (Z₀ ω, X ω)) μ_d0_0 =
      shannonEntropyBitsRV (fun ω => (Z₀ ω, (W₀ ω, X ω))) μ₀₀ := by
    rw [shannonEntropyBitsRV_cache_tx_eq_with_file sch 0 0 μ_d0_0
      (null_demandAt_of_cond_demandAt sch 0 0)]
    have hrew : shannonEntropyBitsRV (fun ω => (W₀ ω, (Z₀ ω, X ω))) μ_d0_0 =
        shannonEntropyBitsRV (fun ω => (Z₀ ω, (W₀ ω, X ω))) μ_d0_0 := by
      let sw : Fin (2 ^ F 0) × ((Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ sch.maxRate)) ≃ᵐ
          (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × (Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate)) :=
        { toFun := fun t => (t.2.1, (t.1, t.2.2))
          invFun := fun t => (t.2.1, (t.1, t.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      change shannonEntropyBitsRV _ μ_d0_0 =
        shannonEntropyBitsRV (sw ∘ fun ω => (W₀ ω, (Z₀ ω, X ω))) μ_d0_0
      exact (shannonEntropyBitsRV_comp_equiv sw Measurable.of_discrete.aemeasurable).symm
    rw [hrew]
    have hlaw := cond_law_priv_user0 sch 0 0
    have hm : μ_d0_0.map (fun ω => (Z₀ ω, (W₀ ω, X ω))) =
        μ₀₀.map (fun ω => (Z₀ ω, (W₀ ω, X ω))) := by
      have ha : μ_d0_0.map (fun ω => (Z₀ ω, (W₀ ω, X ω))) =
          (μ_d0_0.map (fun ω => (X ω, Z₀ ω, W₀ ω))).map rearrange₀ := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have hb : μ₀₀.map (fun ω => (Z₀ ω, (W₀ ω, X ω))) =
          (μ₀₀.map (fun ω => (X ω, Z₀ ω, W₀ ω))).map rearrange₀ := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      rw [ha, hb, hlaw]
    exact shannonEntropyBitsRV_eq_of_map_eq hm
  have hterm2 : shannonEntropyBitsRV (fun ω => (Z₁ ω, X ω)) μ_d1_0 =
      shannonEntropyBitsRV (fun ω => (Z₁ ω, (W₀ ω, X ω))) μ₀₀ := by
    rw [shannonEntropyBitsRV_cache_tx_eq_with_file sch 1 0 μ_d1_0
      (null_demandAt_of_cond_demandAt sch 1 0)]
    have hrew : shannonEntropyBitsRV (fun ω => (W₀ ω, (Z₁ ω, X ω))) μ_d1_0 =
        shannonEntropyBitsRV (fun ω => (Z₁ ω, (W₀ ω, X ω))) μ_d1_0 := by
      let sw : Fin (2 ^ F 0) × ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ sch.maxRate)) ≃ᵐ
          (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × (Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate)) :=
        { toFun := fun t => (t.2.1, (t.1, t.2.2))
          invFun := fun t => (t.2.1, (t.1, t.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      change shannonEntropyBitsRV _ μ_d1_0 =
        shannonEntropyBitsRV (sw ∘ fun ω => (W₀ ω, (Z₁ ω, X ω))) μ_d1_0
      exact (shannonEntropyBitsRV_comp_equiv sw Measurable.of_discrete.aemeasurable).symm
    rw [hrew]
    have hlaw := cond_law_priv_user1 sch 0 0
    have hm : μ_d1_0.map (fun ω => (Z₁ ω, (W₀ ω, X ω))) =
        μ₀₀.map (fun ω => (Z₁ ω, (W₀ ω, X ω))) := by
      have ha : μ_d1_0.map (fun ω => (Z₁ ω, (W₀ ω, X ω))) =
          (μ_d1_0.map (fun ω => (X ω, Z₁ ω, W₀ ω))).map rearrange₁ := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have hb : μ₀₀.map (fun ω => (Z₁ ω, (W₀ ω, X ω))) =
          (μ₀₀.map (fun ω => (X ω, Z₁ ω, W₀ ω))).map rearrange₁ := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      rw [ha, hb, hlaw]
    exact shannonEntropyBitsRV_eq_of_map_eq hm
  have hsubmod := shannonEntropyBitsRV_submodular
    (A := Z₀) (B := Z₁) (C := fun ω => (W₀ ω, X ω)) (P := μ₀₀)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  -- Step 2: lower bound H'
  have hterm3 : shannonEntropyBitsRV (fun ω => (Z₁ ω, X ω)) μ₁₀ =
      shannonEntropyBitsRV (fun ω => (X ω, (Z₁ ω, W₀ ω))) μ₁₀ := by
    rw [shannonEntropyBitsRV_cache_tx_eq_with_file sch 1 0 μ₁₀
      (null_demandAt_of_cond_demandRV sch ![1, 0] 1)]
    let sw : Fin (2 ^ F 0) × ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ sch.maxRate)) ≃ᵐ
        Fin (2 ^ sch.maxRate) × ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0)) :=
      { toFun := fun t => (t.2.2, (t.2.1, t.1))
        invFun := fun t => (t.2.2, (t.2.1, t.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    change shannonEntropyBitsRV _ μ₁₀ =
      shannonEntropyBitsRV (sw ∘ fun ω => (W₀ ω, (Z₁ ω, X ω))) μ₁₀
    exact (shannonEntropyBitsRV_comp_equiv sw Measurable.of_discrete.aemeasurable).symm
  have hdropX : shannonEntropyBitsRV (fun ω => (Z₀ ω, (Z₁ ω, W₀ ω))) μ₀₀ ≤
      shannonEntropyBitsRV (fun ω => (Z₀ ω, (Z₁ ω, (W₀ ω, X ω)))) μ₀₀ := by
    let projX : (Fin (2 ^ M 0) × Fin (sch.randCard 0)) ×
        ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × (Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate))) →
        (Fin (2 ^ M 0) × Fin (sch.randCard 0)) ×
          ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0)) :=
      fun t => (t.1, (t.2.1, t.2.2.1))
    change shannonEntropyBitsRV
        (projX ∘ fun ω => (Z₀ ω, (Z₁ ω, (W₀ ω, X ω)))) μ₀₀ ≤ _
    exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hind_00_10 : shannonEntropyBitsRV (fun ω => (Z₀ ω, (Z₁ ω, W₀ ω))) μ₀₀ =
      shannonEntropyBitsRV (fun ω => (Z₀ ω, (Z₁ ω, W₀ ω))) μ₁₀ := by
    let g_ws : FileLibrary F × RandSpace sch.randCard →
        (Fin (2 ^ M 0) × Fin (sch.randCard 0)) ×
          ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0)) :=
      fun t => ((sch.cacheEnc 0 (t.2 0) t.1, t.2 0),
        ((sch.cacheEnc 1 (t.2 1) t.1, t.2 1), t.1 0))
    exact shannonEntropyBitsRV_eq_of_map_eq
      ((cond_demandRV_map_files_rand sch ![0, 0] g_ws).trans
        (cond_demandRV_map_files_rand sch ![1, 0] g_ws).symm)
  have h2chain1 := two_mul_chain_subadd
    (A := Z₀) (B := X) (C := fun ω => (Z₁ ω, W₀ ω)) (μ := μ₁₀)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hdec_W1_10 : condEntropyBitsRV W₁ (fun ω => (Z₁ ω, W₀ ω)) μ₁₀ ≤
      condEntropyBitsRV (fun ω => (Z₀ ω, X ω)) (fun ω => (Z₁ ω, W₀ ω)) μ₁₀ :=
    condEntropyBitsRV_cache_tx_ge_file sch 0 1 (fun ω => (Z₁ ω, W₀ ω)) μ₁₀
      (null_demandAt_of_cond_demandRV sch ![1, 0] 0)
  have hprod_W1 := shannonEntropyBitsRV_prod_eq_right
    (U := W₁) (V := fun ω => (Z₁ ω, W₀ ω)) (P := μ₁₀)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hdrop_Z1 : (F 0 : ℝ) + (F 1 : ℝ) ≤
      shannonEntropyBitsRV (fun ω => (W₁ ω, (Z₁ ω, W₀ ω))) μ₁₀ := by
    have hfiles_10 := cond_demandRV_entropy_files_two sch ![1, 0]
    have hcomm_f : shannonEntropyBitsRV (fun ω => (W₀ ω, W₁ ω)) μ₁₀ =
        shannonEntropyBitsRV (fun ω => (W₁ ω, W₀ ω)) μ₁₀ := by
      change shannonEntropyBitsRV (MeasurableEquiv.prodComm ∘ fun ω => (W₁ ω, W₀ ω)) μ₁₀ = _
      exact shannonEntropyBitsRV_comp_equiv MeasurableEquiv.prodComm
        Measurable.of_discrete.aemeasurable
    let projZ1 : Fin (2 ^ F 1) × ((Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0)) →
        Fin (2 ^ F 1) × Fin (2 ^ F 0) := fun t => (t.1, t.2.2)
    have hle : shannonEntropyBitsRV (fun ω => (W₁ ω, W₀ ω)) μ₁₀ ≤
        shannonEntropyBitsRV (fun ω => (W₁ ω, (Z₁ ω, W₀ ω))) μ₁₀ := by
      change shannonEntropyBitsRV (projZ1 ∘ fun ω => (W₁ ω, (Z₁ ω, W₀ ω))) μ₁₀ ≤ _
      exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable Measurable.of_discrete
    linarith
  -- Step 3: switch to μ₀₁ and conclude
  have hind_10_01 : shannonEntropyBitsRV (fun ω => (Z₁ ω, W₀ ω)) μ₁₀ =
      shannonEntropyBitsRV (fun ω => (Z₁ ω, W₀ ω)) μ₀₁ := by
    let g_ws : FileLibrary F × RandSpace sch.randCard →
        (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0) :=
      fun t => ((sch.cacheEnc 1 (t.2 1) t.1, t.2 1), t.1 0)
    exact shannonEntropyBitsRV_eq_of_map_eq
      ((cond_demandRV_map_files_rand sch ![1, 0] g_ws).trans
        (cond_demandRV_map_files_rand sch ![0, 1] g_ws).symm)
  have hswap_00_01 : shannonEntropyBitsRV (fun ω => (W₀ ω, X ω)) μ₀₀ =
      shannonEntropyBitsRV (fun ω => (X ω, W₀ ω)) μ₀₁ := by
    have hlaw := cond_law_priv_user0_swap sch 0 0
    have h01_eq : (![(0 : Fin 2), otherUser (0 : Fin 2)] : DemandSpace 2 2) = ![0, 1] := by
      funext r; fin_cases r <;> rfl
    rw [h01_eq] at hlaw
    let projXW : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ F 0) →
        Fin (2 ^ sch.maxRate) × Fin (2 ^ F 0) := fun t => (t.1, t.2.2)
    have hm : μ₀₀.map (fun ω => (X ω, W₀ ω)) = μ₀₁.map (fun ω => (X ω, W₀ ω)) := by
      have ha : μ₀₀.map (fun ω => (X ω, W₀ ω)) =
          (μ₀₀.map (fun ω => (X ω, Z₀ ω, W₀ ω))).map projXW := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have hb : μ₀₁.map (fun ω => (X ω, W₀ ω)) =
          (μ₀₁.map (fun ω => (X ω, Z₀ ω, W₀ ω))).map projXW := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      rw [ha, hb, hlaw]
    have hcomm : shannonEntropyBitsRV (fun ω => (W₀ ω, X ω)) μ₀₀ =
        shannonEntropyBitsRV (fun ω => (X ω, W₀ ω)) μ₀₀ := by
      change shannonEntropyBitsRV (MeasurableEquiv.prodComm ∘ fun ω => (X ω, W₀ ω)) μ₀₀ = _
      exact shannonEntropyBitsRV_comp_equiv MeasurableEquiv.prodComm
        Measurable.of_discrete.aemeasurable
    rw [hcomm]
    exact shannonEntropyBitsRV_eq_of_map_eq hm
  have h2chain2 := two_mul_chain_subadd (A := Z₁) (B := X) (C := W₀) (μ := μ₀₁)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hdec_W1_01 : condEntropyBitsRV W₁ W₀ μ₀₁ ≤
      condEntropyBitsRV (fun ω => (Z₁ ω, X ω)) W₀ μ₀₁ :=
    condEntropyBitsRV_cache_tx_ge_file sch 1 1 W₀ μ₀₁
      (null_demandAt_of_cond_demandRV sch ![0, 1] 1)
  have hW1_W0_01 : condEntropyBitsRV W₁ W₀ μ₀₁ = (F 1 : ℝ) :=
    cond_demandRV_condEntropy_file1_file0 sch ![0, 1]
  have hW0_01 : shannonEntropyBitsRV W₀ μ₀₁ = (F 0 : ℝ) :=
    cond_demandRV_entropy_fileAt sch ![0, 1] 0
  have h_lower : 3 * (F 0 : ℝ) + 2 * (F 1 : ℝ) ≤ H_aux := by
    dsimp only [H_aux]
    linarith
  linarith

/-- One-shot rate-memory bound corresponding to `(DP3)`. -/
theorem oneShot_dp3 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (3 * (F 0 : ℝ) + 2 * (F 1 : ℝ) - 2 * (M 0 : ℝ) - (M 1 : ℝ)) / 3 ≤
      (sch.maxRate : ℝ) +
        (2 * (Real.log (sch.randCard 0 : ℝ) / Real.log 2) +
          Real.log (sch.randCard 1 : ℝ) / Real.log 2) / 3 := by
  obtain ⟨M₀, M₁, rfl⟩ : ∃ M₀ M₁, M = ![M₀, M₁] :=
    ⟨M 0, M 1, funext fun k => by fin_cases k <;> rfl⟩
  let sch' : DemandPrivateScheme 2 2 ![M₁, M₀] F (uniformDemandPMF 2 2) := sch.swapUsers
  have h4 := oneShot_dp4 sch'
  have hmax : sch'.maxRate = sch.maxRate := sch.swapUsers_maxRate
  have hrc0 : sch'.randCard 0 = sch.randCard 1 := sch.swapUsers_randCard 0
  have hrc1 : sch'.randCard 1 = sch.randCard 0 := sch.swapUsers_randCard 1
  rw [hmax, hrc0, hrc1] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 ⊢
  linarith

/-- One-shot rate-memory bound corresponding to `(DP5)`. -/
theorem oneShot_dp5 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (F 0 : ℝ) + (F 1 : ℝ) / 2 - (M 0 : ℝ) ≤
      (sch.maxRate : ℝ) + Real.log (sch.randCard 0 : ℝ) / Real.log 2 := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  let Z₀ := sch.cacheContentRV 0
  let Z₁ := sch.cacheContentRV 1
  let X := sch.txRV
  let W₀ := fileAtRV (F := F) (S := sch.randCard) 0
  let W₁ := fileAtRV (F := F) (S := sch.randCard) 1
  let μ₀₀ := P[|demandRV ← ![0, 0]]
  let μ₁₀ := P[|demandRV ← ![1, 0]]
  have : IsProbabilityMeasure μ₀₀ := isProbabilityMeasure_cond_demandRV sch ![0, 0]
  have : IsProbabilityMeasure μ₁₀ := isProbabilityMeasure_cond_demandRV sch ![1, 0]
  have h_upper : 2 * shannonEntropyBitsRV (fun ω => (Z₀ ω, X ω)) μ₀₀ ≤
      2 * (M 0 : ℝ) + 2 * (sch.maxRate : ℝ) +
        2 * (Real.log (sch.randCard 0 : ℝ) / Real.log 2) := by
    have h1 := shannonEntropyBitsRV_prod_le_add (U := Z₀) (V := X) (P := μ₀₀)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hz0 := shannonEntropyBitsRV_cacheContentRV_le sch 0 μ₀₀
    have hx := shannonEntropyBitsRV_fin_two_pow_le X μ₀₀
    linarith
  have hdec0 := shannonEntropyBitsRV_cache_tx_eq_with_file sch 0 0 μ₀₀
    (null_demandAt_of_cond_demandRV sch ![0, 0] 0)
  have hdropX : shannonEntropyBitsRV (fun ω => (Z₀ ω, W₀ ω)) μ₀₀ ≤
      shannonEntropyBitsRV (fun ω => (W₀ ω, (Z₀ ω, X ω))) μ₀₀ := by
    let projZW : Fin (2 ^ F 0) × ((Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ sch.maxRate)) →
        (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ F 0) :=
      fun t => (t.2.1, t.1)
    change shannonEntropyBitsRV (projZW ∘ fun ω => (W₀ ω, (Z₀ ω, X ω))) μ₀₀ ≤ _
    exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hdropZ : shannonEntropyBitsRV (fun ω => (W₀ ω, X ω)) μ₀₀ ≤
      shannonEntropyBitsRV (fun ω => (W₀ ω, (Z₀ ω, X ω))) μ₀₀ := by
    let projWX : Fin (2 ^ F 0) × ((Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ sch.maxRate)) →
        Fin (2 ^ F 0) × Fin (2 ^ sch.maxRate) :=
      fun t => (t.1, t.2.2)
    change shannonEntropyBitsRV (projWX ∘ fun ω => (W₀ ω, (Z₀ ω, X ω))) μ₀₀ ≤ _
    exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hind_ZW : shannonEntropyBitsRV (fun ω => (Z₀ ω, W₀ ω)) μ₀₀ =
      shannonEntropyBitsRV (fun ω => (Z₀ ω, W₀ ω)) μ₁₀ := by
    let g_ws : FileLibrary F × RandSpace sch.randCard →
        (Fin (2 ^ M 0) × Fin (sch.randCard 0)) × Fin (2 ^ F 0) :=
      fun t => ((sch.cacheEnc 0 (t.2 0) t.1, t.2 0), t.1 0)
    exact shannonEntropyBitsRV_eq_of_map_eq
      ((cond_demandRV_map_files_rand sch ![0, 0] g_ws).trans
        (cond_demandRV_map_files_rand sch ![1, 0] g_ws).symm)
  have hswap_WX : shannonEntropyBitsRV (fun ω => (W₀ ω, X ω)) μ₀₀ =
      shannonEntropyBitsRV (fun ω => (X ω, W₀ ω)) μ₁₀ := by
    have hlaw := cond_law_priv_user1_swap sch 0 0
    have h10_eq : (![otherUser (0 : Fin 2), (0 : Fin 2)] : DemandSpace 2 2) = ![1, 0] := by
      funext r; fin_cases r <;> rfl
    rw [h10_eq] at hlaw
    let projXW : Fin (2 ^ sch.maxRate) × (Fin (2 ^ M 1) × Fin (sch.randCard 1)) × Fin (2 ^ F 0) →
        Fin (2 ^ sch.maxRate) × Fin (2 ^ F 0) := fun t => (t.1, t.2.2)
    have hm : μ₀₀.map (fun ω => (X ω, W₀ ω)) = μ₁₀.map (fun ω => (X ω, W₀ ω)) := by
      have ha : μ₀₀.map (fun ω => (X ω, W₀ ω)) =
          (μ₀₀.map (fun ω => (X ω, Z₁ ω, W₀ ω))).map projXW := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      have hb : μ₁₀.map (fun ω => (X ω, W₀ ω)) =
          (μ₁₀.map (fun ω => (X ω, Z₁ ω, W₀ ω))).map projXW := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
      rw [ha, hb, hlaw]
    have hcomm : shannonEntropyBitsRV (fun ω => (W₀ ω, X ω)) μ₀₀ =
        shannonEntropyBitsRV (fun ω => (X ω, W₀ ω)) μ₀₀ := by
      change shannonEntropyBitsRV (MeasurableEquiv.prodComm ∘ fun ω => (X ω, W₀ ω)) μ₀₀ = _
      exact shannonEntropyBitsRV_comp_equiv MeasurableEquiv.prodComm
        Measurable.of_discrete.aemeasurable
    rw [hcomm]
    exact shannonEntropyBitsRV_eq_of_map_eq hm
  have h2chain := two_mul_chain_subadd (A := Z₀) (B := X) (C := W₀) (μ := μ₁₀)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hdec_W1 : condEntropyBitsRV W₁ W₀ μ₁₀ ≤
      condEntropyBitsRV (fun ω => (Z₀ ω, X ω)) W₀ μ₁₀ :=
    condEntropyBitsRV_cache_tx_ge_file sch 0 1 W₀ μ₁₀
      (null_demandAt_of_cond_demandRV sch ![1, 0] 0)
  have hW1_W0 : condEntropyBitsRV W₁ W₀ μ₁₀ = (F 1 : ℝ) :=
    cond_demandRV_condEntropy_file1_file0 sch ![1, 0]
  have hW0 : shannonEntropyBitsRV W₀ μ₁₀ = (F 0 : ℝ) :=
    cond_demandRV_entropy_fileAt sch ![1, 0] 0
  linarith

/-- One-shot rate-memory bound corresponding to `(DP6)`. -/
theorem oneShot_dp6 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    (F 0 : ℝ) + (F 1 : ℝ) / 2 - (M 1 : ℝ) ≤
      (sch.maxRate : ℝ) + Real.log (sch.randCard 1 : ℝ) / Real.log 2 := by
  obtain ⟨M₀, M₁, rfl⟩ : ∃ M₀ M₁, M = ![M₀, M₁] :=
    ⟨M 0, M 1, funext fun k => by fin_cases k <;> rfl⟩
  let sch' : DemandPrivateScheme 2 2 ![M₁, M₀] F (uniformDemandPMF 2 2) := sch.swapUsers
  have h5 := oneShot_dp5 sch'
  have hmax : sch'.maxRate = sch.maxRate := sch.swapUsers_maxRate
  have hrc : sch'.randCard 0 = sch.randCard 1 := sch.swapUsers_randCard 0
  rw [hmax, hrc] at h5
  simpa using h5

/-- One-shot rate-memory bound corresponding to `(DP7)`. -/
theorem oneShot_dp7 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    ((F 0 : ℝ) + (F 1 : ℝ) - (M 0 : ℝ)) / 2 ≤
      (sch.maxRate : ℝ) + (Real.log (sch.randCard 0 : ℝ) / Real.log 2) / 2 := by
  let P := jointMeasure F sch.randPMF (uniformDemandPMF 2 2)
  let Z₀ := sch.cacheContentRV 0
  let X₀₀ : SampleSpace F sch.randCard → Fin (2 ^ sch.rate ![0, 0]) :=
    fun ω => sch.deliveryEnc ![0, 0] ω.1 ω.2.1
  let X₁₀ : SampleSpace F sch.randCard → Fin (2 ^ sch.rate ![1, 0]) :=
    fun ω => sch.deliveryEnc ![1, 0] ω.1 ω.2.1
  let decBoth : (Fin (2 ^ M 0) × Fin (sch.randCard 0)) ×
      Fin (2 ^ sch.rate ![0, 0]) × Fin (2 ^ sch.rate ![1, 0]) →
      Fin (2 ^ F 0) × Fin (2 ^ F 1) :=
    fun t =>
      (sch.dec 0 0 t.1.2
          (Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := sch.rate) (Finset.mem_univ ![0, 0]))) t.2.1) t.1.1,
        sch.dec 0 1 t.1.2
          (Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := sch.rate) (Finset.mem_univ ![1, 0]))) t.2.2) t.1.1)
  have hcomp : (fun ω : SampleSpace F sch.randCard => (fileAtRV 0 ω, fileAtRV 1 ω)) =
      decBoth ∘ fun ω => (Z₀ ω, (X₀₀ ω, X₁₀ ω)) := by
    funext ω
    refine Prod.ext ?_ ?_
    · exact (sch.dec_eq 0 ω.1 ω.2.1 ![0, 0]).symm
    · exact (sch.dec_eq 0 ω.1 ω.2.1 ![1, 0]).symm
  have hfiles : (F 0 : ℝ) + (F 1 : ℝ) =
      shannonEntropyBitsRV (fun ω => (fileAtRV 0 ω, fileAtRV 1 ω)) P :=
    (shannonEntropyBitsRV_filesRV_two F sch.randPMF (uniformDemandPMF 2 2)).symm
  have hle_dec : shannonEntropyBitsRV (fun ω => (fileAtRV 0 ω, fileAtRV 1 ω)) P ≤
      shannonEntropyBitsRV (fun ω => (Z₀ ω, (X₀₀ ω, X₁₀ ω))) P := by
    rw [hcomp]
    exact shannonEntropyBitsRV_comp_le Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hsub1 := shannonEntropyBitsRV_prod_le_add (U := Z₀)
    (V := fun ω => (X₀₀ ω, X₁₀ ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hsub2 := shannonEntropyBitsRV_prod_le_add (U := X₀₀) (V := X₁₀) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hz0 := shannonEntropyBitsRV_cacheContentRV_le sch 0 P
  have hx00 : shannonEntropyBitsRV X₀₀ P ≤ (sch.maxRate : ℝ) :=
    (shannonEntropyBitsRV_fin_two_pow_le X₀₀ P).trans
      (Nat.cast_le.mpr (sch.rate_le_maxRate ![0, 0]))
  have hx10 : shannonEntropyBitsRV X₁₀ P ≤ (sch.maxRate : ℝ) :=
    (shannonEntropyBitsRV_fin_two_pow_le X₁₀ P).trans
      (Nat.cast_le.mpr (sch.rate_le_maxRate ![1, 0]))
  linarith

/-- One-shot rate-memory bound corresponding to `(DP8)`. -/
theorem oneShot_dp8 {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    ((F 0 : ℝ) + (F 1 : ℝ) - (M 1 : ℝ)) / 2 ≤
      (sch.maxRate : ℝ) + (Real.log (sch.randCard 1 : ℝ) / Real.log 2) / 2 := by
  obtain ⟨M₀, M₁, rfl⟩ : ∃ M₀ M₁, M = ![M₀, M₁] :=
    ⟨M 0, M 1, funext fun k => by fin_cases k <;> rfl⟩
  let sch' : DemandPrivateScheme 2 2 ![M₁, M₀] F (uniformDemandPMF 2 2) := sch.swapUsers
  have h7 := oneShot_dp7 sch'
  have hmax : sch'.maxRate = sch.maxRate := sch.swapUsers_maxRate
  have hrc : sch'.randCard 0 = sch.randCard 1 := sch.swapUsers_randCard 0
  rw [hmax, hrc] at h7
  simpa using h7

/-- Combined one-shot polyhedral bound: every `(2, 2)` demand-private scheme satisfies all
eight linear inequalities `(DP1)`–`(DP8)` up to the shared-randomness overhead
`2 * (log₂ |S₀| + log₂ |S₁|)`. -/
theorem oneShot_satisfiesDPBounds {M F : Fin 2 → ℕ}
    (sch : DemandPrivateScheme 2 2 M F (uniformDemandPMF 2 2)) :
    SatisfiesDPBounds (F 0 : ℝ) (F 1 : ℝ) (M 0 : ℝ) (M 1 : ℝ)
      ((sch.maxRate : ℝ) +
        2 * (Real.log (sch.randCard 0 : ℝ) / Real.log 2 +
          Real.log (sch.randCard 1 : ℝ) / Real.log 2)) := by
  have hL0 : 0 ≤ Real.log (sch.randCard 0 : ℝ) / Real.log 2 := randEntropyBits_nonneg sch 0
  have hL1 : 0 ≤ Real.log (sch.randCard 1 : ℝ) / Real.log 2 := randEntropyBits_nonneg sch 1
  have h1 := oneShot_dp1 sch
  have h2 := oneShot_dp2 sch
  have h3 := oneShot_dp3 sch
  have h4 := oneShot_dp4 sch
  have h5 := oneShot_dp5 sch
  have h6 := oneShot_dp6 sch
  have h7 := oneShot_dp7 sch
  have h8 := oneShot_dp8 sch
  intro i
  rw [dpBound_def]
  fin_cases i <;> dsimp only <;> linarith

end OneShotBounds

section AsymptoticConverse

private lemma dpBound_div (F₀ F₁ M₀ M₁ c : ℝ) (i : Fin 8) :
    dpBound (F₀ / c) (F₁ / c) (M₀ / c) (M₁ / c) i = dpBound F₀ F₁ M₀ M₁ i / c := by
  rw [dpBound_def, dpBound_def]
  fin_cases i <;> dsimp only <;> ring

private lemma dpBound_mono_le {F₀ F₁ M₀ M₁ f₀ f₁ m₀ m₁ δ : ℝ}
    (hF₀ : F₀ ≤ f₀) (hF₁ : F₁ ≤ f₁) (hM₀ : m₀ ≤ M₀ + δ) (hM₁ : m₁ ≤ M₁ + δ)
    (hδ : 0 ≤ δ) (i : Fin 8) :
    dpBound F₀ F₁ M₀ M₁ i ≤ dpBound f₀ f₁ m₀ m₁ i + 2 * δ := by
  rw [dpBound_def, dpBound_def]
  fin_cases i <;> dsimp only <;> linarith

/-- Asymptotic converse for two-user two-file heterogeneous demand-private coded caching:
every achievable memory-rate tuple `(F₀, F₁, M₀, M₁, R)` satisfies all eight linear
inequalities `(DP1)`–`(DP8)` of `SatisfiesDPBounds`. -/
theorem isAchievablePrivateTuple_imp_satisfiesDPBounds (F₀ F₁ M₀ M₁ R : ℝ)
    (h : IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R) :
    SatisfiesDPBounds F₀ F₁ M₀ M₁ R := by
  obtain ⟨n, F_seq, M_seq, sch, hn, _, hFle, _, hM, hR, hS⟩ := h
  intro i
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / 6
  have hδ : 0 < δ := by positivity
  have hM0 := hM 0 δ hδ
  have hM1 := hM 1 δ hδ
  have hRate := hR δ hδ
  have hS_lim : Filter.Tendsto
      (fun m => 2 * (Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 / (n m : ℝ) +
        Real.log ((sch m).randCard 1 : ℝ) / Real.log 2 / (n m : ℝ)))
      Filter.atTop (nhds 0) := by
    have hs0 : Filter.Tendsto
        (fun m => Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 / (n m : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [div_right_comm, zero_div] using (hS 0).div_const (Real.log 2)
    have hs1 : Filter.Tendsto
        (fun m => Real.log ((sch m).randCard 1 : ℝ) / Real.log 2 / (n m : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [div_right_comm, zero_div] using (hS 1).div_const (Real.log 2)
    simpa using (hs0.add hs1).const_mul 2
  have hS_ev : ∀ᶠ m in Filter.atTop,
      2 * (Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 / (n m : ℝ) +
        Real.log ((sch m).randCard 1 : ℝ) / Real.log 2 / (n m : ℝ)) ≤ δ :=
    ((tendsto_order.1 hS_lim).2 δ hδ).mono fun _ hm => hm.le
  obtain ⟨m, hm0, hm1, hrm, hsm⟩ := (hM0.and (hM1.and (hRate.and hS_ev))).exists
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm0 hm1
  have hnm_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
  have hf0 : F₀ ≤ (F_seq m 0 : ℝ) / (n m : ℝ) := by
    rw [le_div_iff₀ hnm_pos]
    have := hFle 0 m
    simp only [Matrix.cons_val_zero] at this
    linarith
  have hf1 : F₁ ≤ (F_seq m 1 : ℝ) / (n m : ℝ) := by
    rw [le_div_iff₀ hnm_pos]
    have := hFle 1 m
    simp at this
    linarith
  have hone := oneShot_satisfiesDPBounds (sch m) i
  have hdiv : dpBound ((F_seq m 0 : ℝ) / (n m : ℝ)) ((F_seq m 1 : ℝ) / (n m : ℝ))
      ((M_seq m 0 : ℝ) / (n m : ℝ)) ((M_seq m 1 : ℝ) / (n m : ℝ)) i ≤
      ((sch m).maxRate : ℝ) / (n m : ℝ) +
        2 * (Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 / (n m : ℝ) +
          Real.log ((sch m).randCard 1 : ℝ) / Real.log 2 / (n m : ℝ)) := by
    rw [dpBound_div]
    calc dpBound (F_seq m 0 : ℝ) (F_seq m 1 : ℝ) (M_seq m 0 : ℝ) (M_seq m 1 : ℝ) i / (n m : ℝ)
        ≤ (((sch m).maxRate : ℝ) +
            2 * (Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 +
              Real.log ((sch m).randCard 1 : ℝ) / Real.log 2)) / (n m : ℝ) :=
          div_le_div_of_nonneg_right hone hnm_pos.le
      _ = ((sch m).maxRate : ℝ) / (n m : ℝ) +
            2 * (Real.log ((sch m).randCard 0 : ℝ) / Real.log 2 / (n m : ℝ) +
              Real.log ((sch m).randCard 1 : ℝ) / Real.log 2 / (n m : ℝ)) := by
          ring
  have hmono := dpBound_mono_le hf0 hf1 hm0 hm1 hδ.le i
  dsimp only [δ] at hmono hrm hsm
  linarith

end AsymptoticConverse

end Papers.arxiv_2610_13914
end
