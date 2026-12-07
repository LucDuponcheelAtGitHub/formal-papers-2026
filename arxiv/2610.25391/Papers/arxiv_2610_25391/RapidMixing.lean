module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2610_25391.BlockComparison
public import Papers.arxiv_2610_25391.BufferedMarginals
public import Papers.arxiv_2610_25391.BufferedPercolationMain
public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingIndependence
public import Papers.arxiv_2610_25391.MarkovComparison
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.SingleBlockPoincare
public import Papers.arxiv_2610_25391.SmallBlockEntropicMain
public import Papers.arxiv_2610_25391.SpinPrimitives
public import Papers.arxiv_2610_25391.TreeOrUnicyclic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rapid Mixing of Single-Site Glauber Dynamics (`thm:rapid-mixing`)

Derives global single-site support connectivity
(`uniformListColoringDist_hasSingleSiteConnectedSupport`), deterministic polynomial mixing from
buffered entropic factorization and percolation bounds (`rapid_mixing_deterministic`), and the main
rapid-mixing theorem (`rapid_mixing`, `thm:rapid-mixing`) for proper `q`-colorings of `G(n, d/n)`
when `q ≥ (1 + η) d`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.uniformListColoringDist_hasSingleSiteConnectedSupport`
- `Papers.arxiv_2610_25391.rapid_mixing_deterministic`
- `Papers.arxiv_2610_25391.rapid_mixing`

## Source correspondence

`section/introduction.tex` (`thm:rapid-mixing`, lines 40--47) and
`section/rapid-mixing.tex` (`Proof of thm:rapid-mixing`, lines
815--830, `arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Global Single-Site Support Connectivity -/

section GlobalConnectivity

private def SingleSiteStep {V : Type*} {q : ℕ} (μ : (V → Fin q) → ℝ)
    (x y : {x : V → Fin q // 0 < μ x}) : Prop :=
  ∃ v : V, ∀ u : V, u ≠ v → x.1 u = y.1 u

private lemma hasSingleSiteConnectedSupport_of_reflTransGen {V : Type*} {q : ℕ}
    {μ : (V → Fin q) → ℝ} (h : ∀ x y, Relation.ReflTransGen (SingleSiteStep μ) x y) :
    HasSingleSiteConnectedSupport μ := by
  intro x y
  have hxy : Relation.ReflTransGen (SingleSiteStep μ) x y := h x y
  induction hxy with
  | refl =>
    exact ⟨0, fun _ ↦ x, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | @tail b c _ hstep ih =>
    obtain ⟨m, γ, h0, hm, hsteps⟩ := ih
    refine ⟨m + 1, Fin.snoc γ c, ?_, by simp, fun i ↦ ?_⟩
    · cases m with
      | zero => simp [Fin.snoc, h0]
      | succ m => simpa [Fin.snoc_castSucc] using h0
    · by_cases hi : i.1 < m
      · let i₀ : Fin m := ⟨i.1, hi⟩
        have hc1 : i.castSucc = i₀.castSucc.castSucc := Fin.ext rfl
        have hc2 : i.succ = i₀.succ.castSucc := Fin.ext rfl
        rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hsteps i₀
      · have him : i.1 = m := by omega
        have hc1 : i.castSucc = (Fin.last m).castSucc := Fin.ext (by simp [him])
        have hc2 : i.succ = Fin.last (m + 1) := Fin.ext (by simp [him])
        rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_last, hm]
        exact hstep

private lemma reflTransGen_singleSiteStep_of_condSpinDist {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (b : Finset V) (τ : (bᶜ : Finset V) → Fin q)
    (hτ : 0 < pinMass μ bᶜ τ) (hconn : HasSingleSiteConnectedSupport (condSpinDist μ bᶜ τ))
    {x y : {z : V → Fin q // 0 < μ z}}
    (hx_pin : ∀ v : (bᶜ : Finset V), x.1 v.1 = τ v)
    (hy_pin : ∀ v : (bᶜ : Finset V), y.1 v.1 = τ v) :
    Relation.ReflTransGen (SingleSiteStep μ) x y := by
  have hcond_pos : ∀ {z : V → Fin q}, 0 < μ z → (∀ v : (bᶜ : Finset V), z v.1 = τ v) →
      0 < condSpinDist μ bᶜ τ z := fun {z} hz hz_pin ↦ by
    rw [condSpinDist_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_pin h]
    exact div_pos hz hτ
  have hpos_of_cond : ∀ {z : V → Fin q}, 0 < condSpinDist μ bᶜ τ z → 0 < μ z := fun {z} hz ↦ by
    rw [condSpinDist_def] at hz; dsimp only at hz
    split_ifs at hz with hpin
    · exact lt_of_le_of_ne (hμ z) fun h0 ↦ by simp [← h0] at hz
    · exact absurd hz (lt_irrefl 0)
  obtain ⟨m, γ, h0, hm, hstep⟩ :=
    hconn ⟨x.1, hcond_pos x.2 hx_pin⟩ ⟨y.1, hcond_pos y.2 hy_pin⟩
  have hwalk : ∀ (k : ℕ) (hk : k ≤ m) (z : {z : V → Fin q // 0 < μ z}),
      z.1 = (γ ⟨k, Nat.lt_succ_of_le hk⟩).1 →
      Relation.ReflTransGen (SingleSiteStep μ) x z := by
    intro k
    induction k with
    | zero =>
      intro hk z hz
      have h0val : (γ ⟨0, Nat.lt_succ_of_le hk⟩).1 = x.1 :=
        congrArg (fun u : {z : V → Fin q // 0 < condSpinDist μ bᶜ τ z} ↦ u.1) h0
      have heq : z = x := Subtype.ext (hz.trans h0val)
      rw [heq]
    | succ k ih =>
      intro hk z hz
      let z_prev : {z : V → Fin q // 0 < μ z} :=
        ⟨(γ ⟨k, by omega⟩).1, hpos_of_cond (γ ⟨k, by omega⟩).2⟩
      have ihk := ih (by omega) z_prev rfl
      obtain ⟨v, hv⟩ := hstep ⟨k, by omega⟩
      refine Relation.ReflTransGen.tail ihk ⟨v, fun u hu ↦ ?_⟩
      rw [hz]; exact hv u hu
  have hmval : y.1 = (γ ⟨m, Nat.lt_succ_of_le le_rfl⟩).1 :=
    (congrArg (fun u : {z : V → Fin q // 0 < condSpinDist μ bᶜ τ z} ↦ u.1) hm).symm
  exact hwalk m le_rfl y hmval

private lemma reflTransGen_singleSiteStep_of_agree_bufU {n D q : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (u : Fin n)
    {x y : {z : Fin n → Fin q //
      0 < uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))) z}}
    (hagree : ∀ v : Fin n, v ∈ bufU G D → v ≠ u → x.1 v = y.1 v) :
    Relation.ReflTransGen
      (SingleSiteStep
        (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))) x y := by
  let τ : ((insert u (bufS G D))ᶜ : Finset (Fin n)) → Fin q := fun v ↦ x.1 v.1
  have hτ :
      0 < pinMass (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
        (insert u (bufS G D))ᶜ τ :=
    pinMass_pos_of_pos (uniformListColoringDist_nonneg G _) x.2
  have hconn_u := single_block_hasSingleSiteConnectedSupport G hq5 hqD hcompTU u hτ
  refine reflTransGen_singleSiteStep_of_condSpinDist
    (uniformListColoringDist_nonneg G _) (insert u (bufS G D)) τ
    hτ hconn_u (fun _ ↦ rfl) fun v ↦ ?_
  have hv_not : v.1 ∉ insert u (bufS G D) := Finset.mem_compl.mp v.2
  have hv_ne : v.1 ≠ u := fun h ↦ hv_not (by rw [h]; exact Finset.mem_insert_self u _)
  have hv_U : v.1 ∈ bufU G D := mem_bufU.mpr fun hvS ↦ hv_not (Finset.mem_insert_of_mem hvS)
  exact (hagree v.1 hv_U hv_ne).symm

private lemma reflTransGen_recoloringAdj_of_hasConnectedCondSupports
    {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}
    {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (hcc : HasConnectedCondSupports ν)
    {a b : W → Fin q} (ha : 0 < ν a) (hb : 0 < ν b) :
    Relation.ReflTransGen (fun s t ↦ 0 < ν s ∧ 0 < ν t ∧ RecoloringAdj s t) a b := by
  let τ₀ : (∅ : Finset W) → Fin q := fun v ↦ False.elim (Finset.notMem_empty v.1 v.2)
  have hpin0 : pinMass ν ∅ τ₀ = 1 := by
    rw [pinMass_def, Finset.filter_true_of_mem fun _ _ v ↦ False.elim (Finset.notMem_empty v.1 v.2)]
    exact hν.sum_eq_one
  have hcond0 : condSpinDist ν ∅ τ₀ = ν := by
    ext σ; rw [condSpinDist_def, hpin0]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun v ↦ False.elim (Finset.notMem_empty v.1 v.2)) h,
      div_one]
  have h1 := hcc ∅ τ₀ (by rw [hpin0]; exact zero_lt_one) a b
    (by rw [hcond0]; exact ha) (by rw [hcond0]; exact hb)
  simpa [hcond0] using h1

/-- Global single-site recoloring connectivity of proper `q`-colorings on `G`
(`HasSingleSiteConnectedSupport μ`) when `5 ≤ q`, `D + 2 ≤ q`, `bufU G D` is nonempty, and every
induced component of `G[bufS G D]` is a tree or unicyclic graph. -/
theorem uniformListColoringDist_hasSingleSiteConnectedSupport {n D q : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q) (hU : (bufU G D).Nonempty)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) :
    HasSingleSiteConnectedSupport
      (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) := by
  let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
  let ν := marginalSpinDist μ (bufU G D)
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G (by omega) (by omega) hcompTU
  have hν_prob : IsProbDist ν := isProbDist_marginalSpinDist hμ_prob (bufU G D)
  have hext : ∀ τ ∈ properListColorings (G.induce (bufU G D : Set (Fin n)))
        (fun _ ↦ Finset.univ),
      ∃ σ ∈ properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q))),
        ∀ u : bufU G D, σ u.1 = τ u :=
    fun _ hτ ↦ exists_properListColoring_extend_bufU G (by omega) (by omega) hcompTU hτ
  have hcc : HasConnectedCondSupports ν := (buffered_conditional_connectivity G hqD hext).1
  have hnu_conn : ∀ a b : ↥(bufU G D) → Fin q, 0 < ν a → 0 < ν b →
      Relation.ReflTransGen (fun s t ↦ 0 < ν s ∧ 0 < ν t ∧ RecoloringAdj s t) a b :=
    fun _ _ ha hb ↦ reflTransGen_recoloringAdj_of_hasConnectedCondSupports hν_prob hcc ha hb
  have hchain : ∀ {a b : ↥(bufU G D) → Fin q},
      Relation.ReflTransGen (fun s t ↦ 0 < ν s ∧ 0 < ν t ∧ RecoloringAdj s t) a b →
      ∀ {z₁ z₂ : {z : Fin n → Fin q // 0 < μ z}},
        (fun u : ↥(bufU G D) ↦ z₁.1 u.1) = a →
        (fun u : ↥(bufU G D) ↦ z₂.1 u.1) = b →
        Relation.ReflTransGen (SingleSiteStep μ) z₁ z₂ := by
    intro a b hrt
    induction hrt with
    | refl =>
      intro z₁ z₂ h1 h2
      obtain ⟨u₀, _⟩ := hU
      refine reflTransGen_singleSiteStep_of_agree_bufU G hq5 hqD hcompTU u₀ fun v hv _ ↦ ?_
      exact congrFun (h1.trans h2.symm) ⟨v, hv⟩
    | @tail b c _ hstep ih =>
      intro z₁ z₂ h1 h2
      obtain ⟨_, hνb, hadj⟩ := hstep
      obtain ⟨z_m, hz_m_pos, hz_m_eq⟩ :
          ∃ z : Fin n → Fin q, 0 < μ z ∧ (fun u : ↥(bufU G D) ↦ z u.1) = b := by
        by_contra hno
        have h0 : ν b = 0 := by
          dsimp only [ν]; rw [marginalSpinDist_def, pinMass_def]
          refine Finset.sum_eq_zero fun z hz ↦ le_antisymm (not_lt.mp fun hp ↦
            hno ⟨z, hp, funext (Finset.mem_filter.mp hz).2⟩) (hμ_prob.nonneg z)
        linarith
      have hleft : Relation.ReflTransGen (SingleSiteStep μ) z₁ ⟨z_m, hz_m_pos⟩ :=
        ih h1 hz_m_eq
      obtain ⟨u₁, _, huniq⟩ := recoloringAdj_iff_existsUnique.mp hadj
      have hright : Relation.ReflTransGen (SingleSiteStep μ) ⟨z_m, hz_m_pos⟩ z₂ := by
        refine reflTransGen_singleSiteStep_of_agree_bufU G hq5 hqD hcompTU u₁.1
          fun v hv hne ↦ ?_
        have hsub_ne : (⟨v, hv⟩ : ↥(bufU G D)) ≠ u₁ := fun heq ↦ hne (congrArg Subtype.val heq)
        have hbc : b ⟨v, hv⟩ = c ⟨v, hv⟩ := by
          by_contra hneq; exact hsub_ne (huniq ⟨v, hv⟩ hneq)
        calc z_m v = b ⟨v, hv⟩ := congrFun hz_m_eq ⟨v, hv⟩
          _ = c ⟨v, hv⟩ := hbc
          _ = z₂.1 v := (congrFun h2 ⟨v, hv⟩).symm
      exact hleft.trans hright
  refine hasSingleSiteConnectedSupport_of_reflTransGen fun x y ↦ ?_
  have hxν : 0 < ν (fun u : ↥(bufU G D) ↦ x.1 u.1) := by
    dsimp only [ν]; rw [marginalSpinDist_def]; exact pinMass_pos_of_pos hμ_prob.nonneg x.2
  have hyν : 0 < ν (fun u : ↥(bufU G D) ↦ y.1 u.1) := by
    dsimp only [ν]; rw [marginalSpinDist_def]; exact pinMass_pos_of_pos hμ_prob.nonneg y.2
  exact hchain (hnu_conn _ _ hxν hyν) rfl rfl

end GlobalConnectivity

/-! ### 2. Deterministic Rapid Mixing from Buffered Factorization and Percolation -/

section DeterministicMixing

/-- Deterministic assembly (`Proof of thm:rapid-mixing`): for `3 ≤ n`, `1 ≤ D`, `5 ≤ q`,
`D + 2 ≤ q`, nonempty `bufU G D`, tree-or-unicyclic components of size `≤ K₁ * log n` on
`G[bufS G D]`, and single-site entropic factorization with constant `0 ≤ C_LD ≤ n ^ B` on
`ν = μ_{bufU G D}`, the discrete-time single-site Glauber dynamics `glauberTransition μ` is
stochastic, primitive, reversible with respect to `supportLaw μ`, and satisfies
`T_rel(P_GD) ≤ n ^ C₁` and `τ_mix(P_GD, ε) ≤ n ^ C * (1 + log (1 / ε))` for every `ε ∈ (0, 1)`. -/
theorem rapid_mixing_deterministic {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn3 : 3 ≤ n) (hD : 1 ≤ D) (hq5 : 5 ≤ q) (hqD : D + 2 ≤ q)
    {K₁ B C_LD : ℝ} (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B) (hCLD : 0 ≤ C_LD)
    (hU : (bufU G D).Nonempty)
    (hcompTU : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n))))
    (hcomp_size : ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      (R.card : ℝ) ≤ K₁ * Real.log n)
    (hent : ∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt (marginalSpinDist
        (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) (bufU G D)) f ≤
        C_LD * ∑ u : ↥(bufU G D), condSpinEnt (marginalSpinDist
          (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))) (bufU G D)) {u} f)
    (hCLD_le : C_LD ≤ (n : ℝ) ^ B) :
    let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
    let P := glauberTransition μ
    let C₁ : ℝ := 2 + (q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q + B
    let C : ℝ := C₁ + ((max 1 (Nat.ceil (Real.log q)) + 1 : ℕ) : ℝ)
    0 < C ∧
      IsProbDist μ ∧
      IsStochasticMatrix P ∧
      P.IsPrimitive ∧
      IsReversibleMeasure P (supportLaw μ) ∧
      P.relaxationTime ≤ (n : ℝ) ^ C ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (P.mixingTime (supportLaw μ) ε : ℝ) ≤ (n : ℝ) ^ C * (1 + Real.log (1 / ε)) := by
  intro μ P C₁ C
  have hμ_prob : IsProbDist μ :=
    isProbDist_uniformListColoringDist_of_bufS_treeOrUnicyclic G (by omega) (by omega) hcompTU
  have hπ_prob : IsProbDist (supportLaw μ) := isProbDist_supportLaw hμ_prob
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP_stoch : IsStochasticMatrix P := isStochasticMatrix_glauberTransition hμ_prob
  have hP_rev : IsReversibleMeasure P (supportLaw μ) := isReversibleMeasure_glauberTransition μ
  have hconn : HasSingleSiteConnectedSupport μ :=
    uniformListColoringDist_hasSingleSiteConnectedSupport G hq5 hqD hU hcompTU
  have hP_prim : P.IsPrimitive := glauberTransition_isPrimitive hμ_prob hconn
  obtain ⟨hne_ν, _, hnt_μ⟩ := exists_pos_spinVar_bufU G (by omega) hqD hU hcompTU
  have : Nontrivial {x : Fin n → Fin q // 0 < μ x} := hnt_μ
  have : Nonempty {x : Fin n → Fin q // 0 < μ x} := Nontrivial.to_nonempty
  let U := bufU G D
  let B_blocks := U.image (fun u ↦ insert u Uᶜ)
  let w : Finset (Fin n) → ℝ := fun _ ↦ 1
  let L_B := blockDynamicsGen μ B_blocks w
  obtain ⟨_, _, hrel_LB, hgap_LB⟩ := block_operator_relaxation_time_le hμ_prob hU hCLD hne_ν hent
  have hcov : B_blocks.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, B_blocks, Finset.mem_image]
    by_cases hv : v ∈ U
    · exact ⟨insert v Uᶜ, ⟨v, hv, rfl⟩, Finset.mem_insert_self v Uᶜ⟩
    · obtain ⟨u₀, hu₀⟩ := hU
      exact ⟨insert u₀ Uᶜ, ⟨u₀, hu₀, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_compl.mpr hv)⟩
  have hUcompl : Uᶜ = bufS G D := by
    ext v; rw [Finset.mem_compl]; change v ∉ bufU G D ↔ v ∈ bufS G D
    rw [mem_bufU, not_not]
  let M : ℝ := (q : ℝ) ^ (2 * (1 + (D : ℝ) * K₁) * Real.log n + 1)
  have hM_nn : 0 ≤ M := by positivity
  have hrel_P_raw : P.relaxationTime ≤ (Fintype.card (Fin n) : ℝ) * M *
      discRelaxationTime μ L_B *
      (Finset.univ.sup' Finset.univ_nonempty
        (fun v : Fin n ↦ ∑ b ∈ B_blocks.filter (v ∈ ·), w b)) := by
    refine relaxationTime_glauberTransition_le hμ_prob B_blocks hcov (fun _ _ ↦ zero_lt_one)
      hM_nn (fun _ ↦ hgap_LB) ?_
    intro b hb τ hτ hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    revert τ hτ hf
    rw [hUcompl]
    intro τ hτ hf
    obtain ⟨_, _, hrel_u, hgap_u⟩ :=
      single_block_relaxation_time G hn3 hD hq5 hqD hK₁ hcompTU hcomp_size hu hτ
    exact ⟨hgap_u hf, hrel_u⟩
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n ↦ ∑ b ∈ B_blocks.filter (v ∈ ·), w b) ≤
        (n : ℝ) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
    calc ∑ b ∈ B_blocks.filter (v ∈ ·), w b
        = ((B_blocks.filter (v ∈ ·)).card : ℝ) := by simp [w]
      _ ≤ (B_blocks.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (U.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  have hsup_nn : 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n ↦ ∑ b ∈ B_blocks.filter (v ∈ ·), w b) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by omega⟩)
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
  have hrel_LB_nn : 0 ≤ discRelaxationTime μ L_B := by
    rw [discRelaxationTime_def]; exact inv_nonneg.mpr hgap_LB.le
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  have hn2 : (2 : ℕ) ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hC₁_le_C : C₁ ≤ C := by dsimp [C]; linarith
  have hq_le_nq : (q : ℝ) ≤ (n : ℝ) ^ q := by
    have hq_lt_2q : q < 2 ^ q := Nat.lt_pow_self (by norm_num)
    have h2q_le_nq : 2 ^ q ≤ n ^ q := Nat.pow_le_pow_left hn2 q
    exact_mod_cast hq_lt_2q.le.trans h2q_le_nq
  have hM_le : M ≤ (n : ℝ) ^ ((q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q) := by
    have hM_eq : M = (q : ℝ) * (n : ℝ) ^ (2 * (1 + (D : ℝ) * K₁) * Real.log q) := by
      dsimp [M]
      rw [add_comm _ 1, Real.rpow_add hq_pos, Real.rpow_one,
        Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hn0]
      congr 2; ring
    rw [hM_eq, Real.rpow_add hn0]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.rpow_natCast] using hq_le_nq)
      (Real.rpow_nonneg hn0.le _)
  have hrel_C₁ : P.relaxationTime ≤ (n : ℝ) ^ C₁ := by
    calc P.relaxationTime
        ≤ (n : ℝ) * M * discRelaxationTime μ L_B *
            (Finset.univ.sup' Finset.univ_nonempty
              (fun v : Fin n ↦ ∑ b ∈ B_blocks.filter (v ∈ ·), w b)) := by
            simpa [Fintype.card_fin] using hrel_P_raw
      _ ≤ (n : ℝ) * (n : ℝ) ^ ((q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q) *
            (n : ℝ) ^ B * (n : ℝ) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hM_le hn0.le)
            (hrel_LB.trans hCLD_le) hrel_LB_nn (by positivity)) hsup_le hsup_nn (by positivity)
      _ = (n : ℝ) ^ C₁ := by
          dsimp [C₁]
          rw [show (2 : ℝ) + (q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q + B =
              1 + (q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q + B + 1 by ring]
          simp only [Real.rpow_add hn0, Real.rpow_one]
          ring
  have hrel_C : P.relaxationTime ≤ (n : ℝ) ^ C :=
    hrel_C₁.trans (Real.rpow_le_rpow_of_exponent_le hn1 hC₁_le_C)
  refine ⟨hC_pos, hμ_prob, hP_stoch, hP_prim, hP_rev, hrel_C, fun ε hε hε1 ↦ ?_⟩
  have hmix := relaxation_time_to_mixing_time hP_stoch hP_prim hP_rev hπ_prob hε hε1.le
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (supportLaw μ) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ x.2
  have hinf_ge : ((q : ℝ) ^ n)⁻¹ ≤ Finset.univ.inf' Finset.univ_nonempty (supportLaw μ) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ ?_
    have hx_mem := uniformListColoringDist_pos_iff.mp x.2
    have hx_eq : supportLaw μ x =
        ((properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))).card : ℝ)⁻¹ := by
      simp [supportLaw_apply, μ, uniformListColoringDist_of_mem hx_mem]
    have hcard_pos :
        (0 : ℝ) < (properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1, hx_mem⟩)
    have hcard_le :
        ((properListColorings G (fun _ ↦ (Finset.univ : Finset (Fin q)))).card : ℝ) ≤
          (q : ℝ) ^ n := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fin])
    rw [hx_eq, inv_le_inv₀ (by positivity) hcard_pos]
    exact hcard_le
  have hdiv_le : 1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ) ≤ (q : ℝ) ^ n := by
    rw [one_div, ← inv_inv ((q : ℝ) ^ n)]
    exact inv_anti₀ (by positivity) hinf_ge
  have hlog_pi : Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ)) ≤
      (n : ℝ) * Real.log q := by
    calc Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ))
        ≤ Real.log ((q : ℝ) ^ n) := Real.log_le_log (one_div_pos.mpr hmin_pos) hdiv_le
      _ = (n : ℝ) * Real.log q := by rw [Real.log_pow]
  let m : ℕ := max 1 (Nat.ceil (Real.log q))
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hlogq_le_m : Real.log q ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hm_le_nm : (m : ℝ) ≤ (n : ℝ) ^ m := by
    have hm_lt_2m : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
    have h2m_le_nm : 2 ^ m ≤ n ^ m := Nat.pow_le_pow_left hn2 m
    exact_mod_cast hm_lt_2m.le.trans h2m_le_nm
  have hn_logq_le : (n : ℝ) * Real.log q ≤ (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
    calc (n : ℝ) * Real.log q
        ≤ (n : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hlogq_le_m hn0.le
      _ ≤ (n : ℝ) * (n : ℝ) ^ m := mul_le_mul_of_nonneg_left hm_le_nm hn0.le
      _ = (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_succ']
  have h1_le_nm1 : (1 : ℝ) ≤ (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact one_le_pow₀ hn1
  have hlog_eps_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hsum_le :
      Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ)) + Real.log (1 / ε) ≤
        (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (1 + Real.log (1 / ε)) := by
    calc Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ)) + Real.log (1 / ε)
        ≤ (n : ℝ) * Real.log q + Real.log (1 / ε) := add_le_add hlog_pi le_rfl
      _ ≤ (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) + (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) * Real.log (1 / ε) :=
          add_le_add hn_logq_le (le_mul_of_one_le_left hlog_eps_pos.le h1_le_nm1)
      _ = (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (1 + Real.log (1 / ε)) := by ring
  have hrel_nn : 0 ≤ P.relaxationTime :=
    (Matrix.relaxationTime_pos_of_isPrimitive hP_stoch hP_prim).le
  have hsum_nn : 0 ≤ Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ)) +
      Real.log (1 / ε) := by
    have hmin_le_one : Finset.univ.inf' Finset.univ_nonempty (supportLaw μ) ≤ 1 :=
      (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary _))).trans
        ((Finset.single_le_sum (fun x _ ↦ hπ_prob.nonneg x)
          (Finset.mem_univ (Classical.arbitrary _))).trans_eq hπ_prob.sum_eq_one)
    have h1_le_inv : 1 ≤ 1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ) :=
      (one_le_div hmin_pos).mpr hmin_le_one
    linarith [Real.log_nonneg h1_le_inv]
  calc (P.mixingTime (supportLaw μ) ε : ℝ)
      ≤ P.relaxationTime *
          (Real.log (1 / Finset.univ.inf' Finset.univ_nonempty (supportLaw μ)) +
            Real.log (1 / ε)) :=
        hmix
    _ ≤ (n : ℝ) ^ C₁ * ((n : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (1 + Real.log (1 / ε))) :=
        mul_le_mul hrel_C₁ hsum_le hsum_nn (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ C * (1 + Real.log (1 / ε)) := by
        rw [← mul_assoc, ← Real.rpow_add hn0]

end DeterministicMixing

/-! ### 3. Main Rapid-Mixing Theorem on `G(n, d/n)` (`thm:rapid-mixing`) -/

section MainTheorem

private lemma tendsto_inter_four_of_tendsto_one' {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μ : ∀ n, Measure (α n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A B C D : ∀ n, Set (α n))
    (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hCm : ∀ n, MeasurableSet (C n)) (hDm : ∀ n, MeasurableSet (D n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1))
    (hC : Tendsto (fun n ↦ (μ n).real (C n)) atTop (𝓝 1))
    (hD : Tendsto (fun n ↦ (μ n).real (D n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n ∩ C n ∩ D n)) atTop (𝓝 1) := by
  have hcompl {E : ∀ n, Set (α n)} (hEm : ∀ n, MeasurableSet (E n))
      (hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 1)) :
      Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hE
    simp only [sub_self] at ht
    exact ht.congr fun n ↦ (probReal_compl_eq_one_sub (hEm n)).symm
  have hAc := hcompl hAm hA
  have hBc := hcompl hBm hB
  have hCc := hcompl hCm hC
  have hDc := hcompl hDm hD
  have hsum0 : Tendsto (fun n ↦ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ +
      (μ n).real (C n)ᶜ + (μ n).real (D n)ᶜ) atTop (𝓝 0) := by
    simpa using ((hAc.add hBc).add hCc).add hDc
  have hunion0 : Tendsto (fun n ↦ (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hsub : (A n ∩ B n ∩ C n ∩ D n)ᶜ ⊆ (A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ ∪ (D n)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and] at hx
      simp only [Set.mem_union, Set.mem_compl_iff]
      tauto
    calc (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ
        ≤ (μ n).real ((A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ ∪ (D n)ᶜ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (μ n).real ((A n)ᶜ ∪ (B n)ᶜ ∪ (C n)ᶜ) + (μ n).real (D n)ᶜ := measureReal_union_le _ _
      _ ≤ ((μ n).real ((A n)ᶜ ∪ (B n)ᶜ) + (μ n).real (C n)ᶜ) + (μ n).real (D n)ᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ + (μ n).real (C n)ᶜ + (μ n).real (D n)ᶜ :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
  refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hunion0 :
    Tendsto (fun n ↦ 1 - (μ n).real (A n ∩ B n ∩ C n ∩ D n)ᶜ) atTop (𝓝 1)).congr fun n ↦ ?_
  rw [probReal_compl_eq_one_sub ((((hAm n).inter (hBm n)).inter (hCm n)).inter (hDm n))]; ring

private lemma tendsto_log_div_self_atTop' :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have h := (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  exact (h.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp

/-- **Theorem `thm:rapid-mixing`** (`arXiv:2610.25391v2`, Section 1, lines 40--47 and Section 5,
lines 815--830): Fix `η ∈ (0, 1)`. For all sufficiently large `d > 1` (depending only on `η`) and
every integer `q ≥ (1 + η) d`, there exists a constant `C = C(η, d, q) > 0` (independent of `n` and
`ε`) such that with probability `1 - o_n(1)` over `G ~ G(n, d/n)`, the uniform `q`-coloring
distribution `μ_{G,q}` is well-defined and the single-site Glauber dynamics `glauberTransition μ`
is stochastic, primitive, reversible with respect to `supportLaw μ`, and has mixing time
`τ_mix(P_GD, ε) ≤ n ^ C * (1 + log (1 / ε))` for every `ε ∈ (0, 1)`. -/
theorem rapid_mixing {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀, ∀ q : ℕ, (1 + η) * d ≤ q →
      ∃ C : ℝ, 0 < C ∧
        Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
            IsProbDist μ ∧
              IsStochasticMatrix (glauberTransition μ) ∧
              (glauberTransition μ).IsPrimitive ∧
              IsReversibleMeasure (glauberTransition μ) (supportLaw μ) ∧
              (glauberTransition μ).relaxationTime ≤ (n : ℝ) ^ C ∧
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ((glauberTransition μ).mixingTime (supportLaw μ) ε : ℝ) ≤
                  (n : ℝ) ^ C * (1 + Real.log (1 / ε))})
          atTop (𝓝 1) := by
  obtain ⟨d_SI, _, hsi⟩ := spectral_independence hη₀ hη₁
  obtain ⟨d_BP, _, hperc⟩ := buffered_percolation hη₀
  obtain ⟨d_EF, _, hent_hp⟩ := buffered_entropic_factorization_high_prob hη₀
  let d₀ : ℝ := max d_SI (max d_BP (max d_EF (max 3 (3 / η))))
  have hd₀1 : 1 < d₀ :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3)
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨d₀, hd₀1, fun d hd q hq ↦ ?_⟩
  have hd_SI : d_SI ≤ d := (le_max_left _ _).trans hd
  have hd_BP : d_BP ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd_EF : d_EF ≤ d :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hd_3 : (3 : ℝ) ≤ d :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hd_eta : 3 / η ≤ d :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hd0 : 0 < d := by linarith
  let D := erCutoffD η d
  have hD_ge3 : 3 ≤ D := by
    dsimp [D]; rw [erCutoffD_def]
    exact Nat.le_floor (by nlinarith)
  have hD1 : 1 ≤ D := by omega
  have hD_le : (D : ℝ) ≤ (1 + η / 3) * d := by
    dsimp [D]; rw [erCutoffD_def]
    exact Nat.floor_le (by positivity)
  have hqD : D + 2 ≤ q := by
    have h23 : 2 ≤ (2 / 3 : ℝ) * η * d := by
      have h1 := (div_le_iff₀ hη₀).mp hd_eta
      nlinarith
    have hreal : (D : ℝ) + 2 ≤ (q : ℝ) := by linarith
    exact_mod_cast hreal
  have hq5 : 5 ≤ q := by omega
  obtain ⟨C_SI, hCSI, hsi_d⟩ := hsi d hd_SI
  have hsi_prob : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        IsSpectrallyIndependent
          (uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q))))
          (C_SI * Real.log n)}) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsi_d q hq) tendsto_const_nhds
      (Eventually.of_forall fun _ ↦
        measureReal_mono (fun _ hG ↦ hG.2) (measure_ne_top _ _))
      (Eventually.of_forall fun _ ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
          (by rw [measureReal_def, measure_univ, ENNReal.toReal_one]))
  obtain ⟨p, _, _, K, B, _, hB, hEF_prob⟩ :=
    hent_hp d hd_EF C_SI hCSI q (by omega) hqD hsi_prob
  obtain ⟨_, _, _, _, K₁, _, hK₁, _, _, hfail_TU⟩ := hperc d hd_BP
  let c_d : ℝ := Real.exp (-d) / 2
  have hcd : 0 < c_d := by dsimp [c_d]; positivity
  have hU_prob : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
        c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}) atTop (𝓝 1) :=
    buffered_isolated_card_lower_bound (D := D) hd0
  have hTU_prob := (buffered_percolation_good_prob_ge hfail_TU).2
  let C₁ : ℝ := 2 + (q : ℝ) + 2 * (1 + (D : ℝ) * K₁) * Real.log q + B
  let C : ℝ := C₁ + ((max 1 (Nat.ceil (Real.log q)) + 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hlogq : 0 < Real.log q := Real.log_pos hq1
    dsimp [C, C₁]; positivity
  refine ⟨C, hC_pos, ?_⟩
  let EvU (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ)}
  let EvTU (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj], ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
      (∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
        IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∧ (R.card : ℝ) ≤ K₁ * Real.log n}
  let EvEF (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
      let ν := marginalSpinDist μ (bufU G D)
      let b := 1 / (q : ℝ) ^ (D + 1)
      let r := Nat.floor (((p : ℝ) / 4) * ((bufU G D).card : ℝ))
      let R₀ := Nat.ceil (4 * (C_SI * Real.log n) / b ^ 2)
      let C_r := blockEntropicConstant (bufU G D).card r R₀
      let C_LD := 2 * C_r * (4 * b ^ (-(3 * (K * Real.log n) + 1)))
      0 < C_LD ∧
        (∀ f : (↥(bufU G D) → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
          spinEnt ν f ≤ C_LD * ∑ u : ↥(bufU G D), condSpinEnt ν {u} f) ∧
        discRelaxationTime ν (singleSiteContinuousGen ν) ≤ C_LD ∧
        C_LD ≤ (n : ℝ) ^ B}
  let EvTarget (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      let μ := uniformListColoringDist G (fun _ ↦ (Finset.univ : Finset (Fin q)))
      IsProbDist μ ∧
        IsStochasticMatrix (glauberTransition μ) ∧
        (glauberTransition μ).IsPrimitive ∧
        IsReversibleMeasure (glauberTransition μ) (supportLaw μ) ∧
        (glauberTransition μ).relaxationTime ≤ (n : ℝ) ^ C ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ((glauberTransition μ).mixingTime (supportLaw μ) ε : ℝ) ≤
            (n : ℝ) ^ C * (1 + Real.log (1 / ε))}
  have hinter1 : Tendsto (fun n ↦ (G(Fin n, erEdgeProb d n)).real (EvU n ∩ EvTU n ∩ EvEF n))
      atTop (𝓝 1) := by
    simpa only [Set.inter_assoc, Set.inter_self] using tendsto_inter_four_of_tendsto_one'
      (fun n ↦ G(Fin n, erEdgeProb d n)) EvU EvTU EvEF EvEF
      (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
      (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
      hU_prob hTU_prob hEF_prob hEF_prob
  have hev_sub : ∀ᶠ n : ℕ in atTop,
      EvU n ∩ EvTU n ∩ EvEF n ⊆ EvTarget n := by
    filter_upwards [eventually_ge_atTop 3] with n hn3
    intro G ⟨⟨hU_ev, hTU_ev⟩, hEF_ev⟩ inst
    have hU_le : c_d * (n : ℝ) ≤ ((bufU G D).card : ℝ) := @hU_ev inst
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hU_pos : 0 < ((bufU G D).card : ℝ) := lt_of_lt_of_le (mul_pos hcd hn0) hU_le
    have hU_ne : (bufU G D).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hU_pos)
    obtain ⟨hCLD_pos, hent, _, hCLD_le⟩ := @hEF_ev inst
    have hrm := rapid_mixing_deterministic G hn3 hD1 hq5 hqD hK₁.le hB.le hCLD_pos.le hU_ne
      (fun R hR _ ↦ (@hTU_ev inst R hR).1) (fun R hR ↦ (@hTU_ev inst R hR).2) hent hCLD_le
    exact hrm.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter1 tendsto_const_nhds
    (by filter_upwards [hev_sub] with n hn; exact measureReal_mono hn (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one]))

end MainTheorem

end Papers.arxiv_2610_25391
